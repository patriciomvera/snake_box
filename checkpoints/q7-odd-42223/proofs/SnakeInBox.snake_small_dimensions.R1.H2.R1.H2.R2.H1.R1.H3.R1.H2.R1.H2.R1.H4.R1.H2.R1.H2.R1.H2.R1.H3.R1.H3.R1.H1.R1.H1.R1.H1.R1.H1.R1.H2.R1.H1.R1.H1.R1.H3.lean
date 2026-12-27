import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2472778 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 155653) (lf 155653)) (lf 125905424130181) (lf 13490495621) (lf 7449960495)) (node (node (lf 112711552835717) (lf 10469629980) (lf 112711552835717) (lf 112711552835717)) (lf 6936768500368374268044) (lf 1958095) (lf 141304359002361)) (node (node (lf 100066162565254) (lf 16644489270) (lf 100066162565254) (lf 100066162565254)) (lf 1396149973036711958) (lf 16980353229) (lf 3178785)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 1612349146651181126) (lf 3408215))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 40136939708425) (lf 202317522370640)) (node (node (lf 2214731785) (lf 1376335) (lf 2214731785) (lf 2214731785)) (lf 7449600047) (lf 1810629) (lf 3227907)) (node (node (lf 32437673631771) (lf 109964048269376) (lf 32437673631771) (lf 32437673631771)) (lf 12953493657) (lf 123160269275294) (lf 3457327)) (node (lf 53330676293649) (lf 69823216705567) (lf 136904835915945) (lf 3408225))) (node (node (node (lf 1630343) (lf 2031623) (lf 1630343) (lf 1630343)) (lf 15637749897) (lf 8560262142083443753096) (lf 8389615707)) (node (node (lf 1543675923) (lf 13892943916) (lf 1543675923) (lf 1543675923)) (lf 3288702993) (lf 1549287205854838808) (lf 3195149)) (node (node (lf 10478164982626875817996) (lf 2031683) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 11584834533905444192282) (lf 8302034753247350751392) (lf 3440955)) (node (lf 123708011454609) (lf 140200551866527) (lf 15906726059) (lf 3506535))) (node (node (node (lf 7379382255801213173892) (lf 13892780056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 15906513101) (lf 140754468831420)) (node (node (lf 99516339626117) (lf 123157382692916) (lf 99516339626117) (lf 99516339626117)) (lf 3691405347) (lf 68725987057755) (lf 3293463)) (node (node (lf 2214846487) (lf 15301640271) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 1603340847750594596) (lf 3227975)) (node (lf 55528894275619) (lf 141300197744801) (lf 68726792429645) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 15369543813) (lf 69826438324327)) (node (node (lf 9961593105864873607174) (lf 125354795368476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709974640019669132) (lf 53331750395921) (lf 141304358969537)) (node (node (lf 18143619768329) (lf 12482797626) (lf 18143619768329) (lf 18143619768329)) (lf 12819292311) (lf 1135030266232406172) (lf 3211559)) (node (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244527) (lf 13208364209366475784230) (lf 3539287))) (node (node (node (lf 13221601413) (lf 1105987) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 12101460469257547055112) (lf 202317522141232)) (node (node (lf 5436088337) (lf 15302197348) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 52232775720983) (lf 3318163)) (node (node (lf 10404368998033204142098) (lf 123158187999296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711590041) (lf 53332690051105) (lf 3424565)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 128108474212521) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 17046683655) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 32438613270563) (lf 1925327) (lf 8523833403)) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 16711885001) (lf 3244303)) (node (node (lf 121506840682651) (lf 13893173320) (lf 121506840682651) (lf 121506840682651)) (lf 11585104749883086422042) (lf 9445746396616225063072) (lf 3326271)) (node (lf 2885984291) (lf 9371810785588483047582) (lf 7315742821) (lf 3285391))) (node (node (node (lf 24740957921293) (lf 126454038577176) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 13758931085) (lf 2089087)) (node (node (lf 810733705035423876) (lf 138550545711156) (lf 810733705035423876) (lf 810733705035423876)) (lf 1482805) (lf 53332555702301) (lf 3473689)) (node (node (lf 4228112411) (lf 2031695) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 130307766132901) (lf 3408201)) (node (lf 10773348923200854310916) (lf 9445602264933595480224) (lf 130307900350637) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 10470088732) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 98530627489893313900199942) (lf 131407411994799)) (node (node (lf 1302663) (lf 139648446742556) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 6510223377) (lf 141304224555201)) (node (node (lf 10330320810210796666888) (lf 12482953274) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711606453) (lf 69825498701911) (lf 3195179)) (node (node (lf 35736342732825) (lf 139653278580836) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211743) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 1105927) (lf 1695879) (lf 1105927) (lf 1105927)) (lf 11342766245) (lf 128107668906183) (lf 811059)) (node (node (lf 10805715085) (lf 17047027838) (lf 10805715085) (lf 10805715085)) (lf 16040583343) (lf 1540282755513507862) (lf 3449251)) (node (node (lf 10604478619) (lf 138551351017536) (lf 10604478619) (lf 10604478619)) (lf 16711491737) (lf 12986944728738600517712) (lf 3359031)) (node (lf 88521223381137) (lf 140200686117051) (lf 1925227) (lf 3391845))) (node (node (node (lf 110510650499205) (lf 94568200896536) (lf 110510650499205) (lf 110510650499205)) (lf 10994520702001000833058) (lf 6241787981) (lf 1711436586065690716)) (node (node (lf 15944596496389) (lf 100067638165556) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 123709622395033) (lf 3440913)) (node (node (lf 6936696433977169445004) (lf 126457259802696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 855787295844155546) (lf 7181492323) (lf 3440961)) (node (lf 6644129827) (lf 175926223028272) (lf 59930565189677) (lf 3408241))) (node (node (node (lf 9887652997286160605188) (lf 11275567132) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11068532859376786292748) (lf 1695823) (lf 1720444884831944766)) (node (node (lf 30238650343447) (lf 12214362166) (lf 30238650343447) (lf 30238650343447)) (lf 1387137825643986964) (lf 12839492374438441861148) (lf 3244315)) (node (node (lf 6375858207) (lf 17046683727) (lf 6375858207) (lf 6375858207)) (lf 139101174472877) (lf 1062977070777794724) (lf 3195211)) (node (lf 99517413499043) (lf 1613893) (lf 130307497500845) (lf 3391869)))) (node (node (node (node (lf 1409392645) (lf 11543830572) (lf 1409392645) (lf 1409392645)) (lf 10846928735012479320070) (lf 1035941177416278150) (lf 1144045712696787118)) (node (node (lf 1187857) (lf 12483625018) (lf 1187857) (lf 1187857)) (lf 4228243499) (lf 1008921229322191048) (lf 1157564758855778496)) (node (node (lf 10330573015638421438472) (lf 16644522042) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282306713) (lf 69825364418591) (lf 3391789)) (node (node (lf 53330676293661) (lf 16913465468) (lf 53330676293661) (lf 53330676293661)) (lf 34638576148527) (lf 136904835916005) (lf 3277151))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 11342749833) (lf 7969930299079227113608) (lf 16712016089)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (lf 3288719405) (lf 53332287348809) (lf 3383707)) (node (node (lf 51129505521685) (lf 704579) (lf 51129505521685) (lf 51129505521685)) (lf 1116998272919339160) (lf 12986944727638820388896) (lf 3506487)) (node (lf 123705863938193) (lf 105015911309487) (lf 8255299691) (lf 3539301))) (node (node (node (lf 110511187435657) (lf 105563317338136) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 7315496973) (lf 208915598770268)) (node (node (lf 10182728842672787832836) (lf 109963242962996) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3959857203) (lf 6376104027) (lf 3473683)) (node (node (lf 8117414155484147122316) (lf 704591) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 1876069) (lf 3547567)) (node (lf 93469629776035) (lf 175926222913568) (lf 7315693613) (lf 3506545))) (node (node (node (lf 95117487743109) (lf 102265050841116) (lf 95117487743109) (lf 95117487743109)) (lf 130304812884139) (lf 909391) (lf 140754603065534)) (node (node (lf 47832446984211) (lf 12214517814) (lf 47832446984211) (lf 47832446984211)) (lf 103366241058964) (lf 15101304989) (lf 3391773)) (node (node (lf 12819095707) (lf 15435874390) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 1892455) (lf 3342667)) (node (lf 95119098552453) (lf 11953832472922519257092) (lf 1135037413930401964) (lf 3506557))))) (node (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (lf 99517413499013) (lf 15369609413) (lf 8523735143)) (node (node (lf 112711552966797) (lf 13892812828) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486564) (lf 1712209) (lf 141304359002337)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 1396146124410372118) (lf 14832738461) (lf 3178789)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 9298023808193998979228) (lf 1612349146651181094) (lf 3424599))) (node (node (node (lf 13221568645) (lf 12482723847) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 44535120453641) (lf 202317522370608)) (node (node (lf 3288473609) (lf 1695912) (lf 3288473609) (lf 3288473609)) (lf 91277957943850287122169894) (lf 1613973) (lf 3252619)) (node (node (lf 32437539397651) (lf 12885549120) (lf 32437539397651) (lf 32437539397651)) (lf 16711688373) (lf 139652943691934) (lf 3178801)) (node (lf 87046200935750735069642768) (lf 69823216672815) (lf 128108608430249) (lf 3440993))) (node (node (node (lf 1122313) (lf 2031751) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 8389615675)) (node (node (lf 1812111379) (lf 11543429164) (lf 1812111379) (lf 1812111379)) (lf 4362477585) (lf 15101272265) (lf 3326221)) (node (node (lf 10478164982626875768844) (lf 16912449603) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 11585104751532957909034) (lf 9445746397716005191840) (lf 3506491)) (node (lf 8265006124671624741008) (lf 140200551833775) (lf 16040943787) (lf 3539303))) (node (node (node (lf 7379454313395251101828) (lf 10201251864) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167055019) (lf 14027432077) (lf 140754468700348)) (node (node (lf 10537312389) (lf 125356405981236) (lf 10537312389) (lf 10537312389)) (lf 3691405331) (lf 53332555816989) (lf 3375385)) (node (node (lf 4228128799) (lf 15302516836) (lf 4228128799) (lf 4228128799)) (lf 103916399599773) (lf 1603336999258325028) (lf 3293511)) (node (lf 29140078338053) (lf 12953559201) (lf 68726792429613) (lf 3506547)))) (node (node (node (node (lf 1335431) (lf 10200743943) (lf 1335431) (lf 1335431)) (lf 8412526040113757855906) (lf 1026932878649892996) (lf 69826438324271)) (node (node (lf 1302673) (lf 126454307012636) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 6510223433) (lf 141304358772929)) (node (node (lf 18143619751945) (lf 109963645616186) (lf 18143619751945) (lf 18143619751945)) (lf 104465886920854) (lf 1826911) (lf 3227943)) (node (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244511) (lf 128108608413863) (lf 3178841))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 12101460473106039095304) (lf 202317387923504)) (node (node (lf 5436219409) (lf 15436415078) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 48934106488855) (lf 3326211)) (node (node (lf 10404369013426501156891) (lf 125357211287616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12953395353) (lf 53332690018337) (lf 3473717)) (node (lf 123705863954589) (lf 106115691405495) (lf 136904835670185) (lf 3539297))) (node (node (node (lf 9740205138888510980100) (lf 17046757502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 58826892337187) (lf 15705161932) (lf 8255266875)) (node (node (lf 15944596496403) (lf 16644407340) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783081) (lf 14564270233) (lf 3260687)) (node (node (lf 121506572230797) (lf 13422477384) (lf 121506572230797) (lf 121506572230797)) (lf 105015911211163) (lf 6913040483) (lf 3350935)) (node (lf 6644080675) (lf 1581121) (lf 8389501035) (lf 3309935))) (node (node (node (lf 42333143965709) (lf 16644243480) (lf 42333143965709) (lf 42333143965709)) (lf 59926672416811) (lf 15906611405) (lf 69826438225983)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 169328347856932) (lf 68725987057693) (lf 3490073)) (node (node (lf 6375596059) (lf 2031823) (lf 6375596059) (lf 6375596059)) (lf 106115557138589) (lf 130307497435301) (lf 3424585)) (node (lf 95119098552483) (lf 565315) (lf 139104127639725) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 1376263) (lf 1409359877) (lf 1409359877)) (lf 30239724199971) (lf 98531217785703672605851654) (lf 140203773485231)) (node (node (lf 1695903) (lf 11544100908) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 123709085556937) (lf 141303956119745)) (node (node (lf 10330573015638421454868) (lf 123157785346106) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12953510057) (lf 53332690001951) (lf 3244331)) (node (node (lf 53328528777241) (lf 16644882534) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 127558852591782) (lf 3342685))) (node (node (node (lf 73735) (lf 704519) (lf 73735) (lf 73735)) (lf 11879653543) (lf 128107132035269) (lf 203417839222834)) (node (node (lf 14026940557) (lf 98967589650476) (lf 14026940557) (lf 14026940557)) (lf 8781505959783715651750) (lf 1540279456911376406) (lf 3482023)) (node (node (lf 12483543195) (lf 139650862661696) (lf 12483543195) (lf 12483543195)) (lf 864791196094234776) (lf 12986944728738600517664) (lf 3408183)) (node (lf 106113677893785) (lf 140200686117047) (lf 7449976939) (lf 3424613))) (node (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 10994736874783114616866) (lf 6241755205) (lf 208915598884972)) (node (node (lf 29139004497941) (lf 102266661453876) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 136904298930329) (lf 3457297)) (node (node (lf 8117288054694580748428) (lf 16644636744) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 103366643761306) (lf 6913024035) (lf 3473729)) (node (lf 11208532131) (lf 175926223028256) (lf 68726792478765) (lf 3441009))) (node (node (node (lf 9887797112474236461060) (lf 94568469331996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11068532859376786243596) (lf 663631) (lf 1720444884026638398)) (node (node (lf 47830836387863) (lf 109963377180726) (lf 47830836387863) (lf 47830836387863)) (lf 169328347742228) (lf 12839492372788972978204) (lf 3277083)) (node (node (lf 10805829787) (lf 17047347326) (lf 10805829787) (lf 10805829787)) (lf 139101174472861) (lf 127558718357668) (lf 3244363)) (node (lf 125905692565667) (lf 55530505183301) (lf 139104127393965) (lf 3416479)))) (node (node (node (node (lf 2483134469) (lf 12080021511) (lf 2483134469) (lf 2483134469)) (lf 10847144907794593103878) (lf 126457663250566) (lf 7449976881)) (node (node (lf 1140957193) (lf 12886278208) (lf 1140957193) (lf 1140957193)) (lf 7449468971) (lf 941365585509941392) (lf 1157563659344150720)) (node (node (lf 10805780629) (lf 138550948364346) (lf 10805780629) (lf 10805780629)) (lf 16711606441) (lf 105784551419033653416149022) (lf 3440941)) (node (node (lf 35736342700049) (lf 17047683198) (lf 35736342700049) (lf 35736342700049)) (lf 34638576148511) (lf 128108608659657) (lf 3318163))) (node (node (node (lf 1122439) (lf 15301640199) (lf 1122439) (lf 1122439)) (lf 15637749925) (lf 8560226109437932765320) (lf 140754200363224)) (node (node (lf 14027071633) (lf 11543273516) (lf 14027071633) (lf 14027071633)) (lf 4362477615) (lf 53332287348761) (lf 3178761)) (node (node (lf 51129237020685) (lf 15033172035) (lf 51129237020685) (lf 51129237020685)) (lf 1116998272785121432) (lf 123710025113761) (lf 3522871)) (node (lf 123708011454621) (lf 105015911309471) (lf 7449960491) (lf 3359079))) (node (node (node (lf 110512261177481) (lf 10201096216) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431523) (lf 100344827939109294114897932) (lf 141304224653501)) (node (node (lf 86321931657349) (lf 12080242740) (lf 86321931657349) (lf 86321931657349)) (lf 3557187619) (lf 6241869851) (lf 3522835)) (node (node (lf 8117414157133615890572) (lf 1695830) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472891) (lf 59930162520101) (lf 3195205)) (node (lf 1351717) (lf 12953575613) (lf 8389501005) (lf 3539313))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 130304007577765) (lf 1712335) (lf 140754602934462)) (node (node (lf 47832447049751) (lf 123157516910646) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 139103322218701) (lf 3440925)) (node (node (lf 14966579355) (lf 2031702) (lf 14966579355) (lf 14966579355)) (lf 139100905906333) (lf 61029808365607) (lf 3391821)) (node (lf 125905692598437) (lf 11953940561512599404548) (lf 1957999) (lf 3539325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229502117) (lf 13758931077) (lf 7449927727)) (node (node (lf 918820095555379332) (lf 10469687324) (lf 918820095555379332) (lf 918820095555379332)) (lf 8707655931444491223180) (lf 5436448841) (lf 141304359002305)) (node (node (lf 18143619768341) (lf 139650191573046) (lf 18143619768341) (lf 18143619768341)) (lf 1396149973036613654) (lf 16980353181) (lf 3195173)) (node (node (lf 18144022470681) (lf 16644833376) (lf 18144022470681) (lf 18144022470681)) (lf 1564735) (lf 1612345298024710182) (lf 3473751))) (node (node (node (lf 10000375941) (lf 12885426183) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 44535120437257) (lf 1657385143260282928)) (node (node (lf 5435957257) (lf 1376342) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 14832836805) (lf 3285391)) (node (node (lf 50031738724379) (lf 13893107776) (lf 50031738724379) (lf 50031738724379)) (lf 12148088985) (lf 1843297) (lf 3375413)) (node (lf 87046201075363972919820304) (lf 69823216672799) (lf 136904835899593) (lf 3473761))) (node (node (node (lf 40133852209157) (lf 16912449543) (lf 40133852209157) (lf 40133852209157)) (lf 1400875) (lf 1695949) (lf 8523833451)) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (lf 11215908654132681342992) (lf 16711950553) (lf 3162383)) (node (node (lf 88521223397525) (lf 17046683715) (lf 88521223397525) (lf 88521223397525)) (lf 11585104751532957909018) (lf 9445746397716005126304) (lf 3522875)) (node (lf 1335331) (lf 140200551833759) (lf 130857723322538) (lf 3359083))) (node (node (node (lf 7379454317793297612932) (lf 123155503644696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 129205167022243) (lf 14832738501) (lf 1153060608667254972)) (node (node (lf 12147990677) (lf 126455917625396) (lf 12147990677) (lf 12147990677)) (lf 3959840803) (lf 68725718605853) (lf 3408153)) (node (node (lf 6375612447) (lf 15435874383) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 13134568224772871192612) (lf 3342663)) (node (lf 55528894341157) (lf 17248559293) (lf 68726792233005) (lf 3539315)))) (node (node (node (node (lf 10872733828) (lf 10201653272) (lf 10872733828) (lf 10872733828)) (lf 8412490009117514285188) (lf 1630279) (lf 110621361574202983892762670)) (node (node (lf 1433745) (lf 16644276252) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 53331750363153) (lf 141304224751841)) (node (node (lf 48930482233365) (lf 12482895930) (lf 48930482233365) (lf 48930482233365)) (lf 12953510069) (lf 53332690034775) (lf 3260711)) (node (node (lf 53330676293663) (lf 16644866148) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 130857454854342) (lf 3342681))) (node (node (node (lf 13221798021) (lf 1695751) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 128106595147973) (lf 1007715)) (node (node (lf 82209907429036952849055752) (lf 2031784) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12819226791) (lf 52232641372183) (lf 3350935)) (node (node (lf 10404369013426501148690) (lf 126456722931776) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711688361) (lf 53332555800609) (lf 3506485)) (node (lf 123705863954585) (lf 106115691405487) (lf 1117020816129425608) (lf 3342691))) (node (node (node (lf 84122371432581) (lf 85772107743256) (lf 84122371432581) (lf 84122371432581)) (lf 58827831877675) (lf 1679437) (lf 8255135803)) (node (node (lf 29138736029715) (lf 138550008840236) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 16711884953) (lf 3293455)) (node (node (lf 121508719730843) (lf 123158724870216) (lf 121508719730843) (lf 121508719730843)) (lf 104466222637226) (lf 7181475939) (lf 3375425)) (node (lf 2886000675) (lf 35738356162593) (lf 7315742765) (lf 3342703))) (node (node (node (lf 42334217707533) (lf 138548666662936) (lf 42334217707533) (lf 42334217707533)) (lf 59926672416805) (lf 15906480269) (lf 1720444884832075870)) (node (node (lf 30238247673875) (lf 102266795671606) (lf 30238247673875) (lf 30238247673875)) (lf 169328347856916) (lf 68725718491165) (lf 3522841)) (node (node (lf 4228112407) (lf 16912449615) (lf 4228112407) (lf 4228112407)) (lf 139101174472885) (lf 129757943210180) (lf 3457353)) (node (lf 99517145063587) (lf 581699) (lf 139104127590605) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 1376391) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 98531217821735768159698950) (lf 140203773452463)) (node (node (lf 1695919) (lf 12080971828) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 123709085556881) (lf 1157564759124410592)) (node (node (lf 10330573011789929414664) (lf 125356808634426) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12953510041) (lf 69825498701855) (lf 3309867)) (node (node (lf 35736342732817) (lf 138553901154406) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956079) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 188423) (lf 1106006) (lf 188423) (lf 188423)) (lf 11342766217) (lf 114912455598217) (lf 17249018089)) (node (node (lf 11879456905) (lf 100067101294636) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 12617996333166656798742) (lf 3514795)) (node (node (lf 1286173) (lf 13422362691) (lf 1286173) (lf 1286173)) (lf 1116998272919437464) (lf 12986944728738600452128) (lf 3424567)) (node (lf 123705863938201) (lf 140200686117039) (lf 7315742763) (lf 3457381))) (node (node (node (lf 110512261111941) (lf 100065759117336) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318601250) (lf 7315628109) (lf 208915598884956)) (node (node (lf 29138736029701) (lf 105565196386356) (lf 29138736029701) (lf 29138736029701)) (lf 864788446912512144) (lf 136903761928345) (lf 3490065)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466155389082) (lf 7181459491) (lf 3506497)) (node (lf 11476967587) (lf 1441187619047604256) (lf 8389501029) (lf 3457393))) (node (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390292621) (lf 647239) (lf 141304358887615)) (node (node (lf 47832447000599) (lf 12214460470) (lf 47832447000599) (lf 47832447000599)) (lf 12685058213) (lf 15101305037) (lf 3326235)) (node (node (lf 12819112095) (lf 15033172054) (lf 12819112095) (lf 12819112095)) (lf 103915996946589) (lf 129757741613220) (lf 3260747)) (node (lf 125906229436579) (lf 55530236715013) (lf 1135037413930598604) (lf 3441021)))) (node (node (node (node (lf 2483200005) (lf 12080701492) (lf 2483200005) (lf 2483200005)) (lf 96218610196643) (lf 1646665) (lf 7449747505)) (node (node (lf 2214731789) (lf 1376323) (lf 2214731789) (lf 2214731789)) (lf 4228243495) (lf 1008921229322190992) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 139650460008506) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711606425) (lf 105785658223678075989245982) (lf 3457325)) (node (node (lf 53328528744465) (lf 139654889193596) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705591) (lf 128108608659625) (lf 3342687))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (lf 15637815465) (lf 8560262138234951729288) (lf 8523849851)) (node (node (lf 14027202705) (lf 109962706092076) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 48934106505241) (lf 3326217)) (node (node (lf 10477894764999764770828) (lf 15301640259) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1531963) (lf 141302345474257) (lf 3359035)) (node (lf 123705863905425) (lf 140200551866551) (lf 109412288176133265261609002) (lf 3424615))) (node (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 14027432133) (lf 139104127525053)) (node (node (lf 10537345173) (lf 13893009460) (lf 10537345173) (lf 10537345173)) (lf 3557187603) (lf 6376087579) (lf 3178773)) (node (node (lf 1302559) (lf 15033172047) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 55531981545509) (lf 3227973)) (node (lf 29140078338083) (lf 12953575585) (lf 8389500973) (lf 3359091))) (node (node (node (lf 112711552868493) (lf 10469531676) (lf 112711552868493) (lf 112711552868493)) (lf 130304812884133) (lf 1695943) (lf 1153061708313116862)) (node (node (lf 84023517438318590189256710) (lf 125356540198966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307581975) (lf 123709890863261) (lf 3490077)) (node (node (lf 12819095703) (lf 16912449622) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 56631493189671) (lf 3440973)) (node (lf 99517145063557) (lf 13758963909) (lf 7449960551) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 125907840311429) (lf 8523735087)) (node (node (lf 918828891648401540) (lf 123155772080156) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488486540) (lf 6510223437) (lf 141304358969569)) (node (node (lf 13745439023113) (lf 105565599039546) (lf 13745439023113) (lf 13745439023113)) (lf 12819292327) (lf 139103053652125) (lf 3227941)) (node (node (lf 35736342749213) (lf 138553498501216) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244535) (lf 1612349146650951718) (lf 3490135))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 12101460473106039095364) (lf 1657385143260282928)) (node (node (lf 3288604689) (lf 15033761888) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 120960776175764) (lf 3293443)) (node (node (lf 50031738707987) (lf 12885606464) (lf 50031738707987) (lf 50031738707987)) (lf 16711590057) (lf 53332690051153) (lf 3391797)) (node (lf 88521357631641) (lf 96114251527134608856825886) (lf 136904835899561) (lf 3490145))) (node (node (node (lf 40133852274697) (lf 16912539772) (lf 40133852274697) (lf 40133852274697)) (lf 32438747504683) (lf 1925325) (lf 8523833435)) (node (node (lf 10109040946669330530323) (lf 125355869110316) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 97318524526761) (lf 15101272217) (lf 3211535)) (node (node (lf 88521223397517) (lf 13422420040) (lf 88521223397517) (lf 88521223397517)) (lf 11585104751532957843482) (lf 9445746397715736690848) (lf 3277119)) (node (lf 2617548835) (lf 7084410014100092207262) (lf 1941613) (lf 3441003))) (node (node (node (lf 1155085) (lf 125354526933016) (lf 1155085) (lf 1155085)) (lf 1053937981860438178) (lf 15906480325) (lf 139104060407996)) (node (node (lf 12147925125) (lf 16644472884) (lf 12147925125) (lf 12147925125)) (lf 3959840787) (lf 68725987057741) (lf 3424537)) (node (node (lf 2080595991) (lf 15436734566) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 1603340847750348836) (lf 3375433)) (node (lf 55528894275589) (lf 17248559265) (lf 139104127639781) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 10469212167) (lf 1089541) (lf 1089541)) (lf 8412526040113757855876) (lf 56630687899719) (lf 140203773485287)) (node (node (lf 1695889) (lf 138548935098396) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 5436416017) (lf 141304224751809)) (node (node (lf 48929945329673) (lf 13893058618) (lf 48929945329673) (lf 48929945329673)) (lf 12282405033) (lf 69825498701915) (lf 3309863)) (node (node (lf 18143888220177) (lf 138553766936676) (lf 18143888220177) (lf 18143888220177)) (lf 35738356211759) (lf 130857454854310) (lf 3195229))) (node (node (node (lf 7231862348606289805445) (lf 1105999) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 128107132035271) (lf 1007667)) (node (node (lf 9731940489) (lf 16912810108) (lf 9731940489) (lf 9731940489)) (lf 16040452263) (lf 1540282755513507910) (lf 3416479)) (node (node (lf 102815008792731) (lf 16644571200) (lf 102815008792731) (lf 102815008792731)) (lf 16711688345) (lf 53332555735073) (lf 3522869)) (node (lf 123708011454623) (lf 106115691405471) (lf 1049465172316979368) (lf 3375461))) (node (node (node (lf 92918464454789) (lf 11275534360) (lf 92918464454789) (lf 92918464454789)) (lf 58827831861283) (lf 5436448837) (lf 2072701)) (node (node (lf 29139004465171) (lf 139649520484396) (lf 29139004465171) (lf 29139004465171)) (lf 97318390276241) (lf 136904298930377) (lf 3326223)) (node (node (lf 103914654638229) (lf 125357748158536) (lf 103914654638229) (lf 103914654638229)) (lf 104466222637210) (lf 6778806307) (lf 3408193)) (node (lf 6644097059) (lf 1441187619047604256) (lf 68726792478821) (lf 3375473))) (node (node (node (lf 24740957888517) (lf 139648178307096) (lf 24740957888517) (lf 24740957888517)) (lf 11068532859376786292772) (lf 8707854109071898083468) (lf 1720444884832075838)) (node (node (lf 47830433718291) (lf 105565330604086) (lf 47830433718291) (lf 47830433718291)) (lf 1387137825643986964) (lf 12839366271999406604316) (lf 3195163)) (node (node (lf 6375596055) (lf 16913129596) (lf 6375596055) (lf 6375596055)) (lf 106115557073053) (lf 129757943210148) (lf 3539273)) (node (lf 125905424130211) (lf 811075) (lf 139104127590573) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 11543085063) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 113263121064070) (lf 1076488969238724782)) (node (node (lf 927837191354318982) (lf 12215189558) (lf 927837191354318982) (lf 927837191354318982)) (lf 3154468903) (lf 123709085524113) (lf 1157564759124213952)) (node (node (lf 10330573015638421454856) (lf 126456320278586) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 16711688375) (lf 69825364451415) (lf 3326251)) (node (node (lf 53328528777233) (lf 139653412798566) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956063) (lf 130857387475110) (lf 3244383))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 15637749927) (lf 8560262142083443769540) (lf 17249018073)) (node (node (lf 14026940553) (lf 102266124582956) (lf 14026940553) (lf 14026940553)) (lf 35737416622125) (lf 1777753) (lf 3547567)) (node (node (lf 18143888236565) (lf 1695811) (lf 18143888236565) (lf 18143888236565)) (lf 1116992775226982552) (lf 12986944728738332016672) (lf 3473719)) (node (lf 106113677893777) (lf 140200686117023) (lf 7449960547) (lf 3506533))) (node (node (node (lf 92919001391241) (lf 102264782405656) (lf 92919001391241) (lf 92919001391241)) (lf 96218878664867) (lf 6241755149) (lf 1711436586065690716)) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 1117015867454455960) (lf 3358995)) (node (node (lf 8117414157133615939724) (lf 139651399532616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187757) (lf 106993846205060452603936802) (lf 3522881)) (node (lf 11476983971) (lf 1441187619047604256) (lf 7315693645) (lf 3482023))) (node (node (node (lf 9887797121271134789636) (lf 100066027552796) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 130303739125925) (lf 778319) (lf 140754603065566)) (node (node (lf 30238650327059) (lf 13893025846) (lf 30238650327059) (lf 30238650327059)) (lf 12685058197) (lf 16980386013) (lf 3375389)) (node (node (lf 10671579287) (lf 15301640278) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 1062977070777794724) (lf 3293515)) (node (lf 99517413531813) (lf 55530505150469) (lf 1067481769849749676) (lf 3473789)))) (node (node (node (node (lf 10000343173) (lf 12214255623) (lf 10000343173) (lf 10000343173)) (lf 100616656707747) (lf 44535120453701) (lf 7315529777)) (node (node (lf 3288473613) (lf 13423149128) (lf 3288473613) (lf 3288473613)) (lf 7449468967) (lf 1777861) (lf 3195139)) (node (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (lf 12953493673) (lf 140202833862815) (lf 3522861)) (node (lf 53330676293657) (lf 69823216705583) (lf 136904835915977) (lf 3375457))) (node (node (node (lf 1368199) (lf 15436144742) (lf 1368199) (lf 1368199)) (lf 128104984289417) (lf 8560262142083443769480) (lf 8389615723)) (node (node (lf 7674638256168252833928) (lf 11543371820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4362477613) (lf 53332287234073) (lf 3178765)) (node (node (lf 10478164982626875818004) (lf 15435874371) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 34638576050203) (lf 9445746397716005191888) (lf 3391803)) (node (lf 123708011454617) (lf 140200551866543) (lf 16040960235) (lf 3457383))) (node (node (node (lf 6198790635083801870468) (lf 10201194520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167038635) (lf 14832771277) (lf 140754468831452)) (node (node (lf 10268876933) (lf 12080300084) (lf 10268876933) (lf 10268876933)) (lf 3959873587) (lf 1810525) (lf 3227925)) (node (node (lf 2214846491) (lf 15034081376) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 1603340847750594628) (lf 3211591)) (node (lf 55528357404707) (lf 17248559295) (lf 7315497005) (lf 3391859))) (node (node (node (lf 95118293049477) (lf 109961632350236) (lf 95118293049477) (lf 95118293049477)) (lf 130303739076749) (lf 1827023) (lf 140203706269886)) (node (node (lf 86871620378758) (lf 126456051843126) (lf 86871620378758) (lf 86871620378758)) (lf 1396149973036711974) (lf 139103322218653) (lf 3522845)) (node (node (lf 14966579351) (lf 17046683734) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401697964) (lf 61029808136231) (lf 3359063)) (node (lf 125906229469349) (lf 15369576645) (lf 8523735147) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe1c4cfc2bf07a1 0x14ca4d0c9191196 0x14e24d1c4e30a1a 0x12c24d2c48709d2) (w 0x160a4d3c0fb0a26 0x12ca4d4c2170c0a 0x324d5c0f50976 0x18c417f49ad83fa)) (q (w 0x26b60f689ac935f 0x26c60dc81ab012d 0x1c8e36287eb0e45 0xc024d9c7f30e4d) (w 0x1ab435549b58e62 0x190c32949b7800a 0x26ee35887289373 0x197a4dec36d0cc1))) (q (q (w 0x1f9c3b949bf89ee 0x270600284430d42 0x270e045808d078d 0x27161d983bd06f9) (w 0x1d5a4e3c5010895 0xb5c17647578d6e 0x272e16c82ea9393 0x1cac4e6c7d70f69)) (q (w 0x1a8635186a0939f 0x1fb436346a3800a 0x274600280890d3e 0x1cc24e9c7e90ea1) (w 0x275e3a689d58ffe 0x1ffc3dd49d985fe 0x1fc24eec7af13b7 0x27863a789df8fe6)))) (q (q (q (w 0xb6417649e387a6 0x279e4dd87f493cb 0x27a616c865705da 0x18ca4f5c19f07a5) (w 0xf423efc6af0fbe 0x9ae1a1865304d6 0x1b3a4f6c1e505d5 0x1d94367c0890d5a)) (q (w 0x27c61af82f893df 0x1aea4f9c0e505f1 0x22402586c50fd6 0x1ae43ee863293eb) (w 0x27e60de809693ef 0x1fba4fdc1ef0019 0x19543ee89fd8ffe 0x1fcc37247dd8c66))) (q (q (w 0x1adc39749ff8e4e 0xf4a501c2ed1403 0x8240064a058306 0x1ffc3a64a0783ea) (w 0x282e4eb89ea9413 0x1e0a506c5ed0895 0x28464018a0f8fd2 0x1fa439a4a138962)) (q (w 0x199a50ac8030e6b 0x28662f78a178a0a 0x12c2506c5e71419 0x144450dc6b90efe) (w 0x287e2ce858e943b 0x32510c4a10ae9 0x1fa44014a238812 0x1ffc3fe4a258f7a))))) (q (q (q (q (w 0x15d2514c7af144f 0x1adc39d4a2b8812 0x1ef63f487bc8e77 0x19bc504ca090ff9) (w 0x28be51387ce945b 0x15d2518c9df0fa1 0x1d3c1ec4a338946 0x1fc43f987a0946b)) (q (w 0x1e9a51bc5330fe3 0x28e63aa87a78f52 0x27661c989d907a1 0x198a51dc9e107b1) (w 0x127c2b94a3d8a0a 0x29063ab83d8947f 0x1ae4521c74d07a1 0x1fb43b84a458e62))) (q (q (w 0x291e04484430d8e 0x292e3028a498bfa 0x44c39887ff0dc5 0x29361ce86708e63) (w 0x4c2527c7ff0f9d 0x281c17c4a5182f6 0x2956513879e94a7 0xf4252bc5990c75)) (q (w 0x1f243864a2d945a 0x15ee2bd866e8e1b 0xca452cc3251159 0x29762d4856c94b7) (w 0x1fa43d94a5f87fe 0x2986413800c8f67 0x24ba531c3ff0ad9 0x239a532c3310656)))) (q (q (q (w 0x29a61988a67864a 0x16a4535c3ff0ae5 0x29be0fd857294db 0x1c42538c3ff0b52) (w 0x206400647118fda 0x29ce4d9874e9033 0x3253ac5ef0cc1 0x1fa438d4a77903a)) (q (w 0x29e6421800c8e37 0x1c6238dc71b0e51 0x29ee3a787198fe6 0x50a377c7ed0ddd) (w 0x1ac43d14a7d89d6 0x1aa635486e094ff 0x1f44370c7f30f61 0x2a0616580968f63))) (q (q (w 0x1bfa38ec7d70e39 0x11f421f46ff8d6e 0x7bc2b94a8388f6 0xa940ba8096950b) (w 0xebe1d78096950f 0xbba544c9cf0ac5 0xff424e4a8b85ae 0x90a546c43f087a)) (q (w 0x2a3e0f582c7043a 0x1952548c7d70fed 0x178c3294a938c86 0x1abc51a4a958c7a) (w 0x1c9e17986af8e4e 0x119623384650cbd 0x15ba37cc7f30df1 0x7c417c4a358bde)))))) (q (q (q (q (q (w 0x1acc39582f2952f 0xaa404b4a998f6a 0x2a761b3834e9537 0x18ea54fc25b0505) (w 0x293c3dd4aa18d02 0x293e51387ee8f77 0x2a8e26e84db0a69 0x2a9628283730cc5)) (q (w 0x762553c4930a91 0xbfc1a18211048a 0x2aae1bc86629553 0x198a556c3ff094d) (w 0x37408e4aaf89fe 0xd9c3314ab18996 0x2a6a55ac5051567 0x5cc1a7835302ea))) (q (q (w 0x2ade28886709537 0x1de21d7c3ad075d 0xf0404b46ad8d5a 0x1a043314ab9877e) (w 0x17ac2f9844a9577 0x2afe2828667157b 0xd3235ac6b50df9 0xe1c1a246fd8772)) (q (w 0x1dc42214ac185be 0x87610e81d88ee3 0x199a51ac1fb1469 0x180c3104ac38b8e) (w 0x1bf612c86fc958b 0x2b1e09783bb069d 0x195237ec6fd012e 0xe741804ac98c5e)))) (q (q (q (w 0x2b364e782ea9597 0xd0a567c62f0ce1 0x152c2c14ad18c92 0xac4155834c95a7) (w 0x1fd256ac5bf0c32 0x279c3294ad78fd2 0x2b6e31e865295b3 0x2b7620d85a3082d)) (q (w 0xb0c56fc4910c55 0x85c10a89d095c3 0xc0417f80f915c7 0x2b9e2a5856095cb) (w 0x2ba630185110ce5 0x1c92575c9d50fdd 0x15ba3fec7fd0ffe 0x279c56d4aed83de))) (q (q (w 0x27f64fe873c95df 0x15ca578c39307a1 0x29aa579c2010812 0x1fac36e4af58b36) (w 0x1b7600280d90d3a 0x1d1e36587c90e8d 0x83a1d4c0890752 0x1dfa105c20b0012)) (q (w 0x1314253420f8ffe 0x28ec329477f89ee 0xb5c4ec4af7833e 0x28b63178a2c93b3) (w 0x158457cc62d0ca5 0xd401b830295f7 0x2bfe4f083d095fb 0x2c0632183870ca6))))) (q (q (q (q (w 0x79446485a11125 0x2c0e2af85670a96 0x2c1615f85dd1601 0x2bb24fcc1ad13f1) (w 0x18b42b04aed8b3a 0x1acc3fa87b50cae 0x1ac6394872b0d62 0xf3c359c9d30dcd)) (q (w 0x1ea437549d38226 0x2c1e041828a8dd7 0x1a9622186a50ee9 0x100c2ba47758f22) (w 0x2c2e064815a9613 0x18ea586c59d0add 0xafc1ec4b0f8b4a 0x2c4e0c883d29623))) (q (q (w 0x14e23b9c7730885 0x1a344c44b158916 0x2c660418288962f 0x26d258dc59f0c75) (w 0x4ca35cc6b901ea 0x273c17849b582f6 0x2c7e2a58580963b 0x27fc08c4b21881e)) (q (w 0x1b1e36380889647 0x1b9a35bc6b70dd9 0x175432946e78fd2 0x1ed654887b48ddb) (w 0x222548c1930a71 0x157a162c2c50e46 0xb2404b47238baa 0x103c2c24b2585a2)))) (q (q (q (w 0x2ca62d38572964f 0x18aa595c0f50601 0x2cbe3298b2d9462 0x2cc607880ed13a1) (w 0x2caa599c2d705d5 0xe1c16f83cf13ae 0x2cde3da8560966b 0x2ce631786310cae)) (q (w 0x129a59dc5d50cb1 0x2cd259ec4f90986 0xb5c1814b3f857e 0x2d0e4ff82ec9683) (w 0x1acc1ec4b458232 0x8441854b47822e 0x2d2e1ae82f89693 0x2cac5a6c9d707a5))) (q (q (w 0xbb44ff8110969f 0x1de63bc844296a3 0xf4a5a9c4eb0ca9 0x276c3f74b558eae) (w 0x3d416b8b5096af 0xb5c0698b5096b3 0x1e0e53f878296b7 0x109c257820f0ecd)) (q (w 0x11025aec40f14ff 0x2d7e26a85ab00ba 0x1d725b0c0f50229 0x1a74002475d8fce) (w 0x6c40ad4b638fd6 0x18f43384b6580f6 0x2da628684ae96cf 0xa025b5c25b03b1))))))) (q (q (q (q (q (q (w 0x99a5b6c1eb04b6 0x2b5c32a4b6f8b86 0x122c31547298e52 0x2dc606482ec95af) (w 0xf161e183c5012d 0x22a2169c2d31501 0x1ac41754a8183ca 0x18f439446b19672)) (q (w 0x120423e85948e53 0x15c60fd857096e7 0xd325bac5c70aed 0x60c1f44b77870a) (w 0xb5c39782ec96f3 0x1444488472f8eb2 0x1b2a5bdc913123a 0x1d1c04446cb8f92))) (q (q (w 0x1fb43824747874e 0x1f2631e86548e0b 0x151e23f847b0a8d 0x1c025bec60f0cf1) (w 0x472380c6c50fd6 0x107c2574b7f8192 0x1c04044441f8a62 0x146428b8a468e03)) (q (w 0x2e0e12f834c9703 0xfc1854b8586c6 0x1ab438b4b87807a 0xa02356c2530886) (w 0x1a843784b898696 0x762350c129000a 0x96c1a64b8b84ba 0x1aac3a587ac971b)))) (q (q (q (w 0xc0a2abc0050aae 0x18c417746ab8422 0x1fac38147ad8ac2 0x1a7600281e90d3a) (w 0x2a1a5c7c6310ac1 0x1ffc39e40b98172 0x1d163ac87448e7b 0x2002543c54112bd)) (q (w 0x125c8c73f0fe6 0x17ec33f469f8d3e 0x2e5624386209727 0x12c2365c6cb0111) (w 0x180c5694b9781ea 0x2e6624b809695a7 0x2a1e23f847b150d 0x1925b7c2ab16dd))) (q (q (w 0x11fc29040658076 0x148e23f85228a43 0x8b230cc4810c31 0x120430b422d807e) (w 0x8be01f822e8c2f 0x3fa080c03d0201 0x11ec24c40ff807a 0x127623d849c8933)) (q (w 0x18224dc47b0935 0xec02f40618076 0x18e01d806280bf 0x3f25cdc3bd0cfd) (w 0xe420840fd806a 0x104e01c84128823 0x12220ac0390829 0xcc02540498066))))) (q (q (q (q (w 0xfe61f583f88097 0x146a1fdc3eb07f5 0x11dc28e451b88ee 0x183623c860c8a3b) (w 0x86210dc0370435 0xb7c5654219806e 0x27d601989f49597 0x2b5254dc0931535)) (q (w 0xd45984ad58902 0x107e25c841e9663 0x19d633a85bf0c31 0x222002c6a70009) (w 0x1b1404446a78d92 0x22636680888d8b 0x2b2364c6d50159 0x1b4405646cd8da6))) (q (q (w 0x1b4636b80c6815b 0x31a369c6d9018d 0x1c8415140c78db6 0x110e3bb84428547) (w 0x116a36ac77b08b5 0x1f142de445b8efa 0x16f63e385bc8daf 0x18ca36cc7e10c65)) (q (w 0x1f8c31946db8fca 0x1b463ff86d08c67 0x1db236bc7ff0dad 0x1f5c3df47218fae) (w 0x1dde3eb87d48edb 0xa8a366c7d70d99 0x1ea43c342a38fae 0x1b263d486c88ef7)))) (q (q (q (w 0x1b5239fc7f30e7d 0x1fa43b546d58fe6 0x1b663f486d88ed7 0x31a38fc7590e3d) (w 0x1fac36240c78eb2 0x1b063f686c08d8b 0x1e3a3acc7ed0eb5 0x1fb434f475b8fda)) (q (w 0x1dc63f687708d3f 0x1b7a3b0c7e70ec1 0x1f9c38346df8fce 0x1c2e3f3870a8e0f) (w 0x123b1c79b0ec5 0x1e6c04440058f36 0x110e3cd84428113 0x1b0a35ec74b0d79))) (q (q (w 0x1d2c37a46c38e96 0x1c5e3a587168deb 0x10423a4c74b0e91 0xfb4209441187da) (w 0x10561f684148827 0x104a208c4750821 0x11d420a441388ea 0x106623e8418882b)) (q (w 0x106a20bc47d082d 0xac433a441b88fa 0x1d2e414800c8ceb 0x323bec0410019) (w 0x20bc00640318062 0x1e3e418844a8f0f 0x323cdc47d15b9 0x205400647a99056)))))) (q (q (q (q (q (w 0x1f16425800c8f7f 0x323e3c83d0019 0x20fc00647d59022 0x1f8641a800c8faf) (w 0x323f1c8210019 0x211c00647e5901a 0x1fa641c800c8fcf 0x1bf2048c0911535)) (q (w 0x17840f446fd86c6 0x2d8c35187030ee6 0x1fae16b82fe8e07 0x1dca3f6c2d70601) (w 0x194c27284ed0c7e 0x4bc1a847f38cb2 0x20361d780970fff 0x27da408c5d51151))) (q (q (w 0x143c3bc89b70a9e 0x20ae2a689f69053 0xd5c16482d11019 0xb4602780be8593) (w 0xd42406c3bd0699 0x1a8a1ddc12f0776 0x11ba417c2db05ba 0x124e1fe849309ea)) (q (w 0x1cca418c3bd06a9 0x1fb417688359366 0x125c05f483d85ae 0xb42fa828a9097) (w 0x87c0ec45f58812 0x2dfa54dc25b03d6 0x1b3c3ce4add81d6 0x8d611a811c96ff)))) (q (q (q (w 0x2e7615d85cb148d 0x24ec4ae883713a1 0xa025cfc98103c2 0x4025d0c36300f6) (w 0x22744e84ba382ee 0x1acc08c4ba59142 0x2e9e15f862a8d67 0x105623a89ef0829)) (q (w 0x1ce44f7c77b0965 0x2eae12389d09753 0x2eb6347868d1251 0x146a5d7c50b0cf5) (w 0x2cac48847998f32 0x2ece59588de9763 0x2ed6002871504a5 0x121c5234bb78b76))) (q (q (w 0x2eee39086e89773 0x19ba5dec0e114f1 0x1a044994bbf942a 0x14545234bc18d1e) (w 0x167c2c74bc38a1e 0x2f1e2a58584978b 0x2f2635387610825 0x28245e5c6030cdd)) (q (w 0x19241c683d1179b 0x2f462fd8622979f 0x2f4e3368a11095d 0x18625eac37302b5) (w 0x2f5e2c68593055e 0x2f2a5eccab711f1 0x16642b74bdb8c92 0x2f7e3248ab697bb))))) (q (q (q (q (w 0x188a5f0c7a70fb1 0x83c3714be38f62 0x2f9e47b844a97cb 0x2fa60cf8191110d) (w 0x112a5f5c5bf0c2d 0xe3455b4bed91ba 0x1b843b44bef8c92 0xe541cb86a68ed3)) (q (w 0x2fce53983d297e3 0x19e2357c6af13c9 0xcc08a4bd197a2 0x29cc1e84bf5806a) (w 0x27941c68bf297ef 0x2fee492844a97f3 0x2c4a5fec13302a5 0x29cc1754bff871a))) (q (q (w 0x300e2f386669803 0x19c2602ca2f0c45 0x15342b043a18742 0x18743394c078b92) (w 0x180c3364c098a6e 0x30363bb872a9817 0x18a2607c4cf161d 0xe345ed4be197c2)) (q (w 0x304e2eb87729823 0x4a410d870d0de5 0x3c414f81cd09ba 0x3044338866f01da) (w 0x2b2c17f8ad1068a 0x1d344ea873d144e 0x19241c382df07a6 0x30562f786668e1b)))) (q (q (q (w 0x112a60bc5fb0b1d 0x181c3374c199146 0x27da60dc649073e 0x11dc3364c1d87de) (w 0x1c040d24c1f88f2 0x58c0b28670834b 0x19240b783a09843 0x6240b781128743)) (q (w 0x6241c583d29847 0x1c2634f8708984b 0x309e23984770a6d 0x18a2614c7a70a6d) (w 0x45a615c47308f2 0x1dca616c0350066 0x1a7c35186c70c02 0x30c60cc83d2985f))) (q (q (w 0x1dca619c71304a9 0xe8c3634c35905e 0xe1433c4c37874a 0x30ee2f58bec9873) (w 0x289c2a1850b0ce1 0x30fe1cd8300987b 0xf4a620c5bb04a5 0x66c3534c438312)) (q (w 0x311e10784b2988b 0x224a624c0470231 0x17bc4494c4b857e 0x24f441d8a46989b) (w 0x2bf440f483b92c2 0x8140fa8818989f 0x59c1a24c518412 0x1dd63ba84ee82cf)))))))) (q (q (q (q (q (q (q (w 0xf62629c1cb13ed 0x8a42c74c558336 0x316638886c698af 0x316e3b9854f0d45) (w 0x30fe16f80f1187d 0xd1262ec54d0abd 0x317e1c583d302be 0xe6e1cd83990d4d)) (q (w 0xb7c5ef8a151655 0x121c5254c61873a 0x292e31586230922 0x318e0908185027d) (w 0x303a2dbc5b713ed 0x28bc3144c658d0e 0x31a63bd873898cf 0x1de2635c50b095d))) (q (q (w 0xd142da81290dea 0xd140628c6d8686 0x31c6157822c98df 0x2a4a639c5930b1a) (w 0x279c1754c7593ce 0x28c43104c778ca6 0x14443364c798ca6 0x27343fb865298f7)) (q (w 0x28c6518862298fb 0x28bc3104c7f95b6 0x180c640c66d145f 0x28ec32c4c838c7a) (w 0x1f043bd84ae9477 0x1ce43bd84b0990b 0xb84171869e990f 0x3cc07789d09913)))) (q (q (q (w 0x323613281d89917 0xbb2647c62f0cdd 0x147c5cc4c9181a6 0x1cda5ccc5430a92) (w 0x60c2a14c938eda 0xe4c1804c958a16 0xe4c41e4c9785ae 0x326e0eb82669933)) (q (w 0x326a177c1e705dd 0x543594c9b854e 0x1ace06a872707b2 0xabe15682af0cf1) (w 0x18ac64ec7770ea5 0xf4a1eac3d5193f 0x328e1c88ca1831a 0x240a652c6d90fe9))) (q (q (w 0x2832653c8ed0c86 0x81c0064ca9921e 0xe444e84cab83e6 0x32be64e83d8995b) (w 0x32c627b868d0cc5 0x1f02659c6810cf1 0x64c0894cb58ef6 0x271e48789c6996f)) (q (w 0x29aa65ccbe50965 0x132431d4cbb83ea 0x12c45f28112997b 0x198c2f589c6997f) (w 0x15bc48a49c78cc2 0x330e34689be9983 0x311a662c9f70e49 0x332625e8cc7881e))))) (q (q (q (q (w 0x2444665c72501ea 0xb5c3bf80c905da 0x7942f588b6999b 0x1ee450082eb0896) (w 0x33341f884670abe 0x242c48b82d70a96 0x168446988ed10ae 0xc9c18d83310b56)) (q (w 0x330c2e3890f1132 0x32a66618ca9122a 0x32a4661c4c50c75 0xcb444c4ca98d1a) (w 0x333e3bd872c999b 0x1602642cc850b01 0x67c1ec4cd18f76 0x33562648b1a99a7))) (q (q (w 0xbb266bc5d90c45 0x13545874cd994e6 0x33762d58cbc99b7 0x28e41eb4cdf9132) (w 0x19e428583850a6e 0x2f8429b4ce18cee 0x338e25f848b17c3 0xf5c4ebc9d70fd9)) (q (w 0x142c2fd8ce299cb 0xe4c48e867b19c2 0x122c07a8ce5070a 0x67c66f890b097e) (w 0x32a44898ccd120e 0x3396668862899c7 0x2264671831b11d9 0xcc444c4ce39222)))) (q (q (q (w 0x338c198885699cf 0xc9c4694ce39132 0x338e44c8ce319d3 0x21e40698b430225) (w 0x67c07a89c706f6 0x33344838ca91226 0x242c25f891105ae 0x23b4654891319be)) (q (w 0x215c19388d30636 0xafc45b88990662 0x22de666890719c6 0x1e7c4e3c20f095d) (w 0x27ac50d874c9687 0xa641d44cdf8976 0x3d425d84b099c7 0x2ee62488bb899d7))) (q (q (w 0xf42676c6470cd9 0x109a677c8090eae 0x14445e1841507e6 0x33c63238a46882b) (w 0x2f2c33986451785 0xb0c5f04bc38c06 0x29043d54be18342 0x33ce1bd86669483)) (q (w 0x304a5f0c49117c1 0xaec1eb4c138b92 0x7ec5ee4cf5872a 0x33c63228cf099ef) (w 0x181c15d8c670ce5 0x33bc3394c67872a 0xf5c64e862699df 0x33de2f78cf699f3)))))) (q (q (q (q (q (w 0x1ce36286bf00e5 0x226267dca390a6d 0x321c5954cfd8636 0x23b416b839301ea) (w 0x2264193831b11a6 0x339c48988570976 0x32a45bd8ccd120e 0x22dc340891d1222)) (q (w 0x2dee50784ae916f 0x2dee5bd875107b1 0x32a65e5862d0b01 0x33fe10882bf13b1) (w 0x1fb266cccd913d5 0x122c29b47318e62 0x32d665a84b49a03 0x157a681c60318fd))) (q (q (w 0xe4c4f14d0587e2 0x284425a4d0795b6 0x18f43764d0996ce 0x34362ea89149a17) (w 0x2c7a590c6031641 0x1fc42984b1f8c06 0x103c2154d0f8ca2 0x2c845ab8ada9a23)) (q (w 0x28942c34b578baa 0x26cc1754d139796 0x345e2ea8b2e9a2b 0x29222cac5a10b29) (w 0x28041754a498576 0x346e5138b669a33 0x291a51bca370ca9 0xea268ec6070bfe)))) (q (q (q (w 0x347e16182bb01e6 0x291c690c63f0ca5 0x3482691c2bb173a 0xe5c5234d218b96) (w 0x103c5e94d25872a 0x2452693c5170c06 0x2b6c2e385d514c6 0x76c06482f29a53)) (q (w 0x34ae1ff8af5094e 0x1962696c82f13ed 0x1c846884b2d965a 0x34c6290867a9a5f) (w 0x1b84699cb8f05d5 0x20bc06682ec9a6b 0x34de36386a70d3e 0xbac69cc0d5105d))) (q (q (w 0x2c8c1794d3b85e6 0x34f606981911647 0x12ca69fc3971a6d 0x14345234d41881e) (w 0x2d0c2984d438a26 0x35164ef87809687 0x291a689c6031a25 0xf64651838f0342)) (q (w 0x18fc3ab8d4787a2 0x2cbc3ed84e109ce 0x1dca6a4c62b165a 0x1954329845509c2) (w 0x139c2ed86589a97 0x353e32086549a9b 0x169c6864d5189c2 0x1952686c8b71236))))) (q (q (q (q (w 0x2da63208b691a8a 0x1da62af8769084d 0x1962673cce710ad 0x3742534d4589c2) (w 0x17ec5df87ea9aa7 0x2efe2c9858d0422 0x27ca6aac62f0ca5 0x1a1c31d4d5786ea)) (q (w 0x3016602866e9ab3 0x28563378a150609 0x20226adc2ad0459 0x277c6944d5d8d6e) (w 0x171c2ea8cc09a53 0xc0c31885849983 0x1e243c2873b0eda 0x3d425e840f0966))) (q (q (w 0x358610784b49abf 0xe446b1c32d120d 0x22644ea8b2b1acb 0x359e67e88ed19ce) (w 0x33f44768d651131 0x247428c8b669acb 0x244c2d5863b0d0e 0x12dc25e84bb1216)) (q (w 0x200c44c88b71236 0x339c6b28b2b0e6a 0x12c26b4ccfd11da 0x1dec6b4811702ca) (w 0x1b8c6b28b2b0e72 0x23b467380f11ace 0xb5c6744d6599fa 0x33f44768d651acf)))) (q (q (q (w 0x2e726b2c9111132 0x35a61618b9d8bb6 0x71c6b5c2c31a6d 0x2cac18182eb071e) (w 0x1b8c37289d51366 0x12ec5ac811701aa 0x2424486891101ea 0xb5c0cf8d651046)) (q (w 0xc9c67e88ed11a6 0x339c44c832d120e 0x35be35b81169adb 0x1dd26b8c08d00c1) (w 0x19bc26c84550b66 0x200c56d865516ce 0x1ccc39a80d313be 0x18f407a8b2b107a))) (q (q (w 0xe4c4888d7385ae 0xcb4193890711a6 0x22dc48d8909121a 0x33f4476889919ce) (w 0x34da6bbc91d1aeb 0x20f439980d51366 0x35e607a82d71656 0x2d6406a80cd0d3d)) (q (w 0x357c10a8d79079a 0xb0c15d89110d8e 0x245c485890711a6 0x16842d5832d064e) (w 0x13146bb86870c76 0x24244868d6d1226 0x339c67e88ed1046 0x2b6a5accd651132))))))) (q (q (q (q (q (q (w 0x12ec08b47b58f6a 0x1d44373891101ea 0x23b4489819f07b2 0x241c5ac8ce719fa) (w 0x34345e84d65999a 0x1a1c44c84c50c76 0xf441c28393123a 0x1ba437387770ea2)) (q (w 0x241c5ac8cfd11da 0x35d26b6cd65199a 0x242a6bbcd650a4a 0x142c241891716ba) (w 0x150c2a485a10b56 0x35dc48e86870c76 0x131427c84a707e2 0x21e46b681150192))) (q (q (w 0x2d645a381830322 0x359444c8ccd120e 0x33f44768ce701ea 0xf44694874e90f3) (w 0x16ac6ac891d0726 0x21e425b84bd1216 0x2d646738cfd11da 0x246c44c8ccd120e)) (q (w 0x21e64888d65116e 0x2f44469872f0fb5 0x3434193810b070a 0x13146ac83d907a2) (w 0x23b466989130d0e 0x21e444c8ce719fa 0x18ac212855e96b3 0x245c48a890b0a96)))) (q (q (q (w 0x16842d38d0d0b56 0x21e444c84c51ab2 0x1d4c3bb874f0dc2 0x122c485491596b2) (w 0x243468685ab1a92 0x22dc48d88231212 0x2f4644c8cfd11da 0xc0c3b981c70d45)) (q (w 0x2bdc32c864109ce 0x7406681071982 0xb5c17582ed03b6 0x243419388d31a42) (w 0x33f447688231212 0x275443c889919ce 0x1d3c4ef89b30e9a 0x2f4445b891b16b2))) (q (q (w 0x2e7248ac9151226 0x2d6632a86590c82 0x2e7631f85d30ca5 0x2d6427084e71a45) (w 0x24345d88b598722 0x33f447688231212 0x21e445b891b0146 0x155410d4bd199ce)) (q (w 0x83c4fb89ab0afa 0x1de431f89110606 0x242448684e109ce 0x33f447688b71236) (w 0x33066738879020e 0x2c52666c1dd1a6d 0x1a9c4fa870b1982 0x328c1e9838f0d9e))))) (q (q (q (q (w 0x1fec3fc87570f4e 0x208c4868bd10fde 0x24540518cfd11da 0x4c673810f033e) (w 0x2d641e94bd190f2 0x1ccc4ea89df0e9a 0x33f45d888ec9983 0xbb46744bb199ce)) (q (w 0x2ec45ac87fb1402 0x67c660889917a2 0x245443c80a319ce 0x22dc48d8cfd11da) (w 0x359c48689091046 0x22de44c8cfd11da 0x1fb248dca011a6d 0x280439d8d370722))) (q (q (w 0x12f402284b30f12 0x357c10a840f0576 0x3d448b890b11a6 0x24442d085ab064e) (w 0x22dc48984c51ab2 0x242448689150146 0x339c67e88ed1046 0x1eba411c8791132)) (q (w 0x208c6b148b7988e 0xbb2411c91d1132 0x41e083810917e6 0x41c3f68a0b1ae9) (w 0x241c469839305ae 0x21e4411832d064e 0x22646738cfd11da 0x208e20784ae8213)))) (q (q (q (w 0x21e605280a10a6d 0xfea484c1091231 0x29431543fb802e 0x7ec2b740a58146) (w 0x6dc0d480969217 0x24460f086a2921b 0x20bc34f80cf05d9 0x160a48ac1e103ce)) (q (w 0x4b248bc2950522 0x1a9a48cc14309b6 0xb0c1ec4a0b8e16 0x107a5e8c1951763) (w 0x3554175441f8a1a 0x353a5f9c1e50bc6 0x153462d4ce789ca 0x14c6245853098b7))) (q (q (w 0x33a6271850f0a65 0x33f631f85cf0ca5 0xda617c83690671 0xab615482ad03b1) (w 0x2f4a686c96b1419 0x12e42888c850c5a 0x2e043384bd3881e 0x1fbc242848f144e)) (q (w 0x17fc30386531a2e 0x301631e85d5180a 0x15b4642c02d0019 0x163411485bf17ba) (w 0x34a62cc859317ae 0x164a441c8830895 0x164a6a7c2270b42 0x358e10081ef0efa)))))) (q (q (q (q (q (w 0x28da5a9c63d16a5 0x162c20c4d6589d6 0x35402281188833 0x37426584a68b17) (w 0x163c21885969acf 0x5de0bb80fe8863 0xd0c0e4828f13a1 0x1b5a6b6c1a1079a)) (q (w 0x19da6bacbb90c3a 0x19c26bbc48108fe 0x30de61b86c70a2a 0x1ed46bcc5d515cd) (w 0xafc46447b58baa 0x1a044674d7b925a 0x2f044984d7d919a 0x230a6becd7d057e))) (q (q (w 0x31fa6bfc927057e 0x7fc5354d818baa 0x3616230849c9b07 0x10ea6c3c5c70c4d) (w 0x2b6a21dc4830086 0x242c4714d898bba 0x36360fd88b89b17 0x31f62ea8c7d1af1)) (q (w 0x1f026c7c5c70add 0x5dc41849ef93de 0x14e43f886589b23 0x12fc3f8c19309d6) (w 0x39c0064d938916 0x334666886209b2b 0x103c07a8cb50b01 0x79458e8ae6996b)))) (q (q (q (w 0x122c1ea4b1d8bb2 0x329432943d5833e 0x17f412685bc9b2f 0x18ce3bd86329b33) (w 0x14442574d9b8966 0xfcc1fa89c09b3b 0x368667e8d4a9b3f 0x14da6d1c7830969)) (q (w 0x277c32c4da5891a 0x36a6110858e9b4f 0x2f4a527ca4f17b5 0x7ec45a4bd38c06) (w 0x23f42e385dd17ba 0x89c2ca4dab8baa 0x7942ec8ae69b5b 0x36c65e988de9b5f))) (q (q (w 0x34026d9c5111a01 0xd9c3334db58f4e 0x105e02084169b6f 0x17646d787b11589) (w 0x2b162ee898e8f63 0x139c2708d1d1901 0x1052640c63d0baa 0x14e42ff8607033a)) (q (w 0x1dac3bb87a70c42 0x1fd43fb87f90a2a 0x18f42ea86511a1e 0x198220ac48b097e) (w 0x2f4c4524d0f8bce 0x36ee2ce85929b73 0x29e2517ca2f0ce5 0x89c6dd4dbd81c6))))) (q (q (q (q (w 0x29e26e0c9931b7f 0x35d26e1c1ef0402 0x2f4c4bb4d758c3e 0x36c446c4dc5929e) (w 0x371e4b9844a9b63 0x103c25e8cb90225 0x369e2ee8da69973 0x1faa6e4c9e70cb1)) (q (w 0x122c2134b4d969a 0x3d425d8cb69b97 0x37362f58660996f 0x198a6e7c3871079) (w 0x97c1a94dd19782 0x2eee5dd81169ba7 0x3756246819d0856 0x1b6a3ddc7bb0b0d))) (q (q (w 0x212a6ebcb2b0e76 0x684353484b80f6 0x37661e883d90712 0x1e6a20dc0410835) (w 0xfc20c479b8082 0x376e4b5844a8833 0x360a048c08b0121 0x16746b14d838b52)) (q (w 0x2e964098ba49ac7 0x2a32693c6471a4d 0x151c5cc4a8d9506 0x2e0623b8b809733) (w 0x350a645c0351915 0x11cc5dc4d4388ee 0x347623c8d1c9773 0x367a65ac4bd1969)))) (q (q (q (w 0x12fc6ea4d9f87d6 0x17d601485f49bab 0x30ba66fc51119bd 0x30ac5254c2f88f2) (w 0x30ae2398d749497 0x20a2691c2c31a45 0x11c6ea482988ee 0x17d620285f49aeb)) (q (w 0xd52414cc1d1051 0x84460b4dd58b82 0x37760f58b6a982f 0x68a6efc3850cf5) (w 0x34e46d041a38e02 0x26cc4ef82f305d6 0x17842708a468e03 0x18f467e8adb0caa))) (q (q (w 0x378627386589a73 0x346c3a64de38bc2 0xe4c47e4d1b93d6 0xe4c47f4de59322) (w 0x17041a64de7932e 0x37ae12c82809bd3 0xeb61d682630699 0x37b633882a10cd9)) (q (w 0xbca6f7c07f0515 0x1fd454a4aef95de 0x8146ab4df19376 0x37d64ff82f29be7) (w 0x2f9a6fbc0d7105d 0x2b241764df98a02 0xbfa6fdc9b313be 0x2f4c4584dfd873a))))))))) (q (q (q (q (q (q (q (q (w 0x241434388fa9bff 0x24cc34389289c03 0x198423586629c07 0x2bc2703c6811c0b) (w 0x1c9a704c2d71802 0xbb2705c0d30322 0x67c4274e0d9aaa 0xf22707c8950e4e)) (q (w 0x28a45744e118592 0x229445488ab0ace 0xa947084e13914e 0x38563da88aa9c23) (w 0x23925eccbd911f5 0x37fc4554e179796 0x37fe453889f114a 0x355a70cc5f10895))) (q (q (w 0x3d46844e1b83e2 0x22ac4278511081e 0x227c45288af112e 0x118424c4d09914e) (w 0xebc03d80bf050e 0x2afe1b18abe9c3b 0xd8c19983dd1c39 0x19470d825b0016)) (q (w 0x2f4c4964e1d8012 0x387e49489211266 0x25fa710c5111a35 0x25f44bb89790f6a) (w 0x105c2c98dfe9c47 0xee404b8ba103a6 0xd8c70e880d0776 0x25a1ddc25b0016)))) (q (q (q (w 0x2a3c1a98e1d82f2 0xeec0f58ba100c2 0x96c005800906c6 0xd4c1568e1c80c3) (w 0x2c1b181eb1742 0x9fc2e243bb84b6 0x1bf41e482ad0562 0xebc55c835302f2)) (q (w 0xd8c041807b0896 0x165a13fc25b0016 0x38762df82b1882e 0x2ae4712cad50561) (w 0x2cac66083d49c4f 0x225c427889b05ae 0x225444f8813115e 0x264450889d114e))) (q (q (w 0x38941de88a50306 0x118404680bf121a 0x16bc70e844b1c4e 0xa042e3856903a6) (w 0x1841dd8065050e 0x96c005800906c6 0x9fc1c28abf1c36 0x252c1ea892680c3)) (q (w 0x2caa032c97510c6 0x235447780bf85ae 0x27543ab83d110b2 0x122c31587cf0fb6) (w 0x17a470c43bb913e 0x96c1b1835287ab 0x386656b889e8ad3 0x38761e887530eee))))) (q (q (q (q (w 0xeee49483bb124d 0x386c1dd8e1d114d 0x96c16482b5070a 0x5e41528097059e) (w 0x2c2e380610ad2 0x260460289748777 0x25744a68989130e 0x2ada602c8371276)) (q (w 0xc1c0ec4e1d8c7a 0x18412d827b0776 0x255470e895684f7 0x1921ddc6290916) (w 0xeec4be89770baa 0x140c22585c50bf6 0x324513877702b6 0xf44707874d0ea6))) (q (q (w 0x225a032c385180a 0x26cc1ddc2eb05ae 0xef41e888950e9e 0xe1455f8e1b00ca) (w 0x25c16782c9056a 0x2e42b48179054a 0x7cc0ed80610016 0x9fc12d827b0512)) (q (w 0x25c167889b06c6 0xa94164856902f2 0x18612d800b00c2 0x2c22032c48b12ad) (w 0x2e3213dc1f30be2 0x3842030c36300c2 0x2db454d82cf1572 0x9fc12d83630016)))) (q (q (q (w 0x4741848ba29613 0x2e41528097016a 0xcbc34b430982f2 0x133471285af0c76) (w 0xb5c59c88fc980b 0x19643fd8a0105d6 0x2d9426f8895115e 0x74c18e8c051572)) (q (w 0xa042e383d503b6 0x5e45848309050e 0x13341a6835304fe 0x2c1b1806101ba) (w 0x18655f8e1b04b6 0x22bc4588b571155 0x356444f88a51152 0x3892184c4c50b5e))) (q (q (w 0x96c143828103a6 0x150405e80969613 0x148c58480b9054a 0xd341a981790016) (w 0xec41994b0984b6 0xef44d8815b01ba 0xa2259cc4f9077e 0xc225b2c1f307aa)) (q (w 0x13e455f8b391612 0xd3413f8b651c36 0x2c12d8061098a 0xab404b406186c6) (w 0xc260f58b6d059e 0xd4c13f817900c2 0x96c1b1800b069a 0x2db411981d880c3)))))) (q (q (q (q (q (w 0xcca119c25b03d6 0x2c261838ba31562 0x2ce625184a102b5 0xb2404b80b51611) (w 0xa0415681d90172 0xd4c0bc8e1b0016 0x96c1a6827f0466 0x106a164c36300c2)) (q (w 0x10e622084390b3e 0x25c05a80bd1672 0x2d626480b9054a 0x2f6217858f0835) (w 0x22c444b8d73109d 0x2254450889d115e 0x388c29284f91ace 0xe1455c8d850dfa))) (q (q (w 0x22ac2888c82885f 0x229c45288af1162 0x67c6608b2a9613 0x225c42782d71a92) (w 0x229440988af1136 0x228444e88a7112a 0x2e8c5588b090762 0x20345844b6d870a)) (q (w 0x10bc04c884b16da 0x112c2df80bd0b2e 0x2afc21c848308c2 0x76c1198b651c36) (w 0xa1c2e382c903a6 0x2c1a98179016a 0x96c1a6827f1672 0x2f61b180610992)))) (q (q (q (w 0x1502217c0b7085d 0x28a46bc443989f2 0x22bc45888ab1c3a 0x10e445388a51152) (w 0x2f421783850a46 0x76c05a82871672 0x9fc5b282330592 0xd8c1a6835302f2)) (q (w 0x2afc03084c904b6 0x1eba217c00b1c36 0x213c6bc82d70d72 0x22a445788ab112e) (w 0xef402c8895114a 0x386c55f842f1572 0x76c1198b65070a 0xd3413f800b0592))) (q (q (w 0x2f412d836300c2 0x335433a858e80b3 0x6c419940bd8b3e 0xcca217cab9077a) (w 0x1a5c0da89b10772 0x2f402c83e1085e 0xd4c0bc80b5050e 0x9fc11982c903a6)) (q (w 0x2afc12d8363069a 0xf86030800b1c36 0x148c29f8e131161 0x18ec1ee842f0866) (w 0x51425383f107c2 0x171c05e80590292 0x76c0e980b5050e 0x5e45b282330592))))) (q (q (q (q (w 0xd341a9838504fe 0x2c1b180610992 0x22c202cce1b04b6 0x18645488af1c2a) (w 0x2d64c685d51331 0x22b2119c50308dd 0x15a40bc830900b2 0x16613f83630016)) (q (w 0x2e3213fc6031b01 0x377202cc36300b2 0x10b42cb42878442 0x18c43d985608593) (w 0x27fc08943098fea 0x10b6400866e87c3 0x10be267859f0881 0x26ec4e687f515f5))) (q (q (w 0x29cc4e4446f8e56 0x15a60b681128a83 0x19d61e889e11529 0x18441a6812f0791) (w 0x112c13283530b8a 0xd9c56a86670a0e 0x381c307844a9097 0x105a425c3671096)) (q (w 0x26ac4be49ff8992 0x67c1ec874d041e 0x323413086189453 0x267470481db03b2) (w 0x27fc51489871ab2 0x240c43682bf081a 0x212c466893111d2 0xcb4193831b0662)))) (q (q (q (w 0x16845b9858f0b26 0x36ba425c2870442 0xc6c48149ff97c6 0x28040f28b331453) (w 0x1644668daf0f72 0x265419388e912de 0x29143f54abf9096 0xcb449882bf148b)) (q (w 0xe14108821f1206 0x119c2fc8de9191a 0x7bc2d3856f0ae6 0x1644668abf131e) (w 0x2c2619388e912de 0x240a4ffc5d913fd 0x3234108821f13b2 0x15bc2b984670bf2))) (q (q (w 0x27fc4c781ef0b4e 0x2d9646682bf0c06 0x4bc5b6c6870a41 0x16fc6ea867f0cf2) (w 0x2f8e0f785a70ade 0x8445f183851489 0x7bc646821f1206 0xc9c47483591262)) (q (w 0x15bc2b984670bf2 0x233415f81ef0b4e 0xd644988b65133a 0x16419388e91612) (w 0x2916425899512de 0x29165228abf131d 0x241455fc6811479 0x7945664b0986ce))))))) (q (q (q (q (q (q (w 0x2f8e16b8b659b5e 0x2c2455f88eb119e 0x29141b383270636 0x23fc5fb8b329613) (w 0x9946f4880d070a 0x1a0470386610bee 0x23946bd899703ca 0xc9c4258b091192)) (q (w 0x15641e58a4506ce 0x25cc34086769613 0x2afa5fbc48108fe 0x28342b74abf86ce) (w 0x2afc4c881ef0b4e 0x29145fb80591612 0x262c6e28980941b 0x230c1c980be9613))) (q (q (w 0x180c4ff88b510a2 0x30146d888e0980b 0x180c31187cf13aa 0x21a416b8cd8980b) (w 0x23944c18de711fe 0x2f4c45e4c838cd2 0x301415f8d7f118a 0x32421b8b091906)) (q (w 0x18d431b84a70836 0xf2c193831b0662 0x301615f89fe8c6b 0x17b423384610c69) (w 0x141c34686670b8e 0x320e02c83671c0a 0x10fc198805b0385 0x102c59c849f0b56)))) (q (q (q (w 0x1641e580090c6a 0x2ce421e449f8836 0x16c05d85ab0992 0x171c24f8d850932) (w 0xc6c1e444998836 0x28f424c8087011a 0x16433480090a0a 0xd9c1a9812f069a)) (q (w 0x320c22585e704ca 0x1a3455744998796 0x70c5858cd8893f 0x2e34043833110c2) (w 0x2f9c1e4839305ae 0x19a41e580090636 0x24c0478449088a 0x257c19388dd012a))) (q (q (w 0x12642828367093e 0xd9c50b8367093e 0x23e522884b141a 0x119c23084c9086d) (w 0x24e2d585070cce 0x23415682391519 0xd3409783c90992 0x24c225826506a6)) (q (w 0x106c4938e1f0b56 0xcb43348367093e 0x2afc49940938636 0x2492049c32d0126) (w 0x23c0498095865a 0x1882047c84b148a 0x272a049c6231856 0x35dc4b94265939e))))) (q (q (q (q (w 0xb8c0768302855b 0x2bc44f08ada8793 0x6642758a3a8933 0x212e53589488c6b) (w 0x15824f0c0f51a81 0x64459a4a0d959a 0x2a361c2867e948b 0x2abe16b839305fd)) (q (w 0xc0a541c05d1505 0x7dc6ab4abf8182 0x2c2e27b853e959b 0x37ba59cc2df1bf9) (w 0x6843674c2b83f2 0x27c607289f09907 0x2a3623f84811519 0x30c26c0c2051695))) (q (q (w 0xe4c68d4dc5870e 0x327664e86289bbb 0x151a53ac36514e9 0x75c1164547898a) (w 0x379e2ee8c7e845b 0xbca6f7c3791479 0x17743294df79bee 0x383e0e48bb49bfb)) (q (w 0x176c708c4ed0cb1 0x385611481d89c27 0xc0a6fec6431bf9 0x35343b94e23838e) (w 0x1a1c4af8d4b0c82 0x3040e386a312d6 0x20b423887ed0fd6 0x2a3400e8d21126e)))) (q (q (q (w 0x277c59989c91aee 0x1d343a789d51366 0xcc44304d7791ee 0x1a1c1e9895f033e) (w 0x19a445182ad151a 0x38960e389d0951b 0x1fb43f580c102c2 0x24dc416847107a6)) (q (w 0x2a344b54e27803a 0x120423f8b9b1aee 0x25ac19888a2951b 0x389a6bbc19f10c2) (w 0x2ccc4e4829f0586 0x28043f5866f15e2 0x1fec4ea8a270eae 0x2a1a713c63d0fde))) (q (q (w 0x389c32a84df098a 0x18f46bb895f12d6 0x25aa6bbc18312e6 0x2a1e4af8a87098a) (w 0x13846b48d1d19dd 0x2a1c0c681a10a52 0x24dc41684710bb6 0x14a626f818312e6)) (q (w 0x259c113859512d5 0x2b6c3f78a271796 0x18f4451847d0902 0x33be2ce8b72950f) (w 0x289c5e58967044e 0x14a44b187c90fde 0x18f44518a870baa 0x14a66bb88f712e6)))))) (q (q (q (q (q (w 0x228c11385a116e5 0x23745468528950f 0x35de5aa880896e7 0x258a543ca8712d5) (w 0x2d342ea821119de 0x259c54388f71a0e 0x228c5b98d771796 0x237454689730c7a)) (q (w 0x228c18d896a950f 0x25cc543839311ee 0x35da543c8dd151a 0x25cc1c68c110a52) (w 0x14a6543890f11ba 0x25ce2ea854b1b2d 0x129c52384df083d 0x133415d85fd12b6))) (q (q (w 0x122c1f9862b18f2 0x11c423d8b5f1292 0x83c4518937105a 0x1d5c62f87f90f4e) (w 0x3243f7873d05b2 0xfc43fd8a0113ca 0x152c3fa87b30abe 0x194c3fb877715c2)) (q (w 0x2a1c48786430baa 0xaec69b441f91ba 0x2b8420f886119a6 0x79c49b882d08e2) (w 0x1ddc5008c7d03c2 0x1fec3ab8c5f0fee 0x194c3f7873d05b2 0x2a1c48786430baa)))) (q (q (q (w 0xe14502441f91ba 0x1a1c33e8547140b 0x11fc240841f12be 0x194c3fd87570a52) (w 0x2a1c48786430baa 0x28142a2441f92d6 0x11ec23f84810cfa 0x151e26d8d688a8b)) (q (w 0x230233ec34507a2 0x169c2e385dd1216 0x31e2460c9631146 0x122c5708a4b1492) (w 0x1ddc49b882d08e2 0x1fec3ab8c5f0fee 0x194c3f7873d05b2 0x2374543890f0c86))) (q (q (w 0x169c27084e71096 0x107c4b188a312d6 0x1fec50082eb03b6 0x243c16c86430ca6) (w 0x1512425c8dd150e 0x1d5c425895f0d0e 0x243c32186530ff6 0x137c4b58529150e)) (q (w 0x151620f896b1182 0x1c140f481cb0fb9 0x11c416182bb0d8e 0x190c3ab8c5f105a) (w 0x279400e87ef0e7a 0x76c2b785f904d2 0x2a4c3fd8a0105d6 0x2a1c48782d90a8a))))) (q (q (q (q (w 0x228c4b585a711ba 0x1124222841f12c6 0xc06c47dd8c9e 0x1b7c383800383d2) (w 0xf646698dd90332 0x317c41684710fba 0x1fbc39e86430eae 0x17e413489e5003a)) (q (w 0x280417581db0ade 0xb642a28a930ff6 0x169c46e8a87121e 0x107c4b188a312d6) (w 0x3663278449088a 0x3644af86870559 0x366294866912d6 0x11f4240859d0b19))) (q (q (w 0xab606c89671146 0x740f080c313a1 0x317c1a282c30576 0xe1c58089c91666) (w 0xb6449b882d08e2 0x28043ab87ef0e7a 0x258c2ea86530ff6 0x2a1c4878643055a)) (q (w 0x89c2cb42ad91ba 0x259c15688f7083f 0x228c23e848101b2 0xab615f8de681b3) (w 0x364451832712d5 0x111633e865481b3 0x259c224c5a10b19 0x13342d58a8288e3)))) (q (q (q (w 0x17542a5855e8a53 0x228c06c80948a8b 0x3544db409592d6 0x6845d840d9819a) (w 0x1f760f08d368cfb 0x2fc2416c40f1b95 0x2fdc4b7484b8e16 0x3d462348c1812a)) (q (w 0x242e1b2866691bb 0x228a487c0f5198d 0x1b846d74937865a 0x259e64e83d692c7) (w 0x2ba2294c5291145 0x3d41c981171aba 0x10fc18d804311ee 0x21840cf84bb0992))) (q (q (w 0x2f4c4a485ab0a52 0x2304451847d08f6 0x10fe4ad8937124a 0x11c2294c511190d) (w 0x228c23e8481087e 0x1a342628b0a887f 0x11ec23f843f12be 0x2564b5809512de)) (q (w 0xf4a21fca3d1119 0x14044414471871a 0x114429b447b8a0a 0x14144cc447d8a66) (w 0x1324556447f911a 0x218660083d88903 0x220e481850510ed 0x164a451c69714ad)))))))) (q (q (q (q (q (q (q (w 0x1ca4175403f807e 0x16842cf889e8e53 0x23de2808dda9183 0x8c00fc01f094d) (w 0x1dd2492c1f90486 0xfc425349378bc2 0x112a4adc5651293 0x101c2bb444b812a)) (q (w 0x10142534407840e 0x17c4203495f81c6 0x25ae04a89b0880f 0xeba04bc095012d) (w 0x25437e43af812a 0x25be04a89f88dfb 0xf124d8c0951571 0x25405c43c5812a))) (q (q (w 0x274604a8b248173 0x162486c0951219 0x2541ea4059812a 0x27e604a8abc87ab) (w 0x112a04ac09505a5 0xf542b742d38806 0x17746c68bdc940b 0x16c45dc4a498b8e)) (q (w 0x2a0e54088929497 0x25e2543c37b1479 0x26fa546c63b0b42 0x17cc60c4ab9989a) (w 0x21c255ec8930bd6 0x112a585c893150e 0x12942b64b258a02 0x67c67d83d2894b)))) (q (q (q (w 0x254425e897896bf 0x2fde2808bfa96e7 0x334a600c5ed17f5 0x1a1c4c34c4d857e) (w 0x2c5c4ce4c9d8d02 0x1a244c44b17993a 0x306264ece030d26 0x16ac4584cef8bd6)) (q (w 0x25ac5cc4d5d92ae 0x36362f58dda9733 0x379e4658dcb8be6 0x380e20080e3094d) (w 0x26fa713c401094d 0x376a714c6831a1a 0x25ea715c5f10bd2 0x38be4a98e2d897a))) (q (q (w 0x376a718c46f05d5 0x140c4af4e339c0a 0x2e146ed8a7912bf 0x38de4658e3580b2) (w 0x38e620185f10aed 0x197a71dc6851549 0x112a71ec5010bda 0x38f44df8e3f8bce)) (q (w 0x13d42618aa69c83 0xdec6e58666954f 0x34c446847f1c87 0x391e2898d009c8b) (w 0x179c724c5ed0895 0x39362f5844a9c97 0xc2a727c9f90ccd 0x114c2134e51877a))))) (q (q (q (q (w 0x15bc0fd88ca9ca7 0xbaa72ac5c70bba 0x183c2cb4e578fba 0x165c3cd858e9cb3) (w 0x17cc28386668b1f 0x396e5c1844b0f37 0x19fa518ca310ca5 0x6346b64e5d8a42)) (q (w 0x8a611485929adb 0x15d25c9cb930c4d 0x14146a94e5f9c56 0x39862fd858e9aa7) (w 0x224a731c0db14f1 0xd943304e6599de 0xe3c15d83d09ccf 0x39ae1c389089cd3))) (q (q (w 0xf1a736c1ef14f1 0x81c2ba41818302 0x2cdc32943c78812 0x1340d8811c966f) (w 0x14146794e6f81b6 0x39c62818bec99e7 0x29e20b3c16718dd 0xc2a637c1ed03fa)) (q (w 0x25a115c22b0772 0x542739c22b158e 0x359273ac11f0306 0x28245f74e778c7a) (w 0x29cc4e54e799862 0x39f626688ac9cf7 0x198a6b6cd6d07a1 0x37dc1754e7f8d32)))) (q (q (q (w 0xfb46ce89389bef 0x11d45e44e81841e 0x1d8e3b1870e88eb 0x1a9a5e4c3651829) (w 0x3692741c187032a 0x5b42584197832e 0xe2462c825282db 0x27dc1a283490a9a)) (q (w 0x4dc1a24c598e7a 0x3a1670e88a49b4b 0x18f428881991ac9 0xd34153822e9acb) (w 0x75c1a6422f8616 0xaf41ec41d78616 0x14141b38e7e9d0f 0x14141bd8e7e9d13))) (q (q (w 0xd401c84b49d17 0x222c207887e9d1b 0x75e0eb822e9d1f 0x12d2117c5071b8d) (w 0x69c0a84e918a26 0x3a56266897a9d27 0x11c274bc4cd1119 0x3a664848bef1412)) (q (w 0x10b274dccc51395 0x10b62a886090fbe 0x254a304c20f1b39 0x7f45304d9d97a6) (w 0x7436e4e9d83da 0x3a863e786229d3f 0x1612751cdaf119d 0x3042594ea5838e)))))) (q (q (q (q (q (w 0x3aa673d84709d4f 0xba295c52b07a5 0x2ac29b4eab8802 0x3abe2ee86589d5b) (w 0x11f4758c9a3148d 0x3ad62758dfa9d67 0x2332749c12f1d25 0x2fbc46f4eb786ba)) (q (w 0x17ec33948d391a6 0x3aee53982f29d73 0x3af61b18b831bb5 0xbaa6d3cda70e9d) (w 0x1d3c51389b3159e 0x22ca75fc3d30e9a 0x387c4934ec186ca 0x17cc2f58bfa9c3f))) (q (q (w 0x3b1618e88ac9d87 0x2836317862d1419 0x1c9274dc2d91d35 0x36c44724d2d9a5a) (w 0x3b1e06f8a789b63 0xd9473385eb1c65 0xc647624ec99196 0xffc2d4843c9d8b)) (q (w 0x3012766c05d1d97 0x27e47334c058c06 0x3a6e3218e9a9d9f 0x1b72768cc470e49) (w 0x23b2769c01d038e 0x1efa76ac393071a 0x16420fac20903ea 0x3ab2104c5fb0422)))) (q (q (q (w 0x2a40d14ead814e 0x16340e98c709daf 0x14a457e4c718b26 0xa42054afd806a) (w 0xd401b83048053 0x3b6e4f187c89db3 0x29e2641c18d1905 0x15041e94edd8406)) (q (w 0x2a7e0f88a9e8a83 0x4c257ecafd1065 0x85c678413182f2 0xb5c4ea89f7155e) (w 0x302660483d682f3 0x3b6a76fc5290fd9 0x240276dc19909d6 0xa7c5dc4ee19d8a))) (q (q (w 0x355c70d8edc9dc7 0x3b762d28a629c37 0x3b963a68a2717b1 0xd4a773c9f919e5) (w 0x3452098c34d0262 0x267c601874f1506 0x199c44984671832 0x225c16b83671dce)) (q (w 0x21a68ac5051aa6 0x2bc1bd8ee988d2 0x4740aa81530046 0xd140c180eb023e) (w 0x1cec3a28471192e 0x19245f788090eae 0x354c2828d150212 0x225c16b839301ba))))) (q (q (q (q (w 0x13a424485349a2b 0x743518ba50ee6 0xa7c59989c9038e 0x3e407d86450c8e) (w 0x1e9c64b8ab70ce6 0x1d544ea8a271366 0x30c45a6874d0e9e 0x228468a88710332)) (q (w 0x225c1c98813113a 0xca444a44898a22 0x22b473e88a50912 0x2f1415844899d8a) (w 0x250c31e8c1c8563 0x257c12f844a9a2b 0x1641b1800d069a 0x71c07c8e9e9cfb))) (q (q (w 0xbac64b8aaf1392 0x204c44e889505ae 0x2024500873b0652 0x40c09a88a51c3a) (w 0xe4c24488af115a 0x3a1274fcec5112e 0x21c4618874d144e 0xe4c24488af1d3e)) (q (w 0x4c2244cec5112e 0x17ec1584e8584b6 0x289c3f586730422 0x179c60042b193aa) (w 0x144425c85309803 0x229c244889a8a63 0x3a7e2ee84988913 0x3bae41781dd05d5)))) (q (q (q (w 0x37aa776c1ef0fc5 0x8842c94deb858e 0x3bb61008eec9ddf 0x1b72778c60313fd) (w 0x19ca779c1dd03c6 0x2fba23cc47908ee 0x272a3fec9cb0ffa 0x35b632484711ada)) (q (w 0x26da77ac5e70add 0x2e9a77bc779002a 0x35b277cc5d90916 0x35b63ab8a010e8a) (w 0x65c322829f1d65 0x289c3d38ab70ce6 0x30c45a6874d0eaa 0x14ac5b34efb8332))) (q (q (w 0x1fbc3fd8a270eae 0x1a9c48a8df68a57 0x30476949158d8e 0x193c23f8e7e9da7) (w 0x3ec2888efa9dfb 0x1cba77dc3931dbe 0x78c0ee88090dba 0x24244658bef0ffa)) (q (w 0x3e477e836706f6 0x254c77d8e971dbe 0x25a44a08e950996 0x12dc1c982d715fa) (w 0x3ba2397c1031dc2 0x4740a9805300ae 0xf4c1a28183023e 0x2fbc40487570e8a))))))) (q (q (q (q (q (q (w 0x39fc1b389090c92 0x11fc06e8d531d16 0x3b8a02bc64f111a 0x19cc4d185370c8a) (w 0x1d5451387a7156e 0x6646188b4d0e9a 0x3b7c07d80eb00ae 0x2bf44a0897b0a22)) (q (w 0x3b8416b83930912 0x3b4c4e440578e5e 0x1ff257ecaaf192e 0xd9c4c6890903ca) (w 0x3a2c73f83ff1196 0x193c446847f1aa6 0x13a403581409d17 0x1b1c3788773025a))) (q (q (w 0x71c06b869f0d46 0x191c14f8ebf1392 0x19cc07c80fb0c8a 0x1be44d98c97156e) (w 0x1d343a789d5144e 0x66473c8c31169a 0x144425c89531d16 0x25a44a0884112f6)) (q (w 0x3b841c9872f00ae 0x23e45e988f280af 0xcc402b406b91fe 0x36d440340578912) (w 0x15e02b88e68283 0xcc402b83250911 0x2bf459940578912 0x38744048a010e76)))) (q (q (q (w 0x21044cc897b1db6 0x40c48083931282 0xcc402b8ec511ce 0x16744c940578912) (w 0xc9402b44e9881e 0x16742b940578912 0xcc402b892e8e5f 0x37c44f640578912)) (q (w 0x37c62bc841a95fb 0x39e60f582210485 0x32a202bc0571309 0x32a630189db144e) (w 0x29c745c1871229 0x3a561e883d31cd2 0x15e244833100ad 0x289c4fb857b155d))) (q (q (w 0x122616b839313aa 0x2abc33782111cc1 0x15ee1c989d5144e 0x341a244c63d0911) (w 0xa447124aaf8bc6 0xf441e987eb014e 0x398602b899a9c4b 0x233a74bc5a11ddd)) (q (w 0x1d32769c8911dce 0x328c07d85131ac2 0x3b8619888b09ac3 0x2bd202bc0571cc2) (w 0x3047124a07940e 0x3722712c01d0fda 0x266a6e4c9ed0bc6 0x11542b34e619dc2))))) (q (q (q (q (w 0x143c3384ee388a6 0x182c3654ee98c8e 0x1914338866f0a2a 0x3ba427987910d4a) (w 0x1d443d18c088c17 0x1b2e37186e7144e 0x30263a68a27159d 0x1eb2774c227143d)) (q (w 0x17cc33347ad8dc2 0x35b616c8d6c9ddf 0x137c3358d870ccd 0x361e24888790a72) (w 0x3bf62f5825f0505 0x14ca77fc4b70b15 0x1d34513847d0c16 0x3b7a305c7550f4e))) (q (q (w 0x38945994f0181ea 0x10c1214f039392 0x33466c4f058422 0x45a783c703105e) (w 0xf40eb4f0990f2 0x3bd62d38ef4807b 0x1dca785c5ed0ccd 0x17bc2b84f0d8bfe)) (q (w 0x159449e45718b4e 0x1efa787c3ef07d6 0x21c4449805901c2 0x141e2838f0a81c3) (w 0x2b3a5dec0591779 0xa5450a4f0b9422 0x2ef44464a158522 0x1e9c6134bbd9196)))) (q (q (q (w 0x3c4e16f89089e23 0x275439e81671595 0x305c3374f158e9a 0x305e4ea8a271672) (w 0x1efa78bc19b0d8d 0x3c66449820303e2 0x7dc0f681fd1031 0xd8475b41ed9e32)) (q (w 0x7d60ff81f483fb 0x20661f683ef0b01 0x7c610181f114f1 0x242266bc2bf19ad) (w 0x212c10c4bdb97b6 0x3ade27e815a9097 0x289c5008d3f1795 0xb0c15d87ef0ff6))) (q (q (w 0x31fc56d81e703c2 0x19a440888a900c2 0x18f4450889d1026 0x22544558603115e) (w 0x66c0238b4680c3 0xb5612c82d49a7f 0x1640ad807f14ed 0x59416181a29e33)) (q (w 0x2d9c1e883d30c0e 0x1fec51387570cde 0x55a78dc63d0fde 0xfbc2af4f1d92d6) (w 0x3d44614f1f87d6 0x224c0708b4a9e43 0x3c8e0e6821a81c3 0x79c69b4f258686)))))) (q (q (q (q (q (w 0x31160c48c449e4f 0x3820b2c1650345 0xb8410d4f2983da 0x27543858b2b060a) (w 0x285415e87ef0d4e 0xe4c31e8675152a 0x2d242c4467581ea 0x285627f8ab28b13)) (q (w 0x1992559c5f317cd 0x399c67784fb0be6 0x28945904b4986ca 0xafc7054a259796) (w 0x21c44498a831e57 0x3062796ca151692 0xe4c4254f2f8bce 0x2b4c3378037038e))) (q (q (w 0xaec23989db144e 0x9fc63c87ef0586 0x175431e8adb0f6a 0xaec745427f8c06) (w 0x28041e883d30586 0x31145d847b58eae 0x3c5a425c82f1a6e 0x1ed478d4bb18312)) (q (w 0x215478bc3931d17 0x307c3fd880b10b6 0x175456d87ef144e 0x6246834f318c7a) (w 0x165233ac5e30cea 0xc1433782110bf6 0x214a799c9d5144e 0x127a79ac331064e)))) (q (q (q (w 0x17ac5594f3786f2 0x2ace60288b51cce 0x347279cc1e51185 0xf4c33781890336) (w 0x38610280e09a3b 0x3cee0ad807f14f1 0x2bfe15f8aff1b11 0x25ac6ed807f1d6d)) (q (w 0xd3412c825f14f2 0xf5a75bc0591086 0xab279ec19b0586 0xb6c4254f3f8c06) (w 0x264c2fd8ee89097 0xc04256851a9dd3 0x19cc654862f0c8e 0x146e6448300895b))) (q (q (w 0xbb409e801b105d 0x37de50086ff1bee 0xd3a7a0c19507b1 0x224c6fb8365023e) (w 0x1d5c1ec82bf113a 0x3d1616e82ec9e87 0x28b44c68bcb1dd1 0xbcc17681e50c5e)) (q (w 0x1d343a78a271366 0x3b02516c99f057e 0xa9c1164ec186c2 0xa62348028845b) (w 0x2a7a153c59d14dd 0xe423a446986ba 0x29be1b28efc88eb 0x39923cdc37b0f35))))) (q (q (q (q (w 0xd9c72d4a9f88d6 0x36663258d989cb7 0x3c6262dc3ef18b5 0x11cc76b4ee986c6) (w 0x2da62708b6888e7 0x2b9275bc3631d6d 0x309c7594ae59db2 0x117c2308664984f)) (q (w 0x19962e68d9888bf 0x592216c6450859 0x5961e983d1014e 0xb643388b9118bd) (w 0x5960d181650c92 0xaec45088131132 0x2e461e883d30586 0x36661b3836510e5))) (q (q (w 0x2424420896902c9 0x167451a416587a6 0x22b4533886a9d67 0x180c2568bca94cf) (w 0x3c9459c44ad93aa 0x304476bc2df0c92 0x3b6423c8e830e16 0x3bf64ea873d144e)) (q (w 0x1aa41a280c501f9 0x306c76b83a10e1e 0x31616f86491596 0xc0207ece631e75) (w 0x58461083a18c5e 0x39a4053816482c3 0x2424533847107a2 0x5840d146a99202)))) (q (q (q (w 0xf441e982c31843 0x289c23c89d51db2 0x289c6478b2a9cc7 0x7dc5a54c8f93aa) (w 0x2ef64658bbd1e33 0xf62792c70b1dad 0xd947a3c1911896 0x89e113830a9e93)) (q (w 0x3d2e01c80370b09 0x2172636c45518d9 0x3d36264886317a6 0x3d3e1c98331112d) (w 0x3d461948327109d 0x3d4e2fd82111789 0xbe27aac4a30ae5 0x14fa0f8c37703e2))) (q (q (w 0x196431584df0906 0x3d4452d886a9eaf 0x3d662828e4e9ea3 0x34a27adc0e30fc9) (w 0x171c76e403f807e 0x392e725865e9a53 0x1f6c3e88a011a69 0x300c283844a9a6b)) (q (w 0x21a27afc3671ebb 0x1cec7814f619a9e 0x3ec40487571402 0x21541c98edf1c3a) (w 0x214c42f885b1016 0x12dc427831b1e07 0x3d8e262886510c6 0x13144328f4d1ec1)))))))))) (q (q (q (q (q (w 0x16527b0c4c9082e 0xafc2fd89d90422 0x393c2e38851145e 0xe4c28883670cce) (w 0x3d34434848b0a0a 0x215477d884d082e 0x218c264885d1ec2 0x217c25b84c510ca)) (q (w 0x35b2517c80b10b6 0x2fbc3fe880903ce 0x3b7c07c8a2f10ae 0x218c7b088550726) (w 0x217c25b84c510ca 0x21423fec80b10b6 0x21a47598dbb19fe 0x219426484171e9a))) (q (q (w 0x219c7b08855098a 0x214c7b1886d0ffa 0xc6c42747fd909e 0x1d5c29683d2945f) (w 0x387429588090f92 0xe4c79888631e06 0x14ae4298a2f10aa 0x2ccc56d81db1b1d)) (q (w 0x287a296c7250fde 0x19bc43482110bf6 0x275451384890fd6 0xc6c42a83930a5a) (w 0x18f429588670b4e 0x215a295c84f10a6 0x2894428864906ca 0x18ec2d5885d180a)))) (q (q (q (w 0x1a3427b866310c6 0x33fe18d88550726 0x175c77183f70da9 0x79c17780191772) (w 0x1f7c572864719e2 0x3ec2558be1085a 0x1db43f68b1f1352 0x2014500873b0dc2)) (q (w 0x180c57488091002 0x14442a582d70726 0x33fc43288630033 0x215442f885b1016) (w 0x3b9c42843f78636 0x1d3474a899f109a 0x216c40582b10e4a 0xc6c42a839310be))) (q (q (w 0x18ec34688650a22 0x21b41fb88690b42 0x1ff4295886710c6 0xac67a88853109e) (w 0x18ea1fbcca90e99 0x12ae2d3842d8d1a 0x1d5c2b8899f10a1 0x2ba442e880907fe)) (q (w 0xe4c255886517a6 0x12ae431831b10aa 0x8445138eb9143d 0x21944ec874d0a22) (w 0x214434682bf133e 0x12ac4348eb314ae 0x21541c982b110c6 0x1ff4295886d0636))))) (q (q (q (w 0xac67a88853109e 0x2252255c4d300ad 0x3d3c745452b8662 0x204456d87fb063a) (w 0x14944508813113a 0x14ac33483cb00ae 0x175e4548f510562 0xac2323c0c91291)) (q (w 0x2cca2ebc5d70662 0x1ff64cf86d594e6 0x30f2429c8931506 0x2ccc75487250306) (w 0x26fa4a4c6490726 0x1a343bf846519de 0x142c5138dec943f 0x21c42a187251dfa))) (q (w 0x37408d89c917f2 0x24243248a1f0192 0x13dc1c988531692 0xc7445788970d1a) (w 0x19a41e580570956 0x3d44158852b0bae 0x295c2b10662 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5923146977392742264197138486566916),(2,14942159955973048942596),(12,172880558255046026864712579650238636531718),(15,990910678431768709),(20,125357748953229),(24,10872717319),(30,69520245237368733740368007),(31,76775977069039782463062199),(36,1188963496839159812),(37,1188989885118226436),(43,139653010686105),(44,102815948365981),(47,756688309946753156),(48,623991301446985537638686531609),(49,900812294115631236),(50,1144024264971395153),(53,8486403093895949590582),(57,1582216129874555527191914881269764),(68,14942214005766452543494),(71,9187320814757347565692),(72,103366643687583),(73,37729114516796535343893572841882635688243166953478),(74,869292046204256390),(75,95668115996806),(82,202317387407369),(86,126940162754778232313184264),(90,138555109965933),(92,105015240040582),(94,9187546028826126966950),(95,11437373172956055117849),(98,63477006242906491070901576172566929432),(99,15975105562108967944211),(108,123615100264523036400721926),(112,69217903070467739208744988),(126,614084757342382404476081512601),(127,10604445847),(128,12215107735),(131,19647332203721133792616457),(132,16711630906),(152,103366643761308),(160,14130642861308324159520),(176,115463853326514027334213663),(178,3568456822780012279324563273388397323056513040),(179,3501383072076922303766703468608220092350824471),(182,12617996333166656741407),(187,10403119255),(188,37726427251136658067293250349428797481953794326534),(192,8228112653018759348398),(203,106389051217824415410790417),(209,1947304454500553425822304321011718),(210,1947304459941199242945950717706246),(235,69520245237368733740368022),(246,12148056108),(248,1139547057314701460),(250,15369412773),(254,851283146057941036),(260,1044962120431427623),(261,1026919682631073957),(263,3383639),(268,1324087980348203042),(269,1324114368627269666),(270,788223404620939427),(275,1040435979809530006),(276,1044962120432017571),(277,1040434330542137494),(278,100067035119783),(279,9372085528807869751422),(281,8707800064226497896588),(282,65288230010875998232559764),(306,196266785415204),(309,63144820948320800601846590331817443373),(317,125907840114851),(319,572025879065829441),(323,1040434329870999715),(337,128452426897000134244384806),(339,1040457421158719657),(342,572025879535296557),(343,140754602549415),(344,1121479878622322712),(354,193137990749621265948722987014),(356,8781699644806007398566),(360,62870636635070970534658181),(361,15705350341),(362,58035339221018021035573392),(375,11363649242107861958661),(388,1715930838434471972),(436,614073272288841651765791359124),(461,119686534117683002794442758),(464,1396183508611162134),(468,2555776747748960717202868393869318),(470,1058452027922145455),(471,869299743993495686),(477,1387208752062963748),(482,1148522920622030982),(483,129757741424773),(484,1396146123604959251),(490,15906676909),(496,11400484171913575448596),(507,1445725306287079486),(508,1459208065542299652),(509,1459221259950268425),(515,1044961021390069893),(520,179226167279687),(521,179227241021511),(522,172884213652326751530160130504031968894982),(523,1638599),(524,128106528039079),(525,1884359),(527,1071983718196240553),(534,1139547610493493464),(535,75264155680196998796443784),(536,1071983719471456422),(540,8302034751047790231709),(541,8560194582591138570249),(543,1153060609472299036),(545,14942340130748496445506),(546,284378992093234247449779208708134702832377378155773958),(548,1121527164602728617),(549,1917132),(557,126941195970631135958433804),(559,1153060606855192764),(562,140754468577477),(564,8707705475438841536675),(567,1391681011582804004),(568,1441221704109482016),(569,237708969987889299084955287558),(570,3763460089245669244944),(572,210015244378174),(573,139103926198300),(574,12986944728738331992096),(575,136354273919004),(576,1121522216062230676),(580,124826276911211767147192373),(585,1062973220876525708),(588,4686036004053637849136),(589,114912656949392),(590,123159329734800),(591,1139547610023428253),(594,1062977070777999577),(597,1144051209113960601),(598,8377581058283849068818555063427102),(628,74961998030262586722295879),(643,1139536613564973213),(653,973114565064578500976355360772),(654,12913288357382577635358),(656,15034212510),(657,17047478430),(660,11474446824332237398038),(661,1121521660064178200),(662,124527919740951148271951925),(664,12987079838376689066057),(672,2398355982999265476628),(674,1603350193733673028),(675,20771398447066532342024390612902699014),(683,2150187987981889525463080228667396),(692,84628054283725385901482004),(696,9335174023511484506281),(701,1022608294151378373042592210997),(708,886422498856947903115425497158),(709,84628054328772927114387461),(711,130857387237542),(714,9187550532425552830630),(731,1860053723763269682),(734,126941712560545388294848554),(762,76170960599260626574221445),(772,15237582615368985927750),(773,29322792865067519280029688223933483922759104987142),(774,13503584176538450182190),(779,131407344877742),(780,139654017663150),(793,188574432247858),(794,4612172460517820334109),(803,120960775135253),(818,15495746963707577983021),(826,172884213652326748507329014076702994931718),(830,175928370536465),(846,247607956756579826726766428164),(847,14499438098204019703812),(848,1825580282690812405835944039596036),(849,14647012050793696116740),(850,14794766178158820032578),(851,14610172612439680614406),(852,53174150329547045955276725244198617112),(853,1396207697397170198),(854,2150158270771006118235230364327970),(855,2398342471100536193044),(856,4612172462718655569956),(857,26598766346968594762637317),(858,3514653),(859,3547417),(860,15237402452140222726169),(862,3350793),(864,3219725),(865,3350797),(866,14351918195407746891782),(867,14462598659850004201478),(868,129660245848911147956273160),(869,695760689052248216017104781344),(870,128451320029296518781566984),(871,15089787958356128956422),(872,15237235799160585879571),(873,15643064168782196015123),(874,176475307679780),(875,124826092376219787239112746),(876,231455385731122),(877,237502699683890),(878,163418362088262686699541282820),(879,3252501),(880,3416421),(883,3449113),(885,3514649),(886,208915598884965),(887,3219739),(890,3350811),(892,3416349),(894,6899906537417474179206),(895,3547421),(896,567611759686263561220191520715571594469382),(897,1393944955634238029669111417706056277599240196),(898,3219749),(899,3252517),(900,10883876259756947587076),(901,3252519),(902,38385793115236675270967321),(904,3219755),(907,3350827),(908,3416365),(909,2531629),(910,3481901),(911,3547437),(912,3481929),(913,1603350193599430724),(915,2398315446753187594260),(916,4686035995256739479588),(919,1040457421158686884),(920,217896187293811511616619069460),(922,3449143),(925,3547447),(926,3383611),(927,3416379),(930,3547451),(931,2555776748051376657561661292544006),(932,3350847),(933,10872717379),(939,3547457),(940,3219781),(941,3219805),(942,3252549),(944,3252551),(945,2679079),(948,267425577478545607964517515332),(949,3449161),(950,3481959),(952,14499618272979467206722),(953,14610298737421724516418),(954,262472305979671133941301526556),(955,3481969),(956,15053020595190753755202),(957,3514711),(958,13355991172),(959,1139547610023493780),(961,2892119),(963,10872717391),(967,15705145479),(972,14757827656764711682078),(973,139101979648157),(979,3514721),(980,109962035494984),(982,126041880375618785197195284),(984,4685936921014551617581),(985,3449189),(986,8782533445845597685855752194072582),(989,1661888742552027174),(990,3449191),(991,11275616388),(994,139648849444990),(995,125355198283876),(996,208915733127260),(1002,89070911914012),(1003,126454709911654),(1006,3434452247611263752108058764759410025710010372),(1007,229256362475570),(1008,10872717398),(1009,100066430844982),(1010,89070643478552),(1011,138549337817212),(1012,123156175028320),(1013,1396149973036736550),(1014,1396149973036736534),(1016,37782916796574630708224025),(1017,119697676230353639839383581),(1022,2398355982999265583140),(1023,7010609527555322273949),(1030,1148521271623344298),(1032,125355600879725),(1036,196819964190787),(1041,12618036868861905264713),(1044,4605276767211846636697727248446603419751333892),(1045,1860053723494785074),(1046,99135717674576324699168836),(1047,14647012061241271173124),(1048,1148520721598988442),(1050,2548021),(1053,564532698138107373520033136656),(1054,279253417023684628),(1061,3568538472602258057717697828184600304748118020),(1072,2398315447853504561184),(1084,12986944728738331500553),(1089,995395581528948764),(1105,628949711471127907417156419776),(1115,1607833451321933846),(1120,136904835915848),(1129,115459278772710264562786356),(1134,15237406969484752117785),(1147,139104865829085),(1156,1523770),(1157,1139540462862295213),(1158,869290396399935622),(1159,124825391300854247319855129),(1160,982954919004746136508650536964),(1162,51177326554227825285614408649511403526),(1163,1612345298024538159),(1164,47193313633483460329740996343027089420),(1165,589382020818794591037401569767299716530180),(1170,574470677118281420653844545669),(1179,20771398479259925793837829633383874588),(1188,42539859952037033524359486128848805924),(1197,881479806860929592300569116708),(1199,118761014403205),(1201,1878057676240756781),(1203,4058644019924580040736),(1205,1013405584475791494),(1207,1013405584475758726),(1209,563017030543646770),(1231,175926223028269),(1232,11807033202147825557559),(1233,106389051204313617468227613),(1234,12986944725439058542621),(1235,12618009843965538787359),(1236,1612345298024587311),(1237,12618009843414642122777),(1238,99517145063558),(1239,1396170314471628838),(1240,1148522920890466438),(1241,3416373),(1242,14966800539),(1243,15089733908562725355524),(1244,208915598770235),(1245,3449141),(1246,1153060608667033781),(1247,140754468831457),(1248,2150158270771006118228631549427716),(1249,864796144299327633),(1250,77076068507949713904205980),(1251,1860038329056813126),(1252,169328482099220),(1253,169328750534692),(1254,3481957),(1255,2924853),(1256,869292046472691846),(1257,217897094246408121622296969236),(1258,3383607),(1259,1445689568937811990),(1260,4685765758938132119590),(1261,3383655),(1262,2941285),(1263,3416445),(1264,103366958002694579468820505),(1265,209461327675424),(1266,169328750534676),(1267,3121461),(1268,37783433354950488090910740),(1269,1441205211435089945),(1270,1387164214124494893),(1271,1616840650576674838),(1272,102816485245085),(1273,103366241058973),(1274,23576710020813959689478148),(1275,227057339220018),(1276,16980484269),(1277,1031417234474451076),(1278,3121467),(1279,4058747622506614882349),(1280,3547445),(1281,238047824592916),(1282,127558718169252),(1283,1040457421494329478),(1284,3137857),(1285,10883930309550351187974),(1286,554002134572900388),(1287,3449175),(1288,3137879),(1289,1724930340235698198),(1290,1153060607928787101),(1291,139104060145821),(1292,1139536612423999645),(1293,1860038329056813078),(1294,15237582615368985927702),(1295,9335174021310917705876),(1296,129757741818020),(1297,125907303153798),(1298,38387896242244754222948414),(1299,3383679),(1300,1135044006637436982),(1301,129757741351045),(1302,5030490718841794358800400452526100),(1303,136901479825432),(1304,563017031013466160),(1305,129757741351061),(1306,1139538264442904745),(1307,37783433305411993916342304),(1308,2892097),(1309,4612172457769041264672),(1310,140754468438173),(1311,127558718529700),(1312,194068164771872),(1313,226503757905968),(1314,26296534919090384597655577),(1315,2150158270771006118235229424582662),(1316,616563963479675691539154968640),(1317,581861138236033145084582281222),(1318,14093884496543291498551),(1319,1715941283929243707),(1320,14966554779),(1321,1031427680908771462),(1322,3137889),(1323,1153058409308528856),(1324,16644481177),(1325,1482905),(1326,1062975419631304873),(1327,129757741654185),(1328,105563988983872),(1329,129757943210185),(1330,11342651456),(1331,16643424280),(1332,11342651444),(1333,127558718398628),(1334,125907571646628),(1335,9335110950025614958756),(1336,125907571679401),(1338,1153060608197222573),(1339,98966919217204),(1340,16644325508),(1341,2629933),(1342,85838345315523856779345932),(1343,28413003779757911432544324),(1344,1026913077574344741),(1345,1026915284315185189),(1346,1044961020786057379),(1347,140754468315293),(1348,1391667816771911716),(1349,1387138925356941332),(1350,9445854480805103714390),(1351,8560077475255120322696),(1352,106389051208817216625811481),(1353,208915598639163),(1354,1711437685778587693),(1355,846776247359135892),(1356,196266382622740),(1357,842273747243442339),(1358,1139515171880018074),(1359,1139541012685062188),(1360,1148557009912398040),(1361,12986944727088527310875),(1362,140754468479133),(1363,1153045213423935648),(1364,6369444187942954241130943197143090),(1365,1153060607593193629),(1366,1031445275444060308),(1367,38388006913682203868504096),(1368,7416311779893550694536),(1369,42540427777791617309000694036812972085),(1370,140754468429981),(1371,14093884496543493054526),(1372,9445872502354197413932),(1373,1148557009912299708),(1374,139104127090732),(1375,11437229051169768382483),(1376,11585104753182225391642),(1377,139102986403949),(1378,1135032457738616877),(1379,846779546565075101),(1380,208915598639155),(1381,1396185707433091094),(1382,99517413531805),(1383,1720444882952634419),(1384,11585127269531094761514),(1385,1612358492500041766),(1386,1144045712897966267),(1387,1657384043010400304),(1388,169882936098924),(1389,208915733127276),(1390,7969714099904672096277),(1391,1657384043010195473),(1392,1657384043010334737),(1393,17115392637104586048600636859390935044),(1394,421967250557172199599835663569579493425156),(1395,1603340847884836900),(1396,14093884486098132590654),(1397,3121463),(1398,1062976521021759651),(1399,4686036004052832387092),(1400,1441221704109449264),(1401,127558718136453),(1402,127008962584740),(1403,37783433354953237272592409),(1404,208915598770275),(1405,14021128846213328445476),(1406,4686036000204541804589),(1407,572025876515373101),(1408,4612172442925231693872),(1409,881488572200419183259267137589),(1410,562985691509088301),(1411,71334187369106840803901597),(1412,8486529217780159340644),(1413,1153060604102410268),(1414,1062976521021759652),(1415,1153058409174204617),(1416,175926222888992),(1417,1441187619047448601),(1418,12986944727638820331552),(1419,1157562001888608352),(1420,71334187369105191335133341),(1421,1153058409308422345),(1422,3800484171886946000916),(1423,1612358492500041798),(1424,13208440770560342548553),(1425,26598323548540835505274888),(1426,16980459741),(1427,13208332681419566948390),(1428,1121522214451355812),(1429,11437373172956055093273),(1430,563009333223882800),(1431,563017030879019056),(1432,1582191373794443236556237485244420),(1433,169328482099236),(1434,26296534919090384597680153),(1435,4612235516962333802532),(1436,1396185707433091110),(1437,208915598712924),(1438,1013420430231576724),(1439,26296534919090384396353561),(1440,1396146124611698710),(1441,29319919527920164951162950),(1442,26598323611591230288461832),(1443,26598766324441800062976008),(1444,9445872500152624062632),(1445,842272647731773588),(1446,2398355982999265525792),(1447,26296534932601183614009369),(1448,16020111928430140967780360),(1449,1711437685778554909),(1450,238048629997600),(1451,4686036001307274960969),(1452,517249968874847473924858459855352206852102),(1453,16624685518704097037041672),(1454,31133308239327159978106948),(1455,29319919509901366918627353),(1456,84628054391824420939399176),(1457,14351864145614343290884),(1458,463926290513543213),(1459,1720444885033271358),(1460,4612122917624928198726),(1461,842268249215500451),(1462,1157565308678693022),(1463,131403183644834),(1464,169334790332466),(1465,1035937872303824921),(1466,1044961020786016365),(1467,103366643761215),(1468,9445602264933595480097),(1469,28413003779752413337354272),(1470,1153061708111863998),(1471,12949965645805820968966),(1472,2576128491667288936085706539925510),(1473,1058450378654703789),(1474,1058450378587480221),(1475,12752183431),(1476,472949921420412164803229081740),(1477,1058441031329284259),(1478,855787295844180131),(1479,1603340847750209572),(1480,53172892775569154263579303658786095128),(1481,111230584243927054073593904),(1482,1657385143260422221),(1483,12617996333166656675865),(1484,5192928275965058066074050271355014),(1485,1148548761762881719),(1486,208915598762029),(1487,37887541377321827859103476480848560132),(1488,56523776100114064710279313),(1489,12215083159),(1490,50776581677408087829512196),(1491,1657384041869484077),(1492,1400667868462891030),(1493,106179065807071620372715647736749119029252),(1494,1157564209166024768),(1495,140754602672223),(1496,118477608307068424572575750),(1497,93698392127253713435115545),(1498,2150098839976533167854894152990724),(1499,2251510887994791519974630409420804),(1500,262472608100405034160608231430),(1501,12138353934861957513224),(1502,9150427333207399956508),(1503,574474000999981869804061909045),(1504,1157564209166270528),(1505,519972560238955430832119850388857202802694),(1506,1121527164602753190),(1507,1612345298226036774),(1508,1139536614571597997),(1509,1720444884832018494),(1510,1445725307562418238),(1511,572013781887442992),(1512,175926222757905),(1513,572013784035156041),(1514,76472675527300427052908684),(1515,1144042963783704774),(1516,115460680734267067421147190),(1517,1720477320760582206),(1518,1121526065091354788),(1519,14093884482798926413883),(1520,4058720597062908911633),(1521,463926290647785517),(1522,2810137),(1523,128656552149046),(1524,1008892082800304153),(1525,131407546204334),(1526,128656552132660),(1527,14093884482798926438459),(1528,119688341966159519812812806),(1529,14020912673430744506413),(1530,1261056275853246471),(1531,1139539363417817152),(1532,4685765761137155244052),(1533,128656552230976),(1534,66497782988262836897218700),(1535,11806488200064876650521),(1536,1139541013222129728),(1537,1139539913710731452),(1538,4685936921013544984621),(1539,195720251220004),(1540,1445725305683034163),(1541,1720444884832018526),(1542,3023157),(1543,1153058409174278345),(1544,1720444883556638779),(1545,14610312254268725903426),(1546,1139536614571606189),(1547,1022608598670229541839668994103),(1548,15705145512),(1549,210015244214319),(1550,227057338966066),(1551,210015244730447),(1552,34896808379660474132667542121431612862468431413254),(1553,84628312650750550461325332),(1554,1441187618846138393),(1555,32154218092820564902849630935278565915110611746822),(1556,15827743316089602965536),(1557,71333560125763489614766213),(1558,1261056276323049479),(1559,18444864046566870888793636277804122116),(1560,1441205211435089949),(1561,14610298719827390717986),(1562,2150158270771006118239079124484100),(1563,65139919988403118505392991128179048454),(1564,140754603065407),(1565,9335119966570986971188),(1567,1396148323769114649),(1568,10994759392781251469346),(1569,1441187619047464985),(1570,119686534126683053747281926),(1571,1860035030454681622),(1572,84628054328761381772492817),(1573,94569274810417),(1574,1441205211434950681),(1575,170436516528135),(1576,125906229436460),(1577,1860053719669055523),(1578,1441187618107891729),(1579,1071984270166646947),(1580,37726371496548079471665006867458304745435018952710),(1581,250093812170447533423001124868),(1582,1603340848153272388),(1583,96725650673923516201844767),(1584,4685909891718796730393),(1585,85837127659277656353087508),(1586,1148554809546907849),(1587,572008835091800111),(1588,2810167),(1589,1540353674013499462),(1590,28683330126454646216349121162268064532652305383442),(1591,136351589933221),(1592,8560329690579020873893),(1593,8560329690579020873890),(1594,169882935853115),(1595,4612235516959112183844),(1596,563017031013466192),(1597,14093884496544365551703),(1598,563017030543646756),(1599,572025879535648816),(1600,1416267478073626111996204767846474518857121798),(1601,123616244075262640916799494),(1602,108312969625734),(1603,1400671167065022486),(1604,14499438109751106387972),(1605,1764762774112797123438590556241924),(1606,1058448727910678691),(1607,124826276843648976442286105),(1608,1387137825643929625),(1609,2941239),(1610,9445746396616224137249),(1611,11437553318590417379350),(1612,4685765758938131906580),(1613,128654404575399),(1614,1157562001888378944),(1615,176478864670768),(1616,1441205211435089951),(1617,1441205211435032607),(1618,209465153175602),(1619,1135009372893569078),(1620,1860056472005165118),(1621,125905692565638),(1622,106179065928810647463260142686384058056708),(1623,202864257794080),(1624,139104932864188),(1625,1148557009912447166),(1626,272377942098623961824756162585),(1627,84628386433217747979804692),(1628,31133049917325893372657684),(1629,1044961021121700003),(1630,140754200363209),(1631,28413003779731519931858964),(1632,423332035604668458008967032172087485792262),(1633,140754200363233),(1634,169882734575666),(1635,15237474524030059487254),(1636,15237474523479363756054),(1637,11400551756147777265689),(1638,3434420939639401343435736071774076892465905668),(1639,2810165),(1640,4058770141607283523654),(1641,1441205211434975257),(1642,140754200355017),(1643,1657385142790397997),(1644,29318849481636657039089684),(1645,1153058409174081689),(1646,140754200109225),(1647,38386973832963681820024854),(1648,5192928279889528504252182466789408),(1649,2555776747748960717201219126427654),(1650,4058747620859159560240),(1651,208915598630941),(1652,106390158035981287140098077),(1653,12618009847264073670681),(1654,1720444884026638427),(1655,1139541011544252584),(1656,2576170576490284032236265043787782),(1657,139104060022941),(1658,1441221704109383712),(1659,9335174024613210726569),(1660,33249444896445932046254112),(1661,11843246596168339816480),(1662,208915598762085),(1664,12986944728738331959328),(1665,572025879401390128),(1666,1603389776487817314),(1667,4686036004053637849120),(1668,41875347376091280486870056019251888190),(1669,208915733127269),(1670,139104865853669),(1671,1153060608600219836),(1672,99135717634043377827258376),(1673,4686022490506312269862),(1674,1860125193092489266),(1675,563017030409257008),(1676,238047824592932),(1677,38388006895683748948852761),(1678,520004628351193473043935472768203318566918),(1679,171516769864796046878317748015293614186502),(1680,25502392427),(1681,63140865323836744350787136037151031302),(1682,21103644591356310488466182758950109190),(1683,4685936915517530628169),(1684,136904567234669),(1685,93095811537533775709282357),(1686,983017785213604111409704124420),(1687,128452168759698135313883144),(1688,1153061707373330590),(1689,13135468948546837192740),(1690,1661887642906042404),(1691,419240837358325359305714266051415610802180),(1692,517250301749810843667535316035428029693958),(1693,119997251088368065554096134),(1694,26598766346961997491544072),(1695,26599061548916969174122513),(1696,12618036865563303157782),(1697,2150175607069896720337866078683142),(1698,1711436585126076507),(1699,435579043897361967706576557386363226685446),(1700,20771378174561053910273186345859284998),(1701,980563363679120083354257047618),(1702,208915598680141),(1703,1121523314097316009),(1704,208915598680155),(1705,1139529466135158937),(1706,208915598770227),(1707,99517413490845),(1708,1148554809748234456),(1709,860287595661549730),(1710,1144051210187161672),(1711,3800421132487614578713),(1712,29319698144463385218441247),(1713,1040457419346722981),(1714,38388006895680451890389021),(1715,990902432094724249),(1716,2535571098588731946571302363709446),(1717,3434420939639644749683349699693513211908243460),(1719,15975276702193544249352),(1720,900816142943199364),(1721,21104029971996780498509908616191320089),(1722,3578997151557035933713),(1723,210560839303200),(1724,1603350193733672996),(1725,1035933478955040817),(1726,77682671253574326743433265),(1727,105564659695665),(1728,1031427131153162388),(1729,125907571744937),(1730,130307161989264),(1731,4103816276142908113568669264760117533046087689),(1732,208915733127213),(1733,71335183457256374564323380),(1734,1139547061073051821),(1735,127558718095469),(1736,9408681751338913300631),(1737,4612172460518357049369),(1738,99516675170438),(1739,563017030879166514),(1740,1139514622123278364),(1741,36875853456449237563097110),(1742,9150485850311313072215),(1743,2150185509078721673959301611405318),(1744,980563363679120080605477978178),(1745,13023824702788266934294),(1746,777463219196379063834483335189),(1747,176480005619757),(1748,1071984270166532259),(1749,75264155486520769241784374),(1750,9187550532425552945321),(1751,1603338098971156525),(1752,8486403092796437962804),(1753,106390158035979637805883424),(1754,15827743316089602908192),(1755,1139540462862295197),(1756,756674563299614793),(1757,1040457421292904614),(1758,136350314766485),(1759,1040457421293019305),(1760,9150616493738538901606),(1761,136354811158693),(1762,11806353092076055748637),(1763,139653681873022),(1764,4612140932570844381229),(1765,139104865853613),(1766,1153060608599883949),(1767,2398342472200383283220),(1768,9335174018563144925248),(1769,1058449279075852442),(1770,1067482317055287450),(1771,36875853451931893033746457),(1772,8032626513990533241755717719015430),(1773,16644915404),(1774,38388006895683748948795417),(1775,140754602934335),(1776,1711436585126076493),(1777,1711436584656314445),(1778,9371972910221762240575),(1779,139104865853484),(1780,1067482317055295675),(1781,56826413392396192471875724),(1783,140754468380829),(1784,1630311),(1785,125906229502109),(1786,154484940767252),(1787,8783266302721597408151757046054918),(1788,1139539363417735222),(1789,1878069770264682516),(1790,208915598368813),(1791,1144040764223324328),(1792,9482747950257939415094),(1793,990910678767476869),(1794,140754468577468),(1795,1148557009912176828),(1796,4685765758938132119588),(1797,2398315446753187569689),(1798,14020912673431214268436),(1799,2150098839976533167856543420432388),(1800,1711436585125912605),(1801,208915598516253),(1802,1040432130646376611),(1803,115460902086188752681025588),(1804,13577704450541929373744),(1805,136351589965981),(1807,9371981940517473091648),(1808,38388006895679900658155545),(1809,11437229051169701388310),(1810,3568541194861193425228125765881074310231269382),(1811,990910678767403141),(1812,1148557009845264609),(1813,136355348521133),(1814,136345415131161),(1815,136352864346137),(1816,4612172462716038299684),(1817,1153060609472676028),(1818,9150557942545605042333),(1819,9150557942545604911148),(1820,1044961021390069924),(1821,140204712665245),(1822,140754468774093),(1823,139104127590604),(1824,140754468774113),(1825,1139547059931947165),(1826,76473708454876764050759701),(1827,106389051190802267890778143),(1828,139104127631589),(1829,140754468774108),(1830,139104127385773),(1831,139102986404013),(1832,1148520721598955670),(1833,99135348699158055144202310),(1834,9150630021578911359085),(1835,3434452247611263752109268022620417981656645636),(1836,1148547113099509926),(1837,1139515171880149149),(1838,1148548761897123998),(1839,1117018614824018084),(1840,17046904958),(1841,68627885967935237069708026530750496792),(1842,1139541011544211500),(1843,1153060608666984621),(1844,175926222970927),(1845,102258943975479),(1846,1117018613012013188),(1847,7969700589106730508421),(1848,1053963820920447028),(1849,571985124563274103195517976710),(1850,6936682918229544542235),(1851,38388006895683750492110877),(1852,70126220726139199461548168),(1853,176475576115236),(1854,7969849226587675009158),(1855,76776124715046117282676924),(1856,1860056471602659395),(1857,119686534126683053747314694),(1858,846779545894019228),(1859,1441187617906622481),(1860,76776124715046115403587741),(1862,1540282755513507847),(1863,8486403079599613861916),(1864,103366736641765694752677910),(1865,56826413320329801267052684),(1866,435612606985355461058847905850421395300358),(1867,1121523314097201315),(1868,6862760805904782204960),(1869,563003833450930212),(1870,864790645600198720),(1871,4686035980413466705965),(1872,226506778181680),(1873,107603769666379853054386229),(1874,13208332681418425802787),(1875,12617969311017995509779),(1876,4685765761137155276832),(1877,7416329789343385321605),(1878,12986944728738331762705),(1879,208915598639149),(1880,263407354616377900741002057703977473162736818802786310),(1881,1139537714687090857),(1882,15385147560757058314260),(1883,74961702706726923278721172),(1884,1720506457818644542),(1885,176475173322772),(1886,9150503899350076596381),(1887,38386863053418397889232928),(1888,1139514622123343916),(1889,1139541010738946112),(1890,1499289),(1891,136350314733717),(1892,1153060609472290860),(1893,8449581673792694198408),(1894,8449581673792694198425),(1895,140754468429997),(1896,1391660669208150038),(1897,1144053402029096988),(1898,837769594772398143),(1899,6369444227231715122961091739967534),(1900,170428463505415),(1901,4686035998006323953693),(1902,136905037226185),(1903,314466089676631048810878378006),(1904,139654688088190),(1906,97024561985143972506878006),(1907,16979959965),(1908,544750141209241382111973376052),(1909,983017480915911197967628943364),(1910,1031424381568720950),(1911,1139531665762648237),(1912,4685936921012739637293),(1913,1338770269086955154129675729649670),(1914,9335174026812233949348),(1915,17614096554156082120542469248692330502),(1916,13577258555143807836205),(1917,1416229364288332610021645656919887367909908486),(1918,8376949622725450602425520903954461),(1919,84632813588743944178704389),(1920,314466089676631048810878378009),(1922,8560081976655387877385),(1923,163322605084112469660390608197255047966108003499013934267158806532),(1924,7140101456227307312058351917121553),(1925,1544804497485185075),(1926,119688342114792052418510914),(1927,1603406818917769252),(1928,1932097572362117152),(1929,12482699315),(1930,29322792862347254105501460070180543680139024023580),(1931,39556136525112093939627640122474022591628180652038),(1932,842272647731814548),(1933,63307059474790309128188315932947578886),(1934,557139515535259412681167306886),(1935,195720318328899),(1936,774649375430483991),(1937,1324114368627302439),(1938,8052894132690821329649429488525358),(1939,3434452247611263752108058764777427173602623494),(1940,842272647395246108),(1941,2398315445103920128025),(1942,5192923325111779626082121200082969),(1943,1139541013222228136),(1945,68626446174375737418082734640961347606),(1946,136900539482136),(1947,1139547610023370909),(1948,774674667016724517),(1949,614084757342382404476081512596),(1950,1441187619047415825),(1951,572025879065534509),(1952,1441187618107924497),(1953,4828651745921239847985473118339895367309623302),(1954,169328347611155),(1955,11806690918673359806489),(1956,792358096674445526586607509529),(1957,196819494387719),(1960,1482776),(1961,1121523314298052647),(1962,127558718095509),(1963,7708226850636103291069590645080112),(1964,139100838797469),(1965,729669461498568728),(1966,1139536614571606173),(1967,1139536614571597981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472778,get4 s2472778 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472778 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab22ebc3311151 0x176c26d81cd052e 0x34843e483450686 0x20243f7874515b6) (w 0xb646088ca91a26 0x180c156863d071a 0x102402c800c8d5b 0x15d444988711722)) (q (w 0x76c13681390b8e 0x2bc41e98adb0f92 0x1d343f78b331392 0x225c1c984890e4a) (w 0x15c2928815063a 0x14ac44a86690796 0x4e64578f510562 0x2ae2136c68d181d))) (q (q (w 0x103c654874d133e 0x225c44f88a50726 0x4e4346831d04da 0x14ac33483cb00ae) (w 0x16fc5ee41398562 0x214e6948ada8913 0x105c3f58f530cdd 0x14b45df89d5144e)) (q (w 0x166434688af0c7a 0x225c455839314ae 0x225402b8139063a 0x19a47a882b10956) (w 0xac4198852b0796 0x29c1488c208273 0x200457883d30fd6 0x22b2053c74f0e66)))) (q (q (q (w 0x180c2c042b18272 0x14ae18c89008957 0xac4539c86b0726 0x37c2534ab98272) (w 0x6560ca8a469723 0x2efe09c831910d5 0x16cc0ca4c218562 0xf4c56d829f02de)) (q (w 0x1fac64b8b670cde 0x275451387510fea 0x1c944dd84e509da 0x240416b8b330e52) (w 0x25a442089411842 0x266431e8f5111ce 0x29a0cacab90272 0xc644808b331366))) (q (q (w 0x21041588ab9032a 0x21ac02b852512d2 0x4e447386690796 0x10245c840a79ea2) (w 0x37e06f8e26832b 0x171c10d81cf0ac1 0x1c2c3ce8667095a 0x61c74186cf06ca)) (q (w 0xf4c73182c31196 0x1fac5788e69133e 0x275451389cd0ea2 0x2ccc392872b1376) (w 0x13dc29289691082 0x19a41e5886b00ae 0x239c61089010726 0x73e0538f510272))))) (q (q (q (q (w 0x1d4460d8efd0d51 0x3aa439289bb144e 0x14940e789091396 0x19a41e5886b00ae) (w 0x239c61089010726 0x4e44c68f510272 0x240415f8e08839f 0x4e47a888e71842)) (q (w 0xf4c6d282f2895b 0x20243ab8a010e8a 0x2424608888d0c92 0x17bc5e4899319e6) (w 0x13dc25688cb1d66 0x19a41e58057014e 0x240416b839310d6 0x3d4409c88e71842))) (q (q (w 0x1fea053c1cf0562 0x2d456d852b1e2e 0x21044a08999039f 0xf2c02b852512d2) (w 0x2634456886b0cd2 0x12b609c8f5111ce 0x14ae392874d1d29 0x3e676b80f90e11)) (q (w 0x275439e8acb018a 0x20246088c1b0a56 0xe3418c89010f6a 0x33cc446890b1212) (w 0x232c25684f71b96 0x7940f381e1115a 0x25a44208941131a 0x239c33483cb00ae)))) (q (q (q (w 0x29c09c886b1ea2 0x14ae0ca8a78895b 0x232a354c13914e5 0x1aa44cc8a9b15fe) (w 0x131c256852b0562 0x21ac33483cb00ae 0x1cec3f5479d8272 0x7645e582111012)) (q (w 0x232c143825b1326 0x14ac3ce890115fe 0x19a41e58057098e 0x239c05381db10d6) (w 0x4e44cc863d1ea2 0x1e7625682b10d52 0x264c2ce84a10ae5 0x1f243f78a271796))) (q (q (w 0x76c354879d09be 0x266431e84ad014e 0x25ea250c2b10272 0x25a44a086ad081e) (w 0x2664250890912a6 0x1aa609c8f5111ce 0x341c60d8efd1e35 0x14b472a8a2715b6)) (q (w 0x240435489930b3a 0x14944b48841177e 0x21ac33483cb00ae 0x4e44738999095a) (w 0x24241c682b11ea2 0x123c0bc42b18942 0x18a42be816f090a 0x289c3018ca90ce6)))))) (q (q (q (q (q (w 0x275464b87530eee 0x36a20bccaf10e9a 0x18640bc89930b3a 0x84464681d904c2) (w 0x2ae418c890113b2 0x25045e488cb057e 0x29c0ed89691082 0xac427b852b12a6)) (q (w 0x19a41e58057098e 0x12b44358f5111ce 0x3e20bcc139115a 0x289c0628acb1836) (w 0x1d345e789d50e7a 0x232c4d081e3057e 0x71405388411282 0x2efc4808909071a))) (q (q (w 0x131c27b852b02f2 0x21ac33483cb00ae 0x239c25682b1115a 0x2722062c1391ea2) (w 0x1d141e98345026e 0x223440487571402 0x17bc4c98cf31822 0xb6448080c51d66)) (q (w 0x24245df838d0c92 0x12b415888ad02f2 0x31609c8f5111ce 0x22b453681cf1319) (w 0x25a442089411332 0x19a41e580570a4a 0x4e44358f5111ce 0x3e606280a703b6)))) (q (q (q (w 0x15c27b89f91215 0x1ed40b241378796 0x202416182bb0eae 0x21044a08c11179e) (w 0x4dc484852512d2 0x79446589010726 0x76c536898d177e 0x29c1e58057115a)) (q (w 0x19a443580c501f2 0x5967a8813911ce 0x26cc5658add1391 0x2bc43a6874f13aa) (w 0x39e454782b512de 0x24240b289930b46 0x2efc4658901026e 0x174536898d03ca))) (q (q (w 0x13dc06f8a79115a 0x131c42180c501f2 0x239c33483cb00ae 0x76c09c886b1ea2) (w 0x119c14240a7814e 0xc12062c0290816 0x3d44ea8c8f0412 0x4de6968d3a81f3)) (q (w 0x126468382bb1889 0x136425741658baa 0x12fc25e897482f3 0x7661888894839f) (w 0x64443842098636 0x121618d889e8563 0x12861c980f519bd 0x12b646f88d111c2))))) (q (q (q (q (w 0x21c42bec1ed1aad 0x20444498d070322 0x204c45288970cea 0x1bb233ac8951142) (w 0xe4c07a8f330fde 0xc9c46f88d111ca 0x3772354c63d0cea 0xc9c25646ad8a22)) (q (w 0x105c13f86a88f3b 0x2e22104c209014e 0x1fc77481590172 0x39f453b80e303f2) (w 0x16440e84c509f2 0x25be5088cea8d53 0x82447183271151 0x284619388ae8413))) (q (q (w 0xf4a104c20911d2 0x29ce0c880d31d76 0x2a3e6168be51d19 0x1dd254dc0e30fd1) (w 0x35cc47d4ab98bb6 0x38846b94add9c42 0x38c25c4c8fd1bca 0xc262ea8adb0612)) (q (w 0x345a5c8c31b1149 0x204a5dfc2c3091e 0x3c7c5df8d370636 0x289c50087b3183e) (w 0x2b6c3f787fb0fea 0xe541cb863d0baa 0xe546458cb897cb 0x79c5f280a69843)))) (q (q (q (w 0xcc2154be583c2 0x187428c8d370072 0x19c41e88f1f0c0e 0x1dac3d984790cde) (w 0x1fd451387571402 0x2efc56d87ef0ff6 0xce25e863d0baa 0x33f467382dd0e05)) (q (w 0x26cc4ef82ed15b6 0x34c1e9874f0073 0x7840f381e50322 0x7845f280328c3b) (w 0x2e44053830903ce 0x27aa242c209090a 0x20cc4ba87010e9e 0x3345a247018c7a))) (q (q (w 0x349441786a3008e 0x3ab469b4b918ee6 0x1fe457b8a010f4e 0x2e4467e85cf0ff6) (w 0x201c0cf8f109723 0x2f9631e8c1f12ba 0x2b6c6d08cfd1e0d 0x346c3a7850f13be)) (q (w 0x24e4419897513d6 0x7840f381e50c7a 0x2b6c4f38914985b 0x39f443b85d5177e) (w 0x23c440f8821116a 0xe5c1ca8ed511ea 0x131431e83850726 0x1fbc0768f32977f))))))) (q (q (q (q (q (q (w 0x59456d89790d46 0x24e441985d504fe 0x18f445288f912b2 0x79c0f08bbf082e) (w 0x375a61ec30903ca 0x33ce1f788f105ae 0x7845df80331879 0x2efe18481e503ce)) (q (w 0x23cc61ec3931ae5 0x2efc4a389351296 0x7845c849358a4a 0x139c270830903ce) (w 0x23ec0cf8511146e 0xe54478881f11f2 0x2f9431e8393072e 0x30b43804947839e))) (q (q (w 0x33cc56e47019272 0x2f944a3870115bb 0x2532380c63d039e 0x1c044a588f30d5a) (w 0x8240538485126a 0x1ab63718112890b 0x25dc5c4831b1151 0x19a4242893d12c2)) (q (w 0xe2242c209014e 0xe60f081e703ca 0x1fec3538a011a75 0x34da380ca95057a) (w 0x242249ac397072a 0x251e1c2838d1cfa 0x25f25c4c0e302b5 0x2cac4be4b9181ea)))) (q (q (q (w 0xb5c599872513aa 0x29c18d89030726 0x28a61c98a28977f 0x15060c880d30a81) (w 0x60c616c74d07a5 0x1fc595815b13aa 0xd8c3f3897d01c6 0x150444784f900b2)) (q (w 0x34c41e4cf385ae 0xc6c679890299ff 0x79446680a71452 0x8244c788af177e) (w 0x323c3a64a29890a 0x34dc4be86071cd2 0xe34422894312da 0x1fb460d8b309a27))) (q (q (w 0x344c39289d5144e 0x345e38681890336 0xe344a1896d0a82 0x2424457831b1206) (w 0x2efc0f381e11452 0x22bc104898f014e 0x1b544f54a29890a 0x3c044be4d258726)) (q (w 0x12fc18d89030726 0x22bc5148955130e 0x8260538209090a 0x12164558f3f1125) (w 0x224a514c1911859 0xf4c15f819101c2 0x19bc404875715e2 0x22ac44b86030726))))) (q (q (q (q (w 0x3d546c040e18c7a 0xafc74f4c2d840a 0x30b444988971a53 0x76444a80e10b32) (w 0x21c2070c209014e 0x224c5ff82051aae 0x2f3c40482bf0eae 0x224a616c38d1796)) (q (w 0x2ffc15f88711be6 0x166460b874d15e2 0x18f444b8c2d1156 0x24240ec8895071a) (w 0x38610480a701c2 0x21d4354c3630d51 0xf4c15f81911166 0x20243ab8c2d95e2))) (q (q (w 0x34b61c9863d1796 0x30b26b6c31b11a2 0x36a453b4c2d8726 0x1d34513866f0bf6) (w 0x35b44728af3185a 0xc6c46883930c7a 0x2eca6b6c3270b4e 0x200c70b4bb385be)) (q (w 0x369631e8bb30e6a 0xa9c5ee85e905a5 0xafc4598dd783f6 0x369460b874d15e2) (w 0x242476a832711a2 0x3842d3831b1ada 0x38631e8209014e 0x331c6fb80ef0259)))) (q (q (q (w 0x35a456d87ef0ff6 0x34c0c884bd1a4e 0x1b1c37788a51adb 0x6441ec82c317e2) (w 0x204c44e889f10e2 0x36961ca83971142 0x18c416d82190b05 0x1dd438580d305da)) (q (w 0x34842ed84d90ee6 0x307c6058adb0f92 0x289c4d989df1032 0x36943a6874f13b6) (w 0x22ac1ca863d0c06 0xd8c01e458385f6 0x160c2428385128e 0xcf42628525014e))) (q (q (w 0x20240c88b54807b 0x22ac31e8bcb10e2 0x2b6c0c48d68890b 0x277c69383d307a2) (w 0x202440084bd0eae 0x204c44e889f114a 0x160e31e8bcb1142 0x6e40ad80e30019)) (q (w 0x1641b186fd00f6 0x13e42c1883f1192 0x29c01e8aff090a 0xfe2cc803e807b) (w 0xf6334803d082e 0x225a242c9471169 0xf4199483f8726 0x29c08180e105d2)))))) (q (q (q (q (q (w 0x160a01ec2090796 0x31b22c1c8ab071a 0x2a4c0b584dd019a 0xd145b389e515b6) (w 0x1cf451389b313be 0xe3431e874d0e9e 0x34c5fc416b85b2 0x32ac5ee4b558322)) (q (w 0x105c2cc8bd70bd2 0x19a457f88151126 0xf44848583071a 0x35b201ec209014e) (w 0xb0c5f886c70dde 0x31fa2c1c395072e 0x21dc30185831b1e 0xab445a81fb128e))) (q (q (w 0x208447f88f90c06 0x23cc47a88f1103e 0x349a156c0a70726 0x23e40c48d69097a) (w 0x23cc47a88f1103e 0x14b41e983d115b6 0x2004513875713be 0x160e31e8bcb1012)) (q (w 0x259449f8d7312f1 0xab22c1c58311fe 0x14940538583071a 0x22046b98884855b) (w 0x3822c1c87710fa 0xf42d3831b055a 0x1f8a156c209098a 0x15ec2964c6d9d2e)))) (q (q (q (w 0xc6c31e841718da 0xf415685a715e6 0x160201ec20901c2 0x19a46ff40e18aa2) (w 0xfe20b8669007e 0xab62cc8c71147d 0x12dc081883f1a11 0x29c20b803f055a)) (q (w 0x252a156c03d0412 0x73c4a681cf0976 0xf2c4518dfe839f 0x30740b5452d8cd2) (w 0x2d5416c863d0e9a 0x824156852c82d7 0x2bcc00642ad807a 0x30f419388e08a5b))) (q (q (w 0x2f9449d897511f6 0x25bc55b457b839e 0x234446f83930a22 0x31b447f483f8c7a) (w 0x23cc47c8af317a6 0x105c2d383931147 0x1a8c2d98d4a92df 0x740e3866f019a)) (q (w 0x2d3451389df19b2 0x1d3c16b8d251a0e 0x23e449c88330e9a 0x67c31e8e2113d6) (w 0x20fa4b7c96f0b67 0x2f942bd896f064e 0xf4156831b039e 0x22bc01ec209014e))))) (q (q (q (q (w 0x23a45d487ec855b 0x240c1c980f5064e 0x255425e840f0636 0x163411884888af7) (w 0x12262d38dbb17ae 0x25f4244857b1329 0xab40538669082e 0x23a201ec03d0412)) (q (w 0x386c4464209864e 0x22b2156c8cb0322 0x107c4c9457b807a 0xf6469d8c44883f) (w 0x1fec38087571402 0xe541cb8a9503ca 0x26cc01c82f28e03 0x64406981130dca))) (q (q (w 0x9640418f1c8073 0x13e45c283511bb6 0x5dc01c888d06c6 0x9fc4c9822701d6) (w 0x40c1c287011196 0x25a44bd84bd1086 0xe605389411082 0xca4b7c61d14e5)) (q (w 0xce18481e703c2 0x26644a9897b0072 0x29c01e830f11ce 0xe62bd803d131a) (w 0xab4184c0b51a0d 0x29c48089991a52 0x239c61e897a855b 0x29c01c8901055a)))) (q (q (q (w 0xf44cc89691282 0x178478a40398a4a 0xe3431e8d0707a6 0xc3c2bd42ad85be) (w 0x2f9401988e697cb 0x26344a980a712f6 0x266401c8909071a 0x137449b4033807a)) (q (w 0x2b6c3e48bff16ce 0x1d34401834519fa 0x275439a873f13be 0x24de1c6863d0e66) (w 0x24dc684cb2b12f5 0xe34019890105be 0x29c29280391212 0x26344cc89691282))) (q (q (w 0x1c0471b4033807a 0x3594187888d11ce 0x2504081897b09ae 0x26644c689691082) (w 0x254c0198985097e 0xe142bd80a7007a 0x24de710897a8073 0xcc4c28999014e)) (q (w 0x261201cc039007a 0xe340538033126e 0xf44cc80391212 0x173c06688288073) (w 0x33643a681e70bc2 0xf4c6928d071a36 0xe4c0cf863d05ae 0xab42878d1a8b9f)))))))) (q (q (q (q (q (q (q (w 0x173c4738bbd1212 0x24041c98aaf1db6 0x26140cf857b0072 0x2504053898d0066) (w 0xf44cc89691082 0x39c5c68a788067 0x17942e987788073 0x1641b18f3a855b)) (q (w 0x2e7422a87748b9f 0x4da2e9cadb0f92 0x308409bc1dd0aa6 0x18f4022804717e2) (w 0x30822f0c0d30322 0xb6c0f187511d0e 0x4645a28d3d0dce 0x12f40c880d30bc2))) (q (q (w 0x4de31e81368bc3 0x4dc6458ed11269 0xe54022804717e2 0x322a2f2c40f097a) (w 0x45c15e8bf1026e 0xe543ab86b707b2 0x1f240bc85d2826f 0x4da2e9c7890ff6)) (q (w 0x4de35b84bd0b16 0x20a60f181dd1269 0x4dc0cd8c451a76 0x17842f285d31402) (w 0x4de20784bd072a 0xbb439289db0955 0x11c61082db0aa6 0x34c0c8840f008a)))) (q (q (q (w 0x19ac07585888957 0x83c4ed84af0966 0x4645a286e30c62 0xe140c880d30956) (w 0x3ada255c40f097a 0x12ac44680591b7a 0x2f4c4c281371196 0x21044a08be511ce)) (q (w 0x24241c2899912d2 0x254c053897b071a 0x15ec20b8dbf1326 0xab209bc03d0066) (w 0x18f45e644ab89c2 0x11540bc8d228b13 0x277c3bd8adb0f92 0x6245e58801100e))) (q (q (w 0x25042c483d307a2 0x266431e89691082 0x103c05384bd026e 0x15ec20b8dbf1326) (w 0xf44bd89530066 0x15ee0738a78826f 0x3e42c4c40f1325 0x13a42e9c4bd11ba)) (q (w 0x2232274c4bd11ba 0xf4c0c885e19aae 0x34a446584e90e9a 0x30f447388ad03fe) (w 0x25ec20b80f519be 0xcc4a989691282 0x24041c980a71332 0x225a019c03d026e))))) (q (q (q (q (w 0x3caa01ec3930622 0x1a3450a88711502 0x37a464d830a826f 0x2a74333834d02ee) (w 0x229a2f2c50506ce 0x4de01e8895026e 0x316c21285d10ac9 0x14dc6748c2701de)) (q (w 0x1e9c4e6811308fa 0x114396872b0dd6 0x382c69e82f3057a 0x228444e887101a6) (w 0x2a3c44a8a811152 0xe5c09b819f0a22 0x229425e85e5072a 0x40c1c28269007a))) (q (q (w 0x4de1c98897113e 0x230c4ba83651961 0x224c3468b488ba3 0x396c2f2466b914e) (w 0x280433e89148bcb 0x1f2668087ab0eae 0x22a4450889d10e2 0x67c4528511151e)) (q (w 0x225a335c66b097e 0x40c44a866b0bca 0xe1401e8137113e 0xf61ca83970726) (w 0x25da09bc31b11a1 0x11c49e89611916 0x46408981e503ba 0x21da335c0d31c16)))) (q (q (q (w 0x1b9c33548078636 0xafc1ec86b30ea2 0x23ec28887c88cd7 0x23d4478881f11f2) (w 0x2fa40e7831b11fa 0xe5c34687c9900e 0xf41938137072a 0x64433548078726)) (q (w 0x23e443b88b5097a 0x13dc331831b06ca 0x316c21285628cd7 0x11f4674853701de) (w 0x1bac3d389cd0226 0xbcc022872d0e56 0x109628880d31646 0xe5c403866b0f91))) (q (q (w 0xf41938137072a 0x212c72b447d8726 0x1eac3ab8a010cfa 0x14443f18d01001e) (w 0x23e447d808f033e 0x23f447a88f1103e 0xd9c24f85e5039e 0xe5c327810308fa)) (q (w 0xf41938137072a 0x23ca09bc3850726 0xf41c981370636 0xafc0f28e0a807b) (w 0xfc3468e40826f 0x24241c98897007a 0xfe0538033071a 0x180c15f8caf0c45)))))) (q (q (q (q (q (w 0x171c47f88b50322 0x26fc2448a7510ee 0x11f6334868d142a 0x23ec20b85a71145) (w 0xfc20b831b08fa 0xe341c98909007a 0x340201ec033014e 0x22942888ceb0f06)) (q (w 0x225c0e788a7033e 0x227c1b08cb10622 0x11f67968894807f 0x253c43f81371179) (w 0x1a3423e449f91b2 0x237c6d988e088fb 0x12c40f08c8a8ac7 0x18b4335c61b0ac2))) (q (q (w 0x2adc33983d71e7a 0x83c51387570dc2 0x162c3cf87ab0f42 0x122c3658d0118ce) (w 0x22944538511033e 0x22a4450889d112a 0xfc23e81cf113e 0x30c46048cd8807f)) (q (w 0x2c8a23ec51101a6 0x2754565478381a6 0x225c5ff80f50e9a 0x3cdc18888a510e2) (w 0x2fbc0cf81408f93 0x73c45288a70a22 0x35dc5f741418f92 0x50444f47c9833e)))) (q (q (q (w 0x32450f8a828283 0x287a403cbf91d52 0x267c4f288930192 0x19c440487571402) (w 0x201c0c185430a16 0x1a3444a84c509ee 0x2d7a0a0c1410c92 0x229c451c48b0a22)) (q (w 0x227c0a081cf114a 0xcc053803f1212 0x1ac47d403f807a 0x506601844a80d7) (w 0x3d2249aca271d71 0x295c455840f07ee 0x285465884c510e2 0x1e7a1fbc89f0d1a))) (q (q (w 0x34042cc858d126a 0x227c20b86691bfe 0x67c45288a70a22 0x12f41fb8935914e) (w 0x197a1fbc89f114a 0x12f449a4a1f894a 0x312a49ac8a5113e 0x22ac4df8bcf0bde)) (q (w 0x24d434684c514ae 0x29c01f83f71212 0x19ba01fc03d0066 0x18bc41789a51e1a) (w 0x79c3d588090a1e 0x29cc3da8b5f19b2 0x1cc21fbc19f01a6 0x2d7a49ac19101a6))))) (q (q (q (q (w 0xc9c01f4a818916 0x174409b8884953b 0x23fa2e8c97711be 0x2abe46888fd1566) (w 0x27be20789ef1641 0x239444581371191 0x22224f7c4bd13de 0x3d44f788e3126a)) (q (w 0x2abc24f85d1097a 0x32c41b2863b0b42 0xc6c3468525142a 0x289447f449f898a) (w 0x246a2e8c8f911fa 0xaec0f381e10312 0x252438688090586 0x25e45aa8c11179e))) (q (q (w 0x24e4419897711be 0x11c24a4c68d12b2 0x1d344018671192a 0x27be32489d50e6a) (w 0x27bc16f8b2b1291 0x174447949498d1a 0x13dc26286491292 0x27be2d0863a8ba3)) (q (w 0x27bc24f85d11211 0x29c34684c50636 0x2a7401f803d0066 0x1e6c7268666893f) (w 0x36647ac88848ba3 0x122c5f183f71186 0x20cc4ba88df12f2 0x2c8250ac9591272)))) (q (q (q (w 0x23844c187ed1926 0x2abc7808db0955f 0x28560e78a1501ea 0x23644a58f011299) (w 0x1ac50a8ab3839e 0x112250acb090636 0x14141b3866715aa 0x237c24583f7110a)) (q (w 0x24e4419897712ea 0x2f5a1fbc66912b2 0xd9c46286670bd6 0x1d34443899f0a0a) (w 0x238447d80f90a82 0x162c33544498cd2 0x23f479e83d70c5a 0x11e45ec867311a2))) (q (q (w 0x3a043ab86e118ce 0x1e841078a2701f2 0x3404365879f0f56 0x11240cf848b0a22) (w 0xfde18d85a107ee 0xfdc224cab311e5 0x73c20b8a150636 0x23ec23e887687ef)) (q (w 0x221223cc8d111f2 0x221a23ec8df0a82 0x11f407a8f01126a 0x29542b1466b88f2) (w 0x2364470819f11a6 0x353c4c146cb839e 0x25344ba8981144a 0x17ec6d648d3882e))))))) (q (q (q (q (q (q (w 0x30445f7866f12f2 0x234c4f5874d144e 0x2e7a469c649082e 0x1c943a68b331cd2) (w 0x6240cd80cd01aa 0x1c3441e8aaf1e66 0x25d44c088fb01ea 0x1c347724a158c92)) (q (w 0x4d450a819f13d6 0x105c22486cb0cd6 0x24244698649039e 0xcc053849f07ee) (w 0xfde54e803f007a 0x169c019868d1985 0x238224fc03f07ee 0x180c4b3470d9b62))) (q (q (w 0x25e46bf819f0916 0x234e1e5894b12ea 0x25344c1840f1951 0x2ba4680895092cf) (w 0x1e9c4b3819f0a22 0x267c3a68755144e 0x1826304874c92a3 0x67c07c879f0ac5)) (q (w 0x237c47088d10e1a 0x3e622481cf082e 0x158e2018ef50895 0x27622b8c57103f6) (w 0x234c6bf8dbb0422 0x105c1e588f90ae2 0x2f2477a847a8ae3 0x3d4462893503f6)))) (q (q (q (w 0x73c03589511e02 0x1ff4462406b8ae2 0x31b477a8f0103b6 0x1ac7598af317ae) (w 0x73c2d384170cd2 0xc6c2d380f90ae2 0x27ac5048c1080d7 0x36ea07cc97512f2)) (q (w 0x3e40cf8b4d0422 0x260a23dc97511f2 0x267c60888c519ee 0x275439a874d1006) (w 0x228c16c88fb1656 0x1b2c18d844908f6 0x242403581cf082e 0x29c1fb849f00d6))) (q (q (w 0x2a7401f803d0066 0x23ec2a08886807b 0x1ae01e88ac807f 0x3242e9823b05f1) (w 0x105c1eb89d30e9a 0x3d41c98953097a 0x25ec053830f1202 0x31bc4f843f7807a)) (q (w 0x64423dc88d0893 0x372c46582bf07ee 0x29c1b084f70cce 0xfde019806b007a) (w 0xafc522830f1201 0xddc1bc88cb111a 0x25ec019806b014e 0x7dc4f9449f807a))))) (q (q (q (q (w 0x1d3458989a1111a 0x240416f8b2b13aa 0x25ec053849f061e 0x24241c6806b007a) (w 0x3c2c675449f87ee 0x3d4294c5291656 0x29c18789010726 0x127c4c285718a22)) (q (w 0x254c053897b097a 0x223224fc06b007a 0xd941b388cb026e 0x174e01980a7007a) (w 0x2b546f38c05083d 0x13dc33384170cd2 0x1ac24f88e70ba6 0x107e01e898d0066))) (q (q (w 0x379a365cdbd0b9d 0x2cac4ea874d133e 0x107c480839305ae 0xcc27b85d30cce) (w 0x127c47380a712f6 0x267a20fc03d131a 0x174e1c681e51cf6 0x145c3bc83f30acd)) (q (w 0x19bc3388c070c36 0x1c943958a27139a 0x145e324838d1396 0x156c2ae842308b5) (w 0x27dc2598d1d09e2 0x83c51386eb022a 0x26ec06686d1024e 0x1a7c03887250e5a)))) (q (q (q (w 0x79c0f08d371916 0x1b3c360875b0a2e 0x30941e882bb0d8e 0x19241c684bd1e7a) (w 0x1c62e98b5505b2 0x33406a81e11769 0x19bc4f289cb0bfe 0x289c4d983431836)) (q (w 0x1c43a6874f0e7a 0xe3432482d90ba6 0x193c292841f1212 0x25a442089410066) (w 0x239c053897b12a6 0x1c601e898d093e 0x232c44681e50849 0x25a4420836506ce))) (q (q (w 0x2f4c4c94127897a 0x24041a78177044e 0x1ac08183850726 0x1c44c2819f024e) (w 0x25ec4c6849f11ce 0x29c019803d12a6 0x107e5408984824f 0x107a211c1e51d7d)) (q (w 0x29c4a984bd024e 0x25ec03889850a22 0x26140cf8e99007a 0xf44bd80a700e2) (w 0x49e686866680e3 0x1a4364441f89ee 0x1d546108047091e 0x382c1ec86b303ba)))))) (q (q (q (q (q (w 0x34c0c884bd057e 0x25044568dbf1326 0x105c4bd895312d2 0x22341b288cb00e2) (w 0x239c053803306ce 0xf41c9890107ee 0x13a45168900884b 0x254c45683d30e9a)) (q (w 0x232c038841712f6 0x239c05380d30322 0xd9c4468425007a 0xf41fb803306ca) (w 0xf40198071083e 0x14444e3872487ef 0x65c36687a4883f 0x11c15e848d00d2))) (q (q (w 0x7746104197833e 0x67c20f82f303c6 0x14440cb840f01a6 0x18246184197897a) (w 0x36fc4c9840f032e 0x223477d8901115a 0xd941b388e71196 0x21044a0803306c2)) (q (w 0x25ec25e841712d2 0x2614053807112a6 0x22b20cbc03d07ee 0x4fc06988e70ae2) (w 0x1bfc1c2834f023e 0x67c28885330f56 0x1eac3ab8c31014e 0x39fc26f847f0a66)))) (q (q (q (w 0x26140cf8511032e 0xcc32783cb07ee 0x29c4bd84bd0cd2 0x24020cbc03d12a6) (w 0x1d344c984e91b7e 0x29c4cf82bf179e 0x1c420b897b12a6 0x65c484803d071a)) (q (w 0x11c645406b80d6 0x464089829b0392 0x1b9c1a1866f0b16 0x1d343a8873d144e) (w 0xe3425e8a731626 0x34c0c882d90c92 0x1ac465837b111a 0x254c4b48941014e))) (q (q (w 0x65c484803312f6 0xfde01e849f11ce 0x305220fc38d0f91 0xfdc03588cb09ee) (w 0x65c484841f130a 0xcc053897b00e2 0xd744394033807a 0x3624457403d86be)) (q (w 0xf64035c74f13be 0x2f2c4c54071857e 0x19a431e8a951bca 0x1c61938070832f) (w 0x341c449831b1169 0x1c40fe88c70baa 0x1c61ae80a70322 0xafc24c831110ed))))) (q (q (q (q (w 0xf4444888f0bc6 0xf4201ec35f00e2 0xe3419382bf00d6 0x22a2035c03d1212) (w 0x2ffc3a789df0dda 0x224a038c649014e 0x1c6038887106ea 0x277c60886ed1315)) (q (w 0x19243a6874f144e 0x2844193807083fb 0xf6035803d1212 0xbd4035c5a514d5) (w 0x242201ec033007a 0x30b473481651e4a 0xc6c13f88d10726 0x275439e8757112a))) (q (q (w 0x29c37687ef0ff6 0x238c31e881b11b6 0x9f42b6407191d2 0x22520b2c3ff15ea) (w 0x7bc3be427d807a 0x2bd4244820107ef 0x242439d8bb2884b 0x239470b8d2d1012)) (q (w 0xc6c4688393084a 0xcc053866904fa 0xf403888e90c7a 0x9f66258bce807b) (w 0x35ec4458a4512f1 0x24241e5827d11fe 0xc4479b836106ee 0x1a3466a80a7064e)))) (q (q (q (w 0x3b0222dc033007a 0x323c48487cf19ae 0x237c46883931292 0x29c30188950636) (w 0x9b447184f7099e 0x1a3466a845b11ca 0x245201ec033007a 0xf6467a83970586)) (q (w 0x28043ab819112de 0x116e31e86ed0ff6 0x224c244c70115fd 0x22a422d887106c6) (w 0x12364508813113a 0x2b4433781e11881 0x289c7188711091f 0x1fbc15d86c70e7a))) (q (q (w 0x1bb461283d11e7a 0x204c454881102d6 0xe3416c82691142 0x18f4246890906fe) (w 0x22bc05382e90796 0x29aa24cc03d091b 0x311469d849f83b6 0x13a62d282bf07b2)) (q (w 0x6c6fb86ef1231 0xb744258bf10d8e 0xf6417982ed0586 0xd8c438819101a6) (w 0xe5c1ca84e91126 0x204c37f8a010eae 0x1fbc5138c1f113a 0x126442987fb0c7a))))))))) (q (q (q (q (q (q (q (q (w 0xcf4019803d014e 0x224c0b288aa89e3 0x59631e8aff1796 0x5941c684f11211) (w 0x169442987ef144e 0x59645780330932 0x1c0443b83631169 0x23d440f88f108b6)) (q (w 0x126633483931bca 0x22d445d8c3d1185 0x23c440f861c89e3 0x160c2a08a7311fa) (w 0x1bb228bc4f106c6 0x307c4b0880113be 0x2bfc28b455d8c7a 0x38c228bc55d0932))) (q (q (w 0x1fbc39e8a27091e 0xb6431e85d50dda 0x25dc49e8c3c891f 0x313c044457191fa) (w 0x123c3f7871513aa 0x3cf415d85710dda 0x5ac612826907a2 0x24241bf8ed505b2)) (q (w 0x14941e5855d0a2e 0xc6c053803d05d2 0x24222c1c63d02ca 0x29c67985411a2e) (w 0x240c1c9894312da 0x23340f081e70636 0xf40b28bbf03ca 0x29aa2c1c583131e)))) (q (q (q (w 0x13c6278860983f6 0xe5440f88f109d2 0x16ac29280a70726 0x28043ab81650636) (w 0x1fbc5138c1f0ff6 0x18f4019858310a6 0x2bfc27844e9807a 0x16ac053852509d2)) (q (w 0x289c60f81650636 0xcc2c188530fde 0x32274c03d0c7a 0x13c62d58af3011e) (w 0x29c2788cf30705 0x211c18d89030726 0xf417481650b06 0x13a627483cb0066))) (q (q (w 0x13a42d5860906fd 0xcc1e581650b06 0x23220b2c03d05d2 0xdfe13e898b0ba6) (w 0xdfc1bd82b1100d 0x29c01e8f2d1212 0x133c0b2868d1636 0x16ac31d403d8066)) (q (w 0x133c0b2868d007a 0xcc0b2826d0066 0x238c13f88e4807b 0x9fc47f416591d2) (w 0x19a41c98de51206 0x65c68588c684db 0x1d3c51389df115e 0xc4413683d30e9a))))) (q (q (q (q (w 0x5965f4816506ba 0x5960b2835f1129 0x2fa41e981fd115d 0x35ec6694197871a) (w 0x22bc13e81fd1306 0x24240cb889506ea 0xcc0538cd502ca 0x19a401e83cb0d2e)) (q (w 0xc6c3ce4165891a 0x65e0538165007a 0x157428b84990b65 0x25f400c890283fb) (w 0x21144c3898f132a 0x3e200cc96d1286 0x7f44848ed515ba 0xc6c00c863d0aba))) (q (q (w 0x29c0b2819719aa 0xf41e586970066 0x169465e40198cd2 0xf2c34b801901f3) (w 0x660198669007a 0x2caa04fc09f14f9 0x1d3c4ea89df1592 0x30f447d41658e9a)) (q (w 0x65e4ba893b12ba 0x1bfc1ec809f1229 0x37ec3fd874f1402 0x27e06984eb16a6) (w 0x21c20fec03d114d 0xd941b38893026e 0x2294454841f1212 0x6405381fd03b2)))) (q (q (q (w 0x2294250889684fb 0x29c13e81fd0563 0x18ec32d8edc83fb 0x13240fe85a504fb) (w 0xc6c0fec0190066 0x123619381fc86ff 0x34c462837b110d 0x126659989c903ca)) (q (w 0x9f626485ab04f9 0x3d424c88350fd9 0x25d447d89810726 0x34941bd8f388933) (w 0x25dc47c839308fa 0x4b6096813c89d3 0x403786ef1346 0x27d436386b50f4e))) (q (q (w 0x382c17980a30e5a 0xe5c1ca80d31a7a 0x22d4335887703ca 0x23f447a836506ce) (w 0x14442508909151e 0x67c274841f0976 0x1234256827d0932 0x107405381fd06fe)) (q (w 0x600c803d0066 0x22aa00cc60319ad 0xf645788a904fe 0x2dc52980e700bd) (w 0xffc21e84370076 0x132420d803d0b4a 0x29c08180330002 0x22bc33a88a88077)))))) (q (q (q (q (q (w 0x15e4053831105d2 0x104503403d8076 0x167c01e8af518e2 0xee01983110076) (w 0x335201ec3851cf9 0xec03040418d2e 0x14f400f4061814e 0x10f421b80b700be)) (q (w 0x1842d283ff181e 0x133c05381030836 0x251c449401f8066 0x204c45080a70e02) (w 0x3c9a030c815113a 0x3114051cd3b03c2 0xf4c79e85190c0e 0x28040308b670cde))) (q (q (w 0x1fec4388a270eae 0x22a456d845b0fde 0x204c44e88a51022 0x133c01d80711142) (w 0x18631e8033014e 0x75413b822b04cd 0x37a41a7834d02ee 0xe141c6890903fb)) (q (w 0xcc57a80a70206 0x129c015877c8457 0x17ec26f8c570b1a 0x289c4ef866f0cb2) (w 0x2bd431e874d0e9e 0x167c1ff856d0b8e 0x280427c8d2a84cf 0x64442987fb10e2)))) (q (q (q (w 0x8ac13383d3112a 0x167c03083ff0ada 0x133c01d8001003e 0xccc4578033014e) (w 0x29c01d81030796 0x75c56380fe803f 0x242473b838510e2 0x107c25d85111c42)) (q (w 0x40c45388a5033e 0x10400f80a70002 0x7c01986690796 0x29c08183cb0666) (w 0x84535401f8076 0x10f421b80b700be 0x7c457402187fe 0x22d402c87e2803f))) (q (q (w 0x7c0008cb08077 0x13242d280208083 0x17e15888a68043 0x1866698a7b04dd) (w 0x104053831100bd 0xd3c0bb81d68457 0x40c1c2838d1212 0x1e6c6774267814e)) (q (w 0x1ed443885050cce 0x301457488931012 0x229444a88a91156 0x2284409889d114e) (w 0x40c20d802104ce 0x7c053822b0002 0x15b2133c0410066 0x7f61ff8af503fa))))) (q (q (q (q (w 0x1e9c48a8d870231 0x1d544d986e70eee 0x334c3a787510ea6 0x34c1ca8397033e) (w 0x9f63c484ae84ef 0xb0c5f884751e86 0x179443880d304ee 0xe341cb83951212)) (q (w 0x420e8103070a 0x15e444e88131142 0x67c00f803304ce 0x229428880a70976) (w 0x8ac44a8041114e 0x33644048ace8563 0x2f21bfc0d30f6a 0x14142f28667060e))) (q (q (w 0x29c20f8908817b 0xac40fe88a8891b 0x40538103070a 0x123401982670b3e) (w 0x7f602088a7114a 0x40c1bf80bd10e1 0x227440988a10002 0x7c0198267112a)) (q (w 0x22942468511014e 0x7f41158041114e 0x15b42f68f2e817b 0x167c05e88a907fe) (w 0x7e00f803304ce 0x29c00f804100bd 0x14a2020c31b003f 0xc9c00f405f8a22)))) (q (q (q (w 0x240c13f88fc817b 0x200c6798bda83fb 0x325c5f18735119a 0x9fc4be88e901ea) (w 0x238a115c0bd014e 0x99e4b0898f0ae2 0x2f4133822b03f9 0x7f605380410a4a)) (q (w 0x24fc47f8c3d11c9 0x8ae4b2899512f2 0x2f4115826d03f9 0x7f605380410a4a) (w 0xffc2d582390ae5 0x106c00f81fd1d96 0x21da0fec0330992 0x3b5445a822b9cfa))) (q (q (w 0x16cc3808d65070a 0x207c47888fd0976 0x208447c88d111ea 0x2382136c8fb1206) (w 0x346a0cbc987032e 0x9fe41f85b308ee 0xac607a84bb1dbd 0xe4c13f897d11d2)) (q (w 0x1fe42418c2884ff 0x14441ff8853086e 0x240c47c826d0976 0x2f40cb819f04fe) (w 0x29c00f85ab03fa 0xcc264841b0082 0x11de2e888c483fb 0x29c01f8be30a0a))))))) (q (q (q (q (q (q (w 0x32c447d83931302 0x2c94331448d8002 0x260c24688e08933 0x40fe8cb10082) (w 0x1914613448d817a 0x1cb451387a718f6 0xe5c28889150e4a 0x3b5411584a1872a)) (q (w 0x67c01984c9070a 0x23c440f88f51042 0x23e425d851117c2 0x301445a8603014e) (w 0x10405e88d111fe 0x844492803a8457 0x1db415a890915a6 0x141440283d708e2))) (q (q (w 0x11e4574837f0c16 0x30145f088b50456 0x132400f85ab0c06 0x40fe8cb10c9e) (w 0x2f4468819f0066 0x23fc478881f11ea 0x144405384bb11fa 0xee246804111f2)) (q (w 0x12ec2888a1315d1 0x8ae46f88e501ea 0x2f8c1bfcf591185 0x44bc897708fa) (w 0xe4c05380bd03fa 0x29c11582b10076 0xec1c9848d017a 0x16c6c28edc8077)))) (q (q (q (w 0xec1ff8ecb086e 0x106c26481fd1962 0xcc00f85ab0002 0x29c38084848077) (w 0x23c440f88f51042 0xaec05186a6817b 0xf4c1e88f3d0312 0x29c22d8877017a)) (q (w 0x1d5c478881f11ea 0x36ac56d87fb1402 0x1324193804111a2 0x28e00f803b0066) (w 0x34ac11c853d085d 0x28c47e83ff15ea 0x36ac56d87fb1402 0xc9c02088d119aa))) (q (q (w 0x7c01d80330992 0x9b47768af48147 0x10405389030146 0xcc00f84c9064e) (w 0x1c40cb40a38076 0x7c19380a304fe 0x2722038c0a70082 0x28047188ed91c4a)) (q (w 0x6244ea8d150eae 0x157468387ef0ff6 0xe4c31e85d50dda 0x309468940bd85ae) (w 0x1d346798f3d1212 0x1ccc4ea88cd1366 0x2cac0f081e703ca 0xb5c05e897d177e))))) (q (q (q (q (w 0x65c1c9826700e2 0x10419380a304fe 0x19a421280a7003e 0x1c600f803b0066) (w 0x1cb42ff87a7184d 0x9dc16189150942 0xe5c28884bb033e 0x380c3f140a3872a)) (q (w 0x28c43b8883011e 0x23e432780a71daa 0x7c264832711a2 0x23ec478881f11ea) (w 0xcc03880011962 0x17ac5f340a38082 0x141445a86670f36 0x144405184790846))) (q (q (w 0x234447d88fd033e 0xc9c02080a711f2 0x1c40008cb1003e 0x33406a8b9e8147) (w 0x20f45998e690312 0x3cf439989b307a6 0x65e3f689d50e9a 0x27543a6899f08ed)) (q (w 0x3d401f87ed0a0a 0x17a01fc97511c2 0xdfa02fc0f50976 0x11f446f8d2503ca) (w 0xe4c01f805f12ee 0xc9c02080a70146 0x1c40008cb1003e 0x2bd41188d628003)))) (q (q (q (w 0xcc00f803b0002 0xe5c0cf809e8003 0x3af4484401f872a 0xee0008385071a) (w 0xfe000830f1159 0x266401f8d291201 0x64418440418002 0x22b40fb8d57111a)) (q (w 0x104465803f1202 0x1060008999014e 0x21044b4845b1119 0x38d400080a71282) (w 0x130c1c2838d1212 0x239c24488cb0066 0x25a44c689990082 0x405389411082))) (q (q (w 0x36f44b585ce80e3 0x210c71a80590772 0x1c44247409f89f2 0x210424482bb1762) (w 0x5ac1e883d31282 0x2424053800112d2 0x1c44b7888d013e 0x122446580330986)) (q (w 0x26344cc804111ce 0x29c4a0884112d2 0x2f448040718002 0x263402088e700e2) (w 0x1060008999014e 0x1c60008d891331 0x1040198d831159 0xaf4414409f8002)))))) (q (q (q (q (q (w 0x64406983d905e6 0x44b488411282 0x2a146de40a3814e 0x28c4468b3d017b) (w 0x1d5c50088ad0b52 0x1041ff80710ff6 0x397a038c0010066 0x28e46588ad03f6)) (q (w 0x402083ff00e2 0x2bfc4cc40718066 0xffc05180710002 0x10601980010082) (w 0x4020809f11cd 0x25ec25d8d648083 0x27e0fb833880e3 0xe4c051c05f12f5))) (q (q (w 0x1044c2803f1202 0x34620b5c001014e 0xbc3fd882f03b6 0x2640288d3917e2) (w 0x56c007812f0386 0xff40418a7902b2 0x1641b1803b1b7a 0xe54446890909be)) (q (w 0x359420f8a37072e 0x12dc4bd85111c42 0x18f401981030796 0x232c0208985033e) (w 0x26640b588e70912 0x29c4a0884112d2 0x38d4446403b8002 0xe141c6801f1212)))) (q (q (q (w 0x12244658041130a 0x25a44cc816b11ce 0x405389411082 0x26644c689370076) (w 0x29c0008041130a 0x2bcc4fd8a3e803f 0x22b401dc8430b52 0x146000801f0066)) (q (w 0x1044cc80711309 0x129a038c001014e 0x144451b84df017a 0x22b42d4897b0976) (w 0x67c31e8071111a 0x26640538041130a 0x4019801f07fe 0x2974456401f80a2))) (q (q (w 0x14607a897a8083 0x2424038cdcb1215 0x34c09b8bf91196 0x6444c6803f11ce) (w 0x400f84f7014e 0x198c6e688f6817b 0x242420f897a82d7 0x1a6409b8ec88387)) (q (w 0x405386690796 0x34c5fc8909003e 0x64405e803f11ce 0xfe000898d014e) (w 0x644c982c918ad 0x74c3d985bf0fa6 0x29e42b385f71196 0xfc41fe840103e2))))) (q (q (q (q (w 0x199c59e81db0b8e 0x26341bc80e513e6 0x193c01f847f111a 0x2f60198001003e) (w 0xdec48485d31195 0x74e00f800106ce 0xbac1f886310ac9 0x3244d986e1167a)) (q (w 0x7c61ec87270e9e 0x148c73984970871 0x2b1c0f8818301fe 0x30142e989931212) (w 0x40c33482bf03ca 0x171c05384c31086 0x2f447381d30cce 0xfc23f898d111a))) (q (q (w 0x7c01980010c9e 0x232c3cd8d8c83e3 0x239c0e9866703e2 0x11fc446898d017a) (w 0x7c3278001007e 0xf2c74481c2817b 0x261400f80a70cd2 0x401f888d017a)) (q (w 0x14dc20d843a807f 0x1b9c3d38af50232 0x382c3a8875503b6 0x67c1ff82bf189a) (w 0x297c45640bd81a6 0xcc00f803f1a1a 0x2754684403f8002 0x29c5ff81c38e9a)))) (q (q (q (w 0xb7c1bc888d0726 0x240400f83611212 0x32620f8c001007e 0x74c44680d300a2) (w 0x239c01f8901014e 0x163a0e9c00103e2 0xc142fd88ad0422 0x264c4bd80f5191e)) (q (w 0x1d4c4ea87770032 0x29c15f8af10e9a 0x401f89010726 0x74c00086671bce) (w 0x7943fe4019803e 0x28e051898483a7 0xc0410b82151661 0x13dc05141f185fe))) (q (q (w 0x24041c9801f0032 0x6600080a7007e 0xffc00f8d0d0081 0xcc0008019131a) (w 0x7e77586a28033 0xce16c8cc513c9 0xfe172824915a1 0x3152020cb6f0cf1)) (q (w 0x2632051ca471a46 0x38ac46540a798fa 0x8ae07a83e083fb 0x28e320863f0145) (w 0x348a11cc1630ad1 0x37ec3a742498fea 0x89e113833a84cf 0x2645c382af012d)))))))) (q (q (q (q (w 0xe1448483a91ca2 0x1664203426d85f6 0x9fe23082d084ef 0xabe0c4819b19c5) (w 0xac6418817b0a41 0xb262e182ab0c2d 0x1984172c5bf0895 0xdfe33c83099c0a)) (q (w 0xbe21c6cb7f0a39 0x1a041bf409f813e 0x244c1c388fa8727 0xe5e03489f4872b) (w 0xe3668080470719 0xcee18582370675 0x197a1dcc7a10a65 0x101e27d83d78be6))) (q (q (w 0xc1220dc2bf1195 0x278c329441f852e 0x277c6aa8b2a8847 0xf443a6874f13aa) (w 0x10a2212c2bf0bba 0x1d341e744299776 0x35642d58332885f 0x190c0194439899e)) (q (w 0x189c2fd8ce08067 0xb5c16c88ec8877 0xd9c1de837e88b7 0xf1430a867886ff) (w 0x99c1e94471812e 0xc0431786ec84cf 0x1d343a789d513be 0x13c0fc802e88ef)))) (q (q (w 0x119c1688145009f 0x25c1678c2b08c2 0x97c5f6812f00fe 0xd341a78a7704b2) (w 0x1cc2168c059103a 0x2c40aa447981ea 0xb3c5d0447d82b2 0x12261ea8574890b)) (w 0x168c2d11129 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711147585),(1,5923146977392742264197138486566916),(2,14942159955973048942596),(12,1040449),(15,983017480915911197966488092676),(16,9187509983536232071320),(20,125357748953229),(24,10872717319),(25,563003833450930196),(28,74960411425634564892369045),(29,1117018616233533609),(30,7969835708091137572927),(31,11585127269531094720547),(32,9445881488109418668194),(36,1188963496839159812),(37,1188989885118226436),(39,59243748495756043683463301),(40,136343133036567),(43,139653010686105),(44,102815948365981),(47,4685909891718998056985),(48,267424367335060721241883443225),(49,900812294115631236),(50,1144024264971395153),(53,136904567234724),(56,1139547059932061869),(57,1582216129874555527191914881269764),(68,14942214005766452543494),(71,9187320814757347565692),(72,103366643687583),(73,37729114516796535343893572841882635688243166953478),(74,869292046204256390),(75,95668115996806),(79,614076294861685644914737741972),(81,4237577169922159561787197415239810013039108102),(82,202317387407369),(83,9150611950002642935844),(86,126940162754778232313184264),(90,138555109965933),(92,105015240040582),(94,315820089731014756425484306824383707717657),(95,11437373172956055117849),(98,564561111473924030507882152068),(99,15975105562108967944211),(108,123615100264523036400721926),(111,990910678767444101),(112,1612349146919657542),(124,140754200338633),(126,614084757342382404476081512601),(127,10604445847),(128,12215107735),(131,19647332203721133792616457),(132,16711630906),(147,1139547060536311996),(150,47193313712719480935624310020183834636),(152,103366643761308),(155,3726535066005186781209),(156,136897721016344),(160,1139536614571737276),(176,115463853326514027334213663),(178,97020909124471417293168665),(179,3501383072076922303766703468608220092350824471),(181,1153060609472299181),(182,12617996333166656741407),(187,10403119255),(188,12617991831216364118086),(192,8228112653018759348398),(202,1031445275443667077),(203,4624944015786798733757227559231510),(209,1947304454500553425822304321011718),(210,1947304459941199242945950717706246),(225,11843926622117671878681),(231,123158724812825),(233,3726535070953660391469),(235,69520245237368733740368022),(236,136901479956532),(246,12148056108),(248,51509674117993261889263145027350167556),(250,15369412773),(254,136355348521004),(260,1135044006637436980),(261,1026919682631073957),(263,3383639),(268,1324087980348203042),(269,1324114368627269666),(270,788223404620939427),(275,614088082036036870035867893910),(276,1044962120432017571),(277,93392766584030482925821972),(278,100067035119783),(279,9372085528807869751422),(281,8707800064226497896588),(282,65288230010875998232559764),(284,10330573032681254363156),(292,69787005302761323715306171338552754182),(306,196266785415204),(307,37782326356634788463640596),(309,63144820948320800601846590331817443373),(310,2854842503835474515066727964507918298836615174),(315,9187519006129119404165),(317,125907840114851),(318,1945606721976852550),(319,586845542563540610300838510725),(323,1040434329870999715),(337,128452426897000134244384806),(339,1040457421158719657),(342,123315045777652445849600045),(343,20936923122512757657351925803304296454),(344,9408848406516499669162),(354,193137990749621265948722987014),(356,16040902827),(360,57430913249738698565853236),(361,15705350341),(362,58035339221018021035573392),(370,16040960204),(375,11363649242107861958661),(388,140754468855996),(413,614088686498946677350455246998),(436,614073272288841651765791359124),(447,9445881522745041674397),(454,263409181493427286794900943521545550315585003793227782),(457,1148557009912053948),(458,8264979114614571147327),(459,1582206226354794655486273055170564),(461,119686534117683002794442758),(464,1396183508611162134),(468,2555776747748960717202868393869318),(470,1058452027922145455),(471,869299743993495686),(476,15348127970173423124512),(477,1387208752062963748),(482,1148522920622030982),(483,129757741424773),(484,1396146123604959251),(490,15906676909),(491,1153060607593390253),(496,11400484171913575448596),(507,1031433727417557124),(508,1459208065542299652),(509,1459221259950268425),(515,1153060607928934573),(520,179226167279687),(521,179227241021511),(522,172884213652326751530160130504031968894982),(523,1638599),(524,128106528039079),(525,136350985101361),(527,11437260579116543205398),(529,4612235516959917588512),(530,37782141889194051502448665),(532,217899512393285328052546617352),(534,1139547610493493464),(535,1855518784765689888),(536,1071983719471456422),(540,631424683969755113124410065048),(541,61149680734346729592941901507184689184),(543,1153060609472299036),(545,14942340130748496445506),(546,284378992093234247449779208708134702832377378155773958),(548,1116995524073169053),(549,1917132),(557,102266795630643),(559,1153060606855192764),(562,140754468577477),(564,8707705475438841536675),(567,1391681011582804004),(568,77380661335245988893425798),(569,237708969987889299084955287558),(570,3763460089245669244944),(571,11843372700804451852310),(572,217903743338447538825491324948),(573,1116995524073168924),(574,8117414155484147122321),(575,136354273919004),(576,1121522216062230676),(578,56523665406138273815044241),(580,125907236135076),(585,1062973220876525708),(588,140754468815036),(589,114912656949392),(590,123159329734800),(591,127558718398501),(594,1062977070777999577),(597,1010196855010560369844457848877),(643,1139536613564973213),(653,973114565064578500976355360772),(654,12913288357382577635358),(656,15034212510),(657,17047478430),(661,9150616505835381342361),(662,1044961018974060678),(664,12987079838376689066057),(672,2398355982999265452057),(674,1603350193733673028),(675,20771398447066532342024390612902699014),(683,2150187987981889525463080228667396),(689,9335174023511551582372),(701,136351589875861),(702,99517413433388),(708,1117019157264146503),(709,84628054328772927114387461),(711,130857387237542),(714,9187550532425552830630),(731,1860053723763269682),(734,126941712560545388294848554),(743,74961518225767689847283860),(747,136904499732580),(752,1116992225001373724),(762,76170960599260626574221445),(772,1044961021121634473),(774,13503584176538450182190),(779,131407344877742),(780,139654017663150),(793,188574432247858),(794,4612172460517820334109),(803,120960775135253),(818,15495746963707577983021),(830,175928370536465),(846,247607956756579826726766428164),(847,14499438098204019703812),(848,1825580282690812405835944039596036),(849,14647012050793696116740),(850,14794766178158820032578),(851,14610172612439680614406),(852,616562148541365726410238566452),(853,1396207697397170198),(854,15200513451097743081492),(855,2398342471100536193044),(856,4612172462718655569956),(857,26598766346968594762637317),(858,3514653),(859,3547417),(860,15237402452140222726169),(862,3350793),(864,3219725),(865,3350797),(866,14351918195407746891782),(867,14462598659850004201478),(869,74961518225767689981526173),(870,128451320029296518781566984),(871,15089787958356128956422),(872,15237235799160585879571),(873,15643064168782196015123),(874,176475307679780),(875,124826092376219787239112746),(876,231455385731122),(877,237502699683890),(878,163418362088262686699541282820),(879,3252501),(880,3416421),(883,3449113),(885,3514649),(886,208915598884965),(890,3350811),(892,3416349),(894,6899906537417474179206),(895,3547421),(897,1393944955634238029669111417706056277599240196),(898,3219749),(899,3252517),(900,10883876259756947587076),(901,3252519),(904,3219755),(907,3350827),(908,3416365),(909,2531629),(910,3481901),(911,3547437),(912,3481929),(913,1603350193599430724),(916,4686035995256739479588),(919,1040457421158686884),(922,3449143),(925,3547447),(926,3383611),(927,3416379),(930,3547451),(931,2555776748051376657561661292544006),(932,3350847),(933,10872717379),(939,3547457),(940,3219781),(941,3219805),(942,3252549),(944,3252551),(945,2679079),(948,267425577478545607964517515332),(949,3449161),(952,14499618272979467206722),(953,14610298737421724516418),(954,262472305979671133941301526556),(955,3481969),(956,15053020595190753755202),(957,3514711),(958,13355991172),(959,1139547610023493780),(961,26598323548540835773751304),(963,10872717391),(967,15705145479),(972,14757827656764711682078),(979,3514721),(980,109962035494984),(982,126041880375618785197195284),(984,4685936921014551617581),(985,3449189),(986,8782533445845597685855752194072582),(989,1661888742552027174),(990,3449191),(991,11275616388),(994,139648849444990),(995,125355198283876),(1002,89070911914012),(1003,126454709911654),(1006,3434452247611263752108058764759410025710010372),(1007,229256362475570),(1008,10872717398),(1009,100066430844982),(1010,89070643478552),(1011,138549337817212),(1012,123156175028320),(1013,1396149973036736550),(1014,1396149973036736534),(1016,37782916796574630708224025),(1017,119697676230353639839383581),(1023,7010609527555322273949),(1030,1148521271623344298),(1032,125355600879725),(1036,196819964190787),(1041,12618036868861905264713),(1045,1860053723494785074),(1046,99135717674576324699168836),(1047,14647012061241271173124),(1048,1148520721598988442),(1050,2548021),(1053,564532698138107373520033136656),(1054,279253417023684628),(1072,2398315447853504561184),(1084,12986944728738331500553),(1089,995395581528948764),(1115,1607833451321933846),(1120,136904835915848),(1134,15237406969484752117785),(1147,139104865829085),(1156,1523770),(1157,1139540462862295213),(1158,869290396399935622),(1159,124825391300854247319855129),(1160,982954919004746136508650536964),(1162,51177326554227825285614408649511403526),(1163,1612345298024538159),(1165,589382020818794591037401569767299716530180),(1197,881479806860929592300569116708),(1199,118761014403205),(1201,1878057676240756781),(1205,1013405584475791494),(1209,563017030543646770),(1231,175926223028269),(1233,106389051204313617468227613),(1234,12986944725439058542621),(1235,12618009843965538787359),(1236,1612345298024587311),(1237,12618009843414642122777),(1238,99517145063558),(1239,1396170314471628838),(1240,1148522920890466438),(1241,3416373),(1242,14966800539),(1243,15089733908562725355524),(1244,208915598770235),(1245,3449141),(1246,1153060608667033781),(1247,140754468831457),(1248,2150158270771006118228631549427716),(1249,864796144299327633),(1250,77076068507949713904205980),(1252,169328482099220),(1253,169328750534692),(1254,3481957),(1255,2924853),(1256,869292046472691846),(1257,217897094246408121622296969236),(1258,3383607),(1259,1445689568937811990),(1261,3383655),(1262,2941285),(1263,3416445),(1264,103366958002694579468820505),(1266,169328750534676),(1267,3121461),(1268,37783433354950488090910740),(1269,1441205211435089945),(1270,1387164214124494893),(1271,1153058409308422313),(1272,102816485245085),(1273,103366241058973),(1274,23576710020813959689478148),(1275,227057339220018),(1276,16980484269),(1277,1031417234474451076),(1278,3121467),(1279,4058747622506614882349),(1280,3547445),(1281,238047824592916),(1282,127558718169252),(1283,1040457421494329478),(1285,10883930309550351187974),(1286,554002134572900388),(1287,3449175),(1288,138555176689788),(1291,139104060145821),(1292,1139536612423999645),(1293,1860038329056813078),(1294,15237582615368985927702),(1295,9445872506202958373081),(1296,129757741818020),(1297,125907303153798),(1299,3383679),(1300,1855518784765534233),(1301,129757741351045),(1303,136901479825432),(1304,563017031013466160),(1305,129757741351061),(1306,1139538264442904745),(1307,37783433305411993916342304),(1308,2892097),(1309,4612172457769041264672),(1310,140754468438173),(1311,127558718529700),(1312,194068164771872),(1313,226503757905968),(1314,26296534919090384597655577),(1315,2150158270771006118235229424582662),(1316,616563963479675691539154968640),(1317,581861138236033145084582281222),(1318,14093884496543291498551),(1319,1715941283929243707),(1320,14966554779),(1321,1031427680908771462),(1323,1153058409308528856),(1324,16644481177),(1325,1482905),(1327,129757741654185),(1328,105563988983872),(1329,129757943210185),(1330,11342651456),(1331,16643424280),(1332,11342651444),(1333,127558718398628),(1334,125907571646628),(1335,9335110950025614958756),(1336,125907571679401),(1337,2398355981898612973593),(1338,1153060608197222573),(1339,98966919217204),(1340,16644325508),(1343,28413003779757911432544324),(1345,1026915284315185189),(1347,140754468315293),(1348,1391667816771911716),(1349,1387138925356941332),(1350,9445854480805103714390),(1352,106389051208817216625811481),(1353,208915598639163),(1355,846776247359135892),(1356,196266382622740),(1357,1008895387510153312),(1359,1139541012685062188),(1360,1148557009912398040),(1361,12986944727088527310875),(1362,140754468479133),(1363,1153045213423935648),(1364,6369444187942954241130943197143090),(1365,1153060607593193629),(1366,1031445275444060308),(1368,7416311779893550694536),(1370,140754468429981),(1372,2535571103425099429427408387194908),(1373,1148557009912299708),(1374,139104127090732),(1375,11437229051169768382483),(1376,11585104753182225391642),(1377,139102986403949),(1378,1135032457738616877),(1379,846779546565075101),(1381,1396185707433091094),(1382,99517413531805),(1384,11585127269531094761514),(1386,1144045712897966267),(1387,1657384043010400304),(1388,169882936098924),(1389,208915733127276),(1391,1657384043010195473),(1392,1657384043010334737),(1393,17115392637104586048600636859390935044),(1394,421967250557172199599835663569579493425156),(1395,1603340847884836900),(1397,3121463),(1398,1062976521021759651),(1399,4686036004052832387092),(1401,127558718136453),(1402,127008962584740),(1403,37783433354953237272592409),(1404,208915598770275),(1405,14021128846213328445476),(1406,4686036000204541804589),(1408,4612172442925231693872),(1409,881488572200419183259267137589),(1410,562985691509088301),(1411,71334187369106840803901597),(1413,1153060604102410268),(1414,1062976521021759652),(1415,1153058409174204617),(1416,175926222888992),(1418,12986944727638820331552),(1419,1157562001888608352),(1420,71334187369105191335133341),(1421,1153058409308422345),(1422,3800484171886946000916),(1423,1612358492500041798),(1424,13208440770560342548553),(1425,26598323548540835505274888),(1426,16980459741),(1427,13208332681419566948390),(1428,1121522214451355812),(1429,11437373172956055093273),(1430,563009333223882800),(1431,563017030879019056),(1432,1582191373794443236556237485244420),(1433,169328482099236),(1434,26296534919090384597680153),(1435,4612235516962333802532),(1436,1396185707433091110),(1437,208915598712924),(1439,26296534919090384396353561),(1440,1396146124611698710),(1441,29319919527920164951162950),(1442,26598323611591230288461832),(1443,26598766324441800062976008),(1445,842272647731773588),(1446,2398355982999265525792),(1447,26296534932601183614009369),(1448,16020111928430140967780360),(1449,1711437685778554909),(1451,4686036001307274960969),(1452,517249968874847473924858459855352206852102),(1453,16624685518704097037041672),(1454,31133308239327159978106948),(1456,84628054391824420939399176),(1457,14351864145614343290884),(1458,463926290513543213),(1460,4612122917624928198726),(1461,842268249215500451),(1462,1157565308678693022),(1463,131403183644834),(1464,169334790332466),(1465,1035937872303824921),(1466,1044961020786016365),(1467,103366643761215),(1468,9445602264933595480097),(1469,28413003779752413337354272),(1470,1153061708111863998),(1472,2576128491667288936085706539925510),(1473,1058450378654703789),(1474,1058450378587480221),(1476,8117414157133615825029),(1477,1058441031329284259),(1478,855787295844180131),(1479,1603340847750209572),(1480,1134975279509479447),(1481,111230584243927054073593904),(1482,1657385143260422221),(1483,12617996333166656675865),(1484,5192928275965058066074050271355014),(1485,1148548761762881719),(1486,208915598762029),(1487,37887541377321827859103476480848560132),(1489,12215083159),(1490,50776581677408087829512196),(1491,1657384041869484077),(1492,1400667868462891030),(1493,106179065807071620372715647736749119029252),(1494,1157564209166024768),(1495,140754602672223),(1496,118477608307068424572575750),(1498,2150098839976533167854894152990724),(1499,2251510887994791519974630409420804),(1500,262472608100405034160608231430),(1502,9150427333207399956508),(1504,1157564209166270528),(1505,519972560238955430832119850388857202802694),(1506,1121527164602753190),(1507,1612345298226036774),(1509,1720444884832018494),(1512,175926222757905),(1513,572013784035156041),(1514,76472675527300427052908684),(1515,1144042963783704774),(1518,1121526065091354788),(1519,14093884482798926413883),(1521,463926290647785517),(1524,1008892082800304153),(1525,131407546204334),(1529,14020912673430744506413),(1530,1261056275853246471),(1531,1139539363417817152),(1533,128656552230976),(1534,66497782988262836897218700),(1536,1139541013222129728),(1537,1139539913710731452),(1539,195720251220004),(1541,1720444884832018526),(1542,3023157),(1545,14610312254268725903426),(1547,1022608598670229541839668994103),(1548,15705145512),(1550,227057338966066),(1553,84628312650750550461325332),(1554,1441187618846138393),(1557,71333560125763489614766213),(1559,18444864046566870888793636277804122116),(1560,1441205211435089949),(1561,14610298719827390717986),(1562,2150158270771006118239079124484100),(1563,65139919988403118505392991128179048454),(1564,140754603065407),(1565,9335119966570986971188),(1567,1396148323769114649),(1569,1441187619047464985),(1570,119686534126683053747281926),(1571,1860035030454681622),(1572,84628054328761381772492817),(1574,1441205211434950681),(1575,170436516528135),(1576,125906229436460),(1577,1860053719669055523),(1580,37726371496548079471665006867458304745435018952710),(1582,1603340848153272388),(1583,96725650673923516201844767),(1584,4685909891718796730393),(1585,85837127659277656353087508),(1586,1148554809546907849),(1588,2810167),(1589,1540353674013499462),(1591,136351589933221),(1592,8560329690579020873893),(1593,8560329690579020873890),(1594,169882935853115),(1595,4612235516959112183844),(1596,563017031013466192),(1597,14093884496544365551703),(1598,563017030543646756),(1599,572025879535648816),(1600,1416267478073626111996204767846474518857121798),(1601,123616244075262640916799494),(1602,108312969625734),(1603,1400671167065022486),(1604,14499438109751106387972),(1605,1764762774112797123438590556241924),(1606,1058448727910678691),(1608,1387137825643929625),(1609,2941239),(1613,128654404575399),(1614,1157562001888378944),(1615,176478864670768),(1616,1441205211435089951),(1617,1441205211435032607),(1618,209465153175602),(1619,1135009372893569078),(1621,125905692565638),(1622,106179065928810647463260142686384058056708),(1624,139104932864188),(1625,1148557009912447166),(1626,272377942098623961824756162585),(1627,84628386433217747979804692),(1628,31133049917325893372657684),(1629,1044961021121700003),(1631,28413003779731519931858964),(1632,423332035604668458008967032172087485792262),(1633,140754200363233),(1635,15237474524030059487254),(1636,15237474523479363756054),(1637,11400551756147777265689),(1638,3434420939639401343435736071774076892465905668),(1639,2810165),(1640,4058770141607283523654),(1641,1441205211434975257),(1642,140754200355017),(1643,1657385142790397997),(1645,1153058409174081689),(1646,140754200109225),(1648,5192928279889528504252182466789408),(1650,4058747620859159560240),(1651,208915598630941),(1653,12618009847264073670681),(1654,1720444884026638427),(1655,1139541011544252584),(1656,2576170576490284032236265043787782),(1660,33249444896445932046254112),(1661,11843246596168339816480),(1662,208915598762085),(1663,2287643992258494275606),(1664,12986944728738331959328),(1665,572025879401390128),(1666,1603389776487817314),(1668,11438098252496061743129),(1669,208915733127269),(1670,139104865853669),(1671,1153060608600219836),(1672,99135717634043377827258376),(1679,171516769864796046878317748015293614186502),(1680,25502392427),(1681,63140865323836744350787136037151031302),(1683,4685936915517530628169),(1687,128452168759698135313883144),(1688,1153061707373330590),(1689,13135468948546837192740),(1690,1661887642906042404),(1691,419240837358325359305714266051415610802180),(1693,119997251088368065554096134),(1695,26599061548916969174122513),(1696,12618036865563303157782),(1697,2150175607069896720337866078683142),(1698,1711436585126076507),(1699,435579043897361967706576557386363226685446),(1700,20771378174561053910273186345859284998),(1701,980563363679120083354257047618),(1702,208915598680141),(1704,208915598680155),(1705,1139529466135158937),(1708,1148554809748234456),(1709,860287595661549730),(1710,1144051210187161672),(1711,3800421132487614578713),(1712,29319698144463385218441247),(1715,990902432094724249),(1716,2535571098588731946571302363709446),(1717,3434420939639644749683349699693513211908243460),(1719,15975276702193544249352),(1720,900816142943199364),(1722,3578997151557035933713),(1724,1603350193733672996),(1726,77682671253574326743433265),(1728,1031427131153162388),(1729,125907571744937),(1732,208915733127213),(1733,71335183457256374564323380),(1734,1139547061073051821),(1735,127558718095469),(1736,9408681751338913300631),(1737,4612172460518357049369),(1738,99516675170438),(1739,563017030879166514),(1741,36875853456449237563097110),(1742,9150485850311313072215),(1743,2150185509078721673959301611405318),(1744,980563363679120080605477978178),(1745,13023824702788266934294),(1747,176480005619757),(1748,1071984270166532259),(1751,1603338098971156525),(1754,15827743316089602908192),(1755,1139540462862295197),(1756,756674563299614793),(1757,1040457421292904614),(1758,136350314766485),(1759,1040457421293019305),(1760,9150616493738538901606),(1761,136354811158693),(1762,11806353092076055748637),(1763,139653681873022),(1764,4612140932570844381229),(1766,1153060608599883949),(1767,2398342472200383283220),(1768,9335174018563144925248),(1769,1058449279075852442),(1770,1067482317055287450),(1771,1121523316177608873),(1772,8032626513990533241755717719015430),(1773,16644915404),(1775,140754602934335),(1776,1711436585126076493),(1777,1711436584656314445),(1779,139104865853484),(1780,1067482317055295675),(1781,56826413392396192471875724),(1783,140754468380829),(1784,1630311),(1786,154484940767252),(1788,1139539363417735222),(1789,1878069770264682516),(1790,208915598368813),(1792,9482747950257939415094),(1795,1148557009912176828),(1797,2398315446753187569689),(1798,14020912673431214268436),(1799,2150098839976533167856543420432388),(1800,1711436585125912605),(1801,208915598516253),(1802,1040432130646376611),(1804,13577704450541929373744),(1807,9371981940517473091648),(1809,11437229051169701388310),(1811,990910678767403141),(1812,1148557009845264609),(1814,136345415131161),(1815,136352864346137),(1816,4612172462716038299684),(1817,1153060609472676028),(1820,1044961021390069924),(1821,140204712665245),(1822,140754468774093),(1823,139104127590604),(1825,1139547059931947165),(1826,76473708454876764050759701),(1827,106389051190802267890778143),(1828,139104127631589),(1829,140754468774108),(1830,139104127385773),(1831,139102986404013),(1832,1148520721598955670),(1833,99135348699158055144202310),(1836,1148547113099509926),(1838,1148548761897123998),(1840,17046904958),(1842,1139541011544211500),(1843,1153060608666984621),(1844,175926222970927),(1845,102258943975479),(1846,1117018613012013188),(1847,7969700589106730508421),(1848,1053963820920447028),(1850,6936682918229544542235),(1852,70126220726139199461548168),(1854,7969849226587675009158),(1858,846779545894019228),(1863,8486403079599613861916),(1864,103366736641765694752677910),(1865,56826413320329801267052684),(1867,1121523314097201315),(1869,563003833450930212),(1870,864790645600198720),(1872,226506778181680),(1873,107603769666379853054386229),(1874,13208332681418425802787),(1875,12617969311017995509779),(1877,7416329789343385321605),(1879,208915598639149),(1880,263407354616377900741002057703977473162736818802786310),(1882,15385147560757058314260),(1883,74961702706726923278721172),(1889,1139541010738946112),(1890,1499289),(1891,136350314733717),(1893,8449581673792694198408),(1894,8449581673792694198425),(1895,140754468429997),(1896,1391660669208150038),(1897,1144053402029096988),(1900,170428463505415),(1902,136905037226185),(1904,139654688088190),(1907,16979959965),(1911,1139531665762648237),(1912,4685936921012739637293),(1913,1338770269086955154129675729649670),(1914,9335174026812233949348),(1915,17614096554156082120542469248692330502),(1916,13577258555143807836205),(1919,84632813588743944178704389),(1922,8560081976655387877385),(1924,7140101456227307312058351917121553),(1927,1603406818917769252),(1929,12482699315),(1932,842272647731814548),(1935,195720318328899),(1936,774649375430483991),(1937,1324114368627302439),(1940,842272647395246108),(1943,1139541013222228136),(1946,136900539482136),(1952,1441187618107924497),(1954,169328347611155),(1955,11806690918673359806489),(1957,196819494387719),(1960,1482776),(1963,7708226850636103291069590645080112),(1965,729669461498568728),(1966,1139536614571606173),(1967,1139536614571597981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472778 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12361de8a510cf5 0x88e11183c30615 0x44a247c1e71221 0x272439686eb00a2) (w 0xf4a250c44911ce 0x26c13844ad93ae 0x77438986a704aa 0x7c690838f0722)) (q (w 0x239c06684ad1666 0x1c644d989df0892 0xf645a3874f0026 0xcf425082bf0bba) (w 0x26644a089691082 0x4e48080511196 0x2704228806d0d99 0x190408780cd1a6e))) (q (q (w 0xe3c1c881dd03c6 0x2ccc32989c91a42 0x112432c88e7095a 0x1d3c3a989b313be) (w 0x4c15f85dd07b2 0x232c480899900a2 0x21044b48941115a 0x1b611589c88027)) (q (w 0x237a04dc1e51c61 0x83c46c88e513c2 0x188a115c74d021f 0x128615f8cd7158a) (w 0x74c274c0bf12ed 0x12842fd8679070a 0x1d4c4ea87770456 0x8ae15f83d90e9a)))) (q (q (q (w 0x13c628585fb1969 0x145e1c28ddf0cf2 0x14662a580f5095a 0x22f446488c71186) (w 0x109446f45299166 0x13a22aec8e90a7b 0x19e41c2855d17c6 0x27543bb84a10bf6)) (q (w 0xf645b9874d0ea6 0x169c29482bf0456 0x1a1c66184390b42 0x18aa115c3cb0206) (w 0x33432089c108a2 0x348432981dd03c6 0x277c3bb8b331392 0xf643a787531366))) (q (q (w 0x23142ee82bf1476 0x238449d895d106e 0x23f2115c22b130e 0x169c3a788ff12c6) (w 0xafc66183d90b42 0x380445a88fb11a2 0x128633483270456 0x1b844ef8afb1151)) (q (w 0x27c43a781db03ea 0x177415f833307b2 0x4c25088af1126 0xf4a009c3cb0206) (w 0xe1c16f81c38386 0x2c1446244a19202 0x1d3435c88a489d3 0x225c1c382df07a6))))) (q (q (q (q (w 0x4c48484a1064e 0x15760e989768a53 0x275459588df1186 0xe1c16f83d30e9a) (w 0x23f40f28c7c8ad3 0x329c45a88d111fe 0x27bc2d385691206 0x15a634384c51986)) (q (w 0x23ec25680f512e9 0xccc2b4839511c2 0x4c48484a10a52 0x3502009c3cb0206) (w 0x2f8c4c743958ef6 0x15a64748529932a 0x330c4f785a70a51 0xadc6224529898a))) (q (q (w 0x15c63a6801f07a2 0x34da2c1c9d7133d 0xcd22d9cb3303c6 0x22b41e581030892) (w 0x277c3a6826a8ba3 0x190c39989d50e7e 0x242416f83871a12 0x24044cc88cb0ba2)) (q (w 0x17466638ea084d7 0x25e20e6c1cd04a9 0x174e46f897713fe 0x174646c84bd0ba1) (w 0x2cbc4a7862d1969 0x169c2ee85d113fe 0xb5c04d45d181ea 0x174c2e888e51316)))) (q (q (q (w 0x15242d384830bba 0x1314661843913de 0x19e428585fb09f2 0x40c1c283cd1bbe) (w 0x26e34381830796 0x33406a89b30ae1 0x2fc41e873313aa 0x157446f457181ea)) (q (w 0x330c2d384250abb 0x16ca04dc6870136 0x952212cb3303ba 0x115c13882730392) (w 0x177432c86530146 0x1d443fa80a3973a 0x109439589bb0e3a 0xe3c1e686c70e22))) (q (q (w 0x257449d819b0312 0x15c44ba45b3906e 0x257441b88e10b66 0xc9c19e809b1276) (w 0x1e241fa891a8137 0x85c2ea84b50ed2 0x231c207854b042a 0x232425e80f51abe)) (q (w 0x230c28584830b4e 0x15246ac89ef117a 0x131434384390a86 0x205c45d88bf09f2) (w 0x40c04d88c51166 0x66c0c481830796 0x794506409b864e 0x169c24188fd165e)))))) (q (q (q (q (q (w 0x330c2ee82bf0a92 0x23ec46884f9098a 0x19a404d8e01116a 0x23a204dc3270306) (w 0x240c4c38b170a52 0x19a4193809b119a 0xc9c2d385688137 0x2c142628cc313de)) (q (w 0x2bac37645298d0e 0x22cc4638569817e 0x190c19385a71186 0x1a1c29488cd1986) (w 0x13a44c34529870e 0x120c59744e98a52 0x13142ee82bf0a92 0x329c45a88fb09f2))) (q (q (w 0x242427489031c02 0x26e0c186690136 0x1ddc52b8811174d 0x12c420787851156) (w 0x10cc44f84bd14fe 0x39407a84a707e2 0xccc452850b0906 0x1a1c2a185490c76)) (q (w 0x229c44984f9098a 0x9ac04d8897115e 0xf2c08180130306 0x26e22488ac8027) (w 0xe1c16f819f0385 0x109204dc09b1212 0xe3c15e8b5913ce 0x139c51d41c38722)))) (q (q (q (w 0x352c32082ad1382 0x78c06686a3136e 0x2ccc4e48b9d03ba 0x334c3a789b313be) (w 0x26cc212426b833e 0xc041e980f10e9e 0xaf415b8cc10386 0x26c47382d704d6)) (q (w 0x250446589011332 0x4c0cf884112d2 0x4bc5b78e5c8137 0xd341a789f303aa) (w 0xe141c3890906be 0xaf60fa89f0856f 0x194c3178b2b1149 0xc9c15e88a90bc6))) (q (q (w 0xaf46fe8908857b 0x1d343a789d513be 0x149415b819f07a6 0xc9c44942b79422) (w 0x70c13542b7856e 0xaf66d38c4c8387 0x24e446f88330385 0x149c5c941c392b2)) (q (w 0x83c3bb84b10a16 0x1d343a985dd057e 0x3d41c28c4d057a 0x9aa0e1c1c30976) (w 0x2fc4ac8939057e 0x1d344ea8ed90a7a 0x70e0e1819f07a6 0xc0c15a81db1e09))))) (q (q (q (q (w 0x1cec1ec8b33022e 0xb5c3ab8a010d6e 0x2bcc04787e684d7 0x1d4462644e98b4e) (w 0x79459985299376 0xe1c48484e9131e 0x14f607a84ac89d3 0x23a42b8c19f12fa)) (q (w 0x70c45788e909d2 0x70e009809b056e 0x13a6669867d16b1 0x35406681c70d39) (w 0x26cc18189c91666 0x13a43a6874f13aa 0x3d425d826b0ff6 0x67c2ac85a71186))) (q (q (w 0x22fc45d88171126 0x26c15b88b305ae 0x9ae0e188cd0026 0x272459980d50fb9) (w 0x19f427487fb1402 0x27022d9c391071e 0x17460f0864109ce 0x1bb432c80d5019a)) (q (w 0x277c4e48b3319fa 0x174e2d9874f1366 0x205c13588c70baa 0xadc45988bf1176) (w 0x70c46680130136 0x9ac79084ac84d7 0x67c15b81c31166 0x225a0e1c09b0026)))) (q (q (q (w 0x33400f426b864e 0x17963b982b785da 0x139c270862f0c7e 0x28ec57b86b31366) (w 0x31342ee82bf0e9e 0x23c40cf88f90976 0x240c45a88f5103e 0x18bc27385e48c0f)) (q (w 0x17965ce86530cb2 0x70c135860711a1 0x2632009c0130136 0x2ccc0f2809b9a1a) (w 0x1ccc4d98683137e 0x239c4bd8387017e 0x1a0c55a8aab1212 0x4d4327847f1202))) (q (q (w 0x242459a897a8387 0x67c48082bf0892 0x49a135c1c3130a 0x49e1c3890906ce) (w 0x11fc09380510b05 0x2612093c1350c9e 0x2cca0e1c1c30a52 0x49c4c6444983ca)) (q (w 0x9ac47381c30892 0x4c45688cb1202 0x70e4e1849a824f 0x392a135c5c719f1) (w 0x103c5d445838d02 0x239407a8b2b097a 0x10e44f788d911be 0x181e3408103098a))))))) (q (q (q (q (q (q (w 0x23840cf8b3f11bd 0xe1c1e588950c0e 0x181e3408def05be 0x25dc2628be31519) (w 0x12f46a0460b92ea 0x10e44f7894f1316 0x1dec2248981098a 0x2fc39987391366)) (q (w 0xf2c081860b01ea 0x2cfc2ae461d8d02 0x15761c3861d033e 0x1c9445289d5017d) (w 0x181c2ae88a90892 0x2ad448483870b06 0x49c3408def0a0a 0x1ddc21d455d8026))) (q (q (w 0x23cc0cf87530916 0x12dc26488fb19a6 0x169c5508cc3057e 0x10ee340865f0b8e) (w 0x13146d789ef11fd 0x27343a88c4d11f6 0x7944e5872b1376 0x2ad4484843b11fa)) (q (w 0x157444b888311a2 0x1a046f7864f026a 0x14f22aec013024e 0x330c46288c3033e) (w 0x2c0a29ec6810b4e 0x181e661877f07e2 0x1d3430389eb1189 0x1ccc4ea80c90dc2)))) (q (q (q (w 0x230c07a80bf1b9e 0x171c1c3853d118e 0x141455a865f1212 0x157445a88931166) (w 0x4c09386811bde 0x190422887748027 0x1ddc3298d210c4e 0xf643a7875313be)) (q (w 0x33243e741279476 0x188c07589531326 0x40c19d85a90b3a 0xe2406a8ccc8a7b) (w 0x267c4f289cb0336 0x1d5c5008c5f07b2 0x194c3f787fb0e7a 0x1a8c61982708abb))) (q (q (w 0x35406681dd08ae 0x190417682eb0eea 0x277c3298d210c5e 0x1d3c15087191366) (w 0x177451d83d9024e 0x103c3dd86228c3b 0x254c20b8dbf1326 0x39b4535465b92f6)) (q (w 0xa7429e8af30cb6 0x6240cd83a90542 0xbec09a83cb0c3a 0x239c4a089691082) (w 0x14f619e85dd12f6 0x9c4389829b04a9 0x114422b86a30c4e 0x1dd406a80cd03ba))))) (q (q (q (q (w 0x18bc32082ed05d6 0x1ddc32986591a42 0x1d4c38c89b313be 0xef429e83d10e9e) (w 0x210409a8669067a 0xc3c473894112d2 0x157229ec9990bba 0x14f4484864305b2)) (q (w 0x25a4420841b0bba 0x266418788e71282 0x3542f2453d9196 0x19044d989df05da) (w 0x313457b874f0c5e 0xada2aec5dd057e 0x19046a542b7905e 0x157447345e58ee6))) (q (q (w 0x25a44a08999061e 0x232c29e88ad1082 0x311229ec013115a 0xf641e8826f0532) (w 0x34ec3fd87570e3e 0xa660f285e317e6 0x9bc1ec82af07a1 0x1cac4dd871d0ea2)) (q (w 0xbec334841b0532 0x178c4a089691082 0x232c18788e703ca 0x272a157c999067a) (w 0xabc484864315b2 0xc3c47381e50bc6 0x14f44c688cb1332 0x135a157c013115a)))) (q (q (q (w 0x2b5c4a9403b8076 0x1abc06484a707fe 0x322c30289928a7b 0x122c0238dbf0c4e) (w 0x25044b48953082e 0x196e536861d92f6 0x1414081803b0a79 0x1d4c3bb819f057e)) (q (w 0x261418788e7189a 0x1a943c884f28077 0x12fc6808b1509b2 0x297c4a944f3833e) (w 0x171c2e685df09e6 0x1e9c7af89090076 0x38a44c28c4d0eaa 0x193c4a08969026a))) (q (q (w 0x3bfc4a9403b8a0a 0x2a9c04c80730a92 0x25ac04b844d08c2 0x2df430a851f1bb6) (w 0xe141c586790cf6 0x210c4208135079e 0xfd403944f392d2 0x1ce2b38625089e)) (q (w 0x2e646ed83c316f9 0x1cc4a984c3154e 0x66c36787cd0c1a 0x91c27981830312) (w 0x9cc1378993049a 0x1ddc3a882bf15ce 0x26ec375871d139a 0x24244e5872d0e56)))))) (q (q (q (q (q (w 0x1a0c4df837f0b8e 0x210c42081350cd2 0x1ce0f2850512d2 0x203412282bf00c1) (w 0x14a44e5424d86ce 0x26140f2824d1212 0x239c01d898d00e6 0xec4c685d9061e)) (q (w 0x4c45688cb055e 0xafc64f8c4c8077 0x11bc14c40738916 0x4c18d803a849b) (w 0x28c43168ce48533 0x19e42a485fb0906 0xf441ec83850306 0x31ac7ab42af857e))) (q (q (w 0x1d4c10789df0eee 0xabc1e1c74d0e9e 0x22ac45284bd081e 0x319427c8a57113e) (w 0xabe15f8687098a 0xabc453855d03b1 0x1774409889d1142 0x228415f824c83b3)) (q (w 0x22a42f18813113a 0x2a0c188889503b2 0x22bc0ec8311112a 0x76601d80130532) (w 0x4c01d831b1125 0x9946d741d983b2 0x38f4797424d83ca 0x32132c6810cbe)))) (q (q (q (w 0x91430380e31c2a 0x313413788ab114e 0x27343a882bf1b5e 0xbac39589bb0e3a) (w 0x994454820b1506 0x141416c865f0b8e 0xc6c40a8893112a 0x1a041bf8def1212)) (q (w 0x4e009803b03b2 0x27544ef83a10ca5 0xee1e9874d0e9e 0x322434f8e2304e5) (w 0x114065813b0d8e 0x27545a381131a7e 0x1b9c3a787190e9a 0x38b40c883d90ea2))) (q (q (w 0xe3c1c88d8312a6 0x277c32c80510076 0x210415f83d90e9e 0x644480894112d2) (w 0x22344cc85dd1196 0x1d44588413b9196 0x34c4e481d99376 0x644480813b11ce)) (q (w 0x4ee4658013111a 0x82e33c84f10cf5 0x95214cc4bb12f5 0x1a4139827103be) (w 0x1c5c1c783910d9e 0x33f4028877908ee 0x13b4272871913be 0x2c141ec8a3b0e9e))))) (q (q (q (q (w 0x25044b48841057e 0xe5a0efc5e30322 0x95613984bd00de 0x266409d81df1319) (w 0x4c4658901111a 0x21d45f188888277 0x27bc19385a71116 0x221c26286871986)) (q (w 0x8aa0efc87310ee 0x2342115c191064e 0x169c19388fd026e 0x22d447d8e011986) (w 0x8ae0ef86690456 0x21cc2ae832710e9 0x223c43e880f1102 0xdfe3fa84e8855f))) (q (q (w 0xbb46fd89bb0e9e 0x22cc16b80d30a82 0x22fc45d8817064e 0xaf445a84eb057a) (w 0x11ac2fc439789d6 0x34c65b897c8743 0x1d44373832711d2 0xe5c4668903189a)) (q (w 0x4c09d822b055e 0x2424522897a8277 0x32e44c9422b9202 0xabe2d4859d12a6) (w 0xe5e08984bd12a5 0xe3c1c882550225 0x2d4441e86eb0e3a 0x11240f2872d0e56)))) (q (q (q (w 0x34c4bd8e29131a 0x8ac1b088e705ae 0x26fc27b85c70cc6 0x24044b4868300a2) (w 0xa8a115c2bf0322 0x1dc4109824b0c02 0xe3c3cb87950d46 0xe3402280ed0a3a)) (q (w 0xafc08c81131846 0x107a109c4bf1a02 0x1a41a689f5070a 0x3be40308273048a) (w 0x76c0ff898d0bb2 0x344484836105f2 0x2cd44d38b470192 0x25ec07a84bb196e))) (q (q (w 0xafc0c8890112d2 0x1c643a6820f13aa 0x1ddc3a886e70e9e 0x8ac4c28c4d0ea6) (w 0x2694271821280c3 0x1d4c0c884bf162a 0x1b9c65b87550f4e 0x25ea109cc4d0ea2)) (q (w 0x18447380d3196e 0x261462687510dce 0x232c480888d0456 0x286a030c13b0026) (w 0x44c6ef86e30a16 0x3d40c8822b88f2 0x2cd4484424b81a6 0x340443c89f484ab)))))))) (q (q (q (q (q (q (q (w 0xe446ef87a70a16 0x12b43598755071e 0xc9c43a8c4d168e 0x67c44280f50976) (w 0x21cc43b81df057e 0x18434080131102 0x3d411541df8276 0x182c2d38cc28457)) (q (w 0x3e44bb42a392ea 0xa8c10981371296 0x20cc4ac893901a6 0x43c21740f991be) (w 0x238c25e854b0a2e 0x253a109c8d911ca 0x8ac25e8b7317c6 0x27bc2d3821301a6))) (q (q (w 0xafc0c886811542 0x2384069822a8427 0xa8e0c884b7098a 0x84e55085ab0425) (w 0x17ec32f8ddf04d5 0x340467084df0a16 0x23643d3848b162a 0xa8c626824b0eaa)) (q (w 0x3e410984b70992 0x6443408669057e 0x2a842d588bc81f3 0x34c11584b7097a) (w 0x1a0407c88c31166 0x37e421d40f98322 0x4dc0ed88fd1dea 0x22d446882bf1c16)))) (q (q (q (w 0x1840ef832701f2 0x30e401d40618276 0x188c2fd88a501ea 0x196427588a70d0e) (w 0x1d3c3a989df0eee 0x225c15f85dd1e8e 0x21c44498191115a 0x19da07cc01300c2)) (q (w 0xe4c1e085210612 0xccc34083611962 0x22bc45282bf04aa 0x21c4449819101f2) (w 0x40c03088ad112e 0x2792030c0130796 0x159a07cca9313ce 0x12f459184af0842))) (q (q (w 0x1cac4e68725041e 0xadc3f9413b85e6 0x1d3c0f189b313be 0x106c2ee83d91c16) (w 0x1844cc830f11ce 0x22b44a089691082 0x4c44681911196 0x914246883083bf)) (q (w 0xbcc395871d04de 0x34344c682bf03ca 0x26fc33185c706fa 0x239c46583cb09ee) (w 0x16a45d780bc8427 0x1734719861d138a 0x269407789c10b62 0x1e9c08981191346))))) (q (q (q (q (w 0x7744c686e70eee 0x1acc3a887530eaa 0xafc6268e0b026e 0x34c10989850976) (w 0x25a4420830f11ce 0x22340c888cb1282 0x173432d40bd92f6 0x76c0ee80ef1382)) (q (w 0x382c0898119131a 0x239c06981370d66 0x1e9c4d189a5061e 0x1d4c3aa86e70eee) (w 0x12ec15f8c4d0ea2 0x77c05e8683130a 0x232c446819112f6 0x21044b48941115a))) (q (q (w 0xaf205ec0610026 0x17546c9413789d6 0x2f418d806083bf 0x22540698e0c8427) (w 0x1d3c4d989df0622 0x18415f85dd07b2 0x4c4388191017a 0xac2122c2131126)) (q (w 0xdf4659867b0b86 0x30642f38661138a 0xf2c1328e3d09ee 0x142c09d42558622) (w 0xe1466188c10cf6 0x2b9c1e788a71156 0x1d4415f8c4d0bb2 0xbcc39589bb139a)))) (q (q (q (w 0x34c12a88a91506 0x9144578311112a 0x21c444988a50322 0x2f403080130426) (w 0x2c546fd87a080c3 0x229a09dc4eb01a6 0x21c444988af026e 0x18434086870426)) (q (w 0x1782009c013017a 0x36d43fc406183ee 0x21046ef8b590a16 0x2f6161894112d2) (w 0x12b209bc75106fd 0xaec16180bd1662 0x38c46a481e703c2 0x25a442084bf0916))) (q (q (w 0x2f60cf82d71282 0x82a109c0d31391 0x114214420b8a96 0x8446af424587ea) (w 0x4a426e84b084ab 0x173c4848643068a 0x1b2a132c88d09f2 0x2422135c4f900b2)) (q (w 0x32b2137cbbd0942 0xf4c06880cb008e 0x1b8c3a68113022e 0x357c46e8217042a) (w 0x25044b48841081e 0xa9a158c4bd01ea 0x16742c6860f05a6 0x2d2c1438d94856f)))))) (q (q (q (q (q (w 0x39ac01d42bd83ee 0x264c15b80b5057a 0x210c134826f0562 0x105c4cc890101ea) (w 0x1840c8897b12a6 0x2d2c5c68d9484df 0xe141c3890906ba 0xffc2d48b748563)) (q (w 0xf4c23b898d0076 0x1840c8826f0562 0x24044bd80f51086 0x2d2a030c99903ee) (w 0xe1c484835d0072 0x8fc6154039870a 0x2bcc153802f17d6 0x8fe0fc807f0812))) (q (q (w 0x9be421896b04d5 0x254c153c0551d55 0x2d41378985017a 0x7e46f5823f131a) (w 0x1646de8a7900fe 0x2664456801306c6 0xe141c389090cf2 0x35a47088d22817b)) (q (w 0x1d443fa83d919ce 0x34c4e4823f9376 0x12b41c880bd111a 0x26644a089691082) (w 0x1d342228652856f 0x2754321873f13be 0x9ac05f89090e66 0x67c4468985017a)))) (q (q (q (w 0xadc0c181910312 0x25044b488410026 0x2f64cc82d701ea 0x15044e48391047d) (w 0x2f4473423f81a6 0x22b4009897b00c2 0x3d441e40619202 0x2424069838712f6)) (q (w 0x5ac1bb836511ce 0x24040308a87111a 0x35438140618026 0x7242da80c309b6) (w 0x27944e58a930ca6 0x26cc4ef8343068a 0xf4c3a6874f0e7a 0x92205ec2d90c86))) (q (q (w 0x1abc4dd84e709c2 0x1fba15bc9e501f2 0x172c2aa824f0dae 0x29a127c6431a42) (w 0xb3c14281db03f6 0x184c4c9809700f6 0x29e5be85c30b7e 0x234045826f0a41)) (q (w 0x94a046c8430dfa 0x136c019834903a2 0x348432987151ad2 0xb0c39e87f50112) (w 0x3e435787251376 0x74616c864313ca 0x1b6c0e487450691 0x13bc2a984db1d36))))) (q (q (q (q (w 0x1b3c36387930d3e 0xa1215ec2d90c86 0xc262e380b503f6 0x1b1c34f855313ed) (w 0x49c32982c30fde 0xb1c15589930612 0x210c420809708e2 0x190c2fd894112d2)) (q (w 0x6e45fe42ab9332 0x19e46ed80830556 0x13e42928909026a 0x147c053867b0a3e) (w 0x190c33d86791086 0x1a7a155c9991212 0x93e3638a47049e 0x93c33e849119f5))) (q (q (w 0x12ec51b84e709c2 0x35406682ab130a 0xe241c581d10192 0x234484864305b2) (w 0x25044b4884104d2 0x25ec4cc830f11ce 0x19ec28586790bf6 0x964418424f870a)) (q (w 0x9b404c8177012e 0x210c42086690752 0x9b648482fb12d2 0x3ac13c8493072d) (w 0x1f41138831069e 0x40c6ed8617091a 0x239c44680d30cf2 0x19ec28f8843012e)))) (q (q (q (w 0x1bcc00d812c80fb 0xb74096c6a51382 0x348467382db09da 0x26cc4ef8dfb05da) (w 0xf64705874f0df2 0x2104081826d0526 0x89e069894112d2 0x88e12c8d910445)) (q (w 0x3484673801b1869 0x277c09e82ed05e6 0x113437286f91366 0x25a44208ddb00fa) (w 0x239c44680d31282 0x170c528883084db 0x147c113816904da 0x19e433d897b0796))) (q (q (w 0xc3c473888d070a 0x89e08189090446 0x13ac25d8dfb0771 0xe2c0e8426d81a6) (w 0x261411381d18712 0x93c44680d304da 0x2104134867b0a16 0xc3c473894112d2)) (q (w 0x89e4bd83851332 0x12f46df8589095d 0x7ec5368953082e 0x83c3fa86ed131a) (w 0x190c4f287251376 0x20c5fe424f92f6 0x9ac27c82799bb6 0x28c2155c88d130a))))))) (q (q (q (q (q (q (w 0x25c03d82cf0612 0x32415585c30c26 0x17ec285851f049e 0x239c42186790cf6) (w 0x190c1c283cd061e 0x223413589091332 0x60c0cf89850322 0x13642774227844e)) (q (w 0x4f2127c0f9049e 0x170c00d8831023e 0xb74276807d1382 0xbb4133898505b6) (w 0x34c1368a7319ce 0x25ec111808d111a 0x19e433d8d210a16 0x1be44d989df0dce))) (q (q (w 0x24243a78751077a 0xf2c08180bd07a6 0x25044b4884104d2 0x89c4cc830f11ce) (w 0x6e00988ad00c2 0xd141e885470ca5 0x26ec39e87510fea 0x190c4f280f90e4a)) (q (w 0x29c13c407d85b2 0x210c33c867b0a3e 0x1b62046c9090c86 0xf4415d8d370396) (w 0x1cf44dd874d1396 0x35416c86430e82 0xf1404640a780fa 0xd1408f815300f6)))) (q (q (q (w 0xb6403e80c9014e 0x13e413589090c86 0x66c0cf888d130a 0x6c0c181910312) (w 0x266418788e7044e 0x25a442188410026 0x6e03088ad1282 0x2362038d8d137d)) (q (w 0x6c47b83d71bb5 0x19c14242278026 0xbcc0a182b503b6 0x1d5c50086ff07b2) (w 0x197c26f85330f56 0x12ec11385eb0b86 0x19e433d850b12f6 0x22340698191070a))) (q (q (w 0x239c0468985150e 0x22b4030801b061e 0x26cc4f242278026 0x89c13cc9eb0e9e) (w 0x34c484808d130a 0x5ac473888d06ca 0x18400d830f150e 0xe200dc8ad0026)) (q (w 0x3adc446406183ee 0xcd2046c0c901a6 0x4c456890100c2 0x2722030c3cb0206) (w 0x3241cb416b87c2 0x26344848d8114da 0x25ec595847705be 0x27540fb890100a2))))) (q (q (q (q (w 0xf4c3a886e70e9a 0x14425642279332 0x4c030822711ce 0x1a82030c901115a) (w 0xd0c54981c909b6 0x1cfc4ef8b33068a 0x35406687331366 0x2b34473807d0fda)) (q (w 0x2424321838705be 0x22344c2805104d6 0x60c0c88189033e 0x1844a089691082) (w 0x266445680131202 0x88e111826e80c3 0x9a411181d11211 0x89e4a089691082))) (q (q (w 0xbac1618c531a6d 0x1fec3ab8a0107b2 0x2dea137c2d90fde 0x264c15e840f0586) (w 0x254c20b84bd1b7e 0x194c2ed877509b2 0x190c1378a931a42 0x21044b4894112f6)) (q (w 0x9bc32980b514e2 0x242432183890716 0x89c06a80cd0446 0x25a44208103111a) (w 0x266418788e71282 0x13b403a42278a4a 0x5a435f813f027a 0xb7400a83a916c6)))) (q (q (q (w 0x44415d82c305b6 0x1bfc1ec82f305da 0x34c3ab8a010d6e 0x1d600880748557) (w 0xb0c1d48169027a 0x139412443098576 0x3e435789bb09da 0xea2124c9e50716)) (q (w 0xf6219ac2bb0586 0x9243ab82ab1a3e 0xb6c09642ab81a6 0x26cc6fd82ed09da) (w 0xf64705874f0df2 0x92407780f3066a 0x29b44a9412d81a6 0x194c65f80b5097a))) (q (q (w 0x12a1bfc9990c5e 0x115c00887790d7a 0x44c09e813f097a 0xbb439686eb0d6a) (w 0x2d2025c0d316a2 0x18bc1bf865303f6 0xcd40b481710096 0x34c12488ad0586)) (q (w 0x1fec6908ce7025a 0x25044cc82690556 0x3bda025c84112d2 0x13b408882db05ba) (w 0x26cc6fd86e705da 0xf64705874f0ea2 0x3484673812d0096 0x34c4bd82ab0ff6)))))) (q (q (q (q (q (w 0x21041348669044e 0x239c17d894112d2 0x4c4568061061e 0x6c1e5869b1332) (w 0x194c2ed824e8097 0x190c4f289bb0fea 0x314c4e542279332 0xb643f787fb1402)) (q (w 0xaf420b8dc0849f 0x2d42ed81fb14da 0x21041278a930ca6 0x2664321894112d2) (w 0x89c06a80cd0d46 0xe246228bb10eb6 0x22344c2826b1212 0x6440c4819b033e))) (q (q (w 0x25a4420804b0306 0x18418788e71282 0x1c0a025c013115a 0x12f42c5888d19ce) (w 0x29b44a9897b0446 0xb740ed8653016a 0xbb4179862f05b6 0x25a442082690206)) (q (w 0x2344cc88ad1282 0x26cc4ef86e71a42 0x24243a78751077a 0x210413480bd07a6) (w 0xc3c473894112d2 0x266400988ad00c2 0x724351408d8096 0x280413289cb0de2)))) (q (q (q (w 0x21043f787fb041e 0xb6432183431282 0x88e446826b1212 0x348432984db1571) (w 0x29c1a282231526 0x32416c86430a4a 0x242403e80cd01aa 0x25a44a0888d04d6)) (q (w 0x414086897b1082 0x2234135890900fa 0x60c0c881890336 0x25044b48841011a) (w 0x22b4030830f11ce 0x1a6c02589990026 0x24a025c01b0796 0x29e42bf84690b8e))) (q (q (w 0x1c3c07382510436 0x22404f89090e22 0x18c416f82e10d8e 0xc144d3850d0c5e) (w 0x23743bb8ceb1656 0xaec16189d5041e 0x274c37186e9056a 0x25ec07a84bb0226)) (q (w 0x210413483cb0206 0x26140cf894112d2 0xe41bb801b0d06 0x22b4187890103ee) (w 0x27a01cc0130096 0xc3c1bb80390192 0x22b400983cb0206 0x268c52540398096))))) (q (q (q (q (w 0x137c23f88f70a72 0x1b9c48487a300e2 0x44c1c78391070e 0x250442080f508f2) (w 0x18625d819f0c9e 0xd945c188f700e1 0xabc075833a80e3 0x23651a897b0206)) (q (w 0x291c325854d0db5 0x28043d389a51346 0x1abc4f282c30e5a 0x390c446808d131a) (w 0x25044b488410796 0x240425d819f115a 0xb644c2897b00c2 0x269403a408d91ce))) (q (q (w 0x1ad43d386c10286 0x2d14161872d0d8e 0x137c23f86af13ca 0xb641c4838b011a) (w 0x9a41c280711212 0x67c32789691082 0xe4473897b0976 0x6c0258683130a)) (q (w 0xef403840758026 0x1c413c890880e3 0x239c030890100ea 0x2614009803912f6) (w 0x6e00d804b0d06 0x6a030c3870959 0x193c01c88e71c8a 0x2f200dc0130096)))) (q (q (q (w 0x77c46c403983a2 0xd8c168404b91c6 0x239410588e280e3 0x10e44f785a711b2) (w 0x40c3438cc3098a 0x268c6b4407591a2 0x1e8c4d3865907b2 0x1b9c10789df0ea2)) (q (w 0x32dc27586e30dca 0x64403a88e10976 0x235c46f807110ea 0xc9c468881b11b6) (w 0x23600d80130796 0x175408787ef0ca5 0x238c46888df097a 0x16ac2d3832711b2))) (q (q (w 0x1a1c66184c513de 0x67c5a740938c86 0x238446f838705be 0x363c6c940e791a2) (w 0x24c19380e6821b 0x6c046810f9212 0x149c2bf8620811b 0x35a438586510436)) (q (w 0xb8428682910d4e 0x12c44d383050c5e 0x23744ef87771656 0x1b9437489d5041e) (w 0x12ec4e981130dc6 0xea0e8c0f5033e 0x238c0c881f78baa 0x330c35485a710ea))))))))) (q (q (q (q (q (q (q (q (w 0x3d40e888e10d0e 0x207404b809911be 0x234440d88db11ae 0x4c19383bf0782) (w 0x23408783850036 0x11f2046c01b0412 0xd8c12f834b1ce2 0xa040fc8a76821f)) (q (w 0x26c4167807b021e 0x207402c836300e2 0x16ac2d3804a80e3 0x171c2ea8d8a8097) (w 0x35ba087c04b1b26 0x196424887fb13ea 0x238a0e8c4eb0fe2 0x23640e885d50c12))) (q (q (w 0x6c009804b021e 0x12ec0c880f511b6 0x12e46f8391071e 0x12c087c1651861) (w 0xf2c03a88e109d6 0x12e46f88d10036 0x330c2d381f711c5 0x13ac08740758d0e)) (q (w 0x12c1c2807511c2 0x1c443a819101a2 0x234447488df01ea 0x32400d8013064e) (w 0x24c073404b811a 0x12c484832711d2 0x12e00d831b0036 0x257441b823f110d)))) (q (q (q (w 0x2fa458b88fb1276 0x11642ea883a80e3 0x50c690865919ce 0x1cb44dd86b50fea) (w 0xa4c33e89c90722 0x13ac6fd874f07b2 0x2362f4856e80eb 0x23c447a82b71205)) (q (w 0x313c1e98c25070e 0x1c944dd89d50ea2 0x1fa2049c19f05da 0x12ec0b540d180b2) (w 0x1f843f180e781ea 0x4da087c19f0192 0x26ec08389591272 0x27245a2803501ea))) (q (q (w 0x41e0cf82d702d6 0x4de0fd85a71409 0x152c07a85171079 0x1f843f187c70f52) (w 0x50e06480e30fae 0xa045f5834b0cf1 0xa46f5828b02b2 0x8ec11e8143094e)) (q (w 0x13e46ac843913de 0xba41e581030d0e 0x50e09b836300b2 0x25d407a803d032d) (w 0x43a0b2c8fb1072 0x14643d4410f81c6 0x7463eb87e10f8e 0xbc2fa825f0501))))) (q (q (q (q (w 0x12b20fbc36300fe 0x1f1c07a85d50ba6 0x1f843a587870062 0x1f8c3f38031833e) (w 0x26c412f84848413 0x7e44af8e7d0896 0xc43f1420b800e 0x4dc0a181650416)) (q (w 0x12c00980590036 0x3d401e84ac8063 0xc4423890312fa 0x4dc0a18165033e) (w 0xc602580130036 0x34201ec10f1535 0x34fa087c5a715e6 0x39d436841438586))) (q (q (w 0x34dc066872502d6 0xe440f08143173e 0x65c2ea8e31071e 0x2604068800f00fe) (w 0x253407a82d7021e 0x23ec49d895d106e 0x12dc1b18975130e 0x14b2068c4c9098a)) (q (w 0x169c71c808d0f1e 0x25a087c05903f6 0x140c027815b0122 0x1fc6f58007080a) (w 0x25a048c36303f2 0xa0416789b10ffe 0x37ac048844b04be 0x82400381f900fe)))) (q (q (q (w 0x131401e80d1021e 0x4c02c83630062 0x25e2018c04b0036 0x2644ac893903e2) (w 0x1c1c289b1017e 0xd52007c2d7001e 0xf6223861704b2 0x112c12f85bf0509)) (q (w 0x19ec33c8a51007a 0x272441a800e807b 0x1c2c15d82188123 0x240c2ea87f30786) (w 0x7843e187fb178e 0x1ed425e840f07a6 0x23cc47f819114e6 0x23d443b88fd11f2))) (q (q (w 0xe1404888f1103e 0xc40098025007a 0xf2c17484390192 0x8ec34389ef0206) (w 0x6c6ac85a7047a 0xba408180e90096 0x32e2012c0310096 0x25544ca809981ea)) (q (w 0x3460e7810712fa 0x18ec11585ab039d 0x19a403888fb12ea 0x2e440b5410f97d2) (w 0x1d44be4107820e 0xf4c08384bb110a 0x1d64e489bb0ea2 0x99c51d85130669)))))) (q (q (q (q (q (w 0x23e427585d504da 0x23d443b890311fa 0x4dc03ac075103e 0x3240128be9021e) (w 0xc419e86690026 0x742012c01b0096 0x41e5b587d50322 0x147c2258613012d)) (q (w 0x19ec33c80790102 0x151201ec007007a 0x223c44588890dc2 0x13c069873307e2) (w 0x26c4048800f00f2 0x27bc0838007007a 0x8f411d82370d0e 0x3412007cd590b4e))) (q (q (w 0x1ed403c804f0f72 0x1f8c01e83851362 0x23fc2ea854b16d6 0x23d443b890311fa) (w 0x3c41088f1103e 0x8dc2d3823b047a 0x1a1c6ac843913de 0x3e1e582e90206)) (q (w 0x35846af814315c5 0x3a3c43f888b01ea 0x21f44078881110a 0x34406980d5019a) (w 0x23ca01ec1cf17d2 0xf443b8903021a 0x29ac31d80711bae 0x43a027c1fb0b4e)))) (q (q (q (w 0x1962040c88701a6 0xbac69086ed0ba2 0x16cc3a789b313be 0x175416b80f5095a) (w 0x221444488770123 0x223c43e880f1102 0x1d406980d5019a 0x3c5f4804f0102)) (q (w 0x6c0098669004a 0x3e0258031067a 0x221c03882a312e9 0x9626282e90cd2) (w 0x6c26484c5007a 0x23ec09d88f2807b 0x13e5f488771206 0x220444280911111))) (q (q (w 0x334447887d101e 0x375c03a80d301aa 0x2fa40278025007a 0x3c25b84c50992) (w 0x6c009833d0062 0x1f2007c04b0cd2 0x3c44be89591272 0xe1c6e7803501ea)) (q (w 0x256449c80bc8063 0xe1c256803501ea 0x54c4da8542807b 0x18607a8060809f) (w 0x13c0c1803d12fa 0xc406484a70052 0x25cc47f404f89f2 0x116c48188fd194e))))) (q (q (q (q (w 0x2224321856880e3 0x13c069888f110a 0x169c03883870062 0x13146ac843913de) (w 0x4c13481030d0e 0x3c48482e90036 0x261a027c04b0796 0x39a470740718ae2)) (q (w 0x277c3a682eb1a42 0x1ccc4ea83431366 0x257441b87ed014e 0x35406681051276) (w 0xc40c4819b033e 0xe1c0388643007a 0x1d4c02386cc8063 0x3b741ec807711e6))) (q (q (w 0x171c6b48a470d86 0x13843bc8bb911fa 0x3484376865309ce 0xe241c5826f1526) (w 0x24c05e80d301aa 0x240c47d8ca7033e 0xc4478881f11ea 0x3c484845b009e)) (q (w 0x12c00d801304d2 0xc612480bc801f 0x3a01ec40f1da1 0x3652007c01b0636) (w 0x8146c089f11d0a 0x4d4794404b86ba 0x7b4158404f84d2 0x3d413488110076)))) (q (q (q (w 0x21c40c888150096 0x3c4578013009e 0xccc0078897114a 0x13e00783cb0206) (w 0x3fc60c827703ad 0xd8c5638b850f7e 0xf4a038c3bd00b2 0x1d60c887570556)) (q (w 0x142c25e840f04f9 0x295c33d889f1156 0x24634384c518ca 0x14e43a7861f19a5) (w 0x12ec2758dfb0cb2 0x1eac3fd8091114e 0x21c40c880d300ea 0x40c025889500e2))) (q (q (w 0x19a400d801304d2 0x204c44e88a1102a 0x13c1de82fb115e 0x34c2025c00f114a) (w 0x30644af84c50c6e 0xd8c5638b850f7e 0x442038c3bd00b2 0xf4c1ec812d0612)) (q (w 0x1b0c37586b50ea2 0xbb43bc872d1376 0x1964673862f09da 0x1d43fd86ed1a42) (w 0x1c4438819101a6 0x22a418888951022 0x13c17d88a50096 0x4c1348669067a))))))) (q (q (q (q (q (q (w 0x204c44e88a10036 0x15f2025c00f115e 0x2754514404f84d2 0x229416f80719656) (w 0x12c4848897070e 0x13c4384075801e 0xf2c08180750666 0x28ca027c00f0026)) (q (w 0xc4400d407587aa 0x35ac1ec404f809e 0x343ab8a01038a 0x35425380910812) (w 0x4c13480390192 0x204c44e88a1102a 0x229427c804f112a 0x3c457801b098a))) (q (q (w 0x24241c58389070a 0x34bc3c240918096 0x2d7425783fb0127 0x120c2858b2f0bb6) (w 0x2ec42a485430eb2 0xe240488183079a 0x242432188131142 0x12f42ac84f90096)) (q (w 0x22ac632889f081e 0x1314452868714ae 0x24600788af0036 0x41408580930969) (w 0x150c03e84830a16 0x2f40c181890a92 0x22ac25e840f0122 0x9a46328a57113e)))) (q (q (q (w 0x204c44e88a10026 0x22940258909115e 0x1a1c007804f112a 0x24627c801b098a) (w 0x17ec0cd82c3024d 0x78450086791a6e 0x1bb471887fb03ce 0x204c44e88a10baa)) (q (w 0x225416c88af0c86 0x1a1c2928135009e 0x3c04888a90036 0x24241c58389070a) (w 0xa3c5d240938096 0x354066834303c2 0x1f40538e31165e 0x66c2a484831022))) (q (q (w 0x9a405e81830312 0x204c44e88a10026 0x225416c88af0c86 0x1a1c0258909009e) (w 0x3c454801b098a 0x1f627c80910126 0x270425381c51445 0x137c27084e71152)) (q (w 0x9bc32a86ed1a42 0x204c44e88a1102a 0x1b32048c19f0c86 0x1b0c023875300ee) (w 0x35a43bc8a4707b2 0x194c69084e109ce 0x227c137848b0caa 0xe241c580910992))))) (q (q (q (q (w 0x2f406480d5019a 0x1f4453819f0072 0x6c0098269026a 0x190c409889d1142) (w 0x13c44a804b1212 0xc201cc00f115e 0xe4438819101a6 0x12c484804f112a)) (q (w 0x228444e8813115e 0x3e0098269001e 0xc9c7338e071875 0x1c2018c68106ca) (w 0x234446f82df070e 0x1a04543832710ea 0xc601889090636 0x26fa01cc6811d9d))) (q (q (w 0x12e34084071c9a 0x23e444283870a81 0x2fa40308876809f 0x23ec012808080c3) (w 0x27d4008813c804b 0x142c2de8d01067e 0x27e400940118bf6 0x7ec77a4071801e)) (q (w 0x318c4d28eb080ef 0xaec16186b50f4e 0x23d417686af0e5a 0x34c12588f1103e) (w 0x16c402780610976 0x197c26f85010896 0x12c5f4802500e2 0x2a1c01c890908b6)))) (q (q (q (w 0x6c00780310d02 0x280c3d540258026 0xc6c0124031962a 0x33bc33040258036) (w 0x227a01cc6811c0e 0x197c26f8edd0062 0x229c25d82d90bde 0x242444a80d30096)) (q (w 0x64401c837706ca 0x3c3408a8710e2 0x9445280130036 0x32cc008867a8063) (w 0xe14325854d0b92 0x26944f58c25148e 0x1ad43d387511346 0x1cb44dd82bb0586))) (q (q (w 0x22a417686af168a 0x12c45384bb0062 0x242406982d9114a 0xe41bb8365112a) (w 0x204c54388710322 0x1a0401288a1113a 0x46009801b001e 0x28a009c0411061)) (q (w 0x66c38884250e36 0x267c1ec8bb10722 0x310a00dcb051cd2 0x2db433f40258722) (w 0xe60b787ec8063 0x33c2020c0e314c1 0x12e33686730526 0x226a027cbad0cc1)))))) (q (q (q (q (q (w 0x277459040619d3a 0x1f65e9892680e3 0x24c2040ca010f59 0x2465d68c9d1a16) (w 0x2e5a015c02b14c1 0x28e25d80938a22 0x19ba053c20f124e 0x2f61cf83430536)) (q (w 0x36bc04889ef1259 0x86a048c8b91256 0xa7411c80a11416 0x12ec08a81130606) (w 0x36bc49380f5017e 0x24ac0e288251246 0x1c944ea88b903de 0x1cac4e6872d0dd6))) (q (q (w 0x216406481db05e6 0xb5c01581eb0662 0x18446a831b11de 0x24a4262809081a3) (w 0x26ec4e687f501a2 0x3240ed82f30e56 0x7ac0f7806111aa 0xae44d892f0056)) (q (w 0x21aa030cadb1261 0xff422540918022 0x4160cc83d881a3 0x348a083c2d913d9) (w 0x339c1e883d3030e 0x3862fe80e08217 0x11ca086c5051b6d 0x43e311862b0c0a)))) (q (q (q (w 0x44616182bb0345 0xb7c3a2873b1551 0xdac072815a824f 0x4ee28884b4825b) (w 0x4f657a8af313f5 0x19e20a1c05910a1 0x2df20b2c34d0592 0xbc20b7ce591ab6)) (q (w 0x34c65b41879512 0x11c0ce8116832f 0x7464878724839f 0x129a0ebc64313ed) (w 0x3bd20f6c0e30812 0x105c6dd8bd70462 0x4f65508827027a 0x179c0158bf7094d))) (q (q (w 0x8161ff8a6314d6 0x2a8409e842d1c3d 0x226a09ec89b040a 0x4f609e82058b4e) (w 0x18ac301848b1939 0x18c459b42098c46 0x21ea105ce31141a 0xb64069890706ce)) (q (w 0x2a9210cc2eb05e6 0x444bf42238d1e 0x8ae07a8dce844f 0x1faa11ccec31171) (w 0x3d467f423f8422 0x3b3457983f68493 0x3d02125ca6d0b52 0x339c7098a471a46))))) (q (q (q (q (w 0x71c5db424f9a42 0x2ce4568866f0182 0x2f400e839d1596 0x7240618bb484a3) (w 0x2b441a2866f0b76 0x2eaa132c0bd003a 0xd1456881210246 0x13ac75742678c92)) (q (w 0x9b60668f4484d7 0x9be28183fd1acd 0x194a13bc1930f05 0x21a213cc6550956) (w 0x3745ea427d8022 0x1a3455d8056851f 0x1fc5c440578d1e 0xd144fe86528547))) (q (q (w 0xabe71f865e8557 0x3c607881850225 0x265a158c6491499 0x9f6496801904fa) (w 0xd3215bc2d90691 0x1a3c33142bd8756 0x264c19888aa85a3 0xb762478c0685b7)) (q (w 0x291a170c4cb1d99 0x2c5216ec6a705ba 0xb6c13e42f19482 0x9f64558993065a) (w 0x373216dc1e50415 0x17645c7430586e2 0x992184c9ed03ca 0x192412842658c92)))) (q (q (q (w 0xcee66784b0866b 0xcfe0f285e30415 0xd2e33d8a51069d 0xbba1aac0f51439) (w 0x67478442ef81aa 0x104c3b1821a86ff 0xe36231849a8713 0xe4e1f482cd066d)) (q (w 0x1c00c80110f89 0x15e42d643978016 0xea62c6827c873f 0x9f21dcc59304f9) (w 0x165c13e43c38b22 0xf362bc8616878b 0x9f21e7c59b04f9 0x168c13e43d38b3e))) (q (q (w 0xf5e2d0827c87ab 0x9f21f0c59d04f9 0x15e42d743f78b32 0x104e308827c880f) (w 0x9f220dc60f04f9 0x88413e441f8c2a 0x896112827c8443 0x9f2212ca5704f9)) (q (w 0x2bb413e442995ea 0x10be5ee827c885b 0x9f221ccc7304f9 0x335413e443b8b2a) (w 0x113e5eb827c888b 0x9f222ccdbb04f9 0xa1c13e44318862 0x118e5e2827c850f)))))))) (q (q (q (q (w 0x9f2234c8c104f9 0x8a413e446f8b1e 0x11c672c827c8453 0x9f2239cb7d04f9) (w 0x31c413e44799492 0x121674b827c88fb 0x9f2246ce7904f9 0x281c13e44938e5e)) (q (w 0x12ae6df827c8943 0x9f226ccb1b04f9 0x305c13e44dd9b52 0x13be4f7827c89d3) (w 0x9f20b2c57902c9 0x5bc13e44f3961a 0x9f62bc82c882df 0xb26003800b0f7d))) (q (q (w 0x143616483311085 0x1f941cb832d14c1 0x2c42182c90a1a 0x2e0068007800e) (w 0x15ca006c4050465 0x1c04b423387ee 0xb2600383ae812f 0x2e21cbc0071361)) (q (w 0x1c4e840b9800e 0x14360038caa875f 0x26b228bc0071219 0x1c04a4519800e) (w 0x14760038d94812b 0x1282293c00714a5 0x1c73e44a1800e 0x1e0038c848a53)))) (q (q (w 0x4c2296c9cf0acd 0x872098c25b00b2 0xcc4453421d84c2 0x9862f38edc84b7) (w 0x8fa26ac4d509b1 0x3b4384423f870a 0x14ce59c8acb0436 0x99a125c4cb0495)) (w 0xf3c531403f807e 0xc16182849884cf 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711147585),(1,5923146977392742264197138486566916),(2,14942159955973048942596),(3,13221798050),(5,1327236),(6,8707800064223880511621),(7,140204644507673),(8,17113292825),(9,633902376145720155115045011610),(12,1040449),(13,4237577169921246823641147195335253842301493254),(15,983017480915911197966488092676),(16,9187509983536232071320),(18,1441187618577702937),(20,125357748953229),(21,105564190449728),(24,9482775008696860131486),(25,563003833450930196),(28,11437409201753074081823),(29,37782916652445147303510038),(30,11400551756698472751126),(31,3501389872573015421419716306270022617006129156),(32,864780199434297408),(36,1188963496839159812),(37,519972560380924870417445831067690667737094),(39,9335174027359237701696),(40,136343133036567),(43,9482766001496397414553),(44,102815948365981),(47,4685909891718998056985),(48,14020660508686996570176),(49,900812294115631236),(50,1144024264971395153),(53,136904567234724),(54,26599578012717786016718868),(56,13171547282412923445321),(57,3984933609221654945817),(58,125905692557461),(59,9335174026812233982121),(62,7084121738088502861888),(64,130881605044285370578272276),(68,14942214005766452543494),(70,1058473471150235812),(71,9187320814757347565692),(72,140204376784961),(73,103367843486943064868970521),(74,106114751733918),(75,11678236816),(76,31133049917338538226163732),(77,139104865853540),(79,614076294861685644914737741972),(81,12618144956902162227225),(82,202317387407369),(83,124828674996945250041651225),(86,126940162754778232313184264),(90,138555109965933),(92,12819243169),(94,115464000900499602628034607),(95,11437373172956055117849),(98,564561111473924030507882152068),(99,15975105562108967944211),(104,15705120965),(108,123615100264523036400721926),(111,990910678767444101),(112,196819762864198),(115,29319661106850701659807764),(120,84628054247696038992486420),(124,563000534916046868),(126,614084757342382404476081512601),(127,10604445847),(128,12215107735),(130,1441205211434975261),(131,1387164214527172653),(132,16711630906),(133,63144820480365259176496424994962907142),(134,139104060137629),(135,61146678561387988617476065163821121542),(136,1947304460243541378314050268758022),(147,130872271239493598526791735),(150,8117436686676826235020),(152,103366643785891),(155,136904567005353),(156,136897721016344),(157,103367843486943064869093398),(158,9335174023512826839104),(160,1139536614571737276),(161,6899816456628497383448),(176,115463853326514027334213663),(178,9445881488110492541031),(179,3501383072076922303766703468608220092350824471),(181,26598397412078324008796180),(182,12617996333166656741407),(183,633902377805976660794781483110),(187,10403119255),(188,12617991831216364118086),(192,8228112653018759348398),(195,30528992813381748808515604),(202,1031445275443667077),(203,84628386433217749590450201),(209,1947304454500553425822304321011718),(210,1947304459941199242945950717706246),(225,63173901247271939285139638),(230,10994736881380318601255),(231,84628386437731242943365137),(232,93393319990873888777494553),(233,3726535070953660391469),(235,1860055372157902898),(236,169878908936224),(239,4612140935320965455897),(246,1031445275443699845),(248,51509674117993261889263145027350167556),(250,15369412773),(251,5111630262894033054227367273234565),(254,136355348521004),(258,1121524415689392192),(260,911201551584915116347091320880),(261,563009333827641380),(263,3383639),(265,1387138925356883993),(268,762647535842285814455130685465),(269,1324114368627269666),(270,842269348928454819),(272,92919941062758),(273,139104932602013),(274,96218610196582),(275,69275004444697),(276,1044943977483362406),(277,26296534919090384933167124),(278,100067035119783),(279,9372085528807869751422),(281,1121522214451314790),(282,65288230010875998232559764),(284,1139541010738053164),(287,1396220899052937269),(290,250090486997218241700841046021),(292,3210012722242485723161),(293,125907571646617),(294,463926290916220973),(295,63144820480365258807557029473636556806),(296,34896853230242715430960374287311592325429187485702),(298,6161676439214264606745),(301,136904231297120),(304,1139547610694852809),(306,520003631430057976609522833652068470923270),(307,129757741654118),(309,1711436584387452957),(310,169328347652115),(311,112713432015001),(315,29319697991322303774007304),(316,1010273924621969205002758537261),(317,125907840114851),(318,16040419431),(319,586845542563540610300838510725),(323,842268249416818790),(327,76472675527300427052949644),(332,136345952133145),(337,8117414164280642871429),(339,7416352316138152099973),(341,37783433354933995416469530),(342,123315045777652445849600045),(343,1153060608197492940),(344,1720444882952609847),(347,11585104749883287748634),(350,869298094726373546),(354,193137990749621265948722987014),(356,106115691405456),(360,1139547609687924924),(361,15705350341),(362,58035339221018021035573392),(365,563009333827641389),(366,3969670134370084147048820659297205152179683334),(368,1031434828875374745),(370,16040960204),(375,11363649242107861999621),(376,29319845722921223789608992),(386,1153060605781311661),(388,1603450798913003565),(410,4259869779082362584854504896625700583462051846),(413,1391663967810281494),(415,68726255165485),(421,9445881488110492541084),(426,124826276785102732720005145),(436,614073272288841651765791359124),(447,871594416043372474616028250129),(452,3763460089245669318690),(454,114912388055181),(457,42540326380601299624570971658780934296),(458,15827770334388765138966),(459,140200551866512),(461,119686534117683002794442758),(463,1117020815994978407),(464,1135037413930541228),(468,130857454583910),(470,1058452027922145455),(471,106114751766686),(476,127556637737062),(477,1387208752062963748),(481,1071984267951915110),(482,130855172620390),(483,129757741424773),(484,1396146123604959251),(486,131407344418919),(489,136904835670118),(490,128106594902118),(491,136904835407974),(496,128108473950310),(507,136904835899494),(508,1459208065542299652),(509,1459221259950268425),(515,1049464070926041191),(520,179226167279687),(521,131407411535974),(522,172884213652326751530160130504031968894982),(523,1638599),(524,128106528039079),(525,140203773485158),(527,140203772993638),(529,4612235516959917588512),(530,1153058409174204518),(532,125907571605606),(534,1062975417483550822),(535,1121526064956604518),(536,1071976021816033382),(540,8560181062994285052006),(541,9187550514281664790630),(543,1153060609472299036),(545,14942340130748496445506),(546,140754200109158),(548,1387164214258737197),(549,1917132),(551,1144042963783434342),(556,1031433177661751398),(557,102266795630643),(559,1153060606855192764),(561,1121527162589200486),(562,140754468577477),(564,136904834859080),(567,130853226463334),(568,1148547110884655206),(569,1153061708111528038),(570,3763460089245669244944),(571,11843372700804451852310),(572,616563357651603215788301664320),(573,1116995524073168924),(574,8560181062994285076582),(575,136354273919004),(576,1121522216062230676),(578,1121505170209136742),(580,125907236135076),(582,70124191570778093102628966),(583,119989614136321549866778630),(585,1031432078150107238),(589,114912656949392),(590,123159329734800),(591,127558718398501),(592,125907571744870),(594,1062977070777999577),(597,1031433178601300070),(598,2398355982999265476630),(618,1153058407294640230),(620,1153058408301666406),(622,1071984266005733478),(628,1022608594833284245514829127735),(631,1153058408301404262),(632,591802740193325966759576395801),(633,1062975417483559014),(643,1139536613564973213),(646,15369347237),(651,106114550341789),(652,12148088997),(653,973114565064578500976355360772),(654,12148031637),(656,15034212510),(657,17047478430),(659,125906699329684),(660,972881985667440797),(661,9150616505835381342361),(662,1391671665263935524),(664,12987079838376689066057),(665,421971238545365985725408102939545460326404),(672,2398355982999265452057),(683,2150187987981889525463080228667396),(689,9335174023511551582372),(701,136351589875861),(705,1148557009912373468),(731,1860053723763269682),(747,136904499732580),(754,980563363679048020811141709890),(774,13503584176538450182190),(780,139654017663150),(793,188574432247858),(794,4612172460517820334109),(803,120960775135253),(818,15495746963707577983021),(830,175928370536465),(846,247607956756579826726766428164),(847,14499438098204019703812),(848,1825580282690812405835944039596036),(849,14647012050793696116740),(850,14794766178158820032578),(851,14610172612439680614406),(853,1396207697397170198),(854,15200513451097743081492),(856,4612172462718655569956),(858,3514653),(859,3547417),(860,15237402452140222726169),(866,14351918195407746891782),(867,14462598659850004201478),(871,15089787958356128956422),(873,15643064168782196015123),(874,176475307679780),(876,231455385731122),(877,237502699683890),(878,163418362088262686699541282820),(879,3252501),(880,3416421),(883,3449113),(885,3514649),(886,208915598884965),(890,3350811),(895,3547421),(898,3219749),(899,3252517),(901,3252519),(908,3416365),(910,3481901),(912,3481929),(913,1603350193599430724),(916,4686035995256739479588),(922,3449143),(925,3547447),(926,3383611),(927,3416379),(931,2555776748051376657561661292544006),(932,3350847),(939,3547457),(942,3252549),(944,3252551),(948,267425577478545607964517515332),(949,3449161),(952,14499618272979467206722),(953,14610298737421724516418),(954,262472305979671133941301526556),(955,3481969),(956,15053020595190753755202),(958,13355991172),(972,14757827656764711682078),(979,3514721),(984,4685936921014551617581),(985,3449189),(986,8782533445845597685855752194072582),(990,3449191),(991,11275616388),(1007,229256362475570),(1010,89070643478552),(1013,1396149973036736550),(1014,1396149973036736534),(1017,119697676230353639839383581),(1032,125355600879725),(1036,196819964190787),(1041,12618036868861905264713),(1045,1860053723494785074),(1046,99135717674576324699168836),(1054,279253417023684628),(1072,2398315447853504561184),(1115,1607833451321933846),(1134,15237406969484752117785),(1147,139104865829085),(1156,1523770),(1157,1139540462862295213),(1162,51177326554227825285614408649511403526),(1163,1612345298024538159),(1197,881479806860929592300569116708),(1231,175926223028269),(1234,12986944725439058542621),(1235,12618009843965538787359),(1236,1612345298024587311),(1237,12618009843414642122777),(1239,1396170314471628838),(1241,3416373),(1242,14966800539),(1243,15089733908562725355524),(1244,208915598770235),(1245,3449141),(1246,1153060608667033781),(1248,2150158270771006118228631549427716),(1252,169328482099220),(1253,169328750534692),(1254,3481957),(1258,3383607),(1261,3383655),(1263,3416445),(1266,169328750534676),(1267,3121461),(1268,37783433354950488090910740),(1269,1441205211435089945),(1270,1387164214124494893),(1273,103366241058973),(1274,23576710020813959689478148),(1275,227057339220018),(1276,16980484269),(1280,3547445),(1282,127558718169252),(1286,554002134572900388),(1287,3449175),(1291,139104060145821),(1292,1139536612423999645),(1293,1860038329056813078),(1295,9445872506202958373081),(1296,129757741818020),(1299,3383679),(1301,129757741351045),(1303,136901479825432),(1306,1139538264442904745),(1308,2892097),(1309,4612172457769041264672),(1310,140754468438173),(1311,127558718529700),(1313,226503757905968),(1314,26296534919090384597655577),(1315,2150158270771006118235229424582662),(1319,1715941283929243707),(1320,14966554779),(1324,16644481177),(1325,1482905),(1328,105563988983872),(1330,11342651456),(1331,16643424280),(1332,11342651444),(1333,127558718398628),(1334,125907571646628),(1335,9335110950025614958756),(1338,1153060608197222573),(1340,16644325508),(1347,140754468315293),(1349,1387138925356941332),(1352,106389051208817216625811481),(1353,208915598639163),(1355,846776247359135892),(1356,196266382622740),(1359,1139541012685062188),(1360,1148557009912398040),(1361,12986944727088527310875),(1362,140754468479133),(1365,1153060607593193629),(1366,1031445275444060308),(1368,7416311779893550694536),(1370,140754468429981),(1373,1148557009912299708),(1374,139104127090732),(1375,11437229051169768382483),(1376,11585104753182225391642),(1377,139102986403949),(1381,1396185707433091094),(1386,1144045712897966267),(1387,1657384043010400304),(1389,208915733127276),(1391,1657384043010195473),(1392,1657384043010334737),(1394,421967250557172199599835663569579493425156),(1395,1603340847884836900),(1399,4686036004052832387092),(1401,127558718136453),(1404,208915598770275),(1406,4686036000204541804589),(1408,4612172442925231693872),(1410,562985691509088301),(1411,71334187369106840803901597),(1413,1153060604102410268),(1415,1153058409174204617),(1418,12986944727638820331552),(1419,1157562001888608352),(1420,71334187369105191335133341),(1422,3800484171886946000916),(1423,1612358492500041798),(1424,13208440770560342548553),(1426,16980459741),(1427,13208332681419566948390),(1428,1121522214451355812),(1429,11437373172956055093273),(1430,563009333223882800),(1431,563017030879019056),(1433,169328482099236),(1437,208915598712924),(1440,1396146124611698710),(1441,29319919527920164951162950),(1443,26598766324441800062976008),(1446,2398355982999265525792),(1447,26296534932601183614009369),(1448,16020111928430140967780360),(1449,1711437685778554909),(1451,4686036001307274960969),(1452,517249968874847473924858459855352206852102),(1453,16624685518704097037041672),(1456,84628054391824420939399176),(1457,14351864145614343290884),(1458,463926290513543213),(1460,4612122917624928198726),(1461,842268249215500451),(1463,131403183644834),(1464,169334790332466),(1467,103366643761215),(1468,9445602264933595480097),(1472,2576128491667288936085706539925510),(1473,1058450378654703789),(1477,1058441031329284259),(1478,855787295844180131),(1482,1657385143260422221),(1485,1148548761762881719),(1486,208915598762029),(1489,12215083159),(1490,50776581677408087829512196),(1498,2150098839976533167854894152990724),(1499,2251510887994791519974630409420804),(1504,1157564209166270528),(1505,519972560238955430832119850388857202802694),(1509,1720444884832018494),(1512,175926222757905),(1513,572013784035156041),(1519,14093884482798926413883),(1521,463926290647785517),(1530,1261056275853246471),(1531,1139539363417817152),(1533,128656552230976),(1536,1139541013222129728),(1537,1139539913710731452),(1541,1720444884832018526),(1542,3023157),(1545,14610312254268725903426),(1548,15705145512),(1550,227057338966066),(1559,18444864046566870888793636277804122116),(1560,1441205211435089949),(1563,65139919988403118505392991128179048454),(1567,1396148323769114649),(1571,1860035030454681622),(1572,84628054328761381772492817),(1574,1441205211434950681),(1576,125906229436460),(1580,37726371496548079471665006867458304745435018952710),(1582,1603340848153272388),(1583,96725650673923516201844767),(1584,4685909891718796730393),(1588,2810167),(1591,136351589933221),(1594,169882935853115),(1595,4612235516959112183844),(1596,563017031013466192),(1597,14093884496544365551703),(1599,572025879535648816),(1600,1416267478073626111996204767846474518857121798),(1601,123616244075262640916799494),(1603,1400671167065022486),(1605,1764762774112797123438590556241924),(1606,1058448727910678691),(1608,1387137825643929625),(1609,2941239),(1613,128654404575399),(1614,1157562001888378944),(1616,1441205211435089951),(1617,1441205211435032607),(1618,209465153175602),(1626,272377942098623961824756162585),(1627,84628386433217747979804692),(1628,31133049917325893372657684),(1629,1044961021121700003),(1631,28413003779731519931858964),(1635,15237474524030059487254),(1637,11400551756147777265689),(1640,4058770141607283523654),(1641,1441205211434975257),(1645,1153058409174081689),(1646,140754200109225),(1651,208915598630941),(1654,1720444884026638427),(1662,208915598762085),(1663,2287643992258494275606),(1664,12986944728738331959328),(1665,572025879401390128),(1669,208915733127269),(1670,139104865853669),(1671,1153060608600219836),(1672,99135717634043377827258376),(1680,25502392427),(1681,63140865323836744350787136037151031302),(1683,4685936915517530628169),(1689,13135468948546837192740),(1690,1661887642906042404),(1691,419240837358325359305714266051415610802180),(1697,2150175607069896720337866078683142),(1698,1711436585126076507),(1699,435579043897361967706576557386363226685446),(1700,20771378174561053910273186345859284998),(1702,208915598680141),(1704,208915598680155),(1705,1139529466135158937),(1710,1144051210187161672),(1711,3800421132487614578713),(1712,29319698144463385218441247),(1720,900816142943199364),(1722,3578997151557035933713),(1724,1603350193733672996),(1726,77682671253574326743433265),(1729,125907571744937),(1732,208915733127213),(1739,563017030879166514),(1741,36875853456449237563097110),(1742,9150485850311313072215),(1743,2150185509078721673959301611405318),(1744,980563363679120080605477978178),(1745,13023824702788266934294),(1751,1603338098971156525),(1756,756674563299614793),(1761,136354811158693),(1762,11806353092076055748637),(1763,139653681873022),(1764,4612140932570844381229),(1768,9335174018563144925248),(1769,1058449279075852442),(1770,1067482317055287450),(1772,8032626513990533241755717719015430),(1773,16644915404),(1776,1711436585126076493),(1777,1711436584656314445),(1779,139104865853484),(1780,1067482317055295675),(1781,56826413392396192471875724),(1784,1630311),(1786,154484940767252),(1790,208915598368813),(1801,208915598516253),(1804,13577704450541929373744),(1811,990910678767403141),(1815,136352864346137),(1821,140204712665245),(1822,140754468774093),(1827,106389051190802267890778143),(1828,139104127631589),(1831,139102986404013),(1832,1148520721598955670),(1833,99135348699158055144202310),(1840,17046904958),(1842,1139541011544211500),(1843,1153060608666984621),(1844,175926222970927),(1845,102258943975479),(1847,7969700589106730508421),(1864,103366736641765694752677910),(1865,56826413320329801267052684),(1873,107603769666379853054386229),(1874,13208332681418425802787),(1875,12617969311017995509779),(1877,7416329789343385321605),(1879,208915598639149),(1882,15385147560757058314260),(1890,1499289),(1891,136350314733717),(1893,8449581673792694198408),(1897,1144053402029096988),(1900,170428463505415),(1902,136905037226185),(1904,139654688088190),(1907,16979959965),(1911,1139531665762648237),(1912,4685936921012739637293),(1913,1338770269086955154129675729649670),(1916,13577258555143807836205),(1927,1603406818917769252),(1929,12482699315),(1932,842272647731814548),(1935,195720318328899),(1937,1324114368627302439),(1946,136900539482136),(1957,196819494387719),(1960,1482776),(1965,729669461498568728),(1966,1139536614571606173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472778 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3e00c80111311 0x26120fac1f5147d 0xcb4494425b84b6 0x261443288a7079e) (w 0x8441dc425b84b6 0x3d435583b8879f 0x14e6069806c8933 0x2cca170cdf105c1)) (q (w 0xb7c0eb449f893e 0x14f61b589f283af 0xa2612f85e90511 0x123a2a2c9d50fd9) (w 0x151e17682eb019e 0xaac211815f0221 0x942088c6431602 0x1fbc4ea873d144e))) (q (q (w 0x190c54980f90e52 0xb1c04b40f985b2 0x12f4688415f859e 0x3a600480e884a3) (w 0x226a163c3d70751 0x1556477854d8636 0xe74274455d81ea 0xb5c18d88ee89d3)) (q (w 0x1f603e89208ad3 0x24122b8c24d1211 0x171c03945798636 0x2a1c28288cf0cbe) (w 0xc6c0cb89048afb 0x1d4445882270dce 0x15fe00c899b189a 0x14046e380771161)))) (q (q (q (w 0x15fc46785ef0cbe 0x644cd857d1122 0x9847248edc80ef 0x15e62bc88b084c3) (w 0x105a2bec3d71161 0x740f44589888a 0x22820f4c9c905d6 0x444b8458b8662)) (q (w 0x163642f89230032 0x25a42c6832d1141 0x96a2c5c9690b16 0x130c12d44cf899e) (w 0x1636348825a8987 0x96a2c7c68704b5 0x6ec12d45918d1a 0x1316262825a8377))) (q (q (w 0x96a2c9c68b04b5 0x1a0c12d45958d26 0x134e269825a8b2f 0x96a27bc4f704b5) (w 0x13fc12d44c7898e 0x6e60dc825a89ff 0x96a0dac1b504b5 0x13ec12d44f989f2)) (q (w 0x13f627e825a89f7 0x96a27ac4f504b5 0x125c12d451f8a3e 0x14ee29d825a892f) (w 0x96a24ac49504b5 0x6fc12d44d189a2 0x6be0d7825a837f 0x96a0d6c1ad04b5))))) (q (q (q (q (w 0x70412d41ab8356 0x6f60de825a8383 0x96a2a4c54904b5 0x150c12d453f8a7e) (w 0x1486292852084b7 0x1a6a24ec5250939 0x149426b45438a4a 0x1426292850889af)) (q (w 0x1a5a2ccc5250d29 0x132c06f45258a4a 0x4e1de801281bf 0xa3a0e7c4bf039d) (w 0x58c0b0428f8366 0x2f632480bc82c3 0x198a155c6430555 0x28e46e2459b89ee))) (q (q (w 0x96c05d853e8b3b 0x167e27a85488177 0x18a2068c0d10881 0x1522220c6050572) (w 0x162c4fa43e387c6 0x168e2c58ae48b43 0x1a9a2d6c58b0fe5 0x162c3b945af8b16)) (q (w 0x16d62c586c48b67 0x1b1a044c58b0111 0x162c36745bb8b16 0x17262c587788b7b) (w 0x1a922e5c58b0ee1 0x162c22145cf8b16 0x17462c587748887 0x6922e9c58b148d)))) (q (q (q (w 0x162c1cd41a58b16 0x17862c58c8a8737 0x59a2fac58b0e8d 0x162c5ac41678b16) (w 0x181e2c58d468c03 0x2f0a304c58b1a6d 0x162c6a4460b8b16 0x18462c58d228c1f)) (q (w 0x3202309c58b186d 0x162c20a46158b16 0x185e2c58d9e882b 0x376230ec58b1b41) (w 0x162c162461f8b16 0x68e2c581a2858b 0x320a312c58b18b1 0x162c48a462d8b16))) (q (q (w 0x19562c587b48c63 0x27020f8c58b03e1 0x162c156465b8b16 0x6e2c5801a855b) (w 0x93a085c58b0215 0x162c025424f8b16 0x19ae2c58c128097 0x9e216ec58b05b9)) (q (w 0x162c01f42798b16 0x4462c58110807f 0x287a2c5c58b0bc9 0x179609e86370c72) (w 0x17920d2c0a10349 0x4446745e59802 0x19be00c82bf0c73 0x18ea338c4c50c75)))))) (q (q (q (q (q (w 0x334c339c4c50b22 0x169c31587db0eae 0x19bc00c80111162 0x38f427b82ae8ceb) (w 0x1a1e2678b0e8d07 0x19233ac6750bc9 0x192345c59104c2 0x1a2c31d84c50992)) (q (w 0x6400888b10b4e 0x2242032c5e50cea 0x197c28284f70afe 0x44467868b0aff) (w 0x15fa33ac5c70032 0x11c6a1457f8032 0x110429b897f04a2 0x12fc3b587770f4e))) (q (q (w 0x255c3a887530eaa 0x1644130819f19a6 0x233c2ef85cd0afe 0x19bc00c8849128a) (w 0x19400886750b8e 0x1d742d940658bca 0x444d425187f2 0x75400340018672)) (q (w 0x1fd457c856484c3 0x2ccc39589bb139a 0x110615480968673 0x25a2b2c64313d1) (w 0xd420d7c1af0382 0x5d4220417382e6 0x2c614582830162 0xea20bac38b1941)))) (q (q (q (w 0x49432d4283882e 0x350c411438b8246 0x15fe27d865e8883 0x25a156c2ad1bc1) (w 0x120c29f45cd8372 0x13dc32f466f8a16 0x1a2e27c88908ceb 0x2d3a346c3271335)) (q (w 0x2c9a348c38705be 0x185a0e5c1cb038e 0x3ac2a24617819e 0x5ac05085f48a8b) (w 0x1cb437580f1022a 0xbf414e80d31392 0x3c62e787988143 0x69608981a50229))) (q (q (w 0x21c22e7c51905f1 0x11ac2254693954a 0x21340a18f5a8d2b 0x1634331414390ae) (w 0x9c29e469789ee 0x7140ca800a804f 0x137c27586a3098e 0xb5229ec6590b5a)) (q (w 0x3458c8b07016e 0xbc144844b0be2 0x361b1840900fe 0xdf216ac4970a91) (w 0x6b404b45f184d2 0x7bc53641ad837a 0x1a663268d9a837b 0x23aa34dc2d91639))))) (q (q (q (q (w 0x9944f246a59d46 0x3a9c77942659396 0xd0431783468d4f 0xd1e20b83c48683) (w 0x266a18cc3191159 0x22b2354c0190022 0x1aa449746ab8626 0xc6443586ab0d53)) (q (w 0x1aa6354886a8633 0x25ea355ca4f1bf9 0x32944dc46af9b3a 0xc7c45646b38c86) (w 0x1a416f803e8d7b 0x13e412d403f80de 0x1362037c1b5098e 0x6431c44cf899e))) (q (q (w 0x224c19888ca89b3 0x136645c84d910a2 0x15b231cc32d1125 0xb5c24c46bf87ee) (w 0x136431c88ca8933 0x1ac17a852689b3 0x7545b7803085eb 0xc61a7834d025e)) (q (w 0x98625382610699 0x12ac0bf83cd1735 0x874728841701fe 0x7bc10f8c8d14da) (w 0x10842f0811481ff 0x5fe2ff8b81095e 0x188c31080ab0589 0x87e1718abe8157)))) (q (q (q (w 0xb8e31f86410b65 0x183219ac3351395 0xf362af8c5d0a96 0x1aec2da80fb1d21) (w 0xa5421580a50092 0x38f2024c48b0c42 0x1c2c2d740a58b2e 0x39a41c886308957)) (q (w 0x28043ab865517a2 0x16d61c88300895f 0x26a410b838f135d 0x16da2f0c9db13aa) (w 0x13ac54845b78b72 0x17fe28c89f28b73 0x1a5c51e8591125d 0x18e632484e88c1b))) (q (q (w 0x285c233856b0815 0x15ae20e89f3005a 0x129c51e8637125d 0x1414072856b0d77) (w 0x141c6018bfa8ad7 0x1aee28286ba8d83 0x18ac2888d7d125d 0x60c3d387d31a02)) (q (w 0x159c0ad87b70f66 0xa425c848b03ca 0x1b0449385c71256 0x193c26c8a17147a) (w 0x1b0e1f88505083a 0x1aea362c1e50acd 0x15ac46a860d0d86 0x1b0628286c08d77))))))) (q (q (q (q (q (q (w 0x17ec0838c0d0c41 0xf5c04784dd120e 0x122c2ec87b11136 0x24ac282864f1ba2) (w 0x1aec49780410d82 0x183426c856b11aa 0x1aee18c89008ad7 0x5fa360c1e51516)) (q (w 0x266c435897b097e 0xfd416082b91082 0x1b14315862107e6 0x1bac4e687771e1e) (w 0x1c94396872b041e 0x4342e3848b0d82 0x15640e280dd0192 0x14cc480417f83ca))) (q (q (w 0x266c43580bd0632 0x2b9c1fa82d91082 0x15642ec8f0f0d8a 0x289c39e89d503ca) (w 0x41c39589cd0e4a 0x37471d817f1212 0x3d744c640bd838a 0x136405e817f8a0a)) (q (w 0x38c005856b0c1a 0x4ca05ec56b0446 0x5640d48517075a 0x1074282802902b6) (w 0x135c19588ac82b3 0x14142fb8159094e 0x56620e8aa50d1e 0x11b4253828f09ad)))) (q (q (q (w 0x5021d6c50508ce 0xeb40ac81418a0a 0x285c20e8aa50d1e 0x2f62b5860d017a) (w 0x21aa0acc6bd11cd 0x141c0a043ad897e 0x15ac05e81588283 0x41a05ec56b0446)) (q (w 0x24ac0f285d90a5a 0x13346a9813d07e2 0x8445a044d7925e 0x249c20b84988a0f) (w 0x27541eb831b11de 0x2d9408387251136 0x126642c82d9083a 0x235424c85e51255))) (q (q (w 0xd9c48384d7125e 0x2f41b9837911aa 0x176436240bd89b2 0x4b41f38aaa8933) (w 0x2422013c505004e 0xf7c40182b1069a 0xdcc2588aab141e 0x9c4f9820d03aa)) (q (w 0xc8443584bb01ea 0x266c480897b0a22 0xc340a085ff0d2e 0x24bc47383731c76) (w 0xc9c44d40278a0a 0x88c0eac8d5025b 0x389c5304027804e 0x3184483808f0082))))) (q (q (q (q (w 0x226c18d88ef124e 0x193c02b859110b2 0x2aec49989210992 0x1552020ca3d0a0a) (w 0x24ac083872509d2 0xf4c5e086490bca 0x241c16c8b65088a 0x1794495804106ce)) (q (w 0x2f426c82231242 0x2f8c04d4041804e 0x22b408683131202 0xb645b2817e80af) (w 0x15e1b980571212 0x2bc0aa8ba31561 0x9bc06f8315010e 0x141406e828f0366))) (q (q (w 0x24bc1b980bd12a6 0x318435d40878082 0xd341c2805e811f 0x17dc2e082bd1202) (w 0x266c1b98697142e 0x17c480409b9c76 0x1c92057c3850756 0x129a0bfc4bb06aa)) (q (w 0x2a2a0d9c3fd0862 0x324185890102fe 0x2b5464d81b302ee 0x111c057834d069e) (w 0x23c484809b021a 0x38ec4cd850512f6 0x79443583730d2e 0xdcc0a084d9131a)))) (q (q (q (w 0x24bc4a9808700ae 0x2f426c80270082 0x10626e800a804f 0x249a02bc2c115bd) (w 0x6b42a4408797be 0x26e0d585cc811f 0x4360c681a10b75 0x45a0a0c50f19d9)) (q (w 0x2a6023842b0152 0x136208bc6a51321 0x2d9426c417786e2 0xf5c227417f86e2) (w 0x6ae19688948343 0x1d320d9c0111e69 0x1362106ce690bc2 0x6cc44a42239cce))) (q (q (w 0x6ac46a801911d6 0x19b426f866e8357 0x1f4c40186510c42 0x13620d9c63d0fea) (w 0x12f4258426f86ae 0xac622f849a851f 0xaf6239830708e1 0x1102183c5d515ad)) (q (w 0xc2e20780e1122e 0x340218ac0f50729 0x16fc1d443559b46 0xe561ad869686af) (w 0x5b21d5c1ab11cd 0x58c29b416d8a26 0x154433243fd8a26 0x4b6191812c8863)))))) (q (q (q (q (q (w 0x1362220c011109d 0x34c6fa41fb83f6 0xab4303444f832e 0x9e65ce82790c82) (w 0x272a156c52909b1 0x1a54556445f98ea 0x7ce0f984d888e3 0x59a239c5dd18ed)) (q (w 0x2a4c4dc8acb09ce 0x275416b863d073a 0x26ec3fa87250e7a 0x135e16b8afc8937) (w 0x13a2287c4fb1bb5 0x13a64dc87ef0c7a 0x26aa28bc24912f5 0x19c2294c9390c66))) (q (q (w 0xfec213452d8b2a 0xa5431043fb8856 0x3d465f42958c56 0x724129442b8a22) (w 0x1cf44dd82b705e6 0x193409f86f70df6 0x174c38a84e3024a 0xa5c1a041258112)) (q (w 0xe644ea873d0fd6 0x263c2d388ae84a7 0xc6c257885485e7 0x19643fd884f1e6a) (w 0x14ce405885b0baa 0x93a09bc13709b1 0x343c59245378fea 0x192c1c545518cc6)))) (q (q (q (w 0x15ae196884e8aab 0x3cd418d8be310a9 0x240b745cd909e 0x129c233840b0bee) (w 0x4a0b7c33305ee 0x53c528837d01d2 0x118425385490a7e 0xc4415e844b08ca)) (q (w 0x133c277841702de 0x9a443788670b9a 0x19d426284f70b36 0x16442b588590032) (w 0x4c05282ae8027 0x216400c886f09ee 0x197a009c5910ad6 0x29626c84f713f2))) (q (q (w 0x4e43585910026 0x16ba074cee709b1 0x19f40ba861f0576 0x5be18d886a829f) (w 0x213a0bac37709b1 0xdc4182416f82de 0xaf650284d8855f 0x40217bc48909b1)) (q (w 0x8c03143058a3e 0x129c08e8435016e 0x131c27c80dd0a92 0x18e14084d88047) (w 0x1faa01cc1710071 0x2ed205bc29f0542 0x1362140c1e103ce 0x1e24259425984b2))))) (q (q (q (q (w 0xb9c09180cb018e 0x1c944ea8b40818f 0xa7e4ef853c8247 0x1362150c2690705) (w 0xd8c26c42e786ea 0xd8e1b784d88667 0x1362167c2cf09b1 0x80c26c4207840e)) (q (w 0x7ae0f584d88407 0x13620fcc1f909b1 0xd9426c435d86ba 0xdbe2f784d886cb) (w 0x13621b8c2690701 0x17cc26c428b8516 0x20e04184d886eb 0x1362142c28509b1))) (q (q (w 0xdec26c42cd859a 0x1fe03f84d886ef 0x13621bdc2690bed 0x17ac26c437d8bd2) (w 0xe0e13485f88703 0x136212ec25d09b1 0x9d426c425f84be 0x95e12b84d884eb)) (q (w 0x136203cc07909b1 0x2e0c26c407b80f6 0xebe1d784d888cb 0x1362244c50d09b1) (w 0x2e3426c427b84f6 0x16602c84d88a1b 0x136229eca8709b1 0x29bc26c45cd946a)))) (q (q (q (w 0x17a648584d88bc3 0x136207ec0fd09b1 0x31426c45eb94ea 0x17be6e984d8818b) (w 0x1362046c08d09b1 0x37ac26c45f396d6 0x7de0fb84d88bef 0x136204fc09f09b1)) (q (w 0x2e2c26c45f9952e 0x183672784d88bff 0x13621d0c2690741 0xe4c26c42a38546) (w 0x187e50c84d88727 0x1362143c28709b1 0x1d426c448d891a 0x57e0af84d880eb))) (q (q (w 0x1362098c13109b1 0xa2426c436986d2 0x2c605884d88513 0x1362006c00d09b1) (w 0x3bbc26c43c7878e 0x19613480648c67 0x45a324cf1909b1 0x9a405e411784d2)) (q (w 0x9e1348026817b 0x1362018c2690061 0x1a344584269855e 0x13660ba859a855f) (w 0xc9c09680191161 0xaa415280628ccb 0xbe4101800a854b 0x110409642038bf2)))))))) (q (q (q (q (q (q (q (w 0xaa633283270652 0x14f22fcc3810895 0x9742e24027804e 0x46e08d854884bb) (w 0x215229ec0d31d69 0x85444b466582de 0x9e631682788cdb 0xb8a07dc0fb0b69)) (q (w 0x25fa2dac61d1bc6 0x129a036c19f00da 0x187606480d30d16 0x32e07780cb0225) (w 0x3f217bc1f305ed 0x6444840fd80b2 0xcb4426887b0022 0x183a316c8710662))) (q (q (w 0x105c23e466f8916 0x192e325882a8d17 0x1a3632482870a39 0x394a34ac5970ce9) (w 0x5e60bc85d108a2 0x1faa228c58d0ce9 0x2dc31182910526 0xa4e137834e8523)) (q (w 0x2232352c1770d2d 0x13ec319462d8c5a 0x6ee0dd862c8d83 0x187a072c0e50c59) (w 0x8442ff461f86ee 0x196422b85d08d87 0x18fc38e87f504e6 0x11cc39589bb0c82)))) (q (q (q (w 0x1aca22bc5dd05d6 0x18b2359c54b0baa 0x15e44cd46c589f2 0x1b1e18d83188af3) (w 0x198c3308381045d 0xcb4458422f86ee 0x14f43d046c99336 0x328c2d7453d8b72)) (q (w 0x16e655a862c8b5f 0x18b2087c391021d 0x34c76946cb80b2 0x1b3e730886e8d9b) (w 0x17e21b1c3630c59 0xf5c5f185f986ea 0xabc47589911162 0x18ec4ce86750af2))) (q (q (w 0x1b464cd84c5162e 0x18ec36885a71161 0x1b464cd84c5162e 0x1b5e06981911971) (w 0x16400580e303ed 0x1acc48e86d70c5a 0x26444bf833f01ea 0x8f411d886f1266)) (q (w 0xcb42d383d70482 0x18ec4588d5d0662 0x266c262857905ae 0xabc47586d10c9e) (w 0x26c01682a483ef 0x38c03f82a3094e 0x16419982ad0016 0x1ae43f7409b89f2))))) (q (q (q (q (w 0x25fc2ea86ed0222 0xb5c42481ed1322 0xabc475899b098a 0x1b4432184f9026a) (w 0x182211dc579070e 0x6244d9874d1cd2 0x1ccc4ea80d50336 0xb5c595822b0d22)) (q (w 0x25fc0e286cf070e 0x15e44a288490016 0x7dc64e82af11d6 0x7dc64e823b1336) (w 0x1fd400d41899336 0x121200dc2bf0ea2 0x255c20b8c8d04aa 0x29ac169800b12fe))) (q (q (w 0x6c4dd89c90c3a 0x22c42d3833110de 0x115c4c881db03da 0x247404d82bf067e) (w 0x212409a84f90312 0x13142bc82d7128a 0x327415788eb0da2 0x14da00dc99b03ee)) (q (w 0x26ec1c8838f0ea2 0x42a04dc2130a82 0x39a4709824f0722 0x21ba085c7510fea) (w 0xabc475809b1dc2 0x21244a285791336 0x7dc64e801b0c5a 0x27da00dc99b0da2)))) (q (q (q (w 0x1b24499409b85c6 0x1cb410a86088313 0x8344c882451aea 0x103c18a8d5f1ac2) (w 0x35742d384bb01ea 0x149431d822709de 0x23ac4a288490c9e 0xf2c4cd8579055e)) (q (w 0x21bc00d8189033e 0x23aa0cdc8b11cc2 0x15e20f6c2af0d9a 0x23ac0c4801b00da) (w 0x1b6730886f055e 0xf345a880170b41 0x16142c082fd0c36 0x12ec3b287cd0822))) (q (q (w 0x1b401285bd097e 0x1d44669867d13d6 0x1cac4dd89db139a 0x2d940f689c90e4a) (w 0x23ac16b88490a96 0x66c4ce819f055e 0x39844378189041a 0x173200bc5790036)) (q (w 0x5c4c885a700ca 0x21bc4cd82af11d6 0x22c40c483cb1cc2 0x25fa00bc19b133a) (w 0xabc47581ed01ce 0x964ce886f0af2 0x76c4c885630925 0x1d3c4d982eb0892)))))) (q (q (q (q (q (w 0x267400b8025189a 0x15e416b88b10336 0x67c4cd82af11d6 0x3984437801b0312) (w 0xcb403b8932802f 0x964cd82af11d6 0x8bc032c2130c59 0x23ac31b8025022e)) (q (w 0x15e44588957055e 0x266c266886f0992 0xe42738b42804b 0x9b406a86090cb6) (w 0x944ce8b691392 0x1edc10a821701c2 0x35d439c87c10e5a 0x212420783151abe))) (q (q (w 0x12dc15788eb128a 0x6c26489570916 0x1334437897f01ea 0x962bc899b002e) (w 0x2644458808d0341 0x35342c5801f091e 0x2d0439989df1a42 0x212417581db079e)) (q (w 0x15f42bc82d7128a 0x1b64cd82af11d6 0x353414e83fd0ba5 0x2cac0e78d211aa2) (w 0x1bac3d387f51682 0x1c9439689bb13aa 0x1de07a848b05ae 0x272413680d500d9)))) (q (q (q (w 0x23ac4a2884900ee 0x1b62bc80f5055e 0x2ad40cf86911239 0x5aa013c579004e) (w 0x9c316819301a6 0x15e407a82af11d6 0x94036899d0c6e 0x255c437897f082e)) (q (w 0x5c25b84c9099a 0x18b200bc99b0036 0x13ac253801b81ba 0x1ddc024402589be) (w 0x1fd43fb820f0ed6 0x9432c8b2d0fde 0x103c3b483f107ea 0x226a013c48b0972))) (q (q (w 0x5c405540498662 0x1de5d1835280db 0x21e1ce8a27010d 0x18b2073cdb9113d) (w 0x5846804117836a 0x8e433041618072 0x5c61ff82f682d7 0x22b20c4c2bf1489)) (q (w 0x110400b419b8552 0x68644d8019033f 0x226a0f6c0191135 0xc441918001033e) (w 0x24ba0cfc3290003 0x7e42fb41f78032 0x22bc6bc88a88457 0x57c0fc8062845f))))) (q (q (q (q (w 0x1961b980648477 0x266200fc0d5003d 0x97c11d4245867e 0x13f403f844b1d26) (w 0x1640da80fd14f2 0xbb431680c90666 0x21044a08a01095e 0x6d407e42a385ae)) (q (w 0x26ec2a340fd8666 0x3f4316810b0b5a 0xa8c3fd865909be 0x2d416b88411282) (w 0x244456864f0ab2 0x3f649781f7002e 0x26e408886550ff5 0x9ca088c2d7070e))) (q (q (w 0x114c38e85d3013a 0xe3c43086410c7e 0x11cc19c872b0722 0x2ccc0e982bf1b92) (w 0x44448480fd03ca 0x24bc00b80b5001e 0x21044a0855903ee 0x3a92007c2d70c9e)) (q (w 0x6bc1c940fd8aa6 0xcd44f242a384b2 0x8b42e242a585ae 0xab61be83c6845b) (w 0x4ee5a08c690275 0x18b2157c5dd15dd 0x2e8c08e415b82b6 0xeac4e4890085ef)))) (q (q (q (w 0x34c05e862c85fb 0xc46074862c817b 0xcd64dc84550ba1 0xce632182d91839) (w 0x17121a9c1fb0add 0xd7c316437d84be 0xe4e4dd810a86bf 0xa2a1e7c3330c59)) (q (w 0x22c0af807903f2 0x22e1c382fe80f3 0xd401b8b41103d 0x1cf416c8264806f) (w 0x33c32d4265944e 0x81c00642ff81ae 0x114e2cb8016801b 0x24222ac5010c65))) (q (q (w 0x24600c80170d02 0x115422583810446 0x4400b445586ca 0x12e458a40118032) (w 0x13242d58aa088af 0x1104431845710ba 0x137c6e287550f4e 0x1a040b7865f10aa)) (q (w 0x1a540cc801110d6 0x18b41c08019002e 0x3a622a80e91212 0xdd428080910cbd) (w 0x2a4a048c0e90896 0x1a0434140e9866a 0x227c22b88a4866b 0x2a821baccdb0662))))))) (q (q (q (q (q (q (w 0x15442d3865d094a 0x4e400b8681109e 0x4143aa87a706ea 0x137c282862d0332) (w 0x5c19a82bf0d02 0x5c2c180110272 0xdd222ac0110272 0xcc418e88970b3a)) (q (w 0x197c48484df0332 0xdbc04885eb0c5a 0x1a0419a84550c3e 0xcd60088139002e) (w 0xa1b7ce690b5d 0xbac36f8707003a 0x1d5c500814f05da 0x213a001c2d90022))) (q (q (w 0x217209bc011026e 0x7bc42a8a6d0cde 0x202c579800b01fe 0x4dc2ee82bf10b6) (w 0x4e400b833510da 0x4e400b84410022 0x169c22040ff8022 0x3fc0088139002e)) (q (w 0x2c14517885481ff 0x21b409b80ff1212 0x19c207fc011066a 0x5c07f858f0b4e) (w 0x5c22080110272 0x2eda07fc0110272 0xc1401141378536 0x1a72011c1b500de)))) (q (q (q (w 0x22c00e80cf0cda 0x26ec39a82ed1396 0x204c44b8b050216 0x8c31682f3113a) (w 0xcd42ac890908b6 0x18ec2128331063a 0x5c2c780ff09a6 0x2292037c0110272)) (q (w 0x74067869d0396 0x42c4dd87bd05da 0x22e16b8813113a 0xe5c0a88ba31cdd) (w 0x2c0b280db00fe 0x18b40da833300b2 0xbcc03784250116 0x134c31d8559066a))) (q (q (w 0x225c2c78687113e 0x4e400b8331063a 0x18b2045c0ff0022 0xbac4dd810b0046) (w 0xbcc409889d0116 0x134c31d8559066a 0xc7444b82d70b1e 0x4409c80170662)) (q (w 0x43c4cf408b81fe 0x26ec3bb87510216 0x4417588610e56 0x36e2ee82bf05ae) (w 0x163c198831d0045 0x8e0088139002e 0xf44067829f0e9d 0xd2c4dd838505da))))) (q (q (q (q (w 0x8c31682a10216 0xafc2ee80db03c6 0x204c44b82d70116 0xba41e582f3113a) (w 0xcc418e83350ab2 0x3fc269863b084a 0x4409c80170b1e 0xcc4457402380de)) (q (w 0x10ba037c33501fe 0x22940f984b9105a 0x65400583f1113e 0x171c26f80250902) (w 0x1dbc3fd86531526 0x37419888130006 0x15640378643099a 0x242409a802301fe))) (q (q (w 0x9618e80fe8007 0x3fc1988b05112d 0x94001890900de 0x1964297862a8007) (w 0x22bc15f80230bba 0x277c3bb874d07b2 0xcd4399873713aa 0x22e15f80ff0662)) (q (w 0x227a06dc335115d 0x120444e88970cde 0x1bc2ee865909be 0xafc01180dd13be) (w 0x3fc198808b006e 0xafc2ee8e1880df 0xc40a68dd48117 0x3b745358aad08e2)))) (q (q (q (w 0x22bc04585a519b6 0x1d3c3e8899f070a 0x1334198833500de 0x3fc011800301ba) (w 0xc60088139002e 0xc402c800d0015 0x3fc1e580dd0662 0xe07f831d0006)) (q (w 0x225c44e89a7049d 0x83c3ab89df1026 0x1e7c3d587a10576 0x66425c845705e2) (w 0x36c452889f09d6 0x94001862d0046 0x42c4dd849e801b 0x36c4098897113a))) (q (q (w 0xc316800d0b4a 0xe07f8331004a 0xc0426d85db02cd 0x190c22f8ac11372) (w 0x1cf44ea82d7070e 0x2ccc4dd87f50e4a 0x27413c81a2801b 0x267c13988610722)) (q (w 0x1c7416b8011057e 0x1d4473487f50e56 0xf8a011cb331376 0x2cc1c64025898a) (w 0x16614b8f228063 0x2c2000c3270001 0x64113406f8172 0x2761f582508117)))))) (q (q (q (q (q (w 0x155a058c0ef018d 0x3b6428d40b387de 0x31e00882188173 0x27a06dc1e50501) (w 0xaa41b4409f8552 0x2be05781f681bb 0x692077c2d703d1 0x1a2400b40ff97ea)) (q (w 0x4e63408016821f 0x5a0a6c685002d 0xecc00b414f877a 0x59e1d8801682cb) (w 0x5a0cac41f002d 0xedc00b41a3876a 0x6d61e08016834b 0x5a0e5c3bf002d))) (q (q (w 0x163c00b41e98836 0x8662c9801683ef 0x5a113c51f002d 0x19ec00b424f8cf2) (w 0x9e633b801684a3 0x148a00bc67f002d 0x19a430c42818cd2 0xa7e33485988537)) (q (w 0x18b20a3c1470c59 0x52c316412f825e 0x5260a4862c8297 0x18b2174c5030c59) (w 0xdac31640838106 0xbce1b9862c85e3 0x18b2180c3790c59 0xd9c316430586b2)))) (q (q (q (w 0xcd6282862c8667 0x18b20d8c1b10c59 0x51431641b7836e 0x38e071862c828b) (w 0x18b203fc07f0c59 0x6a4316407b80f6 0x69e0d3862c8353 0x18b21a5c4ff0c59)) (q (w 0xddc31641b98372 0xb9e173862c86b3 0x18b20aac1550c59 0x55c316415382a6) (w 0x5460a8862c82af 0xdc2042c1350109 0x4d42844367826a 0xdae09a85f086d3))) (q (q (w 0x9a09ac1350541 0x3d409d40278206 0xc6c19388ef11aa 0xe74355413b8976) (w 0x1fec50082648543 0x142c12843718fde 0xd1e0f4834686e7 0xcc4477819710b1)) (q (w 0x65c0ea43758636 0x144407a8a1b0dc6 0x41c48341d58976 0x272a1bbc3590666) (w 0x12fc49383150e5a 0x241c31d85ab1242 0x299442c82390446 0x249a111c8ef1136))))) (q (q (q (q (w 0x2b0a11cc359089e 0x1ebc1ba8ae7066a 0x144407a8a1b0dc6 0x299442c89270976) (w 0x23bc11c8bc11136 0x226c53288590636 0x8e418d82228473 0x15a45b242239136)) (q (w 0x2a62111c89b0446 0x5aa11ccdaf017a 0x1814092416b9782 0x160407083f301e6) (w 0xb644ed81871972 0x9dc4838725008e 0xd9406380d30326 0x209411c816b06b2))) (q (q (w 0x2f4c25b854b123e 0x2484493840f098a 0x13c412740c78992 0xc5439c412584a2) (w 0x23540928385017e 0xc6c193854b11de 0x12f409e84ef1256 0x2f044938cdd1242)) (q (w 0x7c20b5ca6510b2 0x79c0928739070a 0x31c2a583151aea 0x131425e891f081e) (w 0x24ac46a82d702d6 0x337449083270bca 0x249c18d88ef01ea 0x31e53288591782)))) (q (q (q (w 0xcec092cc9106ed 0x142c0f48bf70cc6 0xb5c25e8251049e 0xc9c2f2892b11aa) (w 0x23bc07a8cdd1242 0x21645e089270636 0x198a063c0c714ca 0x4940cb8187866a)) (q (w 0x1ccc39c89b30dd6 0xb5c0638385017e 0xc6c46a892b11de 0x5ac26283270bca) (w 0x2f045328859124e 0xd6433140c79136 0x8e61eb889a82d7 0x241c1998375124d))) (q (q (w 0x1bac39280c7010e 0x299442c81250e5a 0x23bc16b85e51256 0xaa446a889b0636) (w 0x28e10780a2810f 0x299442c80a7018d 0x29e44d831b11de 0x122c31583090589)) (q (w 0x1c942f2892b104a 0x3d41bf87cf0f5e 0xe943cf85110976 0x171c063805f0746) (w 0x249c0cb83350cce 0xc6c4778a6510b2 0x1b8c15488d51136 0x256a13bc087014e))))))))) (q (q (q (q (q (q (q (q (w 0x86c064854f038e 0x11d42d0813b022a 0x1c3c2e3863704ee 0xcd404486670cc6) (w 0x65c1bf83a50746 0x3d4288805f0976 0x1e7c3d782ef124e 0x209405386e30e4a)) (q (w 0x216406385e51256 0xc6c47782d714ca 0x21c15488d51136 0xac2043c2390ce6) (w 0x280429f80bb024a 0x2c8465a87c30a16 0x248447782d7124e 0x31c3018cdd0636))) (q (q (w 0x21642a5859109ee 0x4f4495889b14ca 0xaa446a8087098a 0x17a42e380aa814f) (w 0xe8c50d83350f9e 0x3d40ea8907074a 0x3184288805f0976 0x88c0f28603104a)) (q (w 0xc6c4778a6510b2 0xaa446a892b1136 0x21c09e80c7014e 0x132403e40bb924e) (w 0x31c04380a70176 0x62c3cf8d0080fb 0xc2c6a185d3041e 0xc1c3918d4507e6)))) (q (q (q (w 0xff2043c54b0baa 0x29e3f680391b46 0x16ec6fe870501dd 0x23543f680a70bea) (w 0x1edc0708087064e 0x1f043fc87d90e5a 0x35d410a82170e72 0x3d46af83151136)) (q (w 0x12dc48f882511de 0x1f449884cd10b2 0x24845e9840f0916 0x21e26289270992) (w 0x29e0c5851306a9 0x29a043c54d010d 0x11e449540a781e6 0x2ee03e89310baa))) (q (q (w 0x12141eb8af314c1 0x31e04384c9082e 0x122c39b87770529 0x2ec26284c91242) (w 0xa743f640bb810e 0x2ec19388d51682 0x2ee44d831b11de 0xf0a063c0c71135)) (q (w 0x1fbc2fd89d50a0e 0x3be32189b918f2 0x1e9c0e783fd0be9 0x1f6c3ec80a30d6e) (w 0x10ec2fd86210f9e 0x122c5a080bf0422 0xb140c58e46822b 0x1bac3d3862b039e))))) (q (q (q (q (w 0x45439b87390eee 0xaa446a833f01de 0x226c1eb831b11de 0x2ec063892b0baa) (w 0x249c20b84b7104a 0x1f449884cd10b2 0x131426489210916 0x249c42c855d010e)) (q (w 0x12f45b04087899a 0x3d46ba85d28177 0x216430283f3014e 0x12e40138cd10ed2) (w 0x19042078c9d0916 0x365c493863d0c7e 0x152c043891f104a 0x248403e89310baa))) (q (q (w 0x235418d88ef05ae 0x22dc39140278552 0x18ec120802f07e2 0x1fc20780f5097a) (w 0x21645b2892703f2 0x1f4498854b010e 0xc6c47782d71242 0x38c01382a911aa)) (q (w 0xfcc2e4402f8662 0x33443b485bd0bfa 0x122c6ba80a716d2 0x12f420785d50a96) (w 0x17cc0198906818f 0x1f449884a70192 0xce15488d5010e 0x95c11381b9012d)))) (q (q (q (w 0x1174062853f0a92 0x31c36280330816 0x7ac5ab863b047a 0x20940178a6116ca) (w 0x1f44988087123e 0x3d446a82d70a96 0x249c6af82170422 0xcc449088590ab2)) (q (w 0xc6c47782a9004e 0x273427682dc804f 0x6140c780b10d32 0x14e4050872b0aca) (w 0x9c67f821301a6 0x12f46af821716ae 0x2164493840f01ea 0xc6c47782d70662))) (q (q (w 0xaa446a891f104a 0x1f449885d50a96 0x182013c89b1242 0x1b45e5402f80fa) (w 0x289c3bb89a91816 0x180c3f787f713b6 0x209431e802f0067 0xc6c47785d50a96)) (q (w 0x1f4498889b067e 0x157a017c2a911aa 0x1c943d782ef013a 0x1f4376893080c3) (w 0x2fc0b683a680db 0x1d843a484110976 0x2c631f82e30b92 0x10f421b805b0939)))))) (q (q (q (q (q (w 0x1b842af83f100b7 0x113424386210fa2 0x26a42c0840d0162 0x152c4ea820f13b6) (w 0x182062c41d0baa 0x152c06287cf172a 0x18fc16b841d0baa 0x16e6f8805a818b)) (q (w 0x1842af844d07e2 0x216420e854b0f5e 0xc6c47782d70662 0x21c31d8c9d1a8a) (w 0x175415488d5005e 0x18fc013889b0b56 0x18603e893100da 0xbc31d8d4d1939))) (q (q (w 0x21c013889b0b56 0x4aa063c07d1262 0x3b436987ed02d2 0x280410982ef0cb6) (w 0x1bd416b87b9139a 0x272077c5c901b2 0x3bc6bc855f03ce 0x31c0588585042a)) (q (w 0x1844ea820f13b6 0x1b431f80c50c0a 0x247c41289b91a8a 0x17542a582a911aa) (w 0x24c41988859083a 0x327418d88ef00fa 0x226c2d580870c76 0x26a030c02f004e)))) (q (q (q (w 0x107448f83f90eba 0x1fec50082ef0fde 0x23bc16b833110b2 0x157c013889b0636) (w 0x235403087f50f66 0x24c42ea854b0552 0x113402d406d80fa 0x1ecc2af83f100da)) (q (w 0x18ec64e80610fea 0x9c44d85ab005e 0x24c4043854b0baa 0x2ca444d402780fa) (w 0x6c36284a6805f 0x2b6c64e863a80b7 0x24aa030c5db1a9a 0xac2518027005e))) (q (q (w 0x171c2ee8352805f 0x7bc12a8c8c80db 0x1204493800b1242 0x19644dc84df120e) (w 0xc6c4778af3005e 0x9c49585a700da 0x327204dc07d1262 0xe141d280170a42)) (q (w 0xb0430481f102ba 0x7742df82090522 0x1ac046856f1242 0x272417580d503b6) (w 0x1fdc4ea8a010eee 0x1b404d87ef0ff6 0xc6c47782d70c76 0x21c48f88250b4e))))) (q (q (q (q (w 0x1f449882a911aa 0x12442c80271256 0xb4c49540179136 0x8142b6406b804e) (w 0x1ac2538bfb08d6 0xbc013892b010e 0x1b2c0054017802e 0x216410988ee804f)) (q (w 0x280444d83310636 0xbe15488d50ff6 0x5c20b82390751 0x76c361800a80d7) (w 0x1cd44f682eb1682 0x102036c2d71376 0x1b43fa8d0b03d2 0x2164477892701ea))) (q (q (w 0x100444d83310636 0x235403e893107a6 0x10649580170552 0x1fd414287b30931) (w 0x16fc63f8d0b056a 0x1ac2fd81e90b86 0x1042058029005a 0xaa446a892b0baa)) (q (w 0x111c1f8807d1262 0x8a423e4041802e 0x10bc0058417085a 0xa0a036c01707ee) (w 0x5c1fb806d0b7e 0x106020840907fe 0x17ec055406d85a6 0x298461f829109ba)))) (q (q (q (w 0x1fbc3fb89d50eee 0x2164477833f1372 0x226c198831b07ae 0x24c42ea8017104a) (w 0xaa446a892b00fa 0xcfc143800a8137 0x24c404d89071136 0x5c15488d500fa)) (q (w 0x2fea036c06d1256 0x106020806d080a 0x327427080b11355 0x26e432c8653053a) (w 0x1fd45a08d0b00c2 0x26ec41e89d5041e 0x23bc4e480f50e4a 0x226c198831b10b2))) (q (q (w 0x249c119892b0baa 0x247c25380c90056 0x24c415488d5010e 0xf4c20e804100fa) (w 0x23ba030c017088a 0x1fec18d8a011392 0x24ac2ea86591136 0x2354064802b0466)) (q (w 0x10403e89310552 0xae03084df002e 0x7844d5829d0711 0x3d417586c51682) (w 0x23bc05f82d70426 0x27541078a0110b2 0x1fbc3fd83310636 0x23542ea86591136))))))) (q (q (q (q (q (q (w 0x107403e89310552 0x249c03084df002e 0x118c118889a80c3 0x99c11984710b7e) (w 0x21c01580611256 0x226a015c0170082 0xba45fd825f0476 0x21c253814b025e)) (q (w 0x7a416340618082 0x1fe43d385311136 0x248400b85dd0cb2 0xac20b892709be) (w 0x2fec03e89310d8a 0x10404384a705d2 0xf3c03085ee80db 0x21c25382e917f6))) (q (q (w 0x1aa030c06d0082 0x17543218c790bf6 0xab4030892b120e 0xba42458bfb00da) (w 0x248403e89310d8a 0x10404384a70056 0xfdc1ab86be80c3 0x12442c406b9256)) (q (w 0x11ac35f892b03be 0x5c03e893106d2 0x21c253802b1242 0xbc59d40498082) (w 0x10403084a709be 0x1ac03e8931010e 0x18402484f517f6 0x21c20b84a7002e)))) (q (q (q (w 0x226a017c02b0082 0x105c017800b090a 0x48a017c02b002e 0xee407a89c90422) (w 0xc6c1eb885911de 0x5c15488d50662 0x105c493802f0192 0x24bc00bc89b0056)) (q (w 0xbe03d81568057 0x942020c2f3030d 0x68c04b404982ca 0x7943584061834a) (w 0x26ec3d98d3280d7 0x1f6014815a80db 0x21e07282e70405 0xa0204dc50d0a39))) (q (q (w 0x26c32440b182f6 0x3161b2860c8137 0xd3203ec07d00b5 0x7a414140c784b2) (w 0xf12077c56f0706 0x56a08ac1e9045a 0x62404541238306 0x4ae1138094824b)) (q (w 0x25a04dc35d0135 0x4bc1a7413b80f6 0x72c063412f879e 0x4be0da812e818f) (w 0x56a04dc3850135 0x22a209ec2e90106 0xfa20a5c98d065a 0x59c127415d80c2))))) (q (q (q (q (w 0x5b60ca81ae82d3 0x4443385d71319 0x2920a5c14b1256 0x46c25340a588a6) (w 0x16e208dc46708c2 0xeba0c2c0190272 0x61e12883e9044e 0x1fc005418982ce)) (q (w 0x68e0ad81310317 0x45c1e786c50036 0x1b14099802e834b 0x131c00d807c805f) (w 0x31c04b407d8d8a 0x72e0db81a9038f 0x7561a48aa30d41 0x31a0cec491033a))) (q (q (w 0x6c40d38097079e 0x1de03b811c834f 0x3846ba8d4d0ba5 0x1fe410b8b69014e) (w 0xc546af840f0f82 0x5b40c440a781ea 0x5b610c826f02d2 0x54a024c2270091)) (q (w 0x69409984330052 0x96c2a4863b044e 0x45c362801b00b6 0x52a099c4d303ee) (w 0x4ce4568133067e 0x4cc1d583291159 0x31c09d815a8267 0xd2c0b540c7825e)))) (q (q (q (w 0x4ee09988af08a6 0x114c1a583010cc5 0x5ae1d583291332 0x2f8c12783d30385) (w 0xccc230837b0b7e 0x1524331865f112e 0xd2c269831d0c76 0x5ac45788ad08a6)) (q (w 0x4cc08b814b0276 0x4ee00880128267 0x6820b5c01310d9 0x152c0eb41338266) (w 0x25c28782d48343 0x13440ca81e9035a 0x266422984d8834b 0x339c17f41b18552))) (q (q (w 0x1fec4e48e131a42 0x1b425789bb03c2 0x204c44e88110216 0x2af433a41c38296) (w 0xc7444b81c3115e 0x67c0d58011109e 0x22b444d813303ee 0x19843608e648267)) (q (w 0x67c16d81aa8387 0x52c09988ad0bc6 0xd1c4ea823e83af 0x16fc2678725049e) (w 0x225c1bd8be30892 0x22b4263831d0236 0x66c44a8011109e 0x22bc22984f70cea)))))) (q (q (q (q (q (w 0x52c44d813303ae 0x1e2404087808267 0x266400789008103 0xf3c09781c6801f) (w 0x93c11381a4825f 0x29a20e3c45304a2 0x52c1988319001e 0x6e40ad41d78266)) (q (w 0x50c2538029025e 0x185a014c3cf0d8a 0xbb439180e119ce 0x26ec3d987bd0ff6) (w 0x784014810b095e 0x152c20789090416 0x1754277885d0222 0x218c0fb84c519ba))) (q (q (w 0x3c0b5885b1016 0x4cc0a5801105ae 0xa617d81d70056 0x27e17380e5013d) (w 0x1a4401d809b1211 0x1ab204dc0f50baa 0x192420780c911ba 0x44625e80f50d1a)) (q (w 0x25ec04f81910135 0xeac15481b110d6 0xac099814b0052 0x2152014c2fb03ae) (w 0x26e008886b0636 0x75c01581330052 0x7dc26284ee8053 0xbec16b800f16ca)))) (q (q (q (w 0x6c663782f8801f 0x1c5418181cd04e1 0x174c221862f00d2 0x1c644ef8cfd0ca6) (w 0xe4427684e50e9e 0xec51d83d9071e 0x11ec08581910e6a 0x250458282bf1212)) (q (w 0x3d40a585e31082 0x44cc886b12f6 0xac014800f0756 0x26c0eb81330296) (w 0x3e015813303ae 0x16e40a989b504b5 0x131c27b81170036 0x654230808e8053))) (q (q (w 0x8841a383c506f6 0x159c1f884a71d8e 0x19d42e3814b082e 0x4cc19880a508a6) (w 0x1a600784f7098e 0x29e426e81b50349 0x1a406f83d5038e 0x9cc033802906d6)) (q (w 0x2f8c395871d139a 0x52c1d581e50892 0x166c33a85c709ee 0xac05282bf08a6) (w 0xc94099800f0662 0xac007813b0266 0x1aec198813a8053 0xac099800f0052))))) (q (q (q (q (w 0xa6187809e801f 0x572034c2190311 0x96c11383af005e 0x1b1410c84c500d2) (w 0xbe00781bb06c6 0x15240aa843505ed 0x131c00d807d00b6 0x1b1400781bb0432)) (q (w 0xd8c043802f066e 0x1241d7402f801e 0xd8c017816507d2 0xbe00781bb0432) (w 0xa3a024c3231201 0x3d43928469041e 0x213c4528b3316ca 0xcbc0a581e505ae))) (q (q (w 0x96c285852d005e 0x8640dd86c5098a 0x3c18b8897001e 0x22b2017c3ab115a) (w 0xbe007802f0646 0x16e007832f109d 0x9f409f811f06a1 0x1a40b681690306)) (q (w 0x1594484816704de 0x174a034c3ab0432 0x2ec1cc80470c96 0x275461f82d7017e) (w 0x2fc06984bd0142 0x1f64ea80f51682 0x79c04e863f0db5 0x11a42a5822f0abe)))) (q (q (q (w 0x139427688a500fa 0x204c44e852d0796 0x1c9450082d71022 0x1cac4e6872d0dd6) (w 0x16c18b88970426 0x3c19183ab005e 0x1ac034407d8296 0x84c39686b500fa)) (q (w 0x16c06988971022 0xc8c1d58317005e 0xbe457814b001e 0xe140b38f131655) (w 0x376c24b859e80b7 0x7a411381af012e 0x8641278251032a 0xbc45640698986))) (q (q (w 0x1ae0f4824e805f 0x1f60dd836307d1 0x21aa043c21108dd 0x26e196808f8656) (w 0xba04ec32d10d5 0x25ea04dc00f0136 0x137c32b409f865a 0x1ccc2a480b513be)) (q (w 0x1aec4a9805b092e 0x12dc04f84bd065a 0x70404d802f0432 0x59c484864300c2) (w 0x3d464340a5801e 0x27c19686bb00b6 0x26c285802f014a 0xa8c1a6409f801e)))))))) (q (q (q (q (q (q (w 0xa3a052c21904de 0xf5406840b581ea 0x68403440bf80d6 0x29448480b512a6) (w 0xeac1098725041e 0x142c10c831f00fa 0x1aec0818227012a 0x26c04f832d12f6)) (q (w 0x2960a5800f005e 0x3460dd830507d1 0x12f44a98daf00d1 0x2cac18180d10142) (w 0x1c9439589d5139a 0xc7c1d582d713da 0x210410c83cb1212 0x2864bd86bb01ea))) (q (q (w 0x1aec07a828f12a5 0x37c573806881bf 0x1c94395820f139a 0xbc41d581e5020e) (w 0x25ec10c81bb07d2 0x25404d80a10bc6 0x3c017850b044e 0x2de429c40df8296)) (q (w 0x12f418f83ab06ce 0xcf435d821912a6 0x294050897b01be 0x27c1968227012a) (w 0x52c007802f0136 0x10c57380be822f 0x60c29d89cd16b6 0x79408383e90e56)))) (q (q (q (w 0x25410c83ab06ce 0xc7c261833d044e 0x178c05080df022e 0x1aec4bd80f5014a) (w 0x3c04a814b065a 0x27c04d8227005e 0x10e017800f0626 0xd14362811f02a9)) (q (w 0x92441e873f0192 0xf6c02d83ab0e66 0x1840e08385063e 0x59c48482df0c86) (w 0x12aa02dc6bb01ea 0xd1412380590242 0x16c4bd40598686 0xbc007832d0136))) (q (q (w 0x26e10c8250812b 0x10e04a800f0086 0x1f204ac32d1331 0x254017407d859a) (w 0x166a017c043001e 0xbc007821907b6 0x8640bb81868087 0xdea04fc02f001e)) (q (w 0x13dc08d80a18b7e 0x86412784c708a2 0x10c01781bf013e 0x5dc2cd409f801e) (w 0x296017800f0432 0x13e19b82e5009d 0x13ec02780a11379 0x1a6a027c3cb0cc6))))) (q (q (q (q (w 0x125401240a181a6 0x654225809709f6 0x93c11380a100d6 0x52c17989090432) (w 0xbc1b681ab06b6 0x13c1b68337001e 0x10c04f8013049e 0x294017800f0432)) (q (w 0x3c10c804304a2 0x3c10c859a8087 0xc5c456404f805e 0x342021c00f0086) (w 0x26e10c809b0256 0x9444a9850b0169 0x9343928069041e 0x25ec1d58901020e))) (q (q (w 0xd6c1ed89090432 0xc4c00980a5009e 0x10c18f832b065a 0x3e017800f0296) (w 0x1fba009c4210965 0x19641c2811d0a8a 0x2c26f834d009a 0x1ec60c815b04be)) (q (w 0x6c0d3812f027a 0x133440888950d96 0x2e406089c8805f 0x4344ea8a01174a) (w 0x7843f787fb031a 0x108c15d82c303ce 0xe1c580800d1372 0x36409889d0c86)))) (q (q (q (w 0x3444c83cf005d 0x2254007814b112e 0x4f460c400d9022 0x6c0a78465034e) (w 0x1b740618624805f 0x280462f867d05da 0x1fbc3fd873d0eae 0x10e16c86431372)) (q (w 0x10a017c3cf005d 0x13610581e703c2 0x2274006802f1212 0xac007814b1026) (w 0x213c4578811112a 0x22540a5833f115a 0xc7444b400d915e 0x13ac32c87fb095e))) (q (q (w 0x52c4568811001a 0x22bc4278813113a 0x66c44a802b001e 0x34008889a801b) (w 0xbe0d380c6801b 0x198a027c1e906f9 0x9e2034c661153e 0x7a4035828d0302)) (q (w 0x124429a406b8436 0x130407d84a90b46 0x27e1a0838b134a 0x101c106841d01b6) (w 0x140460c85b100d6 0x1c3c55e865f09be 0x7845b180050f16 0xbb44e580cf01ae)))))) (q (q (q (q (q (w 0x1d3c4ea873d1366 0x133431d8dc50e9a 0x204c25787ab05ae 0xe1c5a684ad113a) (w 0x225c03483651212 0x664427814b063a 0x3c00681391616 0x22b40cf81ab1136)) (q (w 0xc745f18896800b 0x1ae0cf81ab09aa 0x1ac44f8d351df1 0x4e400281e50bb2) (w 0x52c456819f0356 0x213c44d800d001e 0xba002c89b0022 0x1aea006c3cf0036))) (q (q (w 0x3534308402f8662 0x1d5c3fa8ca31a8a 0xea035c7b90f66 0x1844247810d01ee) (w 0x16d467e86010b96 0xaec2ea8d451a9a 0x14c121403b8586 0x84410d8a79073e)) (q (w 0x2724385848f043e 0x27543ab8a0106de 0xb0c01d87ef0ff6 0x76c30782b50576) (w 0x52c2ea820b03c2 0x21044a0848b083a 0x3c36583310d76 0x10c19888408143)))) (q (q (q (w 0x24244dc87ef0672 0x82c0f081e70142 0x3d441d5800f0baa 0x1fc75540a18296) (w 0xcc44a9805d14f2 0x82c0ed80050d96 0x29600d814b0baa 0x275419c80370085)) (q (w 0x29448489b90fde 0x175410581e103ce 0x3c0508f510756 0x3b14002802b0296) (w 0x365c32085ca8087 0xf342db854b07e6 0x123c10f87cb0436 0x18842dd80890e16))) (q (q (w 0x1ddc651836f05da 0x1fdc4ea87571402 0xec03587ef0ff6 0xb5c30782bb0586) (w 0x122c2ea820b03c2 0x1f9403f82a68077 0xc6c42a803b10ba 0x13448481430d96)) (q (w 0x10c42d880b10d6 0x175410581db000a 0x3d441d5802b001e 0xdc257403b8296) (w 0x1fbc4ea86c7005e 0x1fd43d98f1f0ff6 0x10e2ea84eb0cb2 0x13ac021853310d5))))) (q (q (q (q (w 0xac7a883ab0076 0xee0a5800f000a 0x12021c07f14f1 0xec4cc886d0662) (w 0x13a01dc02b0022 0x19343ef404d8702 0xea027c55b0cd6 0xcc46f3406b8622)) (q (w 0xe1c0438b4c80ff 0x23dc0f4804d1212 0x14198807f0cce 0x3c03581990076) (w 0x13652d83ab0056 0x21e4a9845712f5 0x1784037817302bd 0x26cc08e8b3303b6))) (q (q (w 0x30c4256874f01d6 0x1745bb825f0332 0x97c52d83ab0996 0x23dc09883311d8e) (w 0x27a02ec3310cce 0x33c4db8bb50f1a 0x85459982ed03ce 0x2d344ea873d1366)) (q (w 0xe1c3a6874f095a 0x107402e89091b8a 0x137c47b85b1010e 0x12bc3d5807f0cce) (w 0x83419889411082 0x296c1d582d7009a 0xec002814b0206 0xac007806b0332)))) (q (q (w 0x136015803b0122 0x155202ecae10c61 0xa5c3138343090e 0x17415d80b704a6) (w 0x123c4bd80fb009e 0x2ccc06b80cf03c2 0x26cc3bb894113ca 0x24419889d50e7a)) (q (w 0x1d343a78753006a 0xeac61884ad169a 0x242416f83870332 0x1ac026817506ca) (w 0x3c01d80050296 0x358056 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711590040),(1,136904566120501),(2,125357211844734),(3,13221798050),(5,1327236),(6,8117409649683616595996),(7,15301853280),(8,532505),(9,103366404595861071704801289),(11,16711680064),(12,1040449),(13,10268876828),(15,8052879203663144533745319752646662),(16,9187509983536232071320),(17,20771378097804237154147269260521734150),(18,77380439924791254722256992),(19,102813195927580),(20,7084364968755955335196),(21,1572928),(23,11342651446),(24,14027391117),(25,63307059467366296592420701745581490182),(26,1026926276612907052),(27,170436516552711),(28,1396168114978594847),(30,11400551756698472751126),(31,52174774864004437486456014873999548422),(32,140754468479004),(33,1116981777492443164),(36,106115087376438),(37,63473212937124617897047596412019277830),(40,136343133036567),(43,1657384043010170897),(44,427414925648593732047902776795254208200710),(45,5030515484293221875542765270130713),(47,4685909891718998056985),(48,106115691053182),(49,6936768498718703976492),(50,93096623032126379108245529),(52,1153060605445603372),(54,1896074823529308196),(56,13171547282412923445321),(57,3984933609221654945817),(58,125905088454700),(59,4381465996367529562082620394864776),(60,8707709972439318437932),(61,79724055724060),(62,77378373754325563443871772),(64,12654952878853402689556),(65,112709404557340),(66,918813498284212253),(67,12987624830556785311776),(69,5771894809),(70,1058473471150161964),(71,136352395239448),(73,103367843486943064868970521),(74,138551418495100),(75,11678236816),(76,31133049917338538226163732),(77,58337681401419914816520220),(78,106114214723608),(81,15237582615368918556697),(83,20771276762515453835633214941871415302),(84,812173293825538242606318927889),(85,911157118358864260217195184134),(86,126940162754778232313184264),(87,74960448314586121697419289),(88,14966546559),(89,262474119626695481120495026180),(93,84628017435285878737109000),(94,76467251603519573124653077),(98,139102986395692),(101,84628054391811776824156179),(104,77378373754335464417656860),(108,123615100264523036400721926),(110,55012803270515217860296748),(112,196819762864198),(113,10000310300),(114,12147925020),(115,900812292974501985),(116,940872212699894104758149406748),(119,5111741693516979708611948150833197),(120,262472306053458114634186244126),(124,2576175532481312576006844515188742),(126,1612345296145391651),(127,46524927181690797536570286659917234196),(128,12215107735),(130,1441205211434975261),(132,16711630906),(133,126941823042827803957633030),(135,141303955857534),(136,3793258781257409617917569887633433),(138,71335294218790557849731174),(145,8117414150535404331036),(146,2398342472199846469657),(147,130872271239493598526791735),(150,16711589952),(151,842252303611559964),(152,103366643703852),(154,9298023808193997938717),(155,274842637620885214372311384068),(156,141304224751742),(160,1720444884026663003),(162,88521089130524),(163,88521089064988),(164,121506840666140),(165,1867876),(166,141304224292990),(168,6936696432327499284508),(171,8117414157133414498332),(172,16644579380),(173,8117414157133011845148),(176,63477776974471429649919258677320523807),(178,106115691372670),(179,106115691405438),(181,83571205996568),(183,12282167320),(184,125907571597356),(187,139101174472748),(188,465560778445844130154077701857725322379292),(191,76471679385074708387373106),(194,1139547607472283676),(197,89069904560156),(203,84628386433217749590450201),(205,1482920),(206,17678243392548319951286426079866292842291386468129183665012740),(209,66497856896837420581224476),(212,106113677910044),(213,16711581748),(214,95668317397088),(216,1116996073828982932),(217,1039947012221740232904507490400),(219,106113677795356),(221,106113677393948),(222,125907571646627),(225,9445872479810383249452),(229,58337607614439221931376668),(231,10330613570575056158737),(232,93393319990873888777494553),(233,3726535070953660391469),(234,17678243392548320107401171871398215453127661228025437541679108),(236,169878908936224),(246,12886278271),(248,6287802012729674287392267459231748),(249,125905155678252),(250,127558718529717),(253,125905424130092),(254,136355348521004),(259,125905155432492),(261,563009333827641380),(262,56629211357231),(263,3383639),(265,1387138925356883993),(268,141300197212256),(269,1324114368627269666),(270,842269348928454819),(272,92919941062758),(274,96218610196582),(277,56826413392393991502209068),(281,1121522214451314790),(282,65288230010875998232559764),(290,1135043452317638701),(293,125907571646617),(296,140752388079742),(300,102816082649132),(301,9445732885817342558304),(302,1071986469458173996),(303,129205167022124),(304,66498889928031742979252372),(306,8377397775758169701577374646501382),(307,129757741654118),(308,140754468479020),(309,1711436584387452957),(310,169328347652115),(311,106115557187628),(314,97318255829036),(317,125907840032812),(319,586845542563540610300838510725),(323,842266049990410284),(324,71032841357924768278478892),(325,8707709976288884260908),(328,13578199813512034164783),(329,869299194237763628),(330,202317387923503),(332,136345952133145),(333,131407344418943),(335,1157563659343356001),(336,4686036001304456126509),(338,520003635142338116702095508980667689304070),(340,2039989),(341,4612172441275964211226),(343,4686035973815725752340),(347,11585104749883287748634),(350,127558718095404),(356,106115691405456),(358,106114751733804),(359,97318121644076),(360,1139547609687924924),(361,15705350341),(368,1031434826929086567),(375,11363649242107861999621),(376,106115557138460),(377,139101174472732),(378,1121522214786998420),(382,1387245036887244820),(384,139100905971740),(387,13577366643735498661936),(392,16978903068),(394,129661094579312764018679833),(396,2031799),(409,139100906020892),(410,16980353052),(412,1860055370077528117),(415,68726255165485),(419,1058455874735947878),(421,139103052759068),(431,103916399665180),(433,106115556016156),(434,139100906020908),(440,943348695765482007295137513478),(441,140750240071775),(449,1135037413930401837),(457,93394131548521844359536646),(458,139101174456416),(461,14610105065593773359110),(464,1135037413930541101),(468,130857454583910),(469,1474612),(470,1116976276981882953),(471,106114751643692),(477,1387208752062963748),(483,129757741097004),(484,1396146123604959251),(496,128108473950310),(507,136904835899494),(509,812186592452343420791661600838),(520,179226167279687),(521,131407411535974),(522,21104029986856292911396497556418797574),(523,1638599),(524,128106528039079),(532,125907571605606),(533,314466089676631044961043947540),(534,1062975417483550822),(535,1121526064956604518),(536,1891570674280390701),(540,8560181062994285052006),(543,1153060609472299036),(546,140754200109158),(548,1387164214258737197),(549,1917132),(551,29319661106850701928275993),(552,139104060186720),(553,141304223744096),(556,1031433177661751398),(557,102266795630643),(569,4612235486722341052452),(571,11843372700804451852310),(574,8560181062994285076582),(575,136354273919004),(576,1121522216062230676),(580,15369281580),(582,70124191552760394246045740),(583,119989614136321549866778630),(589,51344007512726368946235315768919498780),(592,125907571744870),(597,1328587180855132166),(609,14564270176),(610,16711884896),(611,14563876960),(615,1153058407294222432),(619,4686036000204676046893),(622,1071984266005733478),(628,70122383573652548253868087),(631,1153058408301404262),(633,1062975417483559014),(635,16980353120),(646,855787295844098092),(651,9149864313976961343513),(652,12148088997),(654,12148031637),(659,125906699329684),(660,302086991847196984601066487833),(661,9150616505835381342361),(670,37782510927668212593303577),(673,1157563659343888481),(676,9445723876418527690848),(690,4612172457768638652436),(693,136902150914072),(696,837726162318172205),(701,136351589875861),(703,1153060608667132000),(708,140754200092774),(709,119697676230352541602906178),(710,141304224292960),(714,141303955857504),(717,140754468438112),(729,1783483732595408962),(733,1765436344710070278),(734,1841997538375368710),(740,1837526928123854914),(741,1769972933713297474),(743,103366241099924),(752,9335110950025614884908),(764,16980484140),(767,1058437182904361004),(771,53171270007002193249724695823788670982),(773,63473212919794364041416990683211890694),(774,139102986403884),(776,7707625161601091249870353375412230),(777,7951650389209365051915210374381574),(778,172884213632034437499536714818409610739718),(794,4612172460517820334109),(796,15238055509823473541175),(803,120960775135253),(818,10200989720),(826,140754468831328),(830,175928370536465),(833,140754468773984),(837,8560190070193539817574),(840,3210026235240525332505),(841,1153060605781147676),(843,139101174464608),(846,247607956756579826726766428164),(847,14499438098204019703812),(849,14647012050793696116740),(850,139101173710892),(851,3813547222798667113799067780396969226167033862),(852,16644571288),(855,1117002667274330209),(859,3547417),(861,2031670),(862,16644579509),(863,1121526064956866662),(866,14831845404),(869,102815276302364),(874,176475307679780),(876,231455385731122),(883,3449113),(885,3514649),(886,208915598884965),(890,3350811),(895,3547421),(910,3481901),(912,3481929),(925,3547447),(926,3383611),(939,3547457),(942,3252549),(949,3449161),(955,3481969),(958,13355991172),(979,3514721),(984,4685936921014551617581),(990,3449191),(991,11275616388),(1013,1396149973036736550),(1036,196819964190787),(1054,279253417023684628),(1134,15237406969484752117785),(1147,139104865829085),(1156,1523770),(1231,175926223028269),(1241,3416373),(1242,14966800539),(1244,208915598770235),(1245,3449141),(1252,169328482099220),(1254,3481957),(1258,3383607),(1261,3383655),(1263,3416445),(1267,3121461),(1270,1387164214124494893),(1275,227057339220018),(1280,3547445),(1286,554002134572900388),(1296,129757741818020),(1299,3383679),(1301,129757741351045),(1309,4612172457769041264672),(1311,127558718529700),(1313,226503757905968),(1324,16644481177),(1325,1482905),(1330,11342651456),(1331,16643424280),(1334,125907571646628),(1340,16644325508),(1366,1031445275444060308),(1387,1657384043010400304),(1389,208915733127276),(1395,1603340847884836900),(1401,127558718136453),(1410,562985691509088301),(1423,1612358492500041798),(1431,563017030879019056),(1433,169328482099236),(1443,26598766324441800062976008),(1446,2398355982999265525792),(1449,1711437685778554909),(1460,4612122917624928198726),(1464,169334790332466),(1489,12215083159),(1509,1720444884832018494),(1541,1720444884832018526),(1550,227057338966066),(1559,18444864046566870888793636277804122116),(1567,1396148323769114649),(1571,1860035030454681622),(1572,84628054328761381772492817),(1574,1441205211434950681),(1576,125906229436460),(1584,4685909891718796730393),(1597,14093884496544365551703),(1606,1058448727910678691),(1609,2941239),(1627,84628386433217747979804692),(1628,31133049917325893372657684),(1629,1044961021121700003),(1635,15237474524030059487254),(1637,11400551756147777265689),(1641,1441205211434975257),(1651,208915598630941),(1664,12986944728738331959328),(1665,572025879401390128),(1669,208915733127269),(1670,139104865853669),(1672,99135717634043377827258376),(1680,25502392427),(1683,4685936915517530628169),(1702,208915598680141),(1704,208915598680155),(1711,3800421132487614578713),(1712,29319698144463385218441247),(1720,900816142943199364),(1729,125907571744937),(1732,208915733127213),(1751,1603338098971156525),(1761,136354811158693),(1762,11806353092076055748637),(1770,1067482317055287450),(1773,16644915404),(1780,1067482317055295675),(1784,1630311),(1801,208915598516253),(1815,136352864346137),(1845,102258943975479),(1875,12617969311017995509779),(1879,208915598639149),(1893,8449581673792694198408),(1912,4685936921012739637293),(1927,1603406818917769252),(1957,196819494387719),(1960,1482776)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472778 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x44017c02f0cc9 0xd60158005006a 0x8c4cc833110d9 0x27544e680371e1e) (w 0xbec22487250e56 0x79401580110bb2 0xeac008802f0296 0x8e0158035000a)) (q (w 0xdcc258402f94b6 0x1d3423b820f070a 0x22c66984bb01ea 0xc9c4cc854310d6) (w 0x52c0078005005e 0x8c0158035057e 0xbc19386ba805f 0x2152011c023000a))) (q (q (w 0x19c091402f8022 0x1d44199827307b2 0x1cac4dd89090e3a 0x1aec0e98449070e) (w 0xafc19a83310036 0xac01180050bb2 0x52c01a83ab03ca 0x74c0c28e6a8077)) (q (w 0xec0b7886b10aa 0xd40a583ab0022 0x173a01dc02b0046 0x1401d830101ca) (w 0x76459940238046 0x7940cc83310d76 0x14007814b0756 0x41201dc023006a)))) (q (q (q (w 0xafc18d802f0daa 0x440f2803b10d6 0x14007814b0756 0x12008c023006a) (w 0x1aea017c011064a 0x22a01dc86b024a 0x1d4437380c9196e 0xc9c43586bb189a)) (q (w 0x1401a8023005e 0xd840d88011001e 0xbc193803b1212 0xd400280230022) (w 0xc9c31a8998805f 0x140a585d9057e 0x44011800f006a 0xcac002c02b005e))) (q (q (w 0x8e0a680408023 0x14017c32f1159 0xcac01740118022 0xee227897a806b) (w 0x7c2020c31f0335 0x382026c2df0736 0x12027c4310f7a 0x1643f5405d8082)) (q (w 0x1b4392874113aa 0xb640f282eb141a 0x19e011800480b3 0x44435803b001d) (w 0x1aec033814b03ca 0x113c452406b8756 0x52c0f28317112e 0x14196884f001e))))) (q (q (q (q (w 0xeac008806700d6 0x52c12283aa8023 0x19e002832d0022 0x22bc2ec820b0295) (w 0x52c1d581e500ce 0x22ba008c05d0022 0x534134405d812a 0x1ae008800500cf)) (q (w 0x12037c32d115d 0x213a035c06b00ba 0x72a03fc035013a 0x1fc002408986c6) (w 0x28045b881508117 0x26e415587fb023e 0xf74484845b00f6 0xe140b3816500c2))) (q (q (w 0x4dc0ce406186c6 0x30fc14880ab0b76 0x441e5832d0d76 0x1cf44ea8643000a) (w 0x1fe43d387f70eee 0xbbc3f783390d3e 0x9b416c82eb03c2 0x17544dc87fb1402)) (q (w 0x2460a5806b001e 0x11140268491165d 0xfa415a8307113e 0x2444568897021e) (w 0x14008806106c6 0xbbc3fb87770c86 0xbac4ea8037091e 0x1fec500826d05b2)))) (q (q (q (w 0x17544dc87ef0672 0x246035800f0296 0x1244055813703a9 0x1aec04acc3f0b76) (w 0xa3434f83cb065a 0x27404a8896813b 0x6a40db8097051a 0xdc34f80910306)) (q (w 0x190c00280110796 0x1fbc19c873d13aa 0x1fe43d387f70eee 0xbac0f0826d05de) (w 0x17544dc87fb1402 0x52c03582d9001e 0x25618b83188123 0x29e46ed827f00f1))) (q (q (w 0x4bc1a6807b04be 0x141b182cd065a 0x54203cc0110d96 0xd443df827501c6) (w 0xfa412883af02f6 0xd8c03c88ad021e 0x22400886cb000a 0x18404a80911212)) (q (w 0x22c0a5806b0baa 0x29e2030c011000a 0xcb444b407981c6 0x24240b3829280f7) (w 0x1bfc09f811f0aca 0x13ac2ea86590ff6 0x52c03080d30326 0x1ac0088005001e)))))) (q (q (q (q (q (w 0x1402083ab0116 0x3e1798696800b 0x3b410d81cf0955 0x24c4bd40118792) (w 0x302a030c20f0532 0x172c2de86450a2a 0x1ea035c75f0eca 0x640964089812a)) (q (w 0x184392408b800a 0x1aec16b807f13da 0x1400c802b0296 0x1a3c45740618756) (w 0x222048c445065a 0x1044288804b074a 0x20640a0860b00d6 0x276c5138f4b163e))) (q (q (w 0x124424382b90f5e 0x180c2a58ef11b5e 0x10740a580910f62 0x6401580610756) (w 0x11b40ad404b800a 0x24246f483e71bb6 0x21ac02f8c61070a 0x25ec190843f0cce)) (q (w 0xc34024899908fe 0xac02582f101ca 0x12c04580050032 0x124007805c8093) (w 0x12600280190056 0x140a584d70755 0xac35d86bd0097 0x124045c0050032)))) (q (q (q (w 0xc5c19683ba8127 0x79437687fb1402 0x27419183aa813b 0x640158093013b) (w 0x14024863d0296 0x6403f802a8093 0x79435d803b000a 0xee02483ab0296)) (q (w 0x24241ce851700fd 0xac1d5803b072a 0x266402480050032 0x6401586bd0d76) (w 0x12c35d403b800a 0xee045803a8093 0x1ac2088a0d18f5 0x3d2c58f88190282))) (q (q (w 0x121c15c89db144e 0x1ec477887af0922 0x17641d581e51b5e 0x52c2a58603083a) (w 0xec0488041000a 0x12e00280190056 0x66c1ca85710755 0x244025832d115e)) (q (w 0x1400c802b0296 0x18f404e404b8076 0xac0a5803b0096 0x1a7a01dc0050032) (w 0x184c1fa854f0022 0xa540b085670ac2 0x275437589cd00ae 0x1cac3d187d31006))))) (q (q (q (q (w 0x1b450687250e5a 0x7942ec84bf05d6 0x122c00287b105ae 0xbcc21f40118296) (w 0x64532404b8b1a 0x3d400980ba80af 0x27342b3897b097a 0x204396872b0dd6)) (q (w 0x15c43580d305d6 0x1840f282d70096 0x22b435d86bd0756 0x64015814b0bb2) (w 0x266401d8953000a 0x98c20982b28027 0x4a025c2cb044a 0x6401586bd0092))) (q (q (w 0xcb444f4013800a 0x1400c802b0093 0x198a030c0130076 0xac2ca834b05e6) (w 0x1ae00980050032 0x22744098011109d 0xcbc1d58061065a 0x4c00280190056)) (q (w 0x1400c802b0112 0x11c05640118026 0xfc241818f0582 0x9444f881300b2) (w 0x1c943a08c1d073a 0x1b45068909065a 0x1ac1ad817f00ca 0xec2ec859b09ee)))) (q (q (q (w 0x4c2ca814b03ca 0xb5c00280190056 0x2b9c038897c804b 0x1764457895509de) (w 0x52c0f2803b000a 0x9444b403b8026 0x5ac18b803b065a 0xcbc00884c50b2a)) (q (w 0x4c00280190056 0xcfc1d540118756 0x4a008c14b0022 0x1400c802b0646) (w 0x10c0ad40118022 0x2662009c6cb00f2 0x279c68540258d4a 0xee0a580050426))) (q (q (w 0xdc201fc26f0025 0xfc48489b9073a 0x175401d86c50376 0x1aec35e83ab004a) (w 0xcb443589411082 0x9600880050296 0x9400cc0190055 0x960028057000a)) (q (w 0xfe0bb858d0385 0x96c01880b102ad 0x1b141b181bb0a92 0x13140d588970076) (w 0x22b404a80410b2a 0x4401f88af000a 0x6ca01dc025109e 0x152c30182d70db2))))))) (q (q (q (q (q (q (w 0x16540d584cf112e 0x130c45680950082 0x1754002863d0076 0x94008803f115e) (w 0x7b4012802f0296 0x1832012c005004a 0xbe19a801106c6 0x25ea01dc0110345)) (q (w 0x9400283e9015e 0xfe03f801106c6 0x20c021c22b0015 0xf7404b804b1bb6) (w 0xa1c01f81a9036e 0x94002829f06c6 0x99201fc011059a 0x26e427087ef0936))) (q (q (w 0xfc484839d01f2 0x940028841115a 0x175400880410756 0xcb4452403f8296) (w 0x19443f780a30097 0x441b1803b09be 0x1fc01280050c7a 0x1efa01dc14b0baa)) (q (w 0x441b1832d0262 0x73a01dc03b01c6 0x340430a87ab0d6e 0x52c44f84150916) (w 0x10a02bc025000a 0xe9402b4043850e 0x2294288805f01ea 0x12dc26480431026)))) (q (q (q (w 0x51c0a4806304c2 0x25c12c8351028a 0x6a40db83af0592 0x441b1803b0306) (w 0xee03f8025000a 0x289c50080370549 0x1fbc3fd89d50e7a 0xfc01d81091372)) (q (w 0xeac002814b0baa 0x342a01dc0110082 0x152c31e80110066 0xce002814b0baa) (w 0xcc01b8c931e95 0xf2c01d814b0a96 0x2402019c0410756 0x25402e80330112))) (q (q (w 0x18f4294402f805e 0x941f783ed1286 0x23c416b885b000a 0xb42019c2a90356) (w 0xca01bc363066a 0x25041978037062e 0x1400c8011005e 0xaa435e8018805f)) (q (w 0x84c03f4033800a 0x945a987fb1402 0xde0028019005e 0x34c4bd84bb0855) (w 0xeac012802f0326 0x22b404780050066 0x1b8a01dc0050032 0x944be81970146))))) (q (q (q (q (w 0x1a2017c005005e 0x44137868f065a 0x21b2008c0050032 0xec1978011005e) (w 0xeac00280370032 0x318402540118066 0x1fc00280250032 0x6400889090076)) (q (w 0x1ec00c4011800a 0x460088901000a 0x4400280950031 0x26a008c559000b) (w 0x100c077402582ce 0x12841f081ff0ae6 0x149c002402f800a 0xf8415e403381ca))) (q (q (w 0x37201bc00518a2 0x14628803700ea 0xdc01788ac806f 0x40c0ac80190756) (w 0xde2448004805f 0xb4c08a8419068d 0xee00285750ade 0x2c20b822108b1)) (q (w 0x1412583e115e6 0x36362800c807f 0x12017c02f14cd 0x16a400240438b4a) (w 0x15e1ff80048097 0x1202cc5770009 0x15bc002405d8aea 0x186204800480bf)))) (q (q (q (w 0x12031c4030009 0x80400240658bda 0x1ae2b9800480d3 0x12036c5e70009) (w 0x3434002407195e6 0x1e6515800480eb 0x1203dc27b0009 0x2884002407f85a6)) (q (w 0x20e51f80048103 0x12045cecb0009 0x84002408f8a56 0x2466c180048043) (w 0x12046c08d0009 0xfdc00240938466 0x25e2178004812b 0x1204dcaad0009))) (q (q (w 0x10b4002409d8852 0x2862798004813f 0x12051c3e10009 0xb8400240a58902) (w 0x2b614480048157 0x12057c1f50009 0x4434e40b194da 0x2de1338004816b)) (q (w 0x1205cc2f50009 0x370c00240bb837a 0x30635f8004817f 0x12061c1f30009) (w 0x441fd40c7878e 0x3760fe800481b7 0x1206fc1fb0009 0x5c400240e1840e)))))) (q (q (q (q (q (w 0x4600880b281d7 0x12059ccbb0009 0x1a0c00240038006 0xbe18c802e800b) (w 0xbe01782a90355 0x13742468d710535 0x1fc03540ed8146 0x31c53c40ef811a)) (q (w 0x23407640f781ba 0x22b400480a3059a 0x2601b80f7013a 0xe0c2d8801113ed) (w 0x2804035826d00c6 0x1fbc3fd80a30142 0x2b6c45681dd03c6 0x210431e85dd08e6))) (q (q (w 0x2448082d710d6 0xb5c2394011805e 0x440ed89010c7a 0x264cc8009005e) (w 0x29e2008c0a301dd 0x18c1c185bf09ba 0x28c03880a100d6 0xfc456402f915a)) (q (w 0xea004c0190012 0xbc04e801101ba 0x2fc45640098012 0xc0d540098012) (w 0x2a008c0170007 0x193c004401780d2 0xbe036844a8013 0x22b405f80750141)))) (q (q (q (w 0xee03a8450806f 0x19d2002c4530009 0x266201fc07508a6 0x2618c8009006e) (w 0x25c06080c3000d 0xde04a84e8800f 0x18603080e10125 0x9bc098877d0871)) (q (w 0x186030832d012a 0xcb42e38037112d 0x1c45789090022 0x1841548011065a) (w 0x1e00482a90022 0x304016809f0015 0x2dc04b868b012e 0x292016c009012a))) (q (q (w 0x11f415784170192 0xe84031809303b6 0x254008832d0706 0x37a201bc2a90356) (w 0x4401b83e507be 0x1bc00840618552 0x18e444b40638552 0x1844844069812a)) (q (w 0x16fc1d480690b12 0x18f432980370fde 0xb42e3832d00c6 0x2541548011000e) (w 0x11f404140078012 0x18ec2c4832d005b 0x4404a8007021e 0x4418b80090552))))) (q (q (q (q (w 0xb2003c0090552 0xc5c347863b0b12 0x1c0048095065a 0x4e4057863a805b) (w 0x1c01680190022 0x15fa003c009012a 0x4a415b400980ca 0x2ec00b80b0805b)) (q (w 0x1540054017915a 0x1324010808b0176 0x8600380171be2 0xbf200bc017065e) (w 0x24445640378632 0x24017845080ab 0xbe20780da8013 0x18600380170d5d))) (q (q (w 0xb3406f818b0515 0x59c06e83630a1a 0xc544bd406380c2 0x21ac1d6890100cb) (w 0x7240164069800e 0xbac2e480d90dea 0x34846a8803704da 0x1fe43968c3f1a9a)) (q (w 0x250442087390e86 0xeac48082d710d6 0x242403489990c86 0xb600b895300c6) (w 0xdc136801f0b15 0x1fe43968d4d1a42 0xeac43589411082 0x21ac01680651332)))) (q (q (q (w 0x240400b8953075a 0x122c29e88ad000e 0x5c4a983ad10d6 0x7e18c89990756) (w 0xb64bd8099000d 0x8c05e81930d76 0xf2c435801f00ce 0x5c4a983ab00c2)) (q (w 0x63c624401f806a 0x348470980f08047 0x9419b406199ce 0xe40304025803e) (w 0x275451387f51816 0x18f410987251376 0x34840744039800e 0x250436280131212))) (q (q (w 0x349c3f78d8906c6 0x25ec07a84bd198e 0x1c00b895310d6 0x84c66580388027) (w 0x7c0098039800e 0x5c4a983ab1282 0xb2009c90110d6 0x4c0c181bb01a6)) (q (w 0x21ac00b8953003e 0x2662009c3ab1202 0xc6400f80130076 0x1bac07f4013806a) (w 0x86402d807c805b 0x13201dc00f1332 0x5e43c4873b0152 0x1b8c3b387ef0cae)))))))) (q (q (q (q (q (q (w 0x3540668c470d46 0x85425e840f0c86 0xb2026c0071abe 0x20f465c872d02c6) (w 0x1774027804d006e 0x357c45682170076 0x1444bd840f097a 0x21ac4a088410796)) (q (w 0x2424480801712a6 0x26641d58013004a 0x3e003801f001e 0x12f4028803d0425) (w 0x1c00b895312f6 0xeac435800f1202 0x122007c0350632 0x39a009c00f002e))) (q (q (w 0x1c0078017065a 0x9618b800e803f 0x55c07180271369 0x96c2a4803102b6) (w 0x5c0dd83630d8a 0x225c44e8038804f 0x1a9400981ab115e 0x1314013832d062e)) (q (w 0x213c007801f0b2a 0x222009c00f065a 0x165406881090542 0x84c0444027800e) (w 0x28045e58385004e 0x1fbc3fd82b5144e 0x18f42ee8d891a06 0x4c007801f0356)))) (q (q (q (w 0x1bc0074013800e 0x9c2ca8008804f 0x15ac007801f0026 0x26007832f001e) (w 0x227445284bf014d 0x213c44f8813112e 0xcb400b832f000e 0x4e0078317001e)) (q (w 0x43c1968693115d 0x4e009800f0012 0x1c844e48647084d 0x12d43c487851402) (w 0x152412d84830a16 0x3d425e84c50d8a 0x227c4528897081e 0x9400381ab109e))) (q (q (w 0x5c00981bb065e 0x3c004810f065a 0x12f40e882128013 0x227c4528897109e) (w 0xcbc00481ab000e 0xc5c007832d002e 0xca004c041001e 0x2400c400f8602)) (q (w 0x5e004802a8027 0x2400b80030d51 0x15c02580588007 0x1a440888908803f) (w 0x1aec048895312f6 0xaa400b80290322 0x66c00480031ea2 0x15400140258006))))) (q (q (q (q (w 0x254c2ee8072804f 0xc00780271332 0x7a007c017004a 0x66c001851900ea) (w 0x1d3c4ef826b1332 0x940078003189a 0x1943aa400f802e 0x5c01286bb189a)) (q (w 0x3e003800f12a6 0x2e402180b30a39 0x4007401f8006 0x9e14c800f8006) (w 0x12ec013801f1295 0xa007c00f097e 0x3c00fc86b0552 0x5c46e8a42801f))) (q (q (w 0x1b9c065869e804f 0x11c02287510b76 0xd7c0c88b4707b2 0x9c1c883871212) (w 0x357c10682f9042a 0x66c35d851900a2 0x103c4a088410006 0x5c01282bf12f6)) (q (w 0x9e003802112a6 0x13940798045185d 0x32c01181190c46 0x1ddc7098eaf0226) (w 0x1d443a989df0dce 0x7140c883d90e9e 0x9c064857b01ca 0x254c4bd82bf0bba)))) (q (q (q (w 0xc42089410042 0xc0008025002e 0x5c000886a802f 0x8471740178006) (w 0x7c0018001002e 0x4c01f8998802f 0xc000800f002e 0x2722001c1030003)) (q (w 0x122c017400f8d4e 0x1dac06d4013800e 0x16cc303875d0ea2 0x122c6908d4d0c22) (w 0x5407e869e802f 0x2ccc68885bb1d4e 0x28043b5867d05da 0x1fd410789db0eae))) (q (q (w 0x358400b87ef0ff6 0x83424582d716d2 0x25ec25c8007081e 0x22b435d80ab12a6) (w 0x24bc4a088410756 0x5600480070002 0x1aec00bc3931391 0x200fc0c90036)) (q (w 0x5600a802194b2 0x2400083290021 0x4265809a8023 0x7406780b48047) (w 0x8544d982eb1392 0xe1c6e28b4d0e9e 0x7600382d70332 0x2b42f082cf0109)))))) (q (q (q (q (w 0xd9447b850100f2 0x17e41888011018a 0x74484402581be 0x210445686bb004a) (w 0x24bc18883ab1282 0x2400880151332 0x26cc00782ea803b 0xb5c3a6874f041e)) (q (w 0x1d433340038006 0x267c1c389090666 0xc0048011125e 0x741d589411082) (w 0x26644bd840f0972 0x11fc00d802312a6 0x40038011002a 0x25ea001c0110d76))) (q (q (w 0x12e4009400f8022 0x138c2d9875d001e 0x2b5c04385fd0bbe 0x1dac3bb87a70c52) (w 0x122c3a887530eaa 0x22b40558953020a 0x66400e82bf1282 0x24008892f0006)) (q (w 0x452d8001000e 0x33c05a82ea8007 0x42c00b89bb01ae 0x24bc4cc89411082) (w 0x241d582d70022 0x8443e18586801f 0x17fc3218387024e 0x103c007800d1212)))) (q (q (q (w 0x376c12e897b0bf6 0x3ac061807b12a6 0x266400c8a79038a 0x4406e80c7125e) (w 0x2400080070006 0x1fc11b8c8c800f 0x129a006c05f00ba 0xc263807f0742)) (q (w 0x5f46ea400f8002 0x323411a8ba30202 0x8740d6800d001e 0x360008003098e) (w 0x4d42e0818300ed 0x2041d080531476 0x23c00584df0d8a 0xafc26380bf001a))) (q (q (w 0x22b458289090bba 0x24bc4cc8901000e 0x2400080030022 0x266400f80110632) (w 0x24bc1d589411082 0x600480010022 0x2400c80030009 0x400880208007)) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h30 h52 h56 h58 h59 h60 h64 h73 h92 h105 h107 h109
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472778 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R u1 Z5 1),(R u1 Z5 1)⟩,Z906,(R u106 Z1753 106),(R u56 Z2810 56)⟩,⟨⟨Z292,Z3969,Z292,Z292⟩,Z1123,(R u101 (R u71 Z2000 71) 101),Z3291⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4047 u60 60),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R (R Z1364 u28 28) u59 59),(R u106 Z2372 106),Z3469⟩,⟨⟨(R u71 Z751 71),Z4147,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1551,(R (R Z2615 u52 52) u59 59),Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,Z1822,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z3988 u20 20),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1149 7),(R u106 (R u105 Z2148 105) 106),Z3321⟩,⟨⟨Z602,Z4067,Z602,Z602⟩,(R u92 Z1432 92),(R (R Z2430 u107 107) u109 109),Z3540⟩,⟨Z778,Z1569,Z2682,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 Z1016 92),Z1870,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z389 1),Z4007,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u56 Z1198 56),(R (R Z2247 u42 42) u60 60),Z3373⟩,⟨⟨(R Z676 u30 30),(R Z4097 u60 60),(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1468 u30 30),Z2483,Z3593⟩,⟨Z804,Z1595,(R u101 Z2736 101),Z3791⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,Z1060,(R u101 Z1934 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z483,Z4027,Z483,Z483⟩,(R u57 Z1250 57),Z2332,Z3428⟩,⟨⟨(R u7 Z710 7),Z4120,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1533,(R (R Z2563 u52 52) u58 58),Z3645⟩,⟨Z873,Z1642,Z2770,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,Z910,(R u106 Z1758 106),Z2817⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3974,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1127,Z2026,Z3297⟩,⟨⟨Z551,Z4051,Z551,Z551⟩,(R u92 Z1373 92),(R Z2379 u109 109),Z3500⟩,⟨⟨Z764,Z4152,Z764,Z764⟩,Z1555,(R Z2620 u59 59),Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3913,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,(R Z1842 u52 52),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z343 7),(R Z3993 u20 20),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),Z2177,Z3326⟩,⟨⟨(R Z621 u5 5),Z4072,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1436 92),Z2439,Z3566⟩,⟨Z787,Z1579,Z2689,Z3763⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3937,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1028,(R u101 Z1896 101),(R u57 Z3118 57)⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,Z1210,(R u106 Z2263 106),Z3385⟩,⟨⟨Z682,Z4104,Z682,Z682⟩,(R Z1472 u30 30),Z2487,Z3612⟩,⟨(R u1 Z817 1),Z1604,(R u56 Z2754 56),Z3823⟩⟩,⟨⟨⟨Z261,Z3955,Z261,Z261⟩,Z1076,(R u101 Z1938 101),Z3211⟩,⟨⟨(R Z487 u73 73),Z4032,(R Z487 u73 73),(R Z487 u73 73)⟩,Z1288,Z2344,Z3436⟩,⟨⟨(R u7 Z719 7),(R Z4126 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1537,Z2580,Z3653⟩,⟨(R Z887 u20 20),Z1656,Z2786,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3898,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,Z1787,Z2845⟩,⟨⟨(R u71 Z327 71),Z3979,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1135 7),(R u56 Z2031 56),Z3306⟩,⟨⟨(R Z567 u28 28),(R Z4057 u107 107),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 Z1424 92),Z2388,Z3519⟩,⟨⟨Z770,Z4157,Z770,Z770⟩,Z1559,(R Z2643 u113 113),Z3746⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,(R u92 Z998 92),Z1852,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z362 71),(R Z3998 u20 20),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1175 71),(R (R Z2193 u41 41) u59 59),Z3333⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4077,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R u92 Z1440 92),(R Z2456 u64 64),Z3572⟩,⟨Z795,Z1583,Z2700,Z3776⟩⟩,⟨⟨⟨Z180,Z3941,Z180,Z180⟩,(R Z1044 u5 5),(R u37 Z1907 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z451,Z4017,Z451,Z451⟩,Z1222,Z2267,Z3394⟩,⟨⟨Z699,Z4109,Z699,Z699⟩,(R Z1497 u125 125),(R u57 Z2499 57),Z3616⟩,⟨(R u1 Z830 1),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2760,Z3827⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z3960 u20 20),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1100 u30 30),Z1958,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z499,Z4036,Z499,Z499⟩,(R (R Z1313 u30 30) u58 58),(R Z2352 u42 42),Z3445⟩,⟨⟨(R u7 Z725 7),Z4130,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1541,(R Z2590 u113 113),Z3663⟩,⟨Z895,Z1712,Z2798,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3902,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z938 u20 20),(R Z1814 u97 97),(R Z2856 u120 120)⟩,⟨⟨Z334,(R Z3983 u20 20),Z334,Z334⟩,(R u7 Z1143 7),(R Z2058 u120 120),(R Z3315 u120 120)⟩,⟨⟨(R Z572 u28 28),(R Z4062 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1428 92),Z2401,Z3528⟩,⟨⟨Z774,(R Z4165 u60 60),Z774,Z774⟩,Z1564,Z2675,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 Z1010 92),Z1866,(R u92 Z3098 92)⟩,⟨⟨(R u71 Z368 71),Z4002,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1186 56),Z2228,Z3341⟩,⟨⟨Z665,(R Z4087 u107 107),Z665,Z665⟩,(R u92 Z1445 92),(R Z2461 u64 64),Z3578⟩,⟨Z799,Z1590,(R u37 Z2714 37),Z3783⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,Z1051,(R u37 Z1915 37),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z462 u42 42),Z4022,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3407⟩,⟨⟨Z703,(R Z4116 u107 107),Z703,Z703⟩,Z1529,Z2541,Z3620⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2766 56),Z3831⟩⟩,⟨⟨⟨Z285,Z3964,Z285,Z285⟩,Z1111,(R u37 (R u7 Z1974 7) 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z509,(R Z4042 u107 107),Z509,Z509⟩,(R (R Z1339 u89 89) u122 122),(R u106 Z2368 106),Z3452⟩,⟨⟨(R u71 Z745 71),(R Z4142 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1545,Z2594,Z3670⟩,⟨Z902,(R Z1734 u42 42),(R Z2803 u120 120),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,Z907,(R u106 Z1755 106),(R u56 Z2811 56)⟩,⟨⟨Z293,Z3970,Z293,Z293⟩,Z1124,Z2011,Z3293⟩,⟨⟨Z546,Z4048,Z546,Z546⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2373 106),Z3488⟩,⟨⟨Z758,Z4148,Z758,Z758⟩,Z1552,(R (R Z2616 u52 52) u59 59),Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,Z1825,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z3989 u20 20),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1151,(R u106 (R u105 Z2152 105) 106),Z3322⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R u92 Z1433 92),(R (R Z2434 u107 107) u109 109),Z3545⟩,⟨Z780,Z1571,Z2683,Z3760⟩⟩,⟨⟨⟨Z141,(R Z3934 u60 60),Z141,Z141⟩,Z1019,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z392 1),(R Z4009 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u56 Z1202 56),(R u106 Z2260 106),Z3380⟩,⟨⟨(R Z678 u30 30),Z4099,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1469 u30 30),Z2484,Z3595⟩,⟨Z809,Z1597,(R u101 Z2742 101),Z3792⟩⟩,⟨⟨⟨Z190,(R Z3952 u107 107),Z190,Z190⟩,Z1064,(R u101 Z1935 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u106 Z484 106),Z4028,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u57 Z1251 57),Z2333,Z3432⟩,⟨⟨(R u7 Z713 7),Z4121,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1534,(R (R Z2565 u52 52) u58 58),Z3649⟩,⟨Z881,(R u92 Z1644 92),Z2771,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,Z912,(R Z1761 u97 97),Z2821⟩,⟨⟨(R u71 Z320 71),Z3975,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,(R u56 Z2028 56),Z3300⟩,⟨⟨Z557,Z4053,Z557,Z557⟩,(R (R Z1393 u89 89) u123 123),Z2382,Z3501⟩,⟨⟨Z765,Z4153,Z765,Z765⟩,Z1556,Z2630,Z3725⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3916,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,(R Z1843 u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z344 7),(R Z3994 u20 20),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),Z2179,Z3327⟩,⟨⟨(R Z623 u5 5),Z4073,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u92 Z1437 92),Z2442,Z3568⟩,⟨Z788,Z1580,Z2693,Z3764⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3938,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1030,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u57 Z3123 57)⟩,⟨⟨Z441,(R Z4014 u60 60),Z441,Z441⟩,Z1213,(R u106 Z2264 106),Z3386⟩,⟨⟨Z687,(R Z4106 u107 107),Z687,Z687⟩,Z1487,(R u57 Z2490 57),Z3613⟩,⟨(R u1 Z821 1),Z1606,(R u56 Z2755 56),Z3824⟩⟩,⟨⟨⟨Z262,(R Z3957 u60 60),Z262,Z262⟩,Z1080,(R u101 Z1939 101),Z3231⟩,⟨⟨Z493,Z4033,Z493,Z493⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2345,Z3437⟩,⟨⟨(R u7 Z720 7),(R Z4127 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1538,Z2586,Z3654⟩,⟨Z891,(R u37 (R u1 Z1666 1) 37),Z2788,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3899 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,Z928,Z1788,Z2847⟩,⟨⟨(R u71 Z331 71),(R Z3980 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),Z2048,Z3309⟩,⟨⟨(R Z569 u28 28),Z4058,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1425 92),Z2389,Z3521⟩,⟨⟨Z771,(R Z4159 u60 60),Z771,Z771⟩,Z1560,(R (R Z2644 u113 113) u123 123),Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3923 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 Z1001 92),Z1856,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z364 71),Z3999,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1177,(R (R Z2194 u41 41) u59 59),Z3335⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4078,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,(R u92 Z1441 92),(R Z2458 u64 64),Z3574⟩,⟨Z796,Z1586,(R u37 Z2703 37),Z3778⟩⟩,⟨⟨⟨Z181,Z3942,Z181,Z181⟩,(R Z1046 u5 5),(R u37 Z1910 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z452,Z4018,Z452,Z452⟩,Z1225,Z2268,Z3395⟩,⟨⟨Z700,(R Z4111 u60 60),Z700,Z700⟩,(R (R Z1498 u89 89) u125 125),(R u57 Z2503 57),Z3617⟩,⟨(R u65 Z840 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2762,Z3828⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3961,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1102 u30 30),(R u37 (R u7 Z1962 7) 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z500,Z4038,Z500,Z500⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2354 u42 42),Z3446⟩,⟨⟨(R u71 Z733 71),Z4131,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1542,(R (R Z2591 u113 113) u122 122),Z3665⟩,⟨Z897,Z1724,Z2799,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3903,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z940 u20 20),(R (R Z1817 u97 97) u107 107),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z335 7),(R Z3984 u20 20),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1145 7),(R Z2060 u120 120),(R Z3316 u120 120)⟩,⟨⟨(R u92 Z584 92),Z4063,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u92 Z1429 92),Z2404,Z3530⟩,⟨⟨Z775,(R Z4166 u60 60),Z775,Z775⟩,Z1565,Z2676,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 Z1011 92),Z1867,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z369 71),Z4003,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1191 56),Z2230,Z3351⟩,⟨⟨Z670,Z4089,Z670,Z670⟩,(R u92 Z1446 92),Z2470,Z3579⟩,⟨Z800,Z1591,(R u37 Z2716 37),Z3784⟩⟩,⟨⟨⟨Z186,Z3946,Z186,Z186⟩,Z1054,Z1931,Z3199⟩,⟨⟨Z477,Z4023,Z477,Z477⟩,(R u57 Z1244 57),(R u37 Z2285 37),Z3410⟩,⟨⟨Z704,(R Z4117 u107 107),Z704,Z704⟩,Z1530,Z2548,Z3633⟩,⟨Z864,(R u92 Z1633 92),(R u56 Z2767 56),Z3832⟩⟩,⟨⟨⟨Z287,Z3965,Z287,Z287⟩,Z1115,(R u101 (R u71 Z1988 71) 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,Z1341,Z2369,Z3454⟩,⟨⟨(R u71 Z746 71),(R (R Z4144 u60 60) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1546,Z2607,Z3672⟩,⟨Z903,(R Z1737 u42 42),Z2806,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R u106 Z1756 106),(R u56 Z2813 56)⟩,⟨⟨(R Z295 u69 69),(R Z3972 u107 107),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1125,(R u56 Z2023 56),Z3294⟩,⟨⟨Z547,Z4049,Z547,Z547⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2374 106),Z3489⟩,⟨⟨Z759,(R Z4150 u60 60),Z759,Z759⟩,Z1553,(R (R Z2618 u52 52) u59 59),Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,Z950,Z1831,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 Z341 7),(R (R Z3991 u20 20) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R u106 Z2154 106),Z3324⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,(R u92 Z1434 92),Z2435,Z3563⟩,⟨Z782,Z1572,Z2687,Z3761⟩⟩,⟨⟨⟨Z156,Z3935,Z156,Z156⟩,Z1023,(R u101 Z1889 101),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z398 1),Z4010,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1203 u20 20),(R u106 Z2261 106),Z3382⟩,⟨⟨Z679,Z4101,Z679,Z679⟩,(R Z1470 u30 30),Z2485,Z3596⟩,⟨Z811,Z1598,(R (R Z2748 u113 113) u125 125),Z3801⟩⟩,⟨⟨⟨Z191,Z3953,Z191,Z191⟩,Z1067,(R u101 Z1936 101),(R Z3208 u125 125)⟩,⟨⟨(R u106 Z485 106),Z4029,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u57 Z1253 57),Z2339,Z3433⟩,⟨⟨(R u7 Z714 7),Z4122,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1535,(R Z2566 u58 58),Z3651⟩,⟨Z882,(R u92 Z1645 92),Z2773,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3896,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z913,Z1765,Z2832⟩,⟨⟨(R u71 Z321 71),(R Z3977 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1129,Z2029,Z3302⟩,⟨⟨Z559,Z4054,Z559,Z559⟩,(R u92 Z1421 92),Z2383,Z3503⟩,⟨⟨Z768,(R Z4155 u60 60),Z768,Z768⟩,Z1557,(R (R Z2641 u113 113) u123 123),Z3732⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3918,(R u65 Z71 65),(R u65 Z71 65)⟩,Z964,Z1847,(R u57 Z2923 57)⟩,⟨⟨Z360,(R (R Z3996 u20 20) u60 60),Z360,Z360⟩,(R u71 Z1172 71),Z2188,Z3328⟩,⟨⟨(R Z625 u5 5),Z4074,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 Z1438 92),Z2448,Z3569⟩,⟨Z791,Z1581,(R Z2694 u120 120),Z3774⟩⟩,⟨⟨⟨Z178,Z3939,Z178,Z178⟩,Z1032,Z1905,(R u57 Z3124 57)⟩,⟨⟨Z443,Z4015,Z443,Z443⟩,Z1219,(R u106 Z2265 106),Z3388⟩,⟨⟨Z688,Z4107,Z688,Z688⟩,(R (R Z1495 u89 89) u125 125),(R u57 Z2493 57),Z3614⟩,⟨(R u1 Z823 1),Z1614,(R u56 Z2757 56),Z3825⟩⟩,⟨⟨⟨Z263,Z3958,Z263,Z263⟩,Z1089,(R u101 Z1941 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z496,Z4034,Z496,Z496⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2349,Z3439⟩,⟨⟨(R u7 Z722 7),Z4128,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1539,(R (R Z2588 u113 113) u122 122),Z3656⟩,⟨Z892,(R u37 (R u1 Z1672 1) 37),Z2796,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3900 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z1791,Z2850⟩,⟨⟨(R u71 Z332 71),(R Z3981 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),Z2052,(R Z3311 u120 120)⟩,⟨⟨(R Z570 u28 28),Z4059,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1426 92),Z2392,Z3524⟩,⟨⟨Z772,Z4160,Z772,Z772⟩,Z1562,(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3924 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1004 92),Z1857,(R u92 Z3096 92)⟩,⟨⟨(R u71 Z366 71),Z4000,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R Z2195 u59 59),Z3337⟩,⟨⟨Z652,Z4079,Z652,Z652⟩,(R u92 Z1443 92),(R Z2459 u64 64),Z3575⟩,⟨Z797,Z1588,(R u37 Z2710 37),Z3780⟩⟩,⟨⟨⟨Z183,Z3943,Z183,Z183⟩,(R Z1049 u5 5),(R u37 Z1913 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z454,Z4019,Z454,Z454⟩,(R Z1233 u120 120),Z2269,Z3397⟩,⟨⟨Z701,Z4112,Z701,Z701⟩,(R (R Z1499 u89 89) u125 125),(R u57 Z2506 57),Z3618⟩,⟨(R u65 Z843 65),(R (R Z1630 u30 30) u64 64),(R u56 Z2764 56),Z3829⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3962,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1105,(R u37 (R u7 Z1971 7) 37),Z3246⟩,⟨⟨Z503,Z4039,Z503,Z503⟩,(R u92 Z1325 92),(R u106 Z2366 106),Z3449⟩,⟨⟨(R u71 Z739 71),(R Z4140 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1543,(R (R Z2592 u113 113) u122 122),Z3666⟩,⟨Z899,Z1728,(R Z2800 u120 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3904,(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,Z1818,(R u56 Z2869 56)⟩,⟨⟨(R u7 Z336 7),(R Z3985 u20 20),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1146 7),(R Z2061 u120 120),Z3317⟩,⟨⟨Z594,Z4064,Z594,Z594⟩,(R u92 Z1430 92),Z2408,Z3531⟩,⟨⟨Z776,Z4167,Z776,Z776⟩,Z1566,Z2677,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3928,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1014 92),Z1868,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z370 71),Z4005,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,Z2232,Z3359⟩,⟨⟨(R Z673 u30 30),Z4091,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1447,Z2475,Z3589⟩,⟨Z802,Z1592,Z2722,Z3787⟩⟩,⟨⟨⟨Z187,Z3948,Z187,Z187⟩,Z1056,(R u101 Z1932 101),Z3204⟩,⟨⟨(R u106 Z479 106),Z4024,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3412⟩,⟨⟨Z705,Z4118,Z705,Z705⟩,Z1531,Z2551,Z3635⟩,⟨Z869,(R u92 Z1638 92),(R u56 Z2768 56),Z3833⟩⟩,⟨⟨⟨Z289,Z3966,Z289,Z289⟩,Z1120,(R u101 (R u71 Z1997 71) 101),(R Z3262 u123 123)⟩,⟨⟨Z515,Z4044,Z515,Z515⟩,Z1358,Z2370,Z3456⟩,⟨⟨(R u71 Z748 71),(R Z4145 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1547,Z2610,Z3674⟩,⟨Z904,(R u106 Z1749 106),(R u56 Z2807 56),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,Z909,Z1757,(R u56 Z2815 56)⟩,⟨⟨(R Z296 u69 69),Z3973,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1126,(R u56 Z2025 56),Z3296⟩,⟨⟨Z548,Z4050,Z548,Z548⟩,(R u92 Z1372 92),Z2375,Z3491⟩,⟨⟨Z761,Z4151,Z761,Z761⟩,Z1554,(R (R Z2619 u52 52) u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z952,(R Z1839 u52 52),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z342 7),(R Z3992 u20 20),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),(R (R u106 Z2169 106) u122 122),Z3325⟩,⟨⟨Z618,(R Z4071 u107 107),Z618,Z618⟩,(R u92 Z1435 92),Z2437,Z3564⟩,⟨Z785,Z1577,Z2688,Z3762⟩⟩,⟨⟨⟨Z159,Z3936,Z159,Z159⟩,Z1025,(R u101 Z1892 101),(R u57 Z3117 57)⟩,⟨⟨(R Z410 u41 41),Z4011,(R Z410 u41 41),(R Z410 u41 41)⟩,Z1209,(R u106 Z2262 106),Z3384⟩,⟨⟨Z680,Z4103,Z680,Z680⟩,(R Z1471 u30 30),Z2486,Z3610⟩,⟨(R u1 Z814 1),Z1600,Z2753,Z3805⟩⟩,⟨⟨⟨Z247,Z3954,Z247,Z247⟩,(R Z1072 u69 69),(R u101 Z1937 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u106 Z486 106),(R Z4031 u60 60),(R u106 Z486 106),(R u106 Z486 106)⟩,(R u57 Z1254 57),Z2343,Z3434⟩,⟨⟨(R u7 Z716 7),Z4123,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1536,(R (R Z2567 u52 52) u58 58),Z3652⟩,⟨Z884,(R u92 Z1651 92),Z2784,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,Z916,Z1773,Z2843⟩,⟨⟨(R u71 Z322 71),Z3978,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1132 7),(R u56 Z2030 56),Z3303⟩,⟨⟨Z561,Z4055,Z561,Z561⟩,(R u92 Z1422 92),Z2385,Z3505⟩,⟨⟨Z769,Z4156,Z769,Z769⟩,Z1558,(R (R Z2642 u113 113) u123 123),Z3743⟩⟩,⟨⟨⟨Z87,Z3919,Z87,Z87⟩,Z966,Z1850,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z361 71),(R Z3997 u20 20),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1174 71),(R (R Z2191 u41 41) u59 59),Z3331⟩,⟨⟨Z628,(R Z4076 u60 60),Z628,Z628⟩,(R u92 Z1439 92),Z2450,Z3570⟩,⟨Z794,Z1582,(R Z2696 u120 120),Z3775⟩⟩,⟨⟨⟨Z179,(R Z3940 u20 20),Z179,Z179⟩,Z1041,(R u37 Z1906 37),Z3158⟩,⟨⟨Z446,Z4016,Z446,Z446⟩,Z1220,Z2266,Z3390⟩,⟨⟨Z690,Z4108,Z690,Z690⟩,(R (R Z1496 u89 89) u125 125),(R u57 Z2497 57),Z3615⟩,⟨(R u1 Z827 1),(R (R Z1627 u28 28) u30 30),Z2758,Z3826⟩⟩,⟨⟨⟨Z264,Z3959,Z264,Z264⟩,(R Z1098 u30 30),Z1957,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z497,Z4035,Z497,Z497⟩,(R (R Z1312 u28 28) u58 58),(R Z2351 u42 42),Z3443⟩,⟨⟨(R u7 Z723 7),Z4129,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1540,(R (R Z2589 u113 113) u122 122),Z3660⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2797,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3901,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,(R (R Z1813 u97 97) u107 107),(R Z2855 u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3982 u20 20),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1141 7),Z2055,(R Z3314 u120 120)⟩,⟨⟨(R Z571 u28 28),Z4060,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u92 Z1427 92),Z2394,Z3525⟩,⟨⟨Z773,Z4161,Z773,Z773⟩,Z1563,(R (R Z2646 u113 113) u123 123),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 Z1005 92),Z1865,(R u92 Z3097 92)⟩,⟨⟨(R u71 Z367 71),Z4001,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1184,Z2223,Z3339⟩,⟨⟨Z653,Z4082,Z653,Z653⟩,(R u92 Z1444 92),(R Z2460 u64 64),Z3577⟩,⟨Z798,Z1589,(R u37 Z2712 37),Z3782⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,Z1050,(R u37 Z1914 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z457,Z4020,Z457,Z457⟩,(R u57 Z1239 57),(R Z2274 u107 107),Z3401⟩,⟨⟨Z702,Z4113,Z702,Z702⟩,Z1528,Z2511,Z3619⟩,⟨(R u65 Z849 65),(R (R Z1631 u28 28) u64 64),(R u56 Z2765 56),Z3830⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3963,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1109,(R u37 (R u7 Z1973 7) 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,(R u92 Z1326 92),(R u106 Z2367 106),Z3451⟩,⟨⟨(R u71 Z742 71),(R Z4141 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1544,(R Z2593 u122 122),Z3668⟩,⟨Z901,Z1731,(R Z2802 u120 120),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,Z1819,(R u56 Z2875 56)⟩,⟨⟨(R u7 Z337 7),(R Z3987 u20 20),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1148 7),(R u106 (R u105 Z2145 105) 106),Z3319⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,(R u92 Z1431 92),Z2418,Z3534⟩,⟨Z777,Z1568,Z2681,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3930,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1015,Z1869,(R u57 Z3110 57)⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,(R u56 Z1197 56),Z2241,Z3372⟩,⟨⟨(R Z675 u30 30),Z4093,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1461,Z2482,Z3591⟩,⟨Z803,Z1594,(R u101 Z2729 101),Z3789⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,Z1058,(R u101 Z1933 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u106 Z481 106),(R Z4026 u107 107),(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1248 57),Z2329,Z3415⟩,⟨⟨(R u7 Z707 7),Z4119,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1532,(R (R Z2562 u52 52) u58 58),Z3644⟩,⟨Z871,(R u92 Z1639 92),(R u56 Z2769 56),Z3835⟩⟩,⟨⟨⟨Z290,Z3968,Z290,Z290⟩,Z1121,(R u101 (R u71 Z1999 71) 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4045,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R (R Z1363 u28 28) u59 59),Z2371,Z3458⟩,⟨⟨(R u71 Z749 71),(R Z4146 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1548,Z2613,Z3716⟩,⟨Z905,(R u106 Z1752 106),(R u56 Z2808 56),Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
