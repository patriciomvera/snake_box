import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2471599 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109963645616186) (lf 155653) (lf 155653)) (lf 123708011454609) (lf 1581121) (lf 7315742821)) (node (lf 774704907479523460) (lf 8486322024707295297670) (lf 876621) (lf 140754603065534)) (node (lf 99516339626117) (lf 12819226791) (lf 48384350666774) (lf 3326271)) (node (lf 121506572230805) (lf 101717107974297) (lf 9445746397716005191888) (lf 125354526933016))) (node (node (node (lf 11074084997) (lf 13422420040) (lf 11074084997) (lf 11074084997)) (lf 55528894275619) (lf 1153027620231119008) (lf 7449960495)) (node (lf 1302663) (lf 8560081976655523119240) (lf 5167947789) (lf 3326211)) (node (lf 10256777044239291965458) (lf 106114751766697) (lf 123709622395033) (lf 3178833)) (node (lf 4228112407) (lf 549473243359494170) (lf 59380406698020) (lf 139648446742556))) (node (node (node (lf 40133852209157) (lf 17047347326) (lf 40133852209157) (lf 40133852209157)) (lf 125905692598437) (lf 125907840311429) (lf 7382859856)) (node (lf 11879456909) (lf 1053944579064430763) (lf 1712335) (lf 3195157)) (node (lf 88520954929289) (lf 1482805) (lf 15101304989) (lf 3309935)) (node (lf 53328528793629) (lf 35738356211743) (lf 60480052543526) (lf 12483657786))) (node (node (lf 110511187435657) (lf 56628540203047) (lf 396360752573235268) (lf 8255135803)) (node (lf 15944596496403) (lf 3288719403) (lf 123709085524113) (lf 3227941)) (node (lf 10404368998033204142098) (lf 34638307581975) (lf 123160269275294) (lf 1106006)) (node (lf 87046201075363972919820304) (lf 106115691405471) (lf 128108541542568) (lf 12080300084)))) (node (node (node (node (lf 1335431) (lf 123157785346106) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 35738289045536) (lf 7315693645)) (node (lf 918828892453707908) (lf 26940786647049) (lf 1486246157188972620) (lf 141304358772929)) (node (lf 810733705035423876) (lf 1450033) (lf 6510288983) (lf 3227973)) (node (lf 8117288054694580748428) (lf 106115288703145) (lf 9445746397715736690848) (lf 11544002588))) (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (lf 55528894275589) (lf 1613893) (lf 69826438324327)) (node (lf 1695919) (lf 1400875) (lf 15906513101) (lf 3227913)) (node (lf 1253401) (lf 797232803100295312) (lf 8255168603) (lf 3277149)) (node (lf 10805829783) (lf 105015911211163) (lf 128108474179749) (lf 102265856147496))) (node (node (node (lf 40134926016521) (lf 17046683734) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499013) (lf 56630687899719) (lf 1007715)) (node (lf 14026940553) (lf 95119232770189) (lf 1712209) (lf 3211543)) (node (lf 119307280490633) (lf 29140413874196) (lf 1826911) (lf 3219847)) (node (lf 18143888220177) (lf 34638576148527) (lf 128108608413863) (lf 1695916))) (node (node (lf 7379382255801213173892) (lf 96218610196643) (lf 396360752573218824) (lf 999516)) (node (lf 29139004497941) (lf 4228243499) (lf 1810649) (lf 3227943)) (node (lf 10604478619) (lf 34088551759894) (lf 53332690051105) (lf 17046757502)) (node (lf 106113677910169) (lf 140200686117047) (lf 7449976939) (lf 139650057355316)))) (node (node (node (node (lf 2483101701) (lf 109964048269376) (lf 2483101701) (lf 2483101701)) (lf 6644097059) (lf 141300197744825) (lf 130307497500845)) (node (lf 385055) (lf 26391030824968) (lf 15705161932) (lf 3162371)) (node (lf 47830433718291) (lf 35737416572945) (lf 5973401625) (lf 3260743)) (node (lf 990879889489035404) (lf 864792845495992488) (lf 6778806307) (lf 105563585773596))) (node (node (node (lf 7231862348606289805445) (lf 1695830) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 95119098552483) (lf 11953940561512800755716) (lf 140203773485231)) (node (lf 3288473609) (lf 102815948431523) (lf 14832738445) (lf 3326221)) (node (lf 18143619751945) (lf 3959857203) (lf 53332555816989) (lf 3277151)) (node (lf 12819095707) (lf 12550750362) (lf 129757741613220) (lf 13892911144))) (node (node (node (lf 9740205152083120300036) (lf 126459138850916) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8412490009117514285188) (lf 113263121064070) (lf 1040507)) (node (lf 7674638256168252833928) (lf 130303739076749) (lf 6510223433) (lf 3195163)) (node (lf 7969714099905612644488) (lf 12349513892) (lf 53332690001951) (lf 1409159)) (node (lf 53328528777233) (lf 69823216705567) (lf 127558852591782) (lf 15436447846))) (node (node (lf 86321394720901) (lf 127005338443943) (lf 128106595131529) (lf 69827243663423)) (node (lf 10182836931262867980292) (lf 7449600047) (lf 1613973) (lf 3244331)) (node (lf 51129237069845) (lf 855785096552431766) (lf 436900847076180000) (lf 98966247473176)) (node (lf 106113677893785) (lf 105015911309471) (lf 7449960547) (lf 12214460470)))) (node (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (lf 93469629776035) (lf 141300197695665) (lf 130307430383788)) (node (lf 1187975) (lf 128105521160359) (lf 7315529805) (lf 3252619)) (node (lf 47832446984211) (lf 11215908654132681310224) (lf 5973286937) (lf 3244363)) (node (lf 4228128799) (lf 864792845361676440) (lf 1876069) (lf 10469687324))) (node (node (node (lf 1630343) (lf 15302516836) (lf 1630343) (lf 1630343)) (lf 125905692565667) (lf 13490495621) (lf 7449976913)) (node (lf 5436219409) (lf 129204361715875) (lf 663631) (lf 3260687)) (node (lf 396334361072549896) (lf 3691405347) (lf 6510321693) (lf 3309923)) (node (lf 14966841503) (lf 35738356244527) (lf 61029808365607) (lf 126455112319016))) (node (node (lf 92919001325701) (lf 30239724216359) (lf 40136939708425) (lf 8523833451)) (node (lf 1812127763) (lf 1062946280693907596) (lf 101553310987325458780586000) (lf 3178785)) (node (lf 7969822190145161560200) (lf 1499191) (lf 105784551419033653416149022) (lf 12886007872)) (node (lf 53330676293657) (lf 96114251527134608856825886) (lf 128108608659625) (lf 105565196386356))) (node (node (lf 112711552868493) (lf 127005875298467) (lf 8560262138234951729288) (lf 69827176415294)) (node (lf 10537345173) (lf 16040468655) (lf 48934106488855) (lf 3211583)) (node (lf 414348759850500108) (lf 855785096552431766) (lf 141302345490649) (lf 109961363914776)) (node (lf 123708011454621) (lf 140200551833775) (lf 15906726059) (lf 125356540198966))))) (node (node (node (node (node (lf 286739) (lf 12482895930) (lf 286739) (lf 286739)) (lf 8264866511433774596240) (lf 35738356162593) (lf 893035)) (node (lf 918820095555379332) (lf 1384489) (lf 745551) (lf 140754602934462)) (node (lf 10537312389) (lf 16040452263) (lf 423386749323493398) (lf 3350935)) (node (lf 121506572230797) (lf 106115288719529) (lf 8302034753247350751392) (lf 126454038577176))) (node (node (node (lf 13221568645) (lf 13893173320) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 1153027620231053472) (lf 8523735143)) (node (lf 1433735) (lf 8560118005452542083208) (lf 7315628109) (lf 3350935)) (node (lf 100615985504407) (lf 97318390276241) (lf 123159866572952) (lf 3211601)) (node (lf 6375596055) (lf 549473243359428634) (lf 55531914428452) (lf 11544100904))) (node (node (node (lf 40134925950981) (lf 15033172054) (lf 40134925950981) (lf 40134925950981)) (lf 99517145063557) (lf 15369543813) (lf 7382859824)) (node (lf 14026940557) (lf 1053944579064422562) (lf 1695943) (lf 3227925)) (node (lf 119307817394327) (lf 29140480991253) (lf 123709890863261) (lf 3342703)) (node (lf 35736342749209) (lf 69823350956087) (lf 56631426072614) (lf 12886310976))) (node (node (lf 110512261177481) (lf 10846928735012546469922) (lf 360328107062231048) (lf 8255283293)) (node (lf 29138736029715) (lf 3288719399) (lf 1008921229322191048) (lf 3309861)) (node (lf 10404369013426501156891) (lf 34088551858214) (lf 139652943691934) (lf 15033491552)) (node (lf 88521357631641) (lf 140200686117051) (lf 128108541313192) (lf 123157382692916)))) (node (node (node (node (lf 10872733828) (lf 125356808634426) (lf 10872733828) (lf 10872733828)) (lf 2617548835) (lf 4362469408) (lf 893005)) (node (lf 253969) (lf 26391030841380) (lf 1695949) (lf 17249059040)) (node (lf 1237015) (lf 35737416622121) (lf 53332287348761) (lf 3342661)) (node (lf 990879889489084564) (lf 106115288703129) (lf 9445746396616225063072) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 126457259802696) (lf 11074183301) (lf 11074183301)) (lf 10773132748219717271556) (lf 55530505183301) (lf 69826438291503)) (node (lf 927837191354318982) (lf 1342130966160039970) (lf 14027432077) (lf 3293449)) (node (lf 18143619768341) (lf 864788446912544912) (lf 6376087579) (lf 3342685)) (node (lf 12819112095) (lf 12752216234) (lf 129757943210180) (lf 105564391079976))) (node (node (node (lf 40134926082057) (lf 125359358771296) (lf 40134926082057) (lf 40134926082057)) (lf 125906229502117) (lf 1468220762757857351) (lf 1007667)) (node (lf 11879587985) (lf 130303739125925) (lf 53331750395977) (lf 3227927)) (node (lf 119309428007061) (lf 3557064724) (lf 53332690034775) (lf 10201653272)) (node (lf 35736342732825) (lf 34638576148511) (lf 130857454854342) (lf 1409110))) (node (node (lf 7379454313395251101828) (lf 100616656707747) (lf 128107132035269) (lf 8188166236)) (node (lf 29138736029701) (lf 7449468971) (lf 1777861) (lf 3309863)) (node (lf 12483543195) (lf 105015777091751) (lf 53332689952801) (lf 85772107743256)) (node (lf 123705863954585) (lf 140200686117039) (lf 7315742819) (lf 102266795671606)))) (node (node (node (node (lf 4630585349) (lf 12885549120) (lf 4630585349) (lf 4630585349)) (lf 11208532131) (lf 141300197744817) (lf 130307833233612)) (node (lf 647199) (lf 128104447402149) (lf 1679437) (lf 3187075)) (node (lf 30238650343447) (lf 4362477609) (lf 6510288969) (lf 3342663)) (node (lf 1302559) (lf 864792845495992472) (lf 7181492323) (lf 109961632350236))) (node (node (node (lf 1122439) (lf 15033172047) (lf 1122439) (lf 1122439)) (lf 99517145063587) (lf 1459221259950268420) (lf 140203773452463)) (node (lf 5435957257) (lf 129204227498147) (lf 15906480269) (lf 3162383)) (node (lf 144128933447761928) (lf 3557187619) (lf 6241869853) (lf 3318163)) (node (lf 14966579355) (lf 104466155389082) (lf 1062977070777794724) (lf 11274993704))) (node (node (node (lf 84122371432581) (lf 139653278580836) (lf 84122371432581) (lf 84122371432581)) (lf 1368103) (lf 1035941177416278150) (lf 1007723)) (node (lf 1543675923) (lf 792728653582860428) (lf 53331750363153) (lf 3244315)) (node (lf 7969822190145161576596) (lf 12349513876) (lf 69825498701855) (lf 12080701492)) (node (lf 53330676293661) (lf 69823216672815) (lf 1071984270166769830) (lf 17047060606))) (node (node (lf 95117487743109) (lf 127005875314855) (lf 8560262142083443769540) (lf 69826438225983)) (node (lf 10182836931263069331460) (lf 11879702699) (lf 14832836805) (lf 3309867)) (node (lf 51129505521685) (lf 104465954168998) (lf 436900847076114464) (lf 100065759117336)) (node (lf 123705863938201) (lf 140200551866551) (lf 8255299691) (lf 13893025846)))) (node (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 141300197695649) (lf 1957999)) (node (lf 1302673) (lf 128104984289445) (lf 5436448781) (lf 3260675)) (node (lf 47832447049751) (lf 97318524526761) (lf 15101272265) (lf 3260747)) (node (lf 6375612447) (lf 1531963) (lf 59930162520101) (lf 123155772080156))) (node (node (node (lf 1122313) (lf 15435874383) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 125907571875973) (lf 7449976881)) (node (lf 2951695242168969035784) (lf 129205167055019) (lf 647239) (lf 3293455)) (node (lf 396334361072533512) (lf 3691405331) (lf 6241755165) (lf 3342691)) (node (lf 1318945) (lf 35738356244511) (lf 56631493189671) (lf 139649252048936))) (node (node (lf 110511187370117) (lf 56628003282983) (lf 44535120453641) (lf 8523833435)) (node (lf 3422740499) (lf 1062944631225090188) (lf 123709085556937) (lf 3244321)) (node (lf 1269787) (lf 34638307680295) (lf 105785658228184424664121374) (lf 13422878792)) (node (lf 53330676293649) (lf 96114251522628260181950494) (lf 128108608430249) (lf 109963242962996))) (node (node (lf 95118293049477) (lf 127005875364007) (lf 8560262142083443769480) (lf 69826371108926)) (node (lf 99516071190661) (lf 11745452199) (lf 52232641372183) (lf 3244351)) (node (lf 88521223397525) (lf 104465886920854) (lf 141302345490641) (lf 13892780056)) (node (lf 106113677861009) (lf 140200551833759) (lf 16040943787) (lf 126456051843126))))) (node (node (node (node (node (lf 141839281831940) (lf 13893058618) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624773776) (lf 4362584112) (lf 7315742821)) (node (lf 918828891648401540) (lf 26940786663461) (lf 876623) (lf 1153061708313116862)) (node (lf 12147990677) (lf 16040583343) (lf 1777753) (lf 3178821)) (node (lf 121506840682637) (lf 106115288719513) (lf 9445746397716005191840) (lf 139648178307096))) (node (node (node (lf 10000375941) (lf 13422477384) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 9445602264933327044768) (lf 7449927727)) (node (lf 1433759) (lf 8560118009301034123400) (lf 14027432133) (lf 3178761)) (node (lf 86871620378758) (lf 106114751766673) (lf 6376104027) (lf 3244369)) (node (lf 6375858207) (lf 549471593488007194) (lf 59380406452260) (lf 98967321215016))) (node (node (node (lf 22541666230281) (lf 15301640278) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 1026932878649892996) (lf 7382630448)) (node (lf 10805715081) (lf 97318390292645) (lf 1827023) (lf 3277077)) (node (lf 101715094462601) (lf 3557179428) (lf 14832738461) (lf 3252619)) (node (lf 53328528793625) (lf 69823350956079) (lf 60480052314150) (lf 13423181896))) (node (node (lf 110512261243017) (lf 10847144907794660253730) (lf 396356904081195016) (lf 8188166236)) (node (lf 29139004465171) (lf 4228259887) (lf 941365585509941392) (lf 3326245)) (node (lf 10404369013426501148690) (lf 34088551858198) (lf 1843297) (lf 15301927012)) (node (lf 106113677910173) (lf 106115691372719) (lf 128108407095464) (lf 125356405981236)))) (node (node (node (node (lf 1089541) (lf 126456320278586) (lf 1089541) (lf 1089541)) (lf 2885984291) (lf 106115691389105) (lf 7315693645)) (node (lf 385041) (lf 22542538801160) (lf 1925325) (lf 17249059008)) (node (lf 17044108140563) (lf 3288719401) (lf 5973401673) (lf 3211591)) (node (lf 990879889489084556) (lf 101716973658265) (lf 6913040483) (lf 100066027552796))) (node (node (node (lf 13221666949) (lf 139651399532616) (lf 13221666949) (lf 13221666949)) (lf 10773348921001831055364) (lf 55530236715013) (lf 110621361574202983892762670)) (node (lf 1187857) (lf 96218878664867) (lf 13758931085) (lf 3326217)) (node (lf 13745439023113) (lf 864788446912512144) (lf 1810525) (lf 3211615)) (node (lf 14966595743) (lf 12752216218) (lf 129757943210148) (lf 109962437656616))) (node (node (node (lf 9740061028098951421956) (lf 126458870415456) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 125905692565637) (lf 1468229558850879559) (lf 811059)) (node (lf 14027071633) (lf 130303739125901) (lf 5436448841) (lf 3277079)) (node (lf 119309428072601) (lf 101716973625493) (lf 69825498701915) (lf 10470088732)) (node (lf 53328528777241) (lf 69823216705591) (lf 130857454854310) (lf 15033794656))) (node (node (lf 1155085) (lf 127004935774371) (lf 114912455598217) (lf 884828)) (node (lf 29139004465157) (lf 4228243495) (lf 1777813) (lf 3326247)) (node (lf 1286173) (lf 105015777091735) (lf 53332555735073) (lf 92369177608216)) (node (lf 123708011454623) (lf 140200686117023) (lf 8255283307) (lf 105565330604086)))) (node (node (node (node (lf 1409392645) (lf 13893107776) (lf 1409392645) (lf 1409392645)) (lf 11476967587) (lf 141300197744801) (lf 130307833233580)) (node (lf 647215) (lf 128104984289447) (lf 5436448837) (lf 3195139)) (node (lf 47830836387863) (lf 3288670225) (lf 53332287234073) (lf 3162443)) (node (lf 2214846491) (lf 833265998702641304) (lf 6913024035) (lf 10469629980))) (node (node (node (lf 1237127) (lf 15034081376) (lf 1237127) (lf 1237127)) (lf 125905424130211) (lf 13758963909) (lf 1076488969238724782)) (node (lf 3288604689) (lf 129205167038635) (lf 8707854109071898083468) (lf 3211535)) (node (lf 396334361072549908) (lf 3557187603) (lf 6510321741) (lf 3342687)) (node (lf 12819095703) (lf 1564735) (lf 1892455) (lf 123156577386536))) (node (node (node (lf 92918464454789) (lf 139653412798566) (lf 92918464454789) (lf 92918464454789)) (lf 30239321546787) (lf 126457663250566) (lf 1007707)) (node (lf 1812111379) (lf 1062946280693907620) (lf 5436416017) (lf 3277083)) (node (lf 7969822186296669536392) (lf 101167217803412) (lf 69825364451415) (lf 12214919222)) (node (lf 35736342700049) (lf 69823216672799) (lf 130857387475110) (lf 100067638165556))) (node (node (lf 95118293082253) (lf 100617059360931) (lf 7969930299079227113608) (lf 69827176546398)) (node (lf 86321931657349) (lf 11879702695) (lf 14832672917) (lf 3326251)) (node (lf 3394345040695296950284) (lf 104465954168982) (lf 436900846807679008) (lf 102264782405656)) (node (lf 106113677893777) (lf 140200551866543) (lf 7449960491) (lf 12214517814)))) (node (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (lf 29139809902627) (lf 869299194036617376) (lf 7449960551)) (node (lf 1433745) (lf 6789194545579406164104) (lf 6241755205) (lf 3285391)) (node (lf 10256632915856673923090) (lf 106114751783085) (lf 15101272217) (lf 3293515)) (node (lf 2080595991) (lf 279255615845777434) (lf 59930162274341) (lf 125354795368476))) (node (node (node (lf 22541129293829) (lf 15436734566) (lf 22541129293829) (lf 22541129293829)) (lf 99517413531813) (lf 15369609413) (lf 7449747505)) (node (lf 9731940489) (lf 129205167022243) (lf 778319) (lf 3326223)) (node (lf 84122774184073) (lf 3959840803) (lf 12839366271999406604316) (lf 3211631)) (node (lf 18144022470681) (lf 69823350956091) (lf 61029808136231) (lf 12081004596))) (node (node (lf 110512261111941) (lf 56628540153895) (lf 44535120437257) (lf 8523833403)) (node (lf 225194276496244755) (lf 1062946280693858444) (lf 114912724066449) (lf 3178789)) (node (lf 32437539397651) (lf 34638307680279) (lf 105785658223678075989245982) (lf 1105999)) (node (lf 87045020344130017658339344) (lf 106115691405495) (lf 128108474212521) (lf 12080242740))) (node (node (lf 112710479093893) (lf 6715398561535624495238) (lf 647245) (lf 141304358756543)) (node (lf 10268876933) (lf 12819226795) (lf 51682952798278) (lf 3277119)) (node (lf 88521223397517) (lf 106115288719541) (lf 141302345474265) (lf 10201251864)) (node (lf 123705863905425) (lf 9371810785588751483038) (lf 130857723322538) (lf 139650191573046))))) (node (node (node (node (node (lf 1106053) (lf 12482953274) (lf 1106053) (lf 1106053)) (lf 8265006124671624741008) (lf 4362584096) (lf 893029)) (node (lf 918828892453732493) (lf 22542605918217) (lf 876635) (lf 140203706269886)) (node (lf 12147925125) (lf 8781505959783715651750) (lf 53332287348809) (lf 3195205)) (node (lf 720662262378037388) (lf 101717107875993) (lf 9445746397716005126304) (lf 92369446043676))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 55528088969221) (lf 1153027619828400288) (lf 8523735087)) (node (lf 1695903) (lf 8560118009301034107016) (lf 14832771277) (lf 3211529)) (node (lf 100066162565254) (lf 106114751733905) (lf 6241869851) (lf 3342673)) (node (lf 10805829787) (lf 4501284809600976371738) (lf 130307766132933) (lf 100066832859176))) (node (node (node (lf 40133852274697) (lf 15435874390) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130181) (lf 1630279) (lf 7248412720)) (node (lf 11879456905) (lf 97318390292621) (lf 1958095) (lf 3326229)) (node (lf 119307280507017) (lf 3557179412) (lf 123160135041180) (lf 3187075)) (node (lf 53330676293663) (lf 69823350956063) (lf 131407277777063) (lf 1409103))) (node (node (lf 6198790635083801870468) (lf 10847144912193109418018) (lf 396360752573235208) (lf 999532)) (node (lf 15944596496389) (lf 7449485359) (lf 1008921229322190992) (lf 3211559)) (node (lf 102815008792731) (lf 30239925518358) (lf 53332690051153) (lf 15436144742)) (node (lf 123705863954589) (lf 106115691372703) (lf 1925227) (lf 126455917625396)))) (node (node (node (node (lf 1409359877) (lf 139650460008506) (lf 1409359877) (lf 1409359877)) (lf 6644080675) (lf 106115691389089) (lf 130307900350637)) (node (lf 647185) (lf 26391030841352) (lf 1925327) (lf 17248813248)) (node (lf 30238247673875) (lf 4362477615) (lf 48934106505241) (lf 3227975)) (node (lf 990878240020267148) (lf 106115288604825) (lf 7181475939) (lf 102265050841116))) (node (node (node (lf 13221798021) (lf 704591) (lf 13221798021) (lf 13221798021)) (lf 10773348927598900822020) (lf 1459208065542299652) (lf 140203773485287)) (node (lf 2214731785) (lf 102816082665643) (lf 15906611405) (lf 3178765)) (node (lf 18143619768329) (lf 3691421747) (lf 6510321755) (lf 3244383)) (node (lf 10671579287) (lf 104466155389082) (lf 127558718357668) (lf 11274936360))) (node (node (node (lf 9740205143287027277828) (lf 139653010145376) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 125906229436549) (lf 1468229559387799623) (lf 8188084274)) (node (lf 14027202705) (lf 130304007577765) (lf 6510223437) (lf 3326231)) (node (lf 6789122479188201341064) (lf 101167217803412) (lf 69825498701911) (lf 11275395112)) (node (lf 35736342732817) (lf 69823216705583) (lf 1071984270166769830) (lf 15302230116))) (node (node (lf 1207006482650996740) (lf 100617059377319) (lf 128107668906181) (lf 2089087)) (node (lf 10182728842672787832836) (lf 7449468967) (lf 1810629) (lf 3195179)) (node (lf 18143888236565) (lf 105015642742935) (lf 436900847076180048) (lf 11543969816)) (node (lf 88521223381137) (lf 105015911309487) (lf 7315742763) (lf 109963377180726)))) (node (node (node (node (lf 2483200005) (lf 12885606464) (lf 2483200005) (lf 2483200005)) (lf 11476983971) (lf 106115288670369) (lf 130307833036972)) (node (lf 1216014783430770704) (lf 101716168335497) (lf 6241787981) (lf 3227907)) (node (lf 47832447000599) (lf 4362477585) (lf 6510288921) (lf 3195211)) (node (lf 2214846487) (lf 864792845495894168) (lf 13060772241828668530722) (lf 13892812828))) (node (node (node (lf 1368199) (lf 15301640271) (lf 1368199) (lf 1368199)) (lf 99517413499043) (lf 15369576645) (lf 1144045712696787118)) (node (lf 5436088337) (lf 102816082649251) (lf 1695823) (lf 3244303)) (node (lf 396330512580509704) (lf 3959873587) (lf 53332555702301) (lf 3228003)) (node (lf 14966579351) (lf 35738356244535) (lf 61029808365639) (lf 125355600674856))) (node (node (lf 110510650499205) (lf 56627600613411) (lf 1646665) (lf 1007675)) (node (lf 3422724115) (lf 8707655931444491223180) (lf 6510223377) (lf 3326235)) (node (lf 7969822190145161576584) (lf 12148048020) (lf 69825364418591) (lf 12483354682)) (node (lf 53328528744465) (lf 96111964126363120197550110) (lf 128108608659657) (lf 102266661453876))) (node (node (lf 112710479126669) (lf 127005338427555) (lf 8560226109437932765320) (lf 69827176546366)) (node (lf 99516339658901) (lf 12819243183) (lf 120960776175764) (lf 3178801)) (node (lf 414348759850500116) (lf 101167352037526) (lf 436899747296051232) (lf 105563317338136)) (node (lf 123705863938193) (lf 140200551866527) (lf 16040960235) (lf 123157516910646)))) (node (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 55528088969251) (lf 1153027620231119024) (lf 8523735147)) (node (lf 1695889) (lf 8560118009301034123428) (lf 7315497029) (lf 3293443)) (node (lf 10256777031044749778962) (lf 106114751783081) (lf 14564270233) (lf 3342667)) (node (lf 4228112411) (lf 549473243359494186) (lf 59380406698052) (lf 126454307012636))) (node (node (node (lf 22541666164741) (lf 17046683727) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 13758931077) (lf 7315529777)) (node (lf 10805715085) (lf 1053937981860438178) (lf 909391) (lf 3178773)) (node (lf 101715094462613) (lf 3959840787) (lf 15101305037) (lf 3285391)) (node (lf 35736342749213) (lf 35738356211759) (lf 60480052543558) (lf 12215222326))) (node (node (lf 92919001391241) (lf 56628540137507) (lf 48933703852041) (lf 8255266875)) (node (lf 1220629) (lf 1433647) (lf 123709085556881) (lf 3195173)) (node (lf 50031738724379) (lf 30239992635415) (lf 140202833862815) (lf 1695879)) (node (lf 87046200935750735069642768) (lf 106115691405487) (lf 128108541542600) (lf 13893009460))) (node (node (lf 112711552966797) (lf 8486285992611741450374) (lf 745549) (lf 140754603065566)) (node (lf 12147957909) (lf 16040452267) (lf 51682952798230) (lf 3309887)) (node (lf 121506840682651) (lf 101717107974313) (lf 123709622460577) (lf 123155503644696)) (node (lf 123708011454617) (lf 9371810785588483047582) (lf 1941613) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x215e3fa85090fed 0x216628485170ef9 0x216e421850d104d 0x216c28485131049) (w 0x14c42a5857090b7 0x133c29b857690bb 0x46c2a884fe90bf 0x98431285c090c3)) (q (w 0x45c285850090c7 0x219e121800a90cb 0x1704434c64d06c5 0x8cc433486b84ba) (w 0x7dc0f380aa90cf 0x21be1d482d890db 0x1bde35987470ded 0x21c600286a30d41))) (q (q (w 0x1c62439c6570ccd 0x1424486970e8a 0x21de197834690eb 0x1a5a43cc3310689) (w 0x1a6600286978d32 0x25c34a87490d69 0xe2420f487b800a 0xb6410a82c290fb)) (q (w 0xcc41a3487f85ba 0x220e0ec84069103 0x2aa442c2250689 0xa02443c1ed0402) (w 0x14e42b84889842e 0x25c35186bc9117 0xb7235ec7130d47 0x14b4336488d80ea)))) (q (q (q (w 0x17043268366911f 0x224e08283569123 0x14435987470d49 0xec09c4895812e) (w 0x226610d85ac912f 0xd5244dc21b054d 0x8d4005489d81fe 0x22862ff8666913f)) (q (w 0x101a451c5111049 0x93c00548a58376 0x9742e048a78476 0x22ae0e5840a9153) (w 0x1732456c54f09fd 0x13bc2d848af8bb2 0x22ce221800a9163 0xe8245ac3130811))) (q (q (w 0x110c2d848b782b6 0x22ee03682dc9173 0xd4245ec0ff06a5 0x13c42d848bf8496) (w 0xddc0da81249183 0x1d2438b48c386e6 0x231604b84890d6a 0x5a2463c3cd0cf1)) (q (w 0x229c1ab48c98366 0x23362dc86769197 0x233e1c5838d0f55 0x234607f851f02a9) (w 0x212a469c0ff09ed 0x16aa46ac81b03fe 0x1d5c00548d78bba 0x236e3ac800a91b3))))) (q (q (q (q (w 0x16ba46ec4370b55 0x23862ee88df886e 0x1774471c2410b5d 0x1d2437748e5886e) (w 0x239e3a8800a8ddf 0xa72474c7530015 0x23ae190823d0712 0x942368c7490da1)) (q (w 0x7fc0a848ed842a 0x23c621b85b091df 0xd42479c3e30759 0xc7c05548f58466) (w 0xc7c13782a491ef 0x23ee1f2837091f3 0x2aa47ec26b06ed 0x240617b88ff8356))) (q (q (w 0x23ea481c26b06e1 0xf8405548fb84de 0x8f41c78350920b 0x24261f48680920f) (w 0xd22485c58d0b45 0x9ac14e490d865e 0x2446109800a921f 0xd52489c6570cd1)) (q (w 0x24561c680ff10ce 0xa8a388c73f0e21 0x8dc1a8491784e6 0x246e11b83569233) (w 0xa8a48ec90d0f4d 0xbf4055491f846a 0x248e1da83ac9243 0x2aa492c2b105a9)))) (q (q (q (w 0xf741ba492784de 0xa9410982a69253 0xfac1f680aa9257 0x24be2848816925b) (w 0x14ae29585270ae5 0x94c498c2a90431 0x13da499c363073e 0x3e40a84935886e)) (q (w 0xfbc1b849378a3e 0xfd41d5493984de 0xdd249ec2af1277 0x6ac490493f87e6) (w 0x24860d383ad0762 0x24124a0c54f0cf1 0x7cc0a8490587be 0x25161e6881e9287))) (q (q (w 0x251e1fa83f70155 0x1a0a4a4c24506a9 0xfbc1d5494b8abe 0x253e058840a929b) (w 0x86238bc7170911 0x17fc2d5495184d2 0x188c3204953886e 0x2536157894c92ab)) (q (w 0x255e0b383f10759 0x19a24acc94d0156 0x17fc16c495b8c96 0x257e314867492bb) (w 0x20624b0c3cd06c9 0x19e24b1c1f103e6 0x19741cf49658c96 0x25a62c685c092cf)))))) (q (q (q (q (q (w 0x25ae23280b308c1 0x25b62f485f10b3d 0x11424b7c6510ccd 0x1a524b8c4550bb6) (w 0x16342d049738e92 0x1a4c38a848892eb 0x1c561f586808d27 0x25de02d843908f1)) (q (w 0x11ca4bcc2350b59 0xf0c2024473886e 0x25f610d834492f7 0x16ba4bfc1230155) (w 0x237a4c0c2470886 0x1d1c35f49838bae 0x261600280ef0d22 0x1bf24c3c6070ccd))) (q (q (w 0xf6c4c4c6b90e7e 0xf741d6498b812e 0x263e12e828c931b 0x26462d086490ccd) (w 0x21224c9c5d9053d 0x9741b14995822e 0x26662688466932f 0x16824bcc5d912f1)) (q (w 0x16ba4cdc66b0c92 0x146409b499d8876 0x6bc0b5499f8096 0xbec10b82c29343) (w 0x269603f82dc9347 0x1a76244869d0e35 0x10f42d8471b8e52 0x269e13583728e53)))) (q (q (q (w 0x10720a0c1410539 0xaa41d249a98612 0x26b603f81909357 0x62a4d7c5d90b59) (w 0x12c09d49b182d6 0x26d61da83729367 0xa424dbc3130815 0x72c20349b98076)) (q (w 0x26f638c84889377 0x16c24dfc4d10aed 0x92c1ab49c1895a 0x9141c483509387) (w 0x271e0e9840a938b 0xb024e4c27306e5 0x1fc16d49cb85e6 0x273e0d9816a939b))) (q (q (w 0x25a4e8c10506a5 0x14544df46b58d6a 0x27560e6857693a7 0xc6618c86f7012d) (w 0x2aa37bc6070b3d 0x170a4ebc325063a 0x7d448249d98892 0x277608b836493b7)) (q (w 0xa3a461c26b1185 0x43c43d49df84a6 0xcbc1a249e18226 0x277e01d89de93c7) (w 0x27962c9859510e9 0x1a24f3c21b0539 0x19b2238c02308e2 0x9bc1b949e98c0e))))) (q (q (q (q (w 0x27b632b898693d7 0xddc1ba830111fd 0x27be269846691ff 0x27c62a0851b09ed) (w 0x27ce42785091091 0xd9a4fac3b713b9 0x89414849f7865e 0x1c7e38f848893f3)) (q (w 0x19a24fdc389069d 0x27fe32b89fd8a72 0x271a500c52309ed 0xe0c47d4a038626) (w 0x1aa63a286a891f7 0x4da502c10b0a01 0x1d143844a07822e 0x1d1c34880048e13))) (q (q (w 0x1d40f781909413 0x283632886789417 0xd1a507c54b09f9 0x18c1524a1192b6) (w 0x285615882189427 0x285e11882b105a5 0x2aa50cc5fb057d 0x194433447578eae)) (q (w 0x287626886469437 0x2aa50fc05f01a1 0x23da510c3f907f6 0xf9405548f7864e) (w 0x42c27f43e587ce 0x289630d86769447 0xdd41b98123124d 0x131c26185d2924f)))) (q (q (q (w 0x289e19788848ba7 0x108a514c38f084d 0x153c4034a2b87c6 0x265a516c809101e) (w 0x8943e74a2f865e 0x28ce1ca841c9463 0x25a35cc73f0d71 0x28d61ec89899312)) (q (w 0x1b7a51bc30d062a 0x8b437386df8e92 0x131426085889473 0x252e344894a9477) (w 0x1b6251ec62f0d01 0x77451fc6b30e8e 0x28fc04b4a41812e 0x290e30d8640947f))) (q (q (w 0x29162ab85551189 0x1a12523c9a102a1 0x5a41d64a4987c6 0x29362fb86809497) (w 0x293e3b682250f01 0xeaa528c6510cd5 0x1940ac4a53856a 0x1d5e402875694ab)) (q (w 0x295e01a803706e1 0xdc1bd4a598156 0x12c416c4a5b806a 0x123415f4a5d895e) (w 0xea61d482d294bf 0x58400286970da5 0x298615982188d2f 0x1cea531c2b10755))))))) (q (q (q (q (q (q (w 0x142cb86a10e06 0x42c12983668d43 0x1a443a386dc94cb 0x1682348c005045a) (w 0x32c4804a678c9a 0x29a62a486869203 0x165c38c87450e6d 0x15414e47198912)) (q (w 0x1a5634a800494d7 0xf5a536c11706cd 0x69418a89899312 0x190c18686750c86) (w 0x88c34c4a6f8cee 0x1a1a538c3350666 0x25cc3644a738c36 0x1ae404b4973800a))) (q (q (w 0x29d608b84fe8d73 0xfa453bc6890849 0x29ee311896894f3 0x5a253ec6891455) (w 0xbfc50c41818302 0x158626285609433 0x18da2b1c4c50ac5 0xdc1404637898e)) (q (w 0x9f601b827c8503 0x9fa31ac4c70c69 0xbec444427f806e 0x49e01a81269113) (w 0x138a092c0350249 0x130427344e38982 0x139626084e489cf 0x19a034c03300d1)))) (q (q (q (w 0xcc03540678066 0x11c6019847080d7 0x136253fc3f30d0d 0x12f42ad44d98972) (w 0x156625e85588ab7 0x18b22aec4bd0ab9 0xe0c47c462d897e 0x258619b896091f3)) (q (w 0x24824bbc51f12ed 0xe1c4934921814e 0x28de1898a36924f 0x124a5c3e31295) (w 0x1a7c002469b8d36 0x1a7e35b8096800b 0x25a359c6b3012d 0x1c7424440978d76))) (q (q (w 0x1ade39d85968913 0x165a35dc7370b2d 0x1d1c35945978e72 0x1b063a486c08d67) (w 0x1a52383c7490e0d 0x1d2438b46958e92 0x1c3e3a2870e8e2f 0x1b2a361c7450d85)) (q (w 0x1d1437046cb8e8a 0x1ba63a286e88dc3 0x1a6a35dc7450d75 0x1ccc355469b8e7e) (w 0x1639980048d57 0x122204bc733012d 0x1c0c35644898e66 0x1ac638186b08d5b))))) (q (q (q (q (w 0x1b3a363c7030d8d 0x1c0c36b46cf8e06 0x1b9638186e48daf 0x1bd2376c7030dd9) (w 0x1c0c38046f58e06 0x112e25d844a8e03 0x113a226c4bb0899 0x1d7c005444f8976)) (q (w 0x114e26184528e07 0x1152228c4c308a1 0xdc44444558986 0x1cce01c800a8e3b) (w 0x124239bc75d0015 0x130c4b847398ebe 0x1cfe3ad800a8e77 0x2a3a2c74f0015))) (q (q (w 0x1d9400547478ed2 0x1d363a6800a8e93 0x2a444c7670015 0x1d5400549718ec2) (w 0x2a0e3a5800a9503 0x2482542c7630015 0x144c4df49218142 0x205415a8490950f)) (q (w 0x26f4306822c9513 0x2a2e50486990dba 0x2aa041c0290105 0x2a3615782b10e06) (w 0xd92547c32f06c5 0x8943ce4a91865e 0x49c0a74a938f0e 0x14ec32989bc952b)))) (q (q (q (w 0x2a5e33686670a66 0x24140558167075d 0x2a6e30387b69533 0x2a6254ec58f0c9d) (w 0x34254fc31d064a 0xfcc1d54aa180aa 0xccc19a86989547 0xb341658030954b)) (q (w 0x136c29f84b4859b 0xfcc1d94aa7886a 0x145c28987789553 0x1dfc28c88269557) (w 0x14643be4aad9556 0x228c3bc4aaf8a1a 0x146441648a3955e 0x14643b94aaf8f0a))) (q (q (w 0x14443bf4ab18fde 0x25c242cc8591086 0xb72559ca830a22 0x2ad6221802f0c26) (w 0x2ade190838f0839 0x10744eb812306e9 0x86255cc3dd070a 0x2aee158823104d6)) (q (w 0x2966191831b14b1 0x2af62c5867d0b05 0x17f255fc73710f5 0xa5c0a94ac18c5e) (w 0x94c1b3810b02a2 0xc3c30188c4852f 0x2b16419887a9587 0x49a563c07505a5)))))) (q (q (q (q (q (w 0x74c0bb4ac9835e 0x9641b14acb8a72 0x1af42274acd866e 0x9544f04acf8976) (w 0x2b4e08b881695a3 0x1562566c3c91599 0x96456845598e62 0x12c28a899895a3)) (q (w 0x2b5e45b818a95ab 0x2b6600286f30555 0x133c4624adb8bea 0x2b7e01f828c95bb) (w 0x4ec09a804513c1 0x2b8e025829095c3 0x114572c1d70275 0x15342a988c495cf))) (q (q (w 0x2bae2c685c295d3 0x1c3c2264aed84ba 0x188c33b4aef8d3e 0x2bce223846095e3) (w 0x190a57ac61f0e2d 0xbe431a4af78c36 0x1744181863695f3 0x19745784afb8b96)) (q (w 0x2bfe3f9849095fb 0x2c060ec81cb0f35 0xdcc1bb81b50249 0x2c162fb86349607) (w 0xddc06f810b026d 0xa3c10d825306aa 0x1f7c2484b078522 0x19741de89409613)))) (q (q (q (w 0xf141e3869e9617 0x2c3e2ea883c961b 0xdea588c8150921 0x275a589c2530216) (w 0x2c56213842107ce 0x26ea58bc16b0311 0xf4433c4b19877a 0x18042c785a09637)) (q (w 0x2c7e3118674963b 0x19e2590c3bd15f9 0x18244de4b23877a 0x2c96124834e8c13) (w 0x19da593c7b10921 0x19741e78b298c4e 0x190c2678af49657 0x154c58d4af58c8e))) (q (q (w 0x135c05d4b2d8cba 0x19d2597c045062a 0x782598c4bf097a 0x66c33c41e1947e) (w 0x68c58d4b338332 0x75c5974b1b8cba 0xc440ea8408965f 0x2ccc58d8134966b)) (q (w 0xee42024b378cba 0xeec2034b398616 0xc241454b3b8386 0x212c12587cc967b) (w 0x12e425e8574967f 0xbbc2ce828a9683 0x2d0e18686450c8e 0xbc4145859d0c85))))) (q (q (q (q (w 0xd4a2cec30d05da 0x12c1464b4586fa 0xa2c008828e968f 0x2d2e0e984069693) (w 0x1ad25a6c3310741 0x2bd63238af509ae 0x4ea5a7c1d10aed 0x4d25a8c04503aa)) (q (w 0xdf41a84b538342 0x87e10f85a096ab 0x2d5e1ea83d30d69 0x108a5acc3130f85) (w 0x1141484b5b8612 0x1140e4813a96bb 0x2d86189840496bf 0xfa41b94b63877a))) (q (q (w 0x2d9e39e862c96cb 0x190a5b4c3cb06c9 0x99c14746218c42 0xa44105828e96d7) (w 0x2dbe0e1840696db 0x1a7a5b8c07b0061 0xdf42104b7383aa 0xcdc1b24b7587d2)) (q (w 0xd8c568836496ef 0x223644683e496f3 0x23125bdc8371189 0x164410f4b7d8f8e) (w 0x12e425f8640843f 0x6840ce83a696ff 0x2e0e096828c9703 0x92c5c2c23b11cd)))) (q (q (q (w 0xdf41a88b87849e 0x2e2e05b86469713 0x14f25c6c60b0cc9 0x83c327471b8e36) (w 0x2e460258464971f 0x2e4e0e281130271 0x2e5618881d50815 0xe941cf819f02c1)) (q (w 0x2e661e68676972f 0x1a1a5cdc337132d 0x87434a4b9d8c5e 0x10725d0c6b5173f) (w 0xbc4462488d911a 0x1bbe37786b49747 0x10125d2c07b0321 0x23125d3c30b078a))) (q (q (w 0x2ca638b8b571652 0x2ea64de85910d31 0x2da2310c30d0c41 0x167a5b4c3370226) (w 0x18b43224bab8b1e 0x6560ca83a0975b 0xa2a5d7c22f0519 0x193a5d8c2ef05ce)) (q (w 0x101a19ec33d0b22 0x24b20cac3bb032a 0x16462108427064a 0x2312496c0750321) (w 0xf2434f4bb39066 0x17c43274bb58796 0x2ee618988aa976f 0x2eee3cf81011111)))))))) (q (q (q (q (q (q (q (w 0x9f25c2c24f1709 0x153c33a43038606 0x2efe12e828e977b 0xd5a5e0c6310d01) (w 0x45c1b44bc381fe 0x10bc38386a6978b 0xce419d8694978f 0x454088887a9793)) (q (w 0x2f3615e82189797 0x25fa5e7c38106ed 0xf941b9837504f6 0x192c33b497f870a) (w 0x2f4e074834697a3 0x2f5601f80e70275 0x16fc12d86bd0895 0x1c3c4de46bd8b82))) (q (q (w 0x88c5d04bd78896 0x2f6611e83509743 0x2f6e19783c306c9 0xd225eec217057d) (w 0xbec5ee4bdf8452 0x2f86386844a97bb 0x71c2034be38d2a 0x1faa5f3c3c117cb)) (q (w 0x9144fd4be98cae 0x8e4126800a97d7 0x2fbe0e6813497db 0x16b25f8c37f1185) (w 0x11244034bf38472 0x2fde189897a97eb 0x143c5fcc4490a01 0x9745364bfb822e)))) (q (q (q (w 0x2ffe193842697fb 0x7642054c0183ea 0x301610d83549807 0x1582603c4d10c89) (w 0x302633f86810372 0x25d22b9c1d30ae5 0x142c27f4c0b844a 0x135c56e4c0d822e)) (q (w 0x303e32d867495bb 0xd4a608c3090539 0x196c4624c1381ee 0x305e0ed840a982b) (w 0x182260cc42d1549 0xc3c20446018c02 0x196460a4609878a 0x306e22485c4982b))) (q (q (w 0x2bd456e84a30add 0x189c30f865b118a 0x19ec4a081c703b6 0x19242df4c1d8812) (w 0x13442ba4c1f95e2 0x308e4eb841e9843 0xdea612c21b06ad 0x644c24c2784f2)) (q (w 0x30ae32486649853 0x261a616c52d0cd1 0x92c1aa4c2f8ca2 0x11242334c3181fe) (w 0x30d6069811c9867 0x30ca61bc6250c89 0x171261cc04909aa 0x7344454c3b84a6))))) (q (q (q (q (w 0x25562688954987b 0x29c61a58a71068d 0x30fe313861f1189 0x199a620c651163d) (w 0x2b0c4628c438ca6 0x180c6214c45861e 0xf141e388c49887 0x31262aa8b1e988f)) (q (w 0x13dc10d80df0695 0xa2a625c4371306 0x8942d24c4d844a 0x31460668474989f) (w 0x26f2629caa50c9d 0x30ac2cf4c558c0a 0x7941f28c2298af 0x6a41ba4c2383ea))) (q (q (w 0x302e3038c0a98b3 0xd1a62dca670689 0x1a7c34a8aa501c6 0x3ac5524c5d8d6a) (w 0xd1262fc34b068a 0x19242cf4c618666 0x15442a588c498c7 0x305e1888c1698cb)) (q (w 0x2f9c1df81db1189 0x1692633c4050816 0x15a45064c698c0e 0xd8c142834498d7) (w 0x31be29789bc98db 0x31c633486670946 0x31ce29a860b0cd9 0x14bc63ac6550cd1)))) (q (q (q (w 0x31e629684f698ef 0x19b263dc60b1189 0x3e427b4c7d8a5e 0xcbc636840498ff) (w 0x3206325866698db 0x1ad2641cbc906cd 0x9541b34c859792 0x32261438136990f)) (q (w 0x322e12c825510f5 0x1c5a646c1d70271 0x156a647c52f0a6a 0x11242814c918e5a) (w 0x32560cd84fe9927 0xc5c561c60b1585 0x326604e8068992f 0x326e4de820b0d31))) (q (q (w 0x19a433686551585 0x14bc29a8c449587 0xd12561c3c11586 0x166c3274c9d8416) (w 0x328622484fc993f 0x328e05980af0ae9 0x10ca631cc630ccd 0x2cc3234ca58026)) (q (w 0x9141a84ca78162 0x7d40f280aa9953 0xd1c07286949957 0x32be1108698995b) (w 0x32c61a2864d0b45 0x694659c4ff100d 0x3941a34cb58342 0x8a45528cac996f)))))) (q (q (q (q (q (w 0x19344424cad8442 0xb9c17185c09973 0x32f607286989977 0x1a7a65fc6e90d3d) (w 0x15dc2b880b9034a 0x6a40aa4cc185ca 0x6ec2054cc382b2 0xe1c0918156998b)) (q (w 0x332618b840a998f 0xe1c48b4ccb839e 0x1c563198714922f 0x14e4666c95b0689) (w 0x2824382842e999f 0x14c42a6856e99a3 0x14cc29d8c5499a7 0x256c34c8c558cce))) (q (q (w 0x394076864b0666 0x315266ac34b068a 0x3156325895b154a 0x26f466bc53318e9) (w 0x1a6454b860d0c0a 0x8a462a834701ca 0x31564018cd50442 0x284266cc5630b09)) (q (w 0x337629c8cdb81d2 0xde266fc53913d1 0xf9405583798246 0x33861c78327063e) (w 0x15ba5d4c58f1751 0x94c14e4ce389a2 0x14c42a6857099cb 0x194c30286668a63)))) (q (q (q (w 0xcd4071834899cf 0x646684ce9844a 0xd9a675cce90692 0x2fec3ed4c899912) (w 0x33b63ea87e10ee2 0x8ec1a84cef8fce 0x270625989c099e3 0x33ce17e83010431)) (q (w 0x19d267ac3c30cf1 0x11242a785bf0c92 0x33e6017800a99ef 0x174267dc7970921) (w 0x33f612382350e66 0xa8a67fc65113f9 0x114a680c29f018e 0x7c0ab44538b92))) (q (q (w 0x1ac0ab45c982a6 0x341613c83769a07 0x341e07580410275 0x342607c851f09ed) (w 0x21ea685c1af0249 0x100c1cf820d05c2 0x181c4ba4d0d83b6 0x2bf61e68afc9a1f)) (q (w 0x1a1a688ccab0839 0x90c3a34d139432 0x91446f4d158466 0x34663288af09a2f) (w 0x346e02e8247054d 0x34761e2862b0ced 0xc9c05581af1319 0xdd41b9826f1a22))))) (q (q (q (q (w 0x10ec23b4d1187ba 0x342c1ba4d1f80ba 0x15411f82a69a43 0x17fc2d64d238646) (w 0x9bc1fc83729a4b 0xa7c680832a9a4f 0x34a6083800a8657 0x34ae01a803706ed)) (q (w 0x2a0a608c21b1821 0x11243be4d2d820e 0x34c61f986809a5f 0xdca699c6510ce9) (w 0x13f20dac377036a 0x10b443a4d358a9e 0x339c6384d378856 0x34ee2c689d89a73))) (q (q (w 0x15da69ec4d30ae9 0x173269fc4d303b6 0x188c67b4d4184da 0x108418f8caa99ef) (w 0x33dc3f04d43883e 0x3486690898c9a8b 0xdca6a3c10311d1 0xdca6a4c26f07de)) (q (w 0x1a41514d4b87ba 0xe42284d4d9a02 0x353e67b87b288a3 0xf926a8c5d90ba1) (w 0x2f5a6a9cd431802 0x29aa5ebc54f0a9a 0x9cc6a84a6b847e 0xec410a82be9aab)))) (q (q (q (w 0x5fc0b44d5787be 0xb2c1d680d1096a 0x1cc0178021058a 0x356625284e4858b) (w 0x12426a2cd450fb5 0x8a42d14d5b9082 0x49c0ab4d5d885a 0x19b26afc09b00be)) (q (w 0x8dc3a34d618bfe 0x2e6e1db8b9a9ac7 0xd1c1a280ed173d 0x35962688460973f) (w 0x2fba6b3c3b7080d 0xec2285c1170a16 0x330c0934bef856a 0x35ae12183549ad3))) (q (q (w 0xfc6424d6d81f6 0x85c13f4c85808a 0xee40ed869e9adf 0x1d1a6b8c4050816) (w 0x11526b9c19100f6 0xe439d44558072 0x20e25680828e77 0x1242229c03708a5)) (q (w 0x1f242484d75900a 0x248604d89209aef 0x347a68dc5dd1a35 0xc8c5354d1f8bba) (w 0x2f4e1988bd294d7 0x345a6bcc30d186d 0x244614d178bba 0x33f62ec8cfc9187))))))) (q (q (q (q (q (q (w 0x231247fcd2b11fd 0x20fc4624d7b8f2a 0x312632d8c489afb 0x34426a9c3831aa5) (w 0x12f45eb4d118706 0x2ba625e8ae897af 0x3192522c4bd1489 0x12e456e4c65897a)) (q (w 0x30fe25f8c3e95bb 0x330255ac0291569 0x2cc45944cc19682 0x311618b8c449653) (w 0x3072537cb3114dd 0x123430c4c1d8a9e 0x245f846158c2a 0x2ad621f8ab48c33))) (q (q (w 0x28525f8c0451919 0x18442d84a158462 0x28fe51f81de9aff 0x1a626c0c38506e9) (w 0xff26c1c223043a 0x6d41b9821905fa 0x183429788c49b0b 0x1944673896f0cd2)) (q (w 0x183429a866c9b0f 0x1ae436681209b13 0x36361128a8a9b17 0x8dc6c7c2491501) (w 0x364e15782d29b23 0xd5a15dc2bb0755 0x12c3f74d95849e 0xaee1ef82ba9b2f)))) (q (q (q (w 0x19d26ccc0450271 0xb726cdc67905e2 0x92c4494d9d80f6 0x3686293871a9b3f) (w 0x1efa6d1c69918e1 0x129427b4d919b22 0x369e1ef83ae9b4b 0x99a6d4c3e30755)) (q (w 0xc3421686950dce 0xa344ba85a5043e 0xd5a6d5c04b15c6 0x36b60828d919b22) (w 0x153433a86390add 0xc345744daf8cb6 0x71434f4db1862a 0x1fdc59785771686))) (q (q (w 0x1a644f884a1092a 0x3ac21487ef19d6 0x87c6278dab01be 0x181c5338ce90692) (w 0x36b43ea82250fe2 0x36ac24e8cea8943 0x299c674821f189e 0x12846d687d5044a)) (q (w 0x3b455244a18c0e 0xd141888b0d14cf 0x2d0e20584070696 0xd8a675c48d0a8d) (w 0x2fc0424dab879a 0x27ba6d6c18b031e 0xc4c5a449ef8092 0x36ce25f86b50d2a))))) (q (q (q (q (w 0x36d6634834b0fc9 0x12426dbcd0f0f71 0x8dc4494db98c22 0x36f60d880aa9b77) (w 0x8c456383b119e6 0x17f26dfc2b10012 0xffc679830505a2 0x251c1d881b112b2)) (q (w 0x1fc03a8491120a 0x2772168c2b10012 0x183c6dc4dc1865e 0x370e15883b09b73) (w 0x1ed26e2c6511281 0x18443944dc78626 0xdb456447298472 0x2ac063815102b2))) (q (q (w 0x31e0d8890105ee 0xb6a6e4c3130f49 0x2aa6e5c2391b72 0x8c450b832319e6) (w 0x1f64605881a99e7 0x1eda6e6c81d1817 0x22d440e4db79b6e 0x37466db8d191b9f)) (q (w 0x37446e9cb61103d 0x36de0dd83b51b6e 0x302e6e78b611815 0x1e946e7c9e30f4d) (w 0xed46db83f31816 0xb4c10d89db0376 0x372c6dd89011b7e 0x276e00482b105a2)))) (q (q (q (w 0x192432885a110a5 0x282c2968c0b8cca 0x2414213839501f2 0x37326dbc3dd1b52) (w 0x25d43dc4dbf96c2 0x36fe1da8dbf0f6e 0x36de6df89d71b6d 0x206a6e6c5450969)) (q (w 0x181c3db8dd196c2 0x17fc16c8a9f076a 0x2415882d11b96 0x241588dcb1b6e) (w 0xb444ed8dc30362 0x8946e84db79b76 0xda40cb8db29bab 0x21ac431825d0676))) (q (q (w 0x10241f987d5132e 0x1f9c68c858d0fd2 0xed46ea87e50fb2 0x36cc20287aa9b67) (w 0x2a7c05580ad076a 0x86c169830905ee 0xac46e582091b6e 0xb446e181b10012)) (q (w 0x370c0d88cf31b76 0x370a679c2d10012 0x285c19182f71b7a 0x6426d9c2d10012) (w 0x1a342a08abd09da 0x6c405580cf0d1e 0x240417b8a9f1b86 0x33cc00482b105a2)))))) (q (q (q (q (q (w 0x1dcc25087f89b6f 0x33bc48e88a3121a 0x13b42b1858309c2 0x64407c80df0a82) (w 0x36a4482868b0a82 0x17fc10d8dbf07ba 0x36ec6db82d905a6 0x33cc00482b11b96)) (q (w 0x276c6e181b11b66 0x86c2d044a185a2 0x13b616c82d30bfe 0x1012250c4a114c5) (w 0x1eac1d5891d876a 0x373a4edc309153e 0x25bc3dd4cef9546 0xb4c2ff821b19de))) (q (q (w 0x36ec3d282b105b2 0x276e00482b113b6 0x298a677c26d1429 0x3e450542d185a2) (w 0x4bc33287710a5a 0xd8c1b4828f0c96 0x33ce3ea87d90812 0x313440d8c6d0ff1)) (q (w 0x370c0d880ab19e6 0xb6c1848a9f0bfe 0x84c13b827905a6 0x241588dcb04a6) (w 0x33bc16889db1b76 0x9de53183b50942 0xffa679c5450321 0x36d21ffc3991606)))) (q (q (q (w 0x2b0424884b50852 0x37c07c818107fe 0xffe0d882190436 0x206c6d9c60714a1) (w 0x12426dacb61103e 0x14b42a28db51582 0x33c1da83ff0322 0xbdc6e181b10156)) (q (w 0x372c54f82cf1202 0xb444ed8dbb0012 0x9dc10c8a6319de 0x642167c2b10942) (w 0x302c48680df0a5a 0xf7448287fd03ea 0x2de44c242f79b52 0x2a4462780d30032))) (q (q (w 0x204c3f6832f121a 0x251c0568dd116c2 0x5b417b8dd31546 0xb642ff83b50412) (w 0x9dc10c821b059e 0x241588dcb14c6 0x128467782d113b6 0xb3c16c85ff12de)) (q (w 0x34217bc2b105a2 0x102426481bb1372 0x251c3ec83130c8e 0xbdc4b787e91b52) (w 0x86c16c85ff076a 0xb3c53182770432 0x128467789db1b76 0x9de00482b105a2))))) (q (q (q (q (w 0xb3e34a872309b1 0xdca168c9731869 0x4fe13c8c27027e 0xa3a17bc3b514c5) (w 0x8943f3412f825e 0x181c42843ff90a2 0x25ce26886408943 0x26e60da8d490155)) (q (w 0x276e60089051a85 0x36aa560c0df10ed 0x14e467d4c01866e 0x122c0ff81f1106a) (w 0x43c1b34c0b891e 0x131c5244c4f8676 0x41c3814a49898a 0x224c67d4d4386ae))) (q (q (w 0x36d629c866c9b57 0x1a1a6dbc37f06a1 0x24741b94dbd876a 0x370e1da8dc49b7f) (w 0x372e19783c306c5 0x2f626e7c0d306cd 0xfa43424dd186fe 0x35d453f88409ba7)) (q (w 0x122c26386570ca2 0x26f26eac48f098a 0xcc43274cbd997a 0x9fc1bd4dd78cba) (w 0x28ee0ff8a3a9bb3 0x28ea6edc5ff12dd 0x374a51dc77b0a3a 0x17526e9c4c5098e)))) (q (q (q (w 0x9243814ddd84a6 0x4145a24ddf846e 0x378e075834a9bc3 0x27ea6f2cd5d1309) (w 0x9416e49fb847a 0x8fc6ce4de7847e 0x37a612e83689b3b 0xb7416a807b1519)) (q (w 0x37b66ee883c9bd7 0x37be1da899706c6 0x37c626284c71b79 0xc2448e4df39082) (w 0x37d62f5864e923b 0x1c0a6fbc3811179 0x20c26fcc24d0472 0xe1c4d34dfb93ba))) (q (q (w 0x37fe12d828e9bfb 0xd52700c38106a5 0x93c3814e038702 0x85c13e4e058476) (w 0x382607b834e9c0f 0x9446878213161d 0x86c26184c71072 0x382e2968a1a961f)) (q (w 0x1c0c03d80f50321 0x52e0a583509c1b 0x3802707c33706c5 0x32fc1334e1181ee) (w 0x299e533834a997f 0x1682709c16d02d1 0x107270ac2251972 0xe2c45e4e1783e2))))))))) (q (q (q (q (q (q (q (q (w 0x377c6ab83ac9c33 0xe2c609835102d2 0xa426abc0a7091e 0x29441ab821b0c76) (w 0x32142c3852d0302 0x20c46e28557106a 0x13042628411081e 0x1fcc6fd84b7014e)) (q (w 0x194433b8627141a 0x377c3e44181876a 0xf8c420818106a2 0x20520c0c77b07ba) (w 0xed40c08e1b96c2 0x8546ef82be8303 0x224c70ec0a9091e 0x60405381690756))) (q (q (w 0xcbc6de8dfa8303 0x13142638a7f0fe6 0x387c4b788409c3f 0x38863bd81810fbe) (w 0x119c0d28a45159d 0x18ec31f86770cea 0x12c1478315061a 0x94c2eb88230a32)) (q (w 0x123c26385d515f6 0x182c42086510986 0x181c41c85b50c06 0x10ec2d84afb8ef6) (w 0x181c41c85ff0e06 0x16cc22187029c47 0x181c41c8e230bc6 0x2bc2711c2830bfe)))) (q (q (q (w 0x2bec41e8e2305ee 0x2bee328866f0f92 0x1f243038df91071 0x2bec70f88409c47) (w 0x6043ef877b1c46 0x83456c41819c42 0x5aa70fc0eb15f7 0x21020c0c0a70302)) (q (w 0xba456c4e218d0e 0x388e1cd816a85d3 0x38741d54e25814e 0x122c7128d7506ae) (w 0x38760c080f7091e 0x38946ba8d571c35 0x355e0c0848f0916 0x355e6ab83b51c39))) (q (q (w 0x13142638a7f1591 0x123c2458e251aea 0x5642be81909c37 0x1c0c01d807b01ea) (w 0xdcc1298279051e 0xbb460d84d89c3b 0x1bfc39083d7011a 0x182c30184890d26)) (q (w 0x29bc32281a50aaa 0x20f43118af1163e 0xca42b288311c3a 0x108420e868b0612) (w 0x27c20081f1070a 0x60414184b70152 0x29fc4208dd506b2 0x38946ba84c7098a))))) (q (q (q (q (w 0x37aa1ebc48f0916 0x181c41c87c91bf2 0x27c196896f0bfe 0xa0c3af80a9014e) (w 0x1bfc1ee83d68dff 0x13142638a7f1082 0x123c2458e251aea 0x22e4531870287af)) (q (w 0x17fc30388391bf2 0x123c2458e251aea 0x14b45318e0c9bd7 0x38946ba8deb0cca) (w 0x6040f8848f0916 0x131c34388410ca2 0x2e926f5c7c9098a 0x54c34787030afa))) (q (q (w 0x386c34280df14c6 0x102c42088770376 0x205437f83910626 0xa0c26284c71bd6) (w 0x1f241eb87f30302 0x38946ba8d570fbe 0x2a3a0c0c48f0916 0x6041da8a2f1bda)) (q (w 0x355c3ef83d70fe6 0x1a1a0c0c4c3098e 0x35d426284c707c6 0x5a21ebc48f0916) (w 0x19b20c0c0a70302 0x2c3a2bec60b0a76 0x2d540158ddf1c0a 0x32f237fc283168a)))) (q (q (q (w 0x368a587c4b719ae 0x7e43bd883501c6 0x2c3c67d818b1816 0x37c10e82230a5a) (w 0x180c44083451226 0x123c24586670c16 0x2c3e1988181096e 0x1bfc3ef898d100a)) (q (w 0x388237fcdd50302 0x131c5b08b63076a 0x2d8e37f8815098a 0x2d8c6ba892316c1) (w 0x20540c0848f0916 0x6041d646ff8dfe 0xcbc26184c71bde 0x2c3a491c6ff0fe6))) (q (q (w 0x248e49188050cae 0x1bd40ae82ab0749 0x335c4de871f0d32 0x310c5668337096e) (w 0x1bfc3f986670c16 0x123c2458dab0cae 0x20e46fc89230fbe 0x195c33387c90c0e)) (q (w 0x1a1420c83528917 0xb6c42083b5004a 0xb0c600836305aa 0x131c10482550e06) (w 0x1f7c054848f098a 0x1fcc40283371246 0x20e46fc85ff0dfe 0x20a587c7c90c0e)))))) (q (q (q (q (q (w 0x1a1420c887f1126 0x37ec1da83cd1082 0x33c41c585b10ef6 0x2c3c245800d0e06) (w 0x181c41c87c91bf2 0x131426386670bfe 0x1f7c054809f091e 0x201419b86571246)) (q (w 0xec2245c6ff0fe6 0x350a0c0c48b0302 0x1f7c6ef81810562 0x6063e4848b1246) (w 0xc4c5b0897b1be5 0x1bfc3f98181102a 0x122e10583668303 0x21ea37fcdf10809))) (q (q (w 0x34c0cb87038416 0x12dc2038a91151e 0x278c43b8df1002e 0x1fcc37f830f062e) (w 0x21ee26384c514fe 0x13143468e0b0b0d 0x174a491c8410982 0x30bc41c45d38bb2)) (q (w 0x130c1398d51161f 0x20e25b1c1810f62 0x2a3c30382530ba6 0x20f45b187f312de) (w 0x19440c087b115e2 0x174e3ef887b1082 0x76c462852f1435 0x12dc0dd8923106a)))) (q (q (q (w 0x325a491c8410802 0x2c7c20586690a4a 0x180c4918651096e 0x20f44b788410c16) (w 0xf143f9884116c6 0x21042e983c3078e 0x21022e9c7df10f6 0x21ee2e988051642)) (q (w 0xe842028527192d 0xcc432b8195096e 0x248e3ef85d3100a 0x248a5b1c0af08d1) (w 0x131c33386691b7a 0x174c4028657098a 0xc077487b90f6 0x172a5d2c22d1247))) (q (q (w 0x1ec426184c70bb2 0x32f641e8c0b8302 0x261c41c487b90f6 0x201432b887b1a87) (w 0x375433345d38ba6 0xdfc654487b8c0e 0x21ec41c81810f62 0x1bfc420487b8ba6)) (q (w 0x355e4e187c88dff 0x368e2e989871072 0x23126abcd570ba5 0x65c18b830f093a) (w 0x10142038c630cda 0x21ec3f984b706ca 0x355c41c8c638c0e 0x194432988411be2))))) (q (q (q (q (w 0x355e6d1864b0caa 0x65433485271889 0x182c6d1c3a1080a 0xcdc1db8dab8cce) (w 0x1fcc25b8dbd8cae 0x6043d84dd590f6 0xb546f38a8c8303 0x6043af80a7013e)) (q (w 0x29e4bd86fe813f 0x192c4208df11bf5 0x17fc3bd866712de 0x1f245ec809f071a) (w 0x9146ab80a70612 0x1fca04fc1810ba6 0x3754402809f10f6 0x23145c5840a813f))) (q (q (w 0x12741df83c1188a 0x19542cf8c630cda 0x199c32586490ca6 0x27c41c8607096e) (w 0x8aa04fc87b0fe6 0xdc2002c0050dc6 0xd841da87f30706 0x1714578810b04a6)) (q (w 0x604286844917f2 0x188c328809f102a 0x146c7058580814f 0x13042628bbd106a) (w 0x29c41186230ca2 0x20f46058d428ba7 0x174e41886510ba6 0x1bfe1aa82330015)))) (q (q (q (w 0x20c441180a71979 0x19bc2e9868b0a36 0x29c41845d3961e 0x29e5878c0b107a) (w 0x130c26085dd08e5 0x29c41144738302 0x29e58785d308e6 0x131c34283b51bf5)) (q (w 0x374c3f98337098a 0x27c40a8a49100a 0x1a2451d80a71082 0x29c420809f102a) (w 0x1e5c4ff83d688e7 0x29c420809f102a 0x21c2260c473106a 0x2204261c0e301d6))) (q (q (w 0x224c16187df0412 0x1f24190824105aa 0x14bc41c85ff0e3e 0x19a44c386670a6a) (w 0x123c1cd86571886 0x20540c084b70152 0x2a62398835013e 0x210404f83d71029)) (q (w 0x56c1d140a7814e 0xb540c583b50552 0x1f241908241156e 0x7c429688390bfe) (w 0x19a44c3866701f2 0x29c32b80a90ef6 0x130404f88150302 0x29e0f88ab6813f))))))) (q (q (q (q (q (q (w 0x3322054c4d7169d 0x2cc322418183b6 0xf5e2248d648587 0x1012239c8bb02f1) (w 0x45c280448f876e 0x130608b8bf8896f 0x15d2262c3bd080d 0x11e2263c571092e)) (q (w 0x7dc0c845d38852 0x1dee17f86368ebf 0x1e5e06480cf0549 0x12423d8ccfd1325) (w 0x12423e4c09f14a6 0x11042d94491813e 0x10fc27b4441849a 0x11023f9c1030fbf))) (q (q (w 0xac0c844418c22 0x201603f82d314ba 0x21b240ac16b030d 0x27c0554823813e) (w 0x20c604f89048157 0x221a41ac09f12b1 0x27c47f4839813e 0x210604f8926907b)) (q (w 0x2882436c09f128d 0x27c480487b813e 0xf9604f83e4910f 0x2a6245dc09f1571) (w 0x27c54f48ff813e 0x241604f8a589203 0x2c52493c09f13ad 0x27c4bf4947813e)))) (q (q (q (w 0x164604f859092b3 0x308a4bdc09f1955 0x27c6a9497f813e 0x288604f8d1093af) (w 0x9da51dc09f19c1 0x27c4464277813e 0x31e04f80c6911b 0x23da524c09f1b71)) (q (w 0x27c4dc48f7813e 0x27e04f89da9373 0x15724edc43d0921 0x16b252cc5770a4a) (w 0x110c3a64a5d9492 0x2a6651887a2951b 0x2a7e33f83fb0ac1 0x2ae6415850f108d))) (q (q (w 0x9f2587c0df068d 0x342c1d6427d8426 0x2d3e1da8370962b 0x4e25c5c2e518b9) (w 0x7644db4bd98342 0x308e10d85b09817 0x10e427b4c638bfe 0x32f608581389957)) (q (w 0x1fca581c2791605 0x18442d947f38a8a 0x18bc4844ce1887a 0x350e29689129a23) (w 0x162a6a9c62f0921 0x113c2304d579b4a 0x36e610d88789b4b 0xdea6e9c26f0155))))) (q (q (q (q (w 0x12742304dd587e6 0x379e4c3884a9bbf 0x352a6f5c03b08c9 0x28861c18a21006e) (w 0x17326f6c62f0ba9 0x20d22e6c5d50e76 0x282c41a4def9a56 0x37ce1898c069be3)) (q (w 0x5626fcc5610d0d 0x1840554dfb83de 0x34360e38d0c9c0b 0x5626fdc0611bf5) (w 0x181c3ce4e0d80a6 0x91c03880309c37 0x247e135891e80e3 0x3876695887b1081))) (q (q (w 0x17f2710c36b0d0d 0x186c2e64e25842e 0x38761c38e1c9c4f 0x562714c38706ed) (w 0x14740ac4e2b89e2 0x38be06a89849c5b 0x2aa718c44311b5 0xc3c2024e3383de)) (q (w 0x3d45b84e35877e 0x38e61da84069c6f 0x2aa71dc06102b1 0x16c271ec1fb03d2) (w 0xa9271fc443049a 0x28ea720c2731476 0x9cc1b84a3b84e6 0x183c2d84e43870e)))) (q (q (q (w 0x391e0c088c49c8b 0x37cc62181c71745 0x2e8e4db8b610302 0x642724c2f11315) (w 0x3546864e4b80ee 0x11944b5804c9a1b 0x393e124800a9c9b 0xdea728c5451611)) (q (w 0x2aa13dc27b07de 0xb4a729c27b12ae 0x3d44b84e558612 0x396651183769caf) (w 0x396e3e58b0b0f81 0x397629785351745 0x1f143e38e5f9436 0x25c46e1837a9cc3))) (q (q (w 0x20d401a8007006e 0x370e07c82771416 0x37ba730c4e91cc2 0x9dc5058d73029a) (w 0x398427487d301f2 0x13a46e187a29bdf 0x391a6f7cdef0f76 0x14bc29a8e478bd2)) (q (w 0xef463584c49cc3 0x20045d187a898d7 0x2cc4297853518d6 0x244a5d1c6511436) (w 0x1eec416880f1cba 0x2e8e6f78ba3107e 0x37be3cc8b0b0f1d 0x397a533ca670689)))))) (q (q (q (q (q (w 0x397650187930f2a 0x397672e8cff0f0d 0x34fc18589ff1315 0x14e44e38407034a) (w 0x20b43d081d31116 0x141472e883f0f76 0x25c25d1c3591746 0x12ec5774e5d800e)) (q (w 0x47406d834695df 0xf1c5f24e5f986a 0x2e8e28f8ba29cc7 0x89421485b11095) (w 0x2dc14884690436 0x17fc51f83110092 0x20cc328896f1666 0x5b44278ba7104e))) (q (q (w 0x39946e3840a9ccb 0x28fa732c7b50252 0x399e0ca8405016a 0x299a65bc335196d) (w 0x73c34f4e699b06 0xc445864e6b837e 0x39ac20584071cdb 0x1e6c65b8e691cdf)) (q (w 0x1ed428f8ba71cca 0x2e8c3f1884f1066 0x58c06e4ba38a0a 0x1246ee828e82c7) (w 0x34c6c14ddd816a 0x1b6c1a3834509fe 0x2346cd81dd0c96 0x399630d8c0683bb)))) (q (q (q (w 0x29026eec0b51bba 0x65c27f41dd83ba 0x153c4098ddd03ba 0x3776328881e83bb) (w 0x1b3435c86511b35 0x37744a04e719cbe 0x134c27f8e710342 0x20442a781dd0aea)) (q (w 0x5b428f8451102e 0x141440983590252 0x206440f87ab0fb2 0x1b2461a41dd9746) (w 0x192c1a38b9f09fe 0x74469e44d3996e 0x134c6cd869e83a3 0x13fa269ccb71cd2))) (q (q (w 0x19644a08b9f8342 0x70429884c7137a 0x20442a781d109a6 0x32dc734851f102e) (w 0x1eac40c81dd0f22 0x2e8c3ec8813103e 0x77628283590252 0x36fa298ca6b0e8d)) (q (w 0x1942ed82a50612 0x211261ac38704e6 0xcd44a088251bca 0xd2c325864d0666) (w 0xc2414e821b068a 0xdcc0a383b5080a 0x35441c3812906ee 0x36fe1398c3508a2))))) (q (q (q (q (w 0x14c26eec0171c5d 0x9cc4dc87d3142a 0xaaa298c769070e 0xe942c783b90dde) (w 0x195c377c64f0742 0x34c06a84ff0aa2 0x220400b8221130a 0x14c4407833110f2)) (q (w 0x21246a888530302 0x30d46df883f08a2 0x77413985050252 0x153c72c453182da) (w 0x3d44744de58fc2 0x14c46f287e89c5f 0x7741c382730a0a 0x379662a880a8a63))) (q (q (w 0x74c739c9b5080d 0x36fe13983871b7e 0x390c58e814713cd 0xc3c18483b518ca) (w 0x101c42f8c210302 0x20b442981d30816 0x35446df87a11092 0x9cc2828c3508a2)) (q (w 0x30843ed485f870e 0x74c3f0854f0a3e 0x14c442f87e90f16 0x2a12298c1dd0a0a) (w 0x26e43e68a1514d6 0x217e3b1838704e6 0xef42628b2b1ccd 0x217c40483310cba)))) (q (q (q (w 0x20cc0ee812902da 0x217e298884f0fc6 0xa74735821b14cd 0x101c2028309061e) (w 0xddc1b98147076a 0x20cc42f879b070e 0x77413985310fc6 0x153c1398e588a63)) (q (w 0x207c40c885f902e 0x14140ee83870a62 0x101c0e9878883bb 0x7766fb81dc8a63) (w 0x236a4f3c2491509 0x173250ac23b049e 0xbec13f4c35860a 0x23626dfc37b0756))) (q (q (w 0xeaa721c8e910f2 0x307210bc37b042e 0xcc7024c1d8626 0x101c7348e6c9c0b) (w 0x1e640e98cb7138e 0x1e4a72cc7e1105e 0x12ec60e4e678892 0x85c6df4d359a6a)) (q (w 0xef405a8404842f 0x131459c8195147e 0x28fa6dfc65d0662 0x2e9c7374e6d815e) (w 0x862737ccb71cd2 0x78c0c34e75855a 0x39e665088109cef 0x207440b854f0a3e)))))))) (q (q (q (q (q (q (q (w 0x39f6366811c9cf7 0x171273fcca30521 0x1b2c72f4e8185e2 0xc4451f4e8398e2) (w 0x2902742c405080e 0x15c42b78b33016e 0x39ec40c4e879b36 0x7742828ba3103e)) (q (w 0x35be17d8d6e9747 0x101a73dc3ab06e6 0x37dc5d14e898ad2 0x2a1448c87cc9747) (w 0x3a2e1c08e0101f6 0x2034591c65d1645 0x295c6e983709d1b 0x38ce0f18e329ba7))) (q (q (w 0x3a3e02f81ef029d 0x3a463eb8b0b0fc1 0x1012749ce5f09fd 0x19741d084c51a1a) (w 0xd1400b8331077a 0x2312686c331068e 0xf1405c8c1512be 0x32ce32e8cb292bf)) (q (w 0xef44008c93100d 0x324e7468cb30cf2 0x12f42a78d0d0fc1 0xdd2649cc93145a) (w 0xed45064cb3870e 0xed46594e8d9966 0x3a3450d8569080e 0x76c69e4e959746)))) (q (q (q (w 0x14d42978629118a 0x286c6998d1d1cc6 0x13fc41788250ca2 0x398c6cd8e609a7b) (w 0x194450d8d3312de 0x34f669e883b1cc3 0x286c2b48c970815 0x15342a986510cce)) (q (w 0x3a540858d3d097a 0x34f60ee85050a3e 0x24e465983f10155 0x3a561c380f91d1e) (w 0x3a3c0a781e30155 0x205a74bc05901ea 0x2074282851f1cf2 0x205a73ccd3d03ba))) (q (q (w 0x34f669e8e790a9e 0x39e6119824312e1 0x22041cf820d1bb9 0xef419888790742) (w 0x3a544048ddd8cba 0x3a663b1812902da 0x3a6e34a86e704c5 0x19341998d1d0b86)) (q (w 0xd2c1a280ed0c96 0xfc44814e9d996e 0x19cc61d83709d3f 0x82c5624ea1876a) (w 0x6c4f285c31976 0xec2338465092a 0x10140dd81cf029e 0x155c74e8ea1080e))))) (q (q (q (q (w 0x1e6c65b84fd0aaa 0xd6441384491d32 0x141441983870506 0x1012562c51f1086) (w 0x3a8474e826b1822 0x3f427e879b150a 0xd64413844901f2 0x210c28283870506)) (q (w 0x2a120a4cac50292 0x147c0a44ac581ea 0x2fe44134149909a 0x42c28f88430a0a) (w 0x21345d187e30292 0x52669e881903ba 0x304611982431509 0x2e8c1c380ff06aa))) (q (q (w 0xa720a4c1491a7a 0x3d44444d3d84de 0x78c71c8dd29d33 0xe1c747814f0376) (w 0x2dc611f8b709d47 0xc6c752c3230155 0x170a753c231053a 0x27944c28ea98416)) (q (w 0x3ab606985009d57 0x220424a801b1d56 0x203c232846710f2 0x5b47518e950076) (w 0x11243b4883f0252 0x3b42a882d09d2b 0x16541a384fd0a02 0xdc412985c30c9a)))) (q (q (q (w 0x74c65b8407076a 0xd640948e950f42 0xb462248a0f070e 0x147c41684491409) (w 0x240a74ac50510aa 0x1e843a381d31c72 0x3a5416880f901fa 0xe1c282851f105a)) (q (w 0x7745d1884910aa 0x7760a4881f109e 0x3a5607f8d1506a9 0x2e8c1c381dd0fd2) (w 0xc4434f41498292 0x1f2c2a78c4083bb 0x31067058dc29747 0xc442054ba39746))) (q (q (w 0x14240e983c709a6 0x1e2429887c70a9e 0xed469a44d38f96 0xe042da8e59042e) (w 0x142450187988a63 0x1242298cba30a62 0x370c3e54d358bf2 0x3962751ca1b0a5a)) (q (w 0xc2757c10b115a 0x86c0398eb18872 0x74c5a1800b0156 0x1e644178a63129a) (w 0x3abc284885b0f96 0x142427f4b43806a 0x2e8c5a14eaf8a9e 0x14c4091814506da)))))) (q (q (q (q (q (w 0x360c58645318702 0xcd459889c70622 0x101c1a583470c96 0xbdc3a64b4383a6) (w 0x2d0c3cc80fd1282 0x4a41a3864b09a6 0x134e07c80df06b2 0x2e42ba45318a62)) (q (w 0x23140ed840b1d67 0x34746998e630c52 0x142450d85350a5e 0x1ecc75ac6510a9e) (w 0x14c62988eb78f5e 0x15d4263885d12bd 0x14242058e63080e 0x1f824afc1d30a9e))) (q (q (w 0xe0429887dd1d6a 0x31ac75a88068a63 0x3ae63288a1b1662 0x127c66845318a62) (w 0x205c2a78b1e9d77 0x14c62988ebd8ca2 0x1e1a75fcb0b0fad 0x1e5475a495f92be)) (q (w 0x2e8e5d18e5919fe 0x142472cccff0f31 0x3adc1a98ba29d6b 0xbdc20345318a62) (w 0x25c40e987cb1747 0x134c3c54eb78f32 0x23a417b87bc89a7 0x134c0e98b43080e)))) (q (q (q (w 0x37c07f80f901fa 0x1ebc4af42f78a62 0x3f407c8eb705ee 0xbde75e8eb90a62) (w 0x37c2269ccb71cd1 0x1f343b18a1b0a5a 0x20cc737879b0a63 0x2d0e70087e292bf)) (q (w 0x36fa4afc7b512be 0x20245a18df19cde 0x1ed4419812912be 0x2b1413b87cc92bf) (w 0x2b164198e6f0f36 0x2b145a1c0ff0fc5 0xbdc40c895f0f6a 0x20246f88b42958b))) (q (q (w 0x1ed440c895f158a 0xbde09482f71066 0x1e624afc1671ced 0x3a0c27f4ac59d46) (w 0x34cc7318b438bd2 0x34ca6f8c65112de 0x1f1c328896f1686 0x4a473185090a9e)) (q (w 0x370a5a1cc4106b2 0xed43de8a531ca2 0x2d0e5628b431b8a 0x14241d683b51839) (w 0x1e2c3ca8df09883 0x2b142a785091686 0x39ba562c3590252 0x280c5624b43905e))))) (q (q (q (q (w 0x39c427f4ac59c02 0x28b44038509182e 0x194450d8b3118d6 0xd640948e911cc6) (w 0x8ec0054a2d958a 0x28b67008a2c958b 0x2cc635c86cd1d25 0x1ebc3d9854f1cc1)) (q (w 0x39bc3cf4a2d945a 0x1e62635c83b0fce 0x5a46204b439686 0x1e543a6813f07e2) (w 0x39ba620c0fd01f2 0x142462081d31682 0x2d0e07c8c6b1686 0x4fe0e98e39027d))) (q (q (w 0x31ac5a1878b11d2 0x28b417b80f901fa 0x3e47378dee9687 0x37c74888811006) (w 0x28b407f8b43145a 0x1e1c09f87449007 0x1ee451680f901fa 0xa3a09fc80305ee)) (q (w 0x370c3e148039946 0x153c2848e870a5a 0x4a40b68651102e 0x33fc3c84a2d9026) (w 0x24c2516ca2d1687 0x35446d83a504f2 0x13dc4c2881b0886 0x14b410d821d044a)))) (q (q (q (w 0x244c1a280df002e 0x19741988cff1102 0x4a43ec8a2d0ffe 0xbdc40e87ab0292) (w 0x202209fcdf7027e 0x1e6c6df80f90a62 0x1ed441981291cde 0x3a2c09f88190fc6)) (q (w 0x1b0c077413f827e 0x112428384fc85ef 0x24c601981548a63 0x11e621b85dd08f1) (w 0x33f448b4a2d80ca 0x236a48bc2730bb2 0x3f446d4c4181ea 0x205c284885e98d7))) (q (q (w 0x54c747883c90bf 0x390a6dfc0f9070e 0xc6c14e821b047e 0x9bc6a48e5b1d4e) (w 0xe1c0ac81ef0156 0x370e6df812301f2 0x1940558d491925 0x42c0918dc300be)) (q (w 0xe1c0a48d2b1b7e 0x261c4224c93827e 0x216c03284790ca2 0x4fc0a48c930a12) (w 0x288c7464c9388aa 0x324c75a8e590a9e 0x389c6994c93827e 0x9cc50d8e730ad2))))))) (q (q (q (q (q (q (w 0x324e09f8c93070e 0x324c42f8ebd1039 0x1f3242fc13f070e 0x22940ab4c939d4e) (w 0x32842248a051d42 0x170c3148c9a914b 0x125400d89e50b7e 0x229401d846508ce)) (q (w 0x11246508e9d0aaa 0x229264dccb706b2 0x379a452c4491bd6 0x10a44528827086e) (w 0xe1c07c884309ee 0x286c2968651109a 0x209c64d8842914b 0x212a64dc84d1066))) (q (q (w 0x19422a84790c0e 0x25bc452879b1936 0x4fc1c382830292 0x11e46f348a59032) (w 0x229422a885b00ca 0x1f8c09f81490ca2 0x30d44d348a590be 0xddc0918a850156)) (q (w 0x1d8c1c3805900be 0x324c5424c3584e6 0x39cc0dd815901fa 0x20641c383770246) (w 0x22943b18c3504e6 0x217e09f814910be 0x2c7a452c26b1d4d 0x219a61ac5c10c92)))) (q (q (q (w 0x3fc0aa8355006a 0xcc07f86fe90cf 0xe1c37fc86700b2 0x52409f885f10cf) (w 0x217e1268e36827f 0x244c407443b8876 0xacc31b4c9384ee 0x8e410c85d5055a)) (q (w 0x1da441a4c9b84f2 0x2e8659c8ba09b87 0xc6c4078db90539 0x36e61378769106a) (w 0x1f4a6f5c5bd0c89 0x37be440880f04ee 0x7bc35c82df0155 0x397c0a886cd03c6))) (q (q (w 0x13f428085510216 0x1da40a4812901f2 0x4fc1ac884f107e 0x38de0d085029be3) (w 0x134c185869f0aa2 0x1e840e9840b080e 0x212422489ef1be2 0x215441f882d0a26)) (q (w 0x37c609f881f109e 0x34242968c930015 0x1da421b843b1927 0xccc19a8c289c73) (w 0x89448583450696 0x5b471c8c2990a6 0x4fc42a87d30252 0x280c3d04df19be2))))) (q (q (q (q (w 0x207c4278df11c73 0x3aac1a24df1827e 0x256c28080d30032 0x3e427b852d1422) (w 0x20fc0a4812902da 0x10a409f884f141e 0x1a7c2b38e369c87 0x101c269830b1982)) (q (w 0x390c3d081d30816 0x27bc23284670996 0x207c427883f0892 0x10dc6494e37827e) (w 0x4a40b68c290ed2 0x38e409f88550fa6 0xec71b882d00b6 0x21544f988491be2))) (q (q (w 0x4fc40f884f0f76 0x16c42778a0a9853 0x17fc407821b1b86 0x256c3368913068a) (w 0x22cc27b4c9381f2 0x1f4c64d8c930a5a 0x2612459c0f90ed2 0x3574649c333066a)) (q (w 0x89465c83450696 0x20b422888b310a6 0x52409f816d0252 0x23742968d609167) (w 0x3aea625c5d71896 0x168419983350032 0x32e41a2834b0b46 0x115c6258853044a)))) (q (q (q (w 0x22ce09f81491166 0x1e82625ca03109d 0x207c6148c4b1166 0x4fc3f4813f0f76) (w 0x30a664786b49167 0x22cc4278e111c71 0x22ce09f881f0f76 0x5c625c20b1309)) (q (w 0x112450282d0991f 0x8c411f874685a3 0x102c184829d0fa6 0x330c05581bb04de) (w 0x20b40328dfb02b2 0x215442489f305a2 0x1fa442783870ed2 0x2aa64dc0f910ce))) (q (q (w 0x1da40ac81ef1b72 0x8c46c24db9870e 0x36e402c874719de 0x9cc6df81230fa6) (w 0x1fa41c380f91936 0x207c0a488b310ce 0x144c1684c9b827e 0x240a168c8670fd2)) (q (w 0xe1c07e8747140a 0x112420383b505a2 0x74c41685131092 0x22943a342d190aa) (w 0x33423a84390fa6 0x1da40ac8cc3040a 0x243a452c065070e 0x3f41a587470436)))))) (q (q (q (q (q (w 0x102c18488a501be 0xe1c168806508aa 0x326c3d0884f03a6 0x52445988670fd2) (w 0x39ca0a4c13f103e 0x1e840e9814904e6 0xe1c40f884f1936 0xd5a09fc13f1166)) (q (w 0x8ec3a24149942a 0x19c42e042d1849e 0x2d475948678c9e 0x22ce05b8a3e914b) (w 0x17442e582130605 0x243e3288cf48607 0x39c2014c0290889 0x153c60b84ff1cc6))) (q (q (w 0x1fc43fa87d5088b 0x1f8250ac5050252 0x243a64dc3c318da 0x285464d890f8a9e) (w 0x1efc13b8d8e942b 0x1fd458587eb1126 0x326e189848e9617 0xd5c13b824912e1)) (q (w 0x2b3460b8d869b0b 0x361e3288cf50aa6 0x21146c38d85100d 0x3e441787cb1386) (w 0x285650a8b0b121e 0x2c2e3d3890f0f65 0x10ca50ac13f142a 0x11a438283470032)))) (q (q (q (w 0x30fc30f80490d26 0x2044409859909a2 0x206a6c2c52f0a6a 0xcbc6c28d87944e) (w 0x194474383d51a66 0x4a4409854f02da 0x36ec3e14d859b8a 0x5340c8802711b6)) (q (w 0x36143ec89d11126 0x153c3288e870a5a 0x204c3f687ab102e 0x141409f8129142a) (w 0x53607c851f02da 0x28565e1827713cd 0x28544048acd1d09 0x31b42ab87cd0fc6))) (q (q (w 0x206442183c3141a 0x53441987f70f6a 0x53609f812902da 0x52a50ac3c31169) (w 0x30720a5c9c30496 0x1e1c3ca87990786 0x222a3cac5050f1a 0x30760e987f50a9e)) (q (w 0x1e5460e81d31429 0x285609f8505029a 0x74426382e31829 0x192c1b188610812) (w 0x153c1e181d319ea 0x1ebc3d387b30f5a 0x141409f8795142a 0x5345a1851f029a))))) (q (q (q (q (w 0x1ed45fb8818829b 0x4fc0a687958fee 0x10ee02d843a829b 0x1ebe11d824f1111) (w 0x222250ac24906ad 0x2d240274bf78492 0x249611b8924983b 0x25a26c7cbd106c5)) (q (w 0xf0c6364db984ba 0x2c9607d8b249b7f 0x30d20d8c1b102d1 0x3a2467a4c358c46) (w 0x33d632883c31436 0x11126e1c6490b45 0x4a43f887f510ae 0x111609f8b0b1b7e))) (q (q (w 0x2c2e3ea80ff1b21 0x2c2a487c90f0fc1 0x111609f844519ea 0x6c61d581b10761) (w 0x1242585c5e713b5 0x2c1d587f3056a 0x31e43324d9184ee 0x21bc16985ff005e)) (q (w 0x124415a83b1018e 0x364400587f300f6 0x361a063c27701f2 0xec62848d85086e) (w 0x31c0a4802f11d9 0xec43ec83570756 0xf3429687ff09ee 0x14246e28e87076a)))) (q (q (q (w 0x3e432888170a9e 0x204c0a6812902da 0x11143d587590fda 0x31e2228b43027e) (w 0x5262a7850719c5 0x1e520a6c9e706ad 0x2a02063c13f018e 0xec61c688f51ada)) (q (w 0x32a2222c31b1b25 0xe346094795871a 0x2d0e73c834e91db 0x552609c0b90aed) (w 0xc041d54ca980b2 0x35b618484048603 0x101417388a51661 0x1fd42a787f10cf6))) (q (q (w 0x126c0374b319cc6 0x5940bb817901da 0x1ae435986d50d5e 0x299a24dc5770172) (w 0x1abe35a869f195a 0x2d2c4f180d3191d 0xcbc1a38dcb17b6 0xd4a647c1290786)) (q (w 0x1bfa656c0ff071a 0x391c4b746ff871a 0x14bc1e383c5177a 0x194450d8b310a6a) (w 0x1f523f8c7f10fea 0x215c3f8490f921e 0x4fc4878129191e 0x1fc467a83b08fe3)))))))))) (q (q (q (q (q (w 0x2dc21d8c0c7027e 0x1fc6275800b00b2 0x231442bcb630ae9 0x38c440d896d15ba) (w 0x1fc2487c8130852 0xf343ff87c304ee 0x33fc40b87911b8a 0x243a3f8cac10eb2)) (q (w 0x328440e87c319de 0x153c6cd8bbd1022 0xf343ff83d50ca2 0x2a487c5091b8a) (w 0x243c21c87c314c6 0x14d429787ff09ee 0x3a1c1da83cd0a5a 0x153c2848cff1b8a))) (q (q (w 0x4a456087f1102e 0x1fb432887591026 0x31c1d887d9027e 0x31c1d88759122a) (w 0x1fc62da84548763 0x243e118826d0541 0x372a4b6c623183d 0xcbc1e1864f119a)) (q (w 0x19dc1298e26919b 0x2332598c3c31b96 0x194459848cd8ca2 0x1fdc06388cd109a) (w 0x23361d88819027e 0x1d8c46689150fc5 0x7721d8c0c70762 0x1c0a0eec40b09a6)))) (q (q (q (w 0x101c54780b505c6 0x1246454703880a 0x233639e8bac8ec7 0x3a5248ac8a71305) (w 0x93c1a74b31871a 0x304c35a4b6381f6 0x1c5c63383bf0806 0x304e1858d7c96e3)) (q (w 0x194c32a860b0e2d 0xefc334866d0d6a 0x20fc60b8c6d17ce 0x17ac3334c1f909e) (w 0xefc6be86530c9e 0xcbc60b8c6d17ce 0x307c427852f0a6a 0x2a440698702983f))) (q (q (w 0x110c42f4703802e 0x9dc3a3885f80b2 0x32dc24d840a991f 0xefc64787a103a6) (w 0x203c32a87d30e06 0x2f9c4f189130cd2 0x1f4a24dc83f1422 0x1c0c1db880f191e)) (q (w 0x14e43d08be713c6 0x20fc4f983470936 0x307c3dd832f109e 0x19543068b708937) (w 0x19a43368ce70e06 0xcbc1a38be713c6 0x214c427883f13e6 0x311463349f38936))))) (q (q (w 0x14bc41f8be719ce 0x126c42989f30a6a 0x207c09f87fd109e 0x270c3e9449b8762) (w 0x1eec60b8c1293e7 0x1834598cc671662 0x339c334866d0caa 0x27cc429883f17ce)) (w 0x3fc09f87fd109e 0xec440f849b0fd2 0x16e3 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1918641547994135150596),(20,1026932878649893005),(51,756688309946753156),(52,900803498022609028),(53,900812294115631236),(56,567035781593571926162277466245),(65,108312365498509),(75,1824000733125787664),(79,77378373740823015798841478),(83,7121298991500185804953),(84,436899747295633425),(85,95668115996806),(99,9371954901325375021183),(146,10604445847),(147,12215107735),(151,1771072099553774870551),(159,1144037463540818073),(160,455615133428830169469295992983),(164,572010485164728393),(165,1031443623827579033),(166,8264956591673061834848),(177,5719862354968111621945484153880595),(192,6510092305),(202,549474892626935839),(216,12550750364),(218,101167352037535),(232,3579091737048036646929),(238,193138293128650120546559967261),(240,237708063957665923211175624720),(267,8486358060652213633174),(271,59380406231075),(315,102815948365981),(317,1040434330542137494),(318,819750800968704165),(319,1035923583082487970),(320,1035927981531652258),(331,534841180249096177520994607154),(349,129205569806511),(353,60476360892425),(354,34564086254850299881791036889486205061),(358,71636086715060426458071173),(359,237708971094869586091347935236),(360,1031423831745798184),(372,3910993494044731129860),(379,14646840908510499323908),(384,102816082641063),(385,8560329690579020873893),(396,23576414886428376922570768),(405,574462213456943489783199744164),(414,67076987772963),(444,7010591510957521100953),(468,57733107761610763644657804),(472,1144037463540572287),(491,3800466176732373262404),(498,869299743725060230),(511,8486529193584326156325),(541,8449514104402369257605),(544,1044961021390069893),(546,6899870508621260685452),(549,179226167279687),(550,179227241021511),(551,179227241136199),(552,1638599),(553,128106528039079),(554,1884359),(568,1049447025274388617),(569,584360897662074623858149924890),(572,8449581673792694198408),(580,1824016129241759820),(581,247725469779386390),(583,35738087776304),(584,1917132),(589,1144037463540572213),(592,126459138908262),(603,396364600662482969),(608,3800425643785031442457),(609,1842001386934575125),(610,69823350923296),(611,436900846807654432),(617,218256615219229),(620,12396644407632368042000),(625,123159329734856),(626,114912656949392),(627,123159329734800),(630,6494033130149181694050),(645,3579060193705750372372),(661,436899197002973211),(664,463924094242054217),(684,14757827656764711682078),(685,12913288357932669026334),(686,12913288357382577635358),(688,15034212510),(689,17047478430),(697,3579091739247529959453),(702,630813),(712,77380661164109753815924870),(715,14905446649199623692322),(718,454901499743821865),(740,7969822190145161576581),(742,130857387237542),(745,8560262138234951237701),(768,1783485382601162830),(772,69823350824992),(778,15906668716),(780,824258248953847960),(784,59380808933417),(790,13503584176538450182190),(794,131407344877742),(795,139654017663150),(840,3689528979070252105732),(841,1751958535203831884),(842,216056316706820),(843,27202085455049552476389380),(844,218255339962372),(845,220454363217924),(846,1806001730732277836),(847,1783468336479453200),(848,32040297805993100722716676),(849,1842015131635269648),(852,3252489),(853,3318025),(854,3350793),(855,30528254876060956382961680),(856,3350797),(857,1751943139087859728),(858,1765453937969971216),(859,15053020601789300105250),(860,1805986334616305680),(861,14647192232167689969698),(862,2231320101671632306830275789438992),(864,3219733),(865,3252501),(867,3350805),(869,3252503),(871,3350807),(872,3219739),(875,3350811),(879,3219749),(880,3252517),(882,3350821),(884,3252519),(886,3350823),(887,20272775652228229230524936322814263312),(890,3350827),(891,6778798148),(895,118759403888793),(896,3350847),(897,193138293460732052867383541781),(899,3219781),(900,3252549),(903,3252551),(904,3285319),(906,1153061707843117231),(907,1769972933713313868),(908,262474119626695511910847709218),(909,32040076413534073967443996),(910,126456052408487),(911,1837526928123871308),(916,125907840114851),(921,13355991172),(923,10872717391),(924,15705145479),(925,15637995689),(927,109962035494984),(930,92369849450536),(931,139648849444990),(932,125355198283876),(934,89070911914012),(939,837765198806908986),(943,8302025711408915816588),(945,1582208704954808786960095557787652),(957,139654017663147),(970,125906229469337),(971,8560230603689764896913),(983,1035953820524650598),(984,8523427187535362990246),(996,112162938249389),(1007,990910679035838597),(1016,1630311),(1017,118761014403205),(1025,29319919509883773121773585),(1026,61963942288379895728021637),(1034,6862909458232288379020),(1041,1013405584475791494),(1048,869299743993495686),(1050,6899906537417474179206),(1052,1013416030708703366),(1054,828762947555868816),(1056,7010586999660439797894),(1067,29319919509901367455547409),(1068,15033630809),(1069,15034024025),(1070,3579078226250094084125),(1071,8449388001413779628165),(1072,436897548205482015),(1073,56631425949743),(1074,436896997308817433),(1075,4685936919364143300646),(1076,54429986775078),(1077,495452588020785193),(1078,1148522920890466438),(1079,71333670855769177309012108),(1080,224852409729028),(1081,884795),(1082,32039854985043495507607556),(1083,3691421716),(1084,3959857188),(1085,1148522920622030982),(1086,9445602264933125718185),(1087,71335257271255916770336908),(1088,3959857172),(1089,53330676531225),(1090,55528894382121),(1091,105015240040582),(1092,126454709911654),(1093,436900846807285789),(1094,39216140836325772330354567397378334854),(1095,1810540),(1096,495452587550883862),(1097,12148048029),(1098,193140408490553001469529890820),(1099,617041529609068566),(1100,129757943210021),(1101,8560118009301033877541),(1102,101167217803417),(1103,1031417234474451076),(1104,1941626),(1105,13423018073),(1106,436900846807425041),(1107,125906229436550),(1108,495452590436704297),(1109,35737349365785),(1110,572010484896292886),(1111,1071983720276500646),(1112,129757741818020),(1113,237708971168539468246924099608),(1114,35738288988192),(1115,698125016612954162),(1116,129757741351045),(1117,58337570702943275355152518),(1118,12349513881),(1119,125906430894253),(1120,129757741351061),(1121,828762948092846232),(1122,32039854985043496313012240),(1123,572024229194063927),(1124,14966554779),(1125,125906229297286),(1126,118479379379177874891604014),(1127,833265447134036008),(1128,7416419879478747119752),(1129,990910678432129177),(1130,8412440461270913384512),(1131,1062975419631304873),(1132,102265454100538),(1133,105563988983872),(1134,129757943210185),(1135,127558718398628),(1136,125907571646628),(1137,1044961020786090153),(1138,125907571679401),(1139,11544051844),(1140,98966919217204),(1141,7121258459103539544200),(1142,99517144998041),(1143,68010047216041584393093256),(1144,129757741654180),(1145,140200686084250),(1146,101167217844387),(1147,869292046204256390),(1148,8560158545546373832840),(1149,869295345141883030),(1150,828762948092846230),(1151,58337570662409229239976070),(1152,58337570675921678262050950),(1153,7010591510957722460310),(1154,57430765657770061112615070),(1155,869294245496037529),(1156,1153061708312879287),(1157,56631627382820),(1158,30240126828564),(1159,70126220726139199461548168),(1160,91820294979716),(1161,753723),(1162,1040457421494329478),(1163,8523427186985137283208),(1164,101167217877155),(1165,99517413482644),(1166,12819243073),(1167,70126146975197199200444552),(1168,12550676639),(1169,10182760370069404033028),(1170,8707705475438841536675),(1171,869292046472691846),(1172,869297544769233046),(1173,8560118009301034098824),(1174,8117346603139205333137),(1175,105559626555456),(1176,7969822186296669536391),(1177,49571972792241068836315186),(1178,1031445275444060308),(1179,7416311779893550694536),(1180,6899911046515867852950),(1181,140200283332778),(1182,140200283332781),(1183,1148520721666203798),(1184,572024229395619902),(1185,68010047053911997807755400),(1186,9371810715761507786807),(1187,77378373727311667429376134),(1188,1031425481885687956),(1189,1148541612991144095),(1190,102816619552941),(1191,35736275525641),(1192,788223404620939427),(1193,127558718398573),(1194,572016533216960585),(1195,102816619421853),(1196,8523265057397478129798),(1197,753715),(1198,792728653582663789),(1199,6899798442230055862412),(1200,69822948237334),(1201,725165861937872960),(1202,69825297104947),(1203,571991241496346666),(1204,60480052568102),(1205,396356904081195025),(1206,69825901150270),(1207,1040492),(1208,10872717398),(1209,60480388079689),(1210,59380540940324),(1211,1044945627757355141),(1212,1062976521021759651),(1213,869290396399935622),(1214,11073396786),(1215,633883637574137179581516587142),(1216,127558718136453),(1217,127008962584740),(1218,1254504710997364850692),(1219,999525),(1220,193137991266184148706750873616),(1221,311984466277949306299178270736),(1222,106115422937242),(1223,463901000940683272),(1224,7248584740),(1225,69823915520289693616095396),(1226,1143983578275848215),(1227,463904850171019305),(1228,436897547266080776),(1229,59380406648868),(1230,1044961021121560709),(1231,328785314464317460),(1232,12483518615),(1233,128655344099495),(1234,8707786537483153735837),(1235,855785096552456355),(1236,869299194036486193),(1237,770182610449481754),(1238,8117490725474308169876),(1239,1062976521021759652),(1240,8117405149934428332180),(1241,3246955742287815188500),(1242,101167352037439),(1243,4362412064),(1244,56524071293054690715107462),(1245,35738288889881),(1246,1783483732595425356),(1247,436899747295993888),(1248,125907840041101),(1249,125906229502100),(1250,125907034874025),(1251,53330676416541),(1252,1040435979876753577),(1253,1053944579265757355),(1254,8707786535833684967581),(1255,14966800539),(1256,12349513885),(1257,436899746289025049),(1258,3579082729849251667993),(1259,9445602261084029558918),(1260,463924643527991334),(1261,15705350341),(1262,391847256133091353),(1263,91818415226921),(1264,193135270555792614949463916548),(1265,3691421732),(1266,31133492715770148257153028),(1267,8264956591673263276128),(1268,827484),(1269,855785096552505513),(1270,827451),(1271,3579064707203733987345),(1272,1013420430231576724),(1273,1144040211581403262),(1274,3210026235240525479961),(1275,30240126844950),(1276,454892702644117512),(1277,869294245496037524),(1278,8188076061),(1279,6510043165),(1280,8265132246904217993364),(1281,53330676359197),(1282,83019034189894),(1283,3247018800378709966856),(1284,213857293451268),(1285,8117346601489669456017),(1286,8523595838),(1287,436899197540294726),(1288,6174449684),(1289,70125113957525223174881425),(1290,99517413359749),(1291,6899875012220888047756),(1292,131403183644834),(1293,1040476),(1294,59380138057776),(1295,62870636635070971071570060),(1296,869297544702009501),(1297,83019436851287),(1298,131400163344446),(1299,55529028624425),(1300,9445602257235738886297),(1301,9445881489759692783776),(1302,8449581673792694198425),(1303,463904850171043881),(1304,1026915276597567525),(1305,477902285856014068528362815640),(1306,311984466314865314643757482000),(1307,38084041293694983343513630),(1308,10884029385444088365060),(1309,69822587350213336656715910),(1310,1153061708111863998),(1311,237708063293524588113074257936),(1312,193137990638882247014594314256),(1313,16039903312),(1314,38387305910397901178519568),(1315,65288857168646558186635400),(1316,15906676909),(1317,104466155290780),(1318,1153061708246114494),(1319,8412471985915394564120),(1320,8523710556),(1321,129205368479917),(1322,65289410679062857581273236),(1323,104465954168967),(1324,7099155351487940967603626408411166),(1325,12752183431),(1326,127558718169252),(1327,923333592666693794),(1328,1058441031329284259),(1329,104466155413667),(1330,91819354808370),(1331,218256615178269),(1332,140203706007647),(1333,6789181034780523896965),(1334,391843407506751513),(1335,314473646274754956178328305705),(1336,218256615219220),(1337,140202632265839),(1338,423386749323370521),(1339,77077322904564973222363296),(1340,77077322904561674620371104),(1341,69825901404198),(1342,9408852893623452565664),(1343,1148548761762881719),(1344,100066430844982),(1345,89070643478552),(1346,123156175028320),(1347,53332488560672),(1348,7527136376017900625984),(1349,2211045117290069390397512467234820),(1350,1031432627436093468),(1351,34088551882790),(1352,34088551882774),(1353,8412471988114417819676),(1354,55617303037778584380014728),(1355,217710550695965),(1356,1026915284315185189),(1357,125355600748584),(1358,67077390770226),(1359,9445881514501187559607),(1360,62870636635070970534658181),(1361,140200283398314),(1362,218256615301124),(1363,1062973220876525708),(1364,1148520721598988442),(1365,109961364119641),(1366,123158725328985),(1367,1144024266716463193),(1368,900819991233503286),(1369,89070643478617),(1370,1053950626512609413),(1371,7121298991500185829529),(1372,1035937872303824921),(1373,842273747243442339),(1374,77077323026176458423263392),(1375,401132468977764085492573405188),(1376,9999671349),(1377,29319329110498870263422992),(1378,1031423831544217732),(1379,6494033130150792765585),(1380,12215083159),(1381,436884899929210900),(1382,32439284391977),(1383,3763523139640452431888),(1384,193135270371347692210505252868),(1385,864726316518416407),(1386,436889300727308313),(1387,544741980111296145086623473714),(1388,3910916932851065831428),(1389,4095384373588161347588),(1390,3911146642273739325470),(1391,184668477859241989),(1392,14623090117770467913338498048474644484),(1393,328789163828871193),(1394,3579064680812099280904),(1395,3579064689608527872017),(1396,38387305919409498479771664),(1397,56631627399206),(1398,463926291654434857),(1399,3763460089245669244944),(1400,69827176489022),(1401,896264709727658052),(1402,314469414554689901962386063390),(1403,16039903280),(1404,131407344877745),(1405,3910916932851267158020),(1406,69825901060151),(1407,128656552149046),(1408,1008892082800304153),(1409,1040432681274597528),(1410,131407546204334),(1411,455617249491385008288717545480),(1412,128656552132660),(1413,15369543787),(1414,14610393306415957008400),(1415,9999654962),(1416,128656552230976),(1417,104465885880343),(1418,104466155241623),(1419,66497782988262836897218700),(1420,571992890763616281),(1421,69822948040727),(1422,7181475876),(1423,69827176489054),(1424,69825901109307),(1425,69825297129531),(1426,828761848849571973),(1427,128656552034344),(1428,314473646127099945392227467280),(1429,8523309103),(1430,69825498406943),(1431,436871705521168396),(1432,2832441030071081163891767983992378753527767070),(1433,69827175915551),(1434,292768063391211537),(1435,4685869343927108313108),(1436,35738087710761),(1437,35738087579673),(1438,97309530832932),(1439,1008905833407086688),(1440,53332220174368),(1441,828761848581095510),(1442,106115154485396),(1443,328785315336847385),(1444,26391030841349),(1445,53330676531229),(1446,549473243359518746),(1447,828762947891413055),(1448,3246919713490326421521),(1449,3246910701343672049684),(1450,106115154485412),(1451,14462819353826146312208),(1452,105564659392553),(1453,1153027620230922289),(1454,216195324518277137),(1455,3246811620502199762961),(1456,4362584105),(1457,1031425481885556869),(1458,1148524020201087142),(1459,14462814868371346866222),(1460,32439284260889),(1461,727939572700668332718904590344),(1462,26391030816776),(1463,35738288906265),(1464,1144037463540572252),(1465,119686534126683053747322905),(1466,9445881489759424389280),(1467,34088820334614),(1468,193137386508090400267556749316),(1469,564532698138107373520033136656),(1470,51987721358538431929761808),(1471,884815),(1472,4501271293853754974231),(1473,1512804170622910521365),(1474,125906229493925),(1475,15369412773),(1476,125907034890421),(1477,1582183945549855294934464673742852),(1478,8188035149),(1479,67073565040675),(1480,3246955758233149841433),(1481,3579064697305511960584),(1482,35736879570961),(1483,698235057715132394369278246930),(1484,572024230267805751),(1485,463906499706937385),(1486,1148547113099706558),(1487,423386749323436063),(1488,1582188899123548771359143726563344),(1489,842268249013362720),(1490,5923146977392594690244548810153988),(1491,69823350825001),(1492,30529029805962833669799940),(1493,59380809375812),(1494,110621361551682785256013870),(1495,722987208006798498413974454276),(1496,61026049794084),(1497,554629177676250378731163729936),(1498,14610172621787475927056),(1499,67077659254834),(1500,35736879603737),(1501,8486317514509389709340),(1502,572024230268117079),(1503,463901001410486280),(1504,1153061708111528111),(1505,12148048025),(1506,391847256132993049),(1507,1193495687527440388),(1508,216057726263300),(1509,215425142586392244015402713092),(1510,1058448727910678691),(1511,824258248752439446),(1512,69826370846771),(1513,32439150026777),(1514,3246811622151735681029),(1515,38387305919409498479984711),(1516,3246910701343672049672),(1517,571992890495377430),(1518,128654404575399),(1519,454892702778163205),(1520,215510050996295),(1521,3173164278886158188548),(1522,53330676531231),(1523,53330676473887),(1524,102266796204086),(1525,1031430429688012948),(1526,125905692565638),(1527,129205167038618),(1528,3579064689608527888401),(1529,1062977070777606307),(1530,837726160439271482),(1531,8486317520557777895526),(1532,463919145969852438),(1533,463918595274367001),(1534,3800421122591674408985),(1535,9445602261633785397393),(1536,69822948237350),(1537,53330676416537),(1538,101167217672229),(1539,60479649685552),(1540,140754603065568),(1541,53330676359193),(1542,436900846740365337),(1543,69826371108955),(1544,1008905833676054624),(1546,38387933023129164310626320),(1547,53330676359185),(1548,14647169698224553762867),(1549,495452589698654246),(1550,653654103178505948025053118473),(1552,436900846807621664),(1553,129757741613093),(1554,12147916837),(1555,1040435979809480854),(1556,32040113307015622168920080),(1557,7248568412),(1558,1810554),(1559,1040485),(1560,1031425481885720729),(1561,3800425643785501351944),(1562,69825901346854),(1563,56630217932847),(1564,3800425643785031327761),(1565,91816603738182),(1566,436900846807261209),(1567,4685972943763988004880),(1568,7084279393766033498176),(1569,107),(1570,3320765255824458522654),(1571,314468809833471633321965903888),(1572,69825901322327),(1573,11788391926418074075545604),(1574,454892702644117542),(1575,30239120105491),(1576,65289410742128095838478472),(1577,1787996128852484100),(1578,837725059920863261),(1579,59380406648900),(1580,855785096552390815),(1581,59380406329380),(1582,193134666092882810383789850628),(1583,218256615178265),(1584,3557064739),(1585,125907235610661),(1586,32040113316027771239383056),(1587,262472608100391528860559532080),(1588,6778552356),(1589,864780199165861952),(1590,292768064330965033),(1591,14610298741271021862988),(1592,1783492529762345038),(1593,794701),(1594,753755),(1595,794715),(1596,118760410349661),(1597,32947139699609121939767312),(1598,7248552027),(1599,990910678431932569),(1600,884787),(1601,1769944892676685828),(1602,193135270740314107678650736649),(1603,247725470047821846),(1604,217894071489105704831718440980),(1605,193135270371347694958948777988),(1606,3579064680812233498632),(1608,14462814860124271362078),(1609,1955584570788981940228),(1610,396364598179258390),(1611,4021795574920461557790),(1612,900816142943199364),(1613,35738087776297),(1614,29140413898787),(1615,549499084701319205),(1616,463922444571959369),(1617,436900846807162889),(1618,1459221259950268425),(1619,7247896585),(1620,65288783422201560281809029),(1621,990910678767403141),(1622,12148088985),(1623,14647169687227289714692),(1624,55529901039652),(1625,855784545856987286),(1626,837717913430867999),(1627,3557007379),(1628,55531981414441),(1629,56631425900591),(1630,680091924392255496),(1631,252563344060155608334577418256),(1632,119687235224578136406892576),(1633,7969822189595405746312),(1634,10805059632),(1635,65288746528717261757423752),(1636,4362338321),(1637,4362313745),(1638,6174449700),(1639,53329871011869),(1640,2804229396312455528452),(1641,4685909893919766347805),(1642,454906446874968093),(1643,745501),(1644,77380624414756588567658654),(1645,50581091885081),(1646,53329870954521),(1647,6778789917),(1648,1044961021390069924),(1649,436900847076180041),(1650,6789194545579271716903),(1651,876645),(1652,454892702174224403),(1653,129207650459804),(1654,7379517383582249967668),(1655,1040434329870999715),(1656,125906430894243),(1657,923325895078477964),(1659,572013784035156041),(1660,108312969625734),(1661,128656551936028),(1662,1040457419346722981),(1663,8523620381),(1664,8560118005452542083217),(1665,4381495706021261492624337459609732),(1666,1040432681274597526),(1667,3246955748884884955141),(1668,990902432094724249),(1669,10403119255),(1670,4685909886771397091381),(1671,6913040420),(1672,9445881512852389896375),(1673,9408839381174296338594),(1674,1144013822497169534),(1675,125907571744937),(1676,8523669566),(1677,8449514110450958409861),(1678,572024229798092847),(1679,8449545644995675234437),(1680,7121298999197774045336),(1681,8560118007651766509701),(1682,127558718095469),(1683,1148519072331587753),(1684,99516675170438),(1685,12349530247),(1686,815240603197677592),(1687,684603773108674584),(1688,1153061708312830135),(1689,8523726942),(1690,15906472107),(1691,262473817026211141840735059986),(1692,1783492529426800718),(1693,463926292795432998),(1694,55617340003333672759754888),(1695,3579082729848782200849),(1696,1071984270166532259),(1697,1810491),(1698,7379508347242648707124),(1699,810737003905851444),(1700,842274297670394025),(1701,869297544769233062),(1702,574464631308560197744541761668),(1703,6198678022550444384296),(1704,1040457421292904614),(1705,140203773452492),(1706,1040457421293019305),(1707,77379554481080115515359380),(1708,114912388489360),(1709,139653681873022),(1710,454917443333562373),(1711,65288783480757152201777297),(1712,1941596),(1713,9371761236095836127358),(1714,436897547266080836),(1715,35738087776288),(1716,65288783480748355504734344),(1717,828761848581095557),(1718,11878801470),(1719,126455314186407),(1720,119687235161515096971542558),(1721,628940037260355104867970351230),(1722,128656552181818),(1723,15705145516),(1724,56630217924649),(1725,386269332112014665571836854288),(1726,628911625031406149845175746576),(1727,1031437027764445348),(1728,869299193969320086),(1729,1787958191875989522),(1732,6778789965),(1733,212949262803023434589264822288),(1734,18112881628078557489898240913197645828),(1735,572017629976780838),(1736,7969849226587675009158),(1737,6899875013320668119180),(1738,125906229297285),(1739,7379517314305567694857),(1740,3246811622151467221009),(1742,8707655931444424056965),(1743,125906229502109),(1744,32040076413527476763066395),(1745,36875115532630998487883826),(1746,98531217830747366064988228),(1747,869297544165146778),(1748,140200686084266),(1749,4501356870494354628658),(1750,66498447125092136012382340),(1751,4685963940414098202712),(1752,38387305919409498479796265),(1753,8523653212),(1754,7248551965),(1755,100617462030500),(1756,495452590638030889),(1757,99517413482653),(1758,42885316042807),(1760,391847256133115929),(1761,67626743660580),(1762,69825498636350),(1763,1008898681950707761),(1764,810740296265924657),(1766,8707800064226497896588),(1767,247725469846380563),(1768,100617462063273),(1769,57430765657765662059315344),(1770,1148520721598955670),(1771,69825565515829),(1772,69520245214843587771252886),(1773,1941631),(1774,4685765761137155211288),(1775,3431490758462818295878),(1776,106115154485405),(1777,29139474259973),(1778,1026922973514604573),(1779,125359358951520),(1780,463904850170945558),(1781,463914746849394727),(1782,1148547113099509926),(1783,9371680162503832543252),(1785,495449290224181289),(1786,67077525037106),(1787,12282405017),(1788,1148548761897123998),(1789,65289410679056260041703569),(1790,855784545857069209),(1791,463897153052680200),(1792,100617461899412),(1793,824258248618221716),(1794,905319193217540233),(1795,819750801170038951),(1796,828761848245624985),(1797,1810559),(1798,65288783381669163501232261),(1799,34088820334630),(1801,10604470301),(1802,59380406329385),(1803,7121298997547969519769),(1804,12953493657),(1805,125354795442204),(1806,1148518521636069520),(1807,262459308292904642023077879826),(1808,9408911456361392824487),(1809,10604470331),(1810,1071986469458206883),(1812,824251651682672790),(1813,7969880750134926712968),(1814,8301863583471933489288),(1815,6641557535997004259380),(1816,1031432629449408576),(1817,783714856385847430),(1818,4362526767),(1821,65289410679057909309145233),(1822,869290396399902854),(1823,129757741424773),(1824,4706091014682797406519399298433158),(1826,1058471819668201636),(1828,311994440469385969398853124112),(1829,8117490718327281189009),(1830,653658939804252231110171492356),(1831,815246651384152198),(1833,69822365989273455750676614),(1834,779216205030457393),(1835,729669461565677654),(1838,10872741974),(1842,131398149677104),(1843,7379400247656378327068),(1845,14610172622886114959389),(1846,237708063293524588113074257929),(1847,4685824311230846017565),(1850,788225053687054499),(1853,8486358060652280864936),(1854,14757638469841804517394),(1855,29319919509883773121757201),(1856,463909248754376742),(1858,1947304460244021052212809321119768),(1863,55616823408919120069165201),(1867,455614528965879823710009999493),(1868,8486231943367959421030),(1869,16322195845417702990692356),(1871,56524071293054690513903766),(1874,6530931123547442233478),(1875,455614226734465457947457683590),(1876,463924642386845731),(1878,396364600662204435),(1879,69825498636310),(1880,7416329789343385321605),(1885,4021714505177285935108),(1886,864760954356506688),(1887,56221692011957276891422772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471599,get4 s2471599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc24f9c0ff13e5 0x27cc4298be719ce 0x1fa45b885350a5e 0x4fc3fe883f0936) (w 0x4fe1d8884f103e 0xd4c1a880fb1ac5 0x127425185a48763 0x2c40088c5c8937)) (q (w 0x27ce384842e907f 0x1c9a598cca30271 0xbb42e04b718d5a 0x307e3058c3e9827) (w 0x1d12647c37f06a5 0x1e1c3d182770202 0x358e12c8c8499eb 0x1ad26c2c23b0b59))) (q (q (w 0x8dc3a24d8783aa 0x239a6cdc7a30492 0x8ce11e82330486 0x7f40ac42439b36) (w 0x295e52b884100be 0x1402122c24505a1 0x562168c5d5088e 0x13345224d9b80be)) (q (w 0x372e19f864e9b7f 0x2e9c203819b1d09 0x384612183509be3 0x270a713c1970e05) (w 0x38de3cf82771776 0x9dc5dd8bf706ad 0xcb6157832c9777 0x1f2a5fbc04b051d)))) (q (q (q (w 0x18ec2024e39822e 0x2dae5b68b6a9c87 0x28fa5b9c1c316e5 0x2eec3e84e478336) (w 0x1ba41314bbb8f3e 0x361e0e18d869ca3 0x3966308860f1611 0x4e25ddcbbb1019)) (q (w 0x37c433c4b139626 0x19dc72186669be3 0xc6c0554e438ca2 0x21dc71389e29cb7) (w 0xd92713cbdb080e 0x73c2054e5f9792 0x191424c84d89cc3 0xcd41a34e638c86))) (q (q (w 0x39c602f829c9cd3 0xa217dc2fb1c0d 0xe2c7044029895a 0x382607b8e2e9c0f) (w 0x1c2471c5d911c5 0x14fc6ab407180aa 0x38be0048ea69aaf 0x35ca739c0071d2d)) (q (w 0x34ac4dc4d7384ee 0x22ce25c88b29373 0x295a720c3831c81 0x26c1624a57870e) (w 0x101405a8e46858b 0x3a645054e47880e 0x363a73bc7670156 0xd92313c62704b2))))) (q (q (q (q (w 0x363e0cb8b330c96 0x277273cc8b30c8d 0x8f41ab4bd197a2 0x3a16139837a9d07) (w 0x492743c6ed0e85 0x40c5414e898352 0x383607e8e0c9d17 0x12423b1c0430ec5)) (q (w 0x13dc07e800b0e52 0x1a6c73e4e8d93b6 0x3a4607e84f69cfb 0x3a42749c3111cc1) (w 0x3f46554e918886 0x3a5e0f58cc69d2b 0x2dca74ec12702a1 0x149427e4ea1861e))) (q (q (w 0x3a9e08388889d47 0x2a12755c1070e99 0x40c0c84eb38206 0x3ade1298a7a9d6b) (w 0x317c6c180e314e1 0x3b062c985be9d73 0x61a761c1071509 0x86c44943a98752)) (q (w 0x3b1e251871a9d8b 0x21e2764c33713b9 0x36409a4ecb844a 0x3b364ee884481b3) (w 0x1f3a767c2350e65 0x256c4ee4ed1985e 0x36ec4f388929da7 0x85c4ab812493cf)))) (q (q (q (w 0x3b5e13b88889dab 0x153c6064ed98fa2 0x3b7611e83969db7 0xd94130825f13c1) (w 0x32e42d14edf86c6 0x1c5414ee1844a 0x3b9613b87be9dc7 0x4e265ec03b1979)) (q (w 0x181c4c84ee78512 0x3bae17886429dd3 0x3652776ca190d01 0x232453f4d958202) (w 0x3bc632a864e9ddf 0x285272ece5d1045 0x150c72541018202 0xaf424888230156))) (q (q (w 0x85450c4e4b856e 0x1f763ee88c49de7 0x2b8a5a9c19916a5 0x1cc16b4ef58436) (w 0x3bde0ea8cc885af 0x3be62fd82ff0c69 0x3b761ab8edd06a5 0x1fda77dc4d70aed)) (q (w 0xdd277ec809076e 0xa641cc4eff8732 0xd4214cc37506f6 0xfcc1b94f019a2a) (w 0xcec19c88749e07 0x1d9c41a87d09e0b 0xcc43f54f07901a 0x21dc3fb4f09865e)))))) (q (q (q (q (q (w 0x3c3632589869e17 0x15602a823f0061 0xfd41d582ff0d0d 0x3c4619d80049e1f) (w 0x16c22a1c5430e71 0xfe41bd4f139492 0x8a46574f1584de 0x37e650c8df8995f)) (q (w 0x300c78bc1811585 0x3c6e10586909e33 0x3c764de865518e1 0x185a78fc5450921) (w 0x276c2d84f21895e 0x340472d829e9e47 0x3c9607488769cb7 0x2c5a02ec05d1d61))) (q (q (w 0x8fc16b4b1780ea 0xa66085829885af 0x24fa758cf0d068d 0x26fa793c3f3162a) (w 0x29a46104f298a72 0x183c2d64f2b8c36 0x3cbe13b8a849e5b 0xc455a82b505a5)) (q (w 0x1ec02e4ab580f6 0x2924460405d847e 0x3bb67768aa89183 0x13fa798c0eb1101) (w 0x13fa799c6550ab6 0xcdc4fa4f358a4a 0x3a061768e8093eb 0x220a5b7c3c116dd)))) (q (q (q (w 0x3c663e387cd1e32 0x19a43058f3516f9 0x1ae43988f330cce 0x159477b8e351886) (w 0x1f1c3378f1916de 0x3c663e58511022e 0x6645ec4f358f7e 0x3cde1be837297b3)) (q (w 0x3ce60fe8e3d027d 0x38b279dc1a31521 0x195c6d14e2d81fe 0x3cf60828c8e9b47) (w 0x2941fd81a91bb1 0x3cfe20387c29bb3 0x3d0613f837b076a 0x3d046f6862f1c41))) (q (q (w 0x49412487f30922 0x27404d800b0ac2 0x3cf40dd8de10132 0x38864e8852308a2) (w 0x2c34387f31aa5 0x2841fd81ad1bb2 0x354c71082069aa7 0x376679e8de10a46)) (q (w 0x9fe1b58b9d04fd 0xed40dd8de11e7d 0x36ec1c08dd8973b 0x101c3ac4b9d973a) (w 0x6ec6f08b9d1046 0x1cca5cec3f9076a 0x1a0a6eccdbb0202 0x9fc1bd4e218d1e))))) (q (q (q (q (w 0x354c0c389a10366 0x9fe05283fb12ae 0x3cfa4d0c5411c41 0xed41f988150376) (w 0x13a413f85611342 0x37841248491004e 0x323c44985450a82 0x236213fc9d1020a)) (q (w 0x9fe296827f1226 0x10146e381d90edd 0x9fc6dd87c31e7e 0xfcc1da8e01191e) (w 0x4142a085611342 0x9c488427f9bc2 0x6cc0db818706f6 0x2841fd89a1035a))) (q (q (w 0x224c0828de104fe 0x19a432b87c0835b 0x13a61bf8d6a84ff 0x17dc3478a9f0d01) (w 0x2ce45be45f78b62 0x2cec5ca85350a5e 0x24463b787cd0f82 0x24444d0cce70f9d)) (q (w 0xdfc3e187a304fe 0x8546fc49118702 0x24441f983ab12ae 0x375410389b09223) (w 0xd401b80990142 0x24446dd81010016 0x6b46f081051126 0x27c43e242078702)))) (q (q (q (w 0x89c2d18429085a 0x13fc3778bcb0c9a 0x2e542928527067a 0x183438d8b391676) (w 0x195c13f86670c0a 0x1f3c3d187c10a22 0x1f2c3b787c30f8e 0xdfc6f0810502da)) (q (w 0xcf610385650702 0x296c0b58b9d0315 0x6b4082800b0142 0x1d2448588888ddf) (w 0x12446ec80371bda 0x27c421a84290016 0x224c10d82490dde 0x81c082833d1b76))) (q (q (w 0x394c013875e867b 0x3b547258d0b0016 0xeac1d6895714b6 0x81c19e83f31126) (w 0xe041bf81ad020a 0x365452d8ac4835b 0x2a103c3f31126 0x1c473433d9b2a)) (q (w 0xcf60d68d9f067a 0x10dc2288ded0bc5 0xb042fc8d850b62 0xdfc1fc836b0432) (w 0xcf411d8d9f040e 0xbfc160436b835a 0x114410c8ded0baa 0x158217fc98304f2))))))) (q (q (q (q (q (q (w 0x1a043418b05014a 0x16bc2f189f10d1e 0xdfc6f089db0b62 0x27c42fb46ef820a) (w 0x276440645f7886e 0x192432b88071002 0x17e410c82530cce 0x17dc2f185ad0bfe)) (q (w 0x8ec1b582ff0dde 0x6b46cf8207067a 0x6b61bf8de1020a 0x1742103c10506a6) (w 0x16400542ff8bca 0xd4498433d8066 0x17de6b4815486d7 0x194c0d280b91189))) (q (q (w 0x30f42bb8b410932 0xb9466b866d0cd2 0x76428b85391806 0x126432988c48ddf) (w 0x2d042bb866d0cd2 0x76428b8571034a 0x3c406b864e8ebf 0x35e09a8139001e)) (q (w 0x236a488c26b1c5d 0xb9460a49318206 0x22424abc6750cf6 0x2bba4d8c62304ba) (w 0x2a7e27f84fd0236 0xac46d82370f85 0x2e762a78a74958b 0xf3c1cf82eb0ced)))) (q (q (q (w 0x1f6410d834a9aa7 0xeaa562c0df158a 0x327c3334d69857a 0xcc432b88791ad7) (w 0x367e21a84909b0b 0x369a4a4c37f1291 0xb626d3c97b055e 0x31126ecc2b51202)) (q (w 0x335c2028407037e 0x37e630e8ec09bc3 0x392e33685351379 0x1912760c8930ed5) (w 0x22ca23bc4770992 0x3b5632186470c4a 0x3cf613b807b0015 0x642499c3371265))) (q (q (w 0x6647364f3f820a 0x3d0e2a785029e83 0x227e4c18981113d 0x390a7a2c2770edd) (w 0x3be43404f47877a 0x18143324f498756 0xc344624f4b8ca6 0xa141b34f4d862a)) (q (w 0x36ec08088da9e9f 0xd9c1788c848203 0x3d4612e8de91b72 0x1ffa7a9ca690a05) (w 0x3a42854f5590f2 0x32360238c8c9eaf 0x13da7acc6570c9d 0x2c427adc1030886))))) (q (q (q (q (w 0x2e627aec6110c1e 0xc541474b998cba 0x17127b0c0491ebf 0xdda7b1c62504b6) (w 0x5c62e4f65940a 0x28b44c08ece9ecf 0xd12767c8e10bba 0x31147304f699e12)) (q (w 0x310c66b857d118a 0x3dac1e08de09ed7 0x27ca7b6ce350afa 0x15f454b89f38036) (w 0x38563038e149edf 0x2b6a7b8c1171089 0x259c33b80d30416 0x5c1e689611802))) (q (q (w 0x35456c4adb9aa6 0xe8433b85f5041a 0x17d66a9801712ce 0xd9c1b181a1023d) (w 0x17262e48d0292cf 0x109c20f81fb1061 0x110c12785b09a07 0x1a540218466849f)) (q (w 0x27bc46286b50996 0xc3418a86b88087 0x2a2c0728a1093df 0x194c66b82290442) (w 0x35aa7b9c66d0cd2 0x24b27bac6570662 0x176c151492d83ee 0x1ec46d4f7780ca)))) (q (q (q (w 0x27e27bcc2770322 0x2a5401d80211caa 0x1ec1c8818702ce 0x151454488db1546) (w 0xa0c7bc8541027e 0x395613b8c410682 0x7cc719893d027d 0x3d543e187591caa)) (q (w 0x2b4c133493d844a 0x2b8c146813905c6 0x1a5466886e70096 0x181c10f89750b4a) (w 0x8940068ce90936 0x10a433284f70a0a 0x181c2d085a50c92 0x9dc46d81bb044a))) (q (q (w 0x221c4ae449b8f86 0x151454483af1336 0x126c296818502fe 0x9dc11289310eb2) (w 0x181c4cd41858f86 0x3de44aec52d0937 0x24f43bb8931030a 0x8947aa87c304ee)) (q (w 0x9dc6208f78830b 0x15047aa87c3127b 0x25ba544c56512c6 0x3ab44c2495392a6) (w 0x29842e385fc95a7 0xe9458885e30552 0x10dc21e85ad11b6 0x147427b80d51eb6)))))) (q (q (q (q (q (w 0x17fc44080df130a 0x1ffc19886570cce 0x88c10e87c3127a 0x1ddc4b18a890436) (w 0x61440d828302da 0x39a249ec5410aca 0x24c47bc496381c6 0xba41d0493184ee)) (q (w 0x182c38d8527074a 0xcc462189630cce 0x1ffc174c9130cae 0x5b440987c31262) (w 0x2a267ae85b09263 0xd1410d8c419c62 0x9dc4a687ed065e 0x5b440982e90ffe))) (q (q (w 0x1d6449888230f86 0x206c49e85410aca 0x10dc4f84823830a 0x27c610e8c609263) (w 0x27c441182231bc5 0x2c2c43a4823927a 0x17ac38c493d92c6 0x2614756864f0892)) (q (w 0x10dc4088817127a 0x199c29a852f1512 0x244c10d8223043a 0x3d5419886571102) (w 0x206c40c88130ffe 0x204e13b8c408e33 0x9dc409824d11b5 0x61440d816d0e32)))) (q (q (q (w 0x206449787c31046 0x46402141859046 0x164c434836705e2 0x17142a8864d0b2a) (w 0x112429889d9141e 0x195c450404384ba 0x151421a8d088a63 0x1f6408087c28e33)) (q (w 0x3c4476f4101830a 0x16344ba859f0036 0x101c7508404830b 0x32bc62f4813961a) (w 0x24be1e18e269047 0x317c58680ad1e0d 0xef41e187fb1076 0x16cc14c84fe927b))) (q (q (w 0x294c29289db108e 0x86c62187d10e36 0x25bc2ff84a3127a 0x10041a0883b1436) (w 0xed40b685650252 0xf0c3fd83bd101a 0x24f628888468533 0x311214cce430532)) (q (w 0x286c205853b0a66 0x1e7c0e589bb078e 0x4ea14cc83b0532 0xf14199834b107e) (w 0x26ec1a3840b078e 0x222241fc1cb01d2 0x9dc41a892d0206 0xee43fd880d1617))))) (q (q (q (q (w 0x31062a08767077e 0x21dc7b3812b0915 0x2e3c7b3412b865e 0x262c32b88810662) (w 0x32bc42882990256 0x20ec6208b7318be 0x21340e189630f3e 0x195c6d5412b83b2)) (q (w 0x24b4783448b8662 0x256c3cf80df0a5a 0x3b2c1a28cd50696 0xffc4f187fb0fa2) (w 0x3106428883b0fce 0x1d9c1ab891b1c9d 0xefc70087fa98c3 0x20ec336860d118a))) (q (q (w 0x181c7754ce999ce 0x1014674853b118a 0x3fc66b8ce71076 0x6fc0e9884d1882) (w 0x72c3c18851039e 0x39b2620c313136e 0xa2c148819905da 0xfcc3e44ce9880a)) (q (w 0x11c405e82dc9b57 0x26d43fd40bd853a 0x2032238c48f080a 0xc8440e84711db2) (w 0x9046a680bd0612 0x207205ec4370886 0x3cb44ed44719156 0x22241588219052a)))) (q (q (q (w 0x632455c4430482 0x37443e849b59b4e 0x378e03d8eb49a9b 0x389e13b8e019112) (w 0x38c612482371111 0x6544f18703068d 0x20ec6de4e4f866e 0x3a445f988889cab)) (q (w 0xd3c07d888897e7 0x1f9c1c6823d11ea 0x9ac7388e1c9cd3 0x38c43e84e71870e) (w 0x2d2a75ac3511d43 0xed445a46ef8dde 0x3b7e7508892916b 0x298a630cc610fa1))) (q (q (w 0x2c6440687d1116a 0x22243dc81cb10aa 0x1e0c082879f020e 0x22d640e8c6101fe) (w 0x222445a837f11e9 0x1f4245acc61020e 0x1e0a3d7c7af1182 0x229c1aa83811772)) (q (w 0x1e7c3b387b90f5e 0x1ebe40e88b5040e 0x25243ca88c31d4d 0x1ee23cac7af06fe) (w 0x1e7c3ca8c411a9a 0x2d5445a881d040e 0xf9c47b47959d42 0xd3a3d7c4270842)))))))) (q (q (q (q (q (q (q (w 0xf8c42a48a7820e 0x22d632b8651101a 0x3ad41c5893d0f05 0x44c0de81349293) (w 0x1c3412c8c829633 0x1404630c44d15de 0x2c644cf8137007e 0x3bd258cc11716be)) (q (w 0x1ad41ab8c61061a 0x322c1b38bc90a02 0x45c1c487b91076 0x1fec75a838b0f06) (w 0x7246cc4c838f2a 0x17842e98c689a9b 0x20ac28d88cb10a2 0xd5c01d804b0436))) (q (q (w 0x353464181bd0272 0x2c6406f80e101ce 0x252422a8847022e 0x1ee41c587830ece) (w 0x3ad43ca87fb0712 0x1e0c5b48bbb08ab 0x3ad43ca87fb0716 0x44c64a81348ba7)) (q (w 0x252605a81e08bc3 0x1fec1b383371775 0x3b141484bbb8f2a 0xbb40f08315008a) (w 0x1e0c200883b1776 0xe243dc85650716 0x174c22a879f1d6a 0x31847568c829777)))) (q (q (q (w 0x37c0258045001e 0xe2c3c181350272 0x1fec75a83890f72 0x30941484c838f2a) (w 0x78409b831501be 0x27741b48259190a 0x20ec4238c831776 0x15941c587830802)) (q (w 0x1e543fd83890f72 0x11562e984551d6a 0x11542e9c117108d 0x1e543fd838b0f06) (w 0xe2c3c1893d1d6a 0x17fc52844559d6a 0x22d45268854927b 0x2eee2ff866514a2))) (q (q (w 0x2b3446285d317e1 0x20ec6d4880d16d2 0x213428b83890f72 0x3ad41c5878308aa) (w 0x21522e9c7950ff6 0x14d429785d312de 0x12442f385f91776 0x174e2ff8455109a)) (q (w 0x213428b8b9d108d 0x3ad41c5878308aa 0x3c3a5ddc7950ff6 0x7944bd816b0ac2) (w 0x1e7c0828f3f031e 0x115442687670a72 0x2eec42a84b3095e 0x174e2ff85d30cda))))) (q (q (q (q (w 0x30962a483e30d05 0x309464accff10a9 0x1e7c4ff8c3d101a 0x1e0c22a884d0a2e) (w 0xeaa612ceb50716 0x3cf403b832905e6 0x105c1c487671e7e 0x30fa03bceb5081a)) (q (w 0x19dc036854d165e 0x2da41e68f3f141a 0x1ee420b8077101a 0x151432884930712) (w 0xe2c3c18455109a 0x1de3ca87fb1d6a 0x2b9c02280150175 0x21d456e8f4d03ae))) (q (q (w 0x9542a6861f187e 0x30045068677021e 0x2da456683cd12c2 0x3d345ae40bb8ca2) (w 0x154c2a6861f187e 0xbce3288a0d0cee 0x15c42ba852f15b9 0x211a339c6730c3e)) (q (w 0x108c0dd8673177a 0xbcc1da83d307aa 0x1dc32888930436 0x145c2498855184a) (w 0xe243dc8455109a 0x1fec75a838b0f06 0x3d2203bc83b0f2a 0x15144d642f387c6)))) (q (q (q (w 0x29404d8329020a 0x108c57c86850ac2 0x211c08b8c830376 0x20345b4848d0712) (w 0x145c612807705e6 0xe2c3c18455109a 0xca675a87950ff6 0xca420683eb10fd)) (q (w 0x12342e98eb500fe 0x1f44612807705e6 0x14d43058a5080ef 0x211a05dc5170176) (w 0xcdc1da82f393ba 0x3ad41c58783101a 0x320a194c7950ff6 0x2da40dd8847022e))) (q (q (w 0x1154426880d0a2e 0x1fec75a838b0f06 0x283c56e45d38f2a 0x18b4603864515de) (w 0x45c5f886a30e86 0xc2424885e7108e 0x2ec19485d30846 0x20ec4068b69159a)) (q (w 0x213428b83890f72 0x3ad41c5878308aa 0x2ee03b87950ff6 0x1244194c2b50fa1) (w 0x2ec75a840d0756 0x14d452845d380ee 0x15342a98c1f1652 0x21540568a0d0cee)))))) (q (q (q (q (q (w 0xed445a83e31062 0x179c15d897b0846 0x1fec22a884d0ece 0x12442e980bb0f2a) (w 0x17ec34240bb80ee 0x124464a8da907c6 0x27fc61e880d0a92 0x145c03b80bb0f3e)) (q (w 0xe2c3c18455109a 0x197446340779d6a 0x174e01080d08177 0xeaa313c3d30c4d) (w 0x7142bb43298652 0x1d0c38b86a30a6a 0x191c31683150e7a 0x2da4406487f8c82))) (q (q (w 0xb5432282b51e9a 0x214439e824b0c5a 0x17fc30586070e2e 0x179c20c883b10fe) (w 0x115442685170fa2 0x1e543fd838b0f06 0xe243dc80771776 0x152c42348c79d6a)) (q (w 0x213428b852f0ade 0x3ad41c5878308aa 0x2be6529880c935b 0x1f444d688c7159a) (w 0x1dc1c487b90822 0x231e3ca87fb1d6a 0x104456683291019 0x3ad403b83890f72)))) (q (q (q (w 0x23c2194c7950ff6 0x17fc30388510496 0x20ac32a852f0cca 0x213446387d109a2) (w 0x2da457c49ad88aa 0xca43e889ad15ba 0x1e543fd85e7118e 0xe2c3c18455109a)) (q (w 0xca675a80770822 0x2ac06880790921 0xec40683ab055e 0x1d9c0c98b9316d2) (w 0x213428b87950ff6 0x10441c5878308aa 0x3ad403b841b0832 0x36ec70040798652))) (q (q (w 0x199429685390f3e 0x213420d86530c06 0x106e75a807708aa 0x182c38b8f4d1199) (w 0x1282463cadd10fe 0x132406f887f1386 0x7140898079026a 0x1e543fd883b118e)) (q (w 0x213428b83890f72 0x1a2c337838b0f06 0x106c03b84551d6a 0x14e406f817480f3) (w 0x1b471b89c3039a 0x17fc30382dd10a2 0x964145821b0832 0x2034479815b061a))))) (q (q (q (q (w 0xe2c3c1884d159a 0x1e543fd83890f72 0x1dc22a8eb50d16 0xbc4782836280db) (w 0x1b43238643099e 0x1e412c830d1692 0x1ee43ca87fb1076 0x3ad422a884d0712)) (q (w 0x270416e406d8836 0x17fc30388510496 0x195429784910cca 0x2134194841900da) (w 0x1f4403b84551d6a 0xedc19b82f280db 0x1b440e87950ff6 0xc4c73487b880ef))) (q (q (w 0xedc1a084050fa2 0x1b440e87950ff6 0x1de40680770f06 0x1e7a03cce311785) (w 0x1e0c76e86ef020a 0x1b440e879500f2 0xed41b240798fa2 0xbce28e86fe82eb)) (q (w 0x3c6476e8a631d4d 0x101c1da83c310aa 0x1fec17987830396 0x1e4426879500ee) (w 0x1f4203bc06d103a 0x1dc3dc8c411386 0x1e607f806d103a 0x1e41cb88bf0fa1)))) (q (q (q (w 0x1e5403b87b91882 0x1e7a036c06d103a 0x3b62036c06d1dbe 0x1e63e8807780f6) (w 0x68405880111715 0x4d409d84070816 0xd1c199834b03b2 0xca675c869e85e7)) (q (w 0xe9220dcc171741 0xe3c68144558662 0x1bfe489880c8943 0x2224248807b1bb1) (w 0x1e5613b87670a8a 0x284243fc1031dad 0x37c03687e70a72 0xeaa463c87f0f3e))) (q (q (w 0x231c3e848cd87ba 0x1b41a387e6918f 0x203419880df135b 0x231e03687e7118e) (w 0x20c24e0c0f51dad 0x2be62138421064a 0xa9a0bdc17b1b4d 0x269a597c065071e)) (q (w 0x16402f888910f6 0x28b25aec3870ece 0x50c47d4b8b8a3e 0x23943dc4ba19c7a) (w 0x1e0c0ec87d1136e 0x9042d84bbb8a3e 0x37cc32087b90bfe 0x134409f8c090c36))))))) (q (q (q (q (q (q (w 0x2eec4158a010fa2 0x159434788c709ee 0x69446248c7903a 0x100c4df8c210a5e) (w 0x389c40649bf861e 0x101c245879f0376 0x20743e8883b1696 0x244a5ddc06d0fce)) (q (w 0x30261dd83b91852 0x1e7a60fc1d31e51 0x30244068c1f1db2 0x144c0c08c431776) (w 0x231c22184371056 0x2d9a463c83b103a 0x25bc33685350e2e 0x165a5b3cc7d1886))) (q (q (w 0x310c3278489041e 0x195c43c85350a5e 0xeaa5ddc3311226 0x25ec4188c25855e) (w 0x1f443b38e2703ea 0x1f9c41d8bbb101a 0x231e463859900da 0x12444ed824d1afd)) (q (w 0x6c415882b51112 0x2032614c8c70fa2 0x231c3cf8c2913fe 0x231c66f8850918f) (w 0x30fc4ab86449853 0x14dc2ba81d10382 0x134466981490a9e 0x14de11f844483a3)))) (q (q (q (w 0x24842228e770f05 0x389c13b807912c6 0x14d440687b910ea 0x86c1ff82290442) (w 0x316c621866d0cae 0x181c63e87d1130e 0x30a43cf88511076 0x231e03687e7118e)) (q (w 0x1b43dc83ff1321 0x1f424abc6070b32 0x19b440685ff0f2a 0x14b466e879f1226) (w 0x30a603687e7118e 0x102c1878c750ebd 0x7644418ef71883 0x231c2968c29103a))) (q (q (w 0x135c18a86469853 0xe64466839498eb 0x320e2b2868e919b 0x222264ac0af08cd) (w 0xea2669c23f0462 0x7c405389c100ee 0x334c2a380778642 0x1e0c4638565095e)) (q (w 0x12c42a340a79852 0x231c2b282dd00ee 0x1e0c0538cd30642 0x27a442840779852) (w 0x16ca053c8c70a5a 0x10121d4c2a71156 0x325c462864505e2 0x19b462186550c16))))) (q (q (q (q (w 0x2a1c3348d3f038e 0x177441584d10a26 0x14b441d80a70752 0x1dc669881d118e) (w 0x38d463d866c814f 0x76c0e386550ca6 0x14b441d8a870cd2 0x1fec1d4c82b118e)) (q (w 0x4fc40e8b5d00ca 0x30a43c1856500ee 0x20ec7b6879e8963 0x30a43c183870ff6) (w 0x257c75282dc9157 0x22ac4e08079088a 0x20743b384b1014e 0x1dc6698c290f06))) (q (q (w 0x138c23582cc814f 0x287c5638ed90542 0x38cc055832300be 0x36ac222895f0502) (w 0x1d9c13b89c100f2 0x1e646384af0aca 0x184c4708a871055 0x1e43cf8ceb03a6)) (q (w 0x4fc66980a7095e 0x14b42b28077103a 0x1f446148783118e 0x1de463852d0dfe) (w 0x1e627984f502b1 0x255a053c65d0be9 0x277c1b842cd80ee 0xc244938123029e)))) (q (q (q (w 0x2b6a258c385083a 0x134c3cf44f58cba 0x203432a8795137a 0x19a43e885ff0c16) (w 0x20ec33689131886 0x1dc3dc88c70a5a 0x37ca3cac06d0fce 0x10ec41583a91c92)) (q (w 0x214441d839b1dae 0x4fc3378181059a 0x1f4461487830aca 0xc4c2058b610332) (w 0x1e5440e8a030f3e 0x14b437f80770f72 0x2f42d84077918e 0xc8444682d50e3a))) (q (q (w 0x199c2ff87d10482 0x2144328876703f2 0x21343448855185e 0xf7420e40bd80ee) (w 0xcbc19887fb101a 0x20e2166c06d0fce 0x1d9c19082cd129a 0xcbc3fd8077109a)) (q (w 0x1b43f38331101a 0x1e7c07489ad0fa2 0x1b43f38783017a 0xea61e48264817b) (w 0x1e7a21dc1f9084d 0x1f44190843b17a6 0x1e0c03b884d017a 0x20c221dc06d0fce)))))) (q (q (q (q (q (w 0x2034213841f0402 0x1d9c3e883210876 0x2f605e8077109a 0x220443c83bd014d) (w 0x83c174443b8662 0x1dc41d88790c9e 0x195c4d680e901d6 0x1b43f387830662)) (q (w 0xd9c1058f668dff 0x278c08b8e3510ee 0x1fea3cac32f16de 0x211c77b87951e4e) (w 0x1e0c41d829910aa 0x1b43f38077109a 0x1bfc40680bd103a 0x19b424e8874817b))) (q (q (w 0x195432989630b3e 0x8a411086670c92 0x2f44288ee90c0e 0x1b43f387831076) (w 0x2e54095840a817b 0x1e0c1898b611772 0x4ae03687e70fa2 0x21340fc85411c4d)) (q (w 0x134c4de429980ee 0x1e7c66b87958afa 0x2034095881d0532 0x20ec62187d10dfe) (w 0x1ee4095c06d0fce 0xa6440640bd817a 0x3a43cf87d10dfe 0xe0c3fd878310ee)))) (q (q (q (w 0x1f9c05e812b0f72 0x2d4c64b412b80da 0x20ec4dd8cd708e2 0x1e0c4728ab90cce) (w 0x192c4c388510fa2 0xe643f3881d068e 0xa6603680bd0256 0x1e7a238c87f1259)) (q (w 0x20343e882991616 0x1d9c50888810a5a 0x2f41c98077109a 0xa6603687e70256) (w 0x1bfc40684711e0d 0x4ac05e83930fa2 0xa64074879f0a82 0x213403687e70f06))) (q (q (w 0x17d443c40bd80ee 0x1974198812b9102 0x1b421d87e68533 0x37841da87c888e3) (w 0x1bfe3cf883b0afa 0x213428e8e911111 0x1f7a3c1c0bd00ee 0x14fc531888901fa)) (q (w 0x2f403b884d0a3a 0x7f426f8abc8fbf 0x390c42a44df90da 0xed428e853f09be) (w 0x21343b386ff0fbe 0x137e3e880bd00ee 0x1bfe34188c90759 0x1e5666b8c430f29))))) (q (q (q (q (w 0x3dcc110853b10e9 0x21dc4f180ed01ca 0x6423efcce719ae 0x9dc444807b0a82) (w 0x213405e81f31382 0x22ca26fc4df00ee 0x190c323819905e2 0x137e26f87d09057)) (q (w 0x3a5c0ac89111d31 0x2f40f9838716ba 0x1e7a41cc077109a 0xee41dd88391ed6) (w 0x20ec7a3848b10aa 0x1fec03687e70fa2 0x147426f880d1caa 0x1e7e05e8077109a))) (q (q (w 0x19145b58e870c59 0x3dac20588b31cda 0x199c1dc83bb0c06 0x20ec23883130916) (w 0x195c05e812900ee 0x1b43f3879f0f72 0x11c626f880d1caa 0x2f403b851d1099)) (q (w 0x22d453b885489bf 0x20740ff866712de 0x1dc42680bd08e2 0x1d9c49387d08f3f) (w 0x161241cc471103a 0x1e0a41dc6890abe 0x2adc4ab885114c6 0x2f4238881d03fe)))) (q (q (q (w 0x1f44423c077109a 0xf86238881d07c2 0xf9443fc1231b01 0x2f4238881d0ece) (w 0xf3409548898136 0x203419888890ff6 0x20ec42a865107c2 0x2f4238881d03fe)) (q (w 0x1f9c26f8077109a 0x252c42a412b80da 0x21344898a1b101a 0x14b4238881d00ee) (w 0xed452b412b8256 0x10dc2fa80df0bc6 0x16c44068347068a 0x8e445d82cd17e6))) (q (q (w 0x14b42ff87830fa2 0x137c3b38a1b0f3e 0x2154328806d0fce 0x2f41c281ff14f2) (w 0x1dc4268471103a 0x29e442a8c2f10a2 0x11c440e81ff070a 0x20e403b884d017a)) (q (w 0x28e413242cd8256 0x2ac1b382df0416 0x54c02f86070216 0xe3c14b829d0f3e) (w 0x20740ff87670506 0x1dc42680bd08e2 0x1b43f3832f09be 0xed420e43e18436))))))))) (q (q (q (q (q (q (q (q (w 0x7fc0a9810b1522 0x213405e8471103a 0x1b43f384df00ee 0x211c40645f581be) (w 0xcbc50d84f50a5a 0x1e0e3e8806d0fce 0x3cb429689350bc5 0x355c40684911226)) (q (w 0x20740ff868914fa 0x1dc42680bd08e2 0x104466c479f89be 0x215450d87830a5a) (w 0xffc3e885f50f3e 0x86c00b83e10f72 0xcbc43b834501be 0x20740ff82cd0ff6))) (q (q (w 0x1dc42680bd08e2 0x20e403687e709be 0x43c0b1406d8256 0x1be434c86d101c6) (w 0x37543aa83d90df6 0xdc00480070e8e 0x2640518757006a 0x26ec77140778142)) (q (w 0x3b1c4b740bd8012 0x25043ae816d1436 0x19dc31486790aaa 0x1da41bd83b50ca2) (w 0x4ae01a80371baa 0x1d3409585d50ecd 0xe433b861b017a 0x236c3288761076a)))) (q (q (q (w 0x24003837b07ba 0xd401b8dd50ed2 0x1d3c7378df0817b 0x2f3c1c385650ea6) (w 0x194405e8129027e 0x236c1da83770eba 0x24003837b07ba 0xd401b8dd50ed2)) (q (w 0x4ae4dd874c817b 0x28404c80bd0ead 0x1d3205ec7550146 0x7cc0ca8b3903ba) (w 0xd1c06f81510376 0x1d740048007006a 0x147432b83310066 0x58c70e874e82c7))) (q (q (w 0x1d5401a8bcf0ea6 0x58e04c80bd006e 0x2840b183fd06f5 0x2f4200839b0146) (w 0x58e01b8755006a 0x305c59c8df51189 0xb3619881950eba 0xe1c14e891d06e1)) (q (w 0x128c29782cd0e9e 0x21e433386690436 0x240038163150a 0x1d4c05e86570066) (w 0xdc3aa8035179e 0xb361da8a5a82c7 0x2cec5ca8b390651 0x17a42df43298eba))))) (q (q (q (q (w 0x1124751871b13ca 0x3554498806d0eb6 0x1d742b28f750eca 0x1d3425187550072) (w 0x1c00480bd17a6 0x2a14166888287c3 0x1d3c06f80eb07c2 0xca41a3896310f2)) (q (w 0x19a433387550662 0x2477180071566 0xb3605e86570ec2 0xed41fe81ad0255) (w 0xb343a9837b1a56 0xd420081631dc6 0x28401b8009000e 0x2f41cd87550146))) (q (q (w 0x1d541be8d2a8257 0x14b456b874c82c7 0xd1c50d80df01d2 0xfa41c287691dc6) (w 0xdec69583b5081e 0xdc0048007006a 0x1d4c19886570eaa 0x2f4095875902c6)) (q (w 0x4ae1da89ba817b 0x58e07f838d06d5 0x6b654285090ec1 0x542166c8770ea5) (w 0xcc01a81ff161e 0xca605e832f0a0a 0xd641c88b0f06d5 0xca405e832f0a0a)))) (q (q (q (w 0x28b43b243298ea6 0x1d3428687df0eb6 0x37c0a881f30ec2 0xcbc1948283068e) (w 0x2400380350ea6 0x2f401c80330eba 0x292c3ab43298a0a 0x26420383b5076e)) (q (w 0x6ec05e80a30142 0x7cc1b5838b11b6 0x141419480ff02a2 0x1c0048033006a) (w 0x6b400480071566 0x13fa0d6c009000e 0x2842b0432981a6 0x101c1da8e2087c3))) (q (q (w 0x2400381f111b6 0x37c0a881bb07c2 0x11ca1f0c033006a 0x2a5c2a881650bfe) (w 0x1b4c44589ff0a72 0x105c3a784d311ce 0x81465b885d071e 0xd1410d83e10e9a)) (q (w 0x2a1405080990eba 0xcbc3b08009000e 0xdac05e81ad0ea6 0xd406f81510376) (w 0x1d4c19783470066 0x7c40a84165817a 0x4fc67f874d01f2 0xcc01a81650ed2)))))) (q (q (q (q (q (w 0x5960048007150a 0x86c4e18c690ec9 0x10a43a883e19126 0x2fbc3ab43fd89ee) (w 0x1ce46f6806d1736 0xff42a2817f0ea2 0xe2c46d813f040a 0x58c1b581510e9e)) (q (w 0x1c01a816501fe 0xe401b80330012 0x2f405180a10132 0x44c0e2813482cb) (w 0x4d42b484fe840b 0x19021b5c0bd022e 0x17ec4ed87650c0e 0x153c3a386870c36))) (q (q (w 0x13dc1d584ff0ace 0xff62968009000e 0x2a121ffc8ad0ed1 0x1d84004800707fa) (w 0x11c60508561076a 0x179c10880e310e9 0xf84248864f0ea6 0x13dc4738429095a)) (q (w 0x63c29a852f0cae 0x23640b5833706ce 0x80c09c800f08e2 0x14b404c875d0376) (w 0x1d841b580df022e 0x6b40508007150a 0x2f400481651dc6 0x27fc0c5874c8423)))) (q (q (q (w 0x2400388d902d6 0xed41fe44718142 0x2842b0821108e2 0x1d8408b836b01be) (w 0x59477181ad0a5a 0x240038a85017a 0xff60508a4a8423 0x101c1d683e30eb1)) (q (w 0x1b14078816d02d2 0x1d5c09c800f0d36 0xcec19b85690e8e 0x303476d8dc10672) (w 0x28c050809913ba 0x2a143b080bd022e 0xdac1088009000e 0x3b8c0038a850ec2))) (q (q (w 0x3c60d6800902ca 0x27fc3ab83e31495 0x28c050809902da 0x1744224806c8423) (w 0x94449a85a90eb6 0xd5c43283e10712 0x1c27b842906a6 0x2f401c80370012)) (q (w 0x192c31d866484a3 0x9741b3828b1122 0xd5c1c4821b0e9e 0x37b403680bd06a6) (w 0x151439c8039006e 0x2a14108874d04a2 0x2f408b80f1000e 0xffc00481651dc6))))) (q (q (q (q (w 0x45c0d68007150a 0x240b28ee3017a 0x2f40d68b9c8423 0x1d9421e84f684a3) (w 0x19943a686070a8a 0xdc6f6873919ba 0x1d4c12887470072 0x59477180f10422)) (q (w 0xdae0048007150a 0x28d456e81d70aed 0x15442a589130ca6 0xbb43ae836b09fe) (w 0x370408b832f06ce 0x1d4c12880bd035a 0x3b8c07887590422 0x240038a8502ca))) (q (q (w 0xf860758bde86d7 0x1d6c03b84790eca 0x13fc22485510a96 0xbb401c803310ca) (w 0x9743a7825f1b82 0x2f408b832f06ce 0x4e4007869880ef 0xf640eb86fb026a)) (q (w 0x1da1ffc75d146a 0xdac0368f571226 0x1d64108875304a2 0x3c40d68007150a) (w 0x240b28ee3017a 0x2f41df875e80ef 0x102417186b48423 0x2cc10883691cbe)))) (q (q (q (w 0x15c42bb800f0a96 0x76443081350272 0x2a143ae811700ee 0x240b28ee3000e) (w 0x1d8407880bd035a 0x37c16680bc80ef 0x142c082874c81e3 0x37c05e8009000e)) (q (w 0x1c54280f10ec2 0x1dc00481651dc6 0x3c62de836680ef 0x167a0b2cb9d0179) (w 0x2cc2108c9750036 0x2fac3ac425183ae 0x168c0ec87530eca 0x440098135121a))) (q (q (w 0xdae05e81ad001e 0x7642b4891307b1 0x1d7417686b90dfa 0x2f4539889088e3) (w 0xed400480070e8e 0x2254058847688e7 0x9743a7836b0bba 0x11cc17685bd0b76)) (q (w 0xe4019875d086e 0x13fc2a8854908ae 0x1c542816510ca 0x6b408b80770a46) (w 0x11ce0048ee3017a 0x16f444a80b10585 0x11de22b875d05da 0x2afc1ff8d87129d))))))) (q (q (q (q (q (q (w 0xcec19b8bc905e2 0x11dc1b388910672 0x3d442c6874f06d6 0x5943ae84730eca) (w 0x148c27f855110ca 0x6b4771811700ee 0x240038a85017a 0xdc2ed85d087ff)) (q (w 0xfc63044738072 0x1d9c239874f17e2 0x1544432845707fe 0x45c03b852309fe) (w 0x2a1405e81ad1dc6 0x358a1ffc009000e 0x1d9a23bc0bd0eba 0x11ce05e826108e6))) (q (q (w 0x1b142bb853901ad 0x2afc34d81d70166 0x11dc3a7847306d6 0x192c32683390676) (w 0xffc4ee8dc106d2 0x1dc29184ff0aa2 0x2f40d68ee3022e 0x35e0048007150a)) (q (w 0xd9a1b5ced30179 0x45c1b5895b08e2 0x15a40eb8551017a 0xbb412e8aee86d7) (w 0xffe08b89dd06ce 0x13fc06b836b0271 0x2a147718165022e 0x2400380bd035a)))) (q (q (q (w 0x1d3408282cc81af 0x2a1406b80df0a16 0x2f40048ee3000e 0x5961258e4481af) (w 0x314a166c04b131d 0x35c3b0436b841e 0x11c62a2873881af 0x1d9c473814b05fd)) (q (w 0xdc3ae874f0086 0x1d8428f875b0072 0x2a140d680d700ee 0x52e05e8009000e) (w 0xe341a7823d11cd 0x2400380ff0296 0x1d7478b414b81ae 0x11241324473817a))) (q (q (w 0xc0698ead06ce 0x1a7c36086e901de 0x102c4e381db0d6a 0x1c0c00b83bf08e6) (w 0x1d741418347068a 0xcbc28f875b0252 0x35c3b088db10c2 0x2f40a5875300ee)) (q (w 0x240038a85035a 0x53c0dd89b688e7 0xcc01a834701be 0x1d3c1c880bd065e) (w 0x52c3a9835908e6 0x2f4004800711b6 0x15f443a447381ae 0x14e433486530eba))))) (q (q (q (q (w 0xd1c00b8cd7196e 0x11e605e832f068a 0xe3c19089930ecd 0x8843a789d90eca) (w 0x239c23c821d0416 0xdc29c86690c92 0x1d6c0048007150a 0x1dc06b87610a3e)) (q (w 0xcbc1a2821b08e6 0x11e605e814b0ea6 0xd9c1428e6505a1 0x8743b3898501a6) (w 0x2a541c7874f0086 0x5c23c874d03e2 0x1d741a3834501be 0xd6405080370066))) (q (q (w 0x4a40048007150a 0x35c3b0851f0eb6 0x52c3a9832f00ee 0x1de23980bd035a) (w 0x35e0c8807f0e71 0x16ec327414b88e2 0x13921adc89106b6 0x297c04244718956)) (q (w 0x7e44498f3f0592 0x26400480070a82 0x2c6477142c98146 0x3b8c5fe874e88e7) (w 0x2f4004838b0712 0x37c07f847288f3 0x1d9447589c30e9e 0x24003898711ce)))) (q (q (q (w 0x6b405e80370066 0x38b2239c6570ec2 0x13fa255c1ff0716 0x12ac7718117035a) (w 0x2f4004803300ee 0x27144d044ad8ec2 0x1cb43a7871711d6 0x11cc2ad853b04ba)) (q (w 0x2da41b38cd70cd2 0x1d7419b89610cae 0x1d8408b84ad006e 0x2401984ab1dc6) (w 0x11ce05e80770aca 0x170226fc1730271 0x37a43268c8505e2 0x4dc2f0847904ba))) (q (q (w 0x22fc4e180df1632 0x3b8c08b81ad0eba 0x2f400480770956 0xdc475874f0ec2) (w 0x17847a844798066 0x6b43ae8b19026e 0x321a285c0bd022e 0x38407388750672)) (q (w 0x11e43b28ce70a16 0x14ec47388eb0e9e 0x1d740038cd70cd2 0x12ac7718117006e) (w 0x2f4004803300ee 0x1c004874d0ec2 0xf6438087348673 0xd9c0d282ed0ab6)))))) (q (q (q (q (q (w 0x192c328852913ba 0x1c3a684730672 0x12ac77181170aca 0x2f4004803300ee) (w 0xce63ac84ad0ec2 0x11dc09c89490521 0x27745e883691762 0x1d3c3b483b50aae)) (q (w 0x86c1c48da90756 0x1d5c44989d10592 0x12b40b681ad0eba 0x12ac7718761022e) (w 0x2f42b280090066 0x28c05083390eb2 0x62c71180770132 0xce42a081f9020a))) (q (q (w 0xb2603b80a10eb2 0x41419ccedd0ea1 0x4a420080bd06b2 0x4d406f833888e7) (w 0x24239874d0396 0x1c094840106b2 0xb2405e8761022e 0x2840b44339835a)) (q (w 0x2a9c17f87668143 0x6c439c890b0596 0xdc27b84290106 0x86c0508bef0072) (w 0x239c4e1876506ae 0xcc01a815103e6 0x1c03b851d02c6 0xce43a580ff0012)))) (q (q (q (w 0x14fc39c41638132 0x1c4738bef02c6 0x5440f980a10012 0x147407f8033006a) (w 0x28603b83390e96 0x6ec0508d6711b1 0x1d2c28e80ff02a2 0x1c01a82c90672)) (q (w 0x1dc05e80330012 0x7fc6b388da8143 0x147406f81510376 0xd45e9874b068e) (w 0x1dc0198009000e 0x2f40508753065e 0xcc01a894282c7 0x16144e7818a8593))) (q (q (w 0x1d643a381f90d12 0x3b8c08b89f512c2 0x150405e87610592 0x2446c81630e9a) (w 0x1d920b1c077000e 0x3dd46f685ff1e46 0x21e43b386670436 0x25843a384c10cae)) (q (w 0x3b8c3ad8761022e 0xe401b851d0a36 0x6b4050875300ee 0xb2e0038009017a) (w 0xb2c0b180df1101 0x1c46c80a10ea6 0x65c20341638012 0x1d2c28e88ee8597))))) (q (q (q (q (w 0x37c019803501d2 0x11ce28e82c88673 0xed40fc8a530295 0x3b8c0b187611b82) (w 0x1d6419c874d08e6 0xcbc1a380df000e 0x2843a9800900ee 0xafc1d5414b817a)) (q (w 0xed40a58085091a 0x11cc77187611b82 0x28c04c85410322 0xce43a681f901be) (w 0x1d4c05e832f068e 0x1c00480770142 0xb2204cc1630eb2 0xe520a5c51d01f2))) (q (q (w 0xafe21184210642 0x6ec20383b507f9 0x1474019803502a2 0xd1c06f80e90e96) (w 0x26400380090e9a 0x2f40508753065e 0x3cca003c07702c6 0x16f434a835b0e5a)) (q (w 0x2dbc1b3850104be 0x3b8c6e0811712c6 0xd1c1a280170296 0xcbc03b85650012) (w 0x2f40d680a10ea6 0x1b433780070132 0x1d8401c80371bda 0xd44978768806b)))) (q (q (q (w 0x2f405087530eba 0x3d3c3a740358132 0xc2472e829d022e 0x7cc2058ee30726) (w 0x28c01b80330376 0xd1410d840106b2 0x26403b8007065e 0x2405e80a10ea6)) (q (w 0x2406b87508013 0xd42a1834701be 0x2843a9832f000e 0x178a003c0bd00ee) (w 0x16d42ef40098b6a 0xd62e5806c8067 0x1b201bc5d100d9 0x175403640398b9e))) (q (q (w 0x2662da828080ef 0x1c72050c5b50c69 0x175c03640a38b6a 0x35e2ed806c817b) (w 0x1b20a5c5d900d9 0x18bc036416384e6 0x9ce319806c835b 0x1b2140c5c700d9)) (q (w 0x9b4036427984f2 0x9c6138806c84db 0x1b2164c98300d9 0x2564036433992f2) (w 0xff6613806c86b7 0x1b2239c71500d9 0x3544036447799fa 0x12ae677806c88f3)))))))) (q (q (q (q (q (q (w 0x35ba256c7b100d9 0x1734036450b8b6a 0x150e720806c8a53 0x1b22a5c8e300d9) (w 0x344403645679bda 0x16ee51e806c8b53 0x1b22e3c9c900d9 0x2c0c03645cb915e)) (q (w 0x173e51d806c8b9b 0x1b22e8cd0500d9 0xc0c036427b84f6 0x85e2da82168607) (w 0x39ea2eac91700d9 0x394c03645d78b6a 0x176e487806c8bb3 0x1b22efc91500d9))) (q (q (w 0xb4403645e39aaa 0x17d66a0806c85a3 0x2c12317ce8500d9 0x3ddc03646338b6a) (w 0xbfe17f806c8c6b 0x1b234dc9af00d9 0x16d477c406d913e 0x2e003800a8b6b)) (q (w 0x2fe40858b4f12d9 0x8846c646c18892 0x19b41a283e10caa 0x339c4b1895b0cd2) (w 0x1fac772878c8d8b 0x10fe21f8dcc8da7 0x21bc15782c50155 0x5fc493880505ba)))) (q (q (q (w 0x129c257807b02ce 0x1c055417f800e 0xb1600388308157 0x210237ec0071069) (w 0x1c4364715800e 0x1cd6003887a8e3b 0xf9239cc007110d 0x1c45d43e5800e)) (q (w 0x1d3e00388fe8e97 0x249a3a8c0071201 0x1c4a34753800e 0xd6e003835a8eab) (w 0x2fb22c8c0070b21 0x1c4bd4757800e 0x1d6e003897e8eb3 0x23da3aec00713ad))) (q (q (w 0x1c04f4761800e 0x1d960038d28813f 0x38f22a1c0070a85 0x1c2e74767800e) (w 0x176600385d88b9f 0x177a3b4c0071195 0x1c6c845df800e 0x1e7e0038e8c8f07)) (q (w 0x340a3d8c0071cb5 0x1c67c47b9800e 0x1f7e0038e328fa3 0x1b23f3c0071b4d) (w 0x1c6ec406d800e 0x20360038f388ff7 0x128240ec0071369 0x1c57c44a1800e))))) (q (q (q (q (w 0x5ee003817a9063 0x12c241ac0071741 0x1c3d744b1800e 0xa740318032800f) (w 0x9dc0d8429f853e 0xc9c50f47af8562 0xade15b89509073 0x20c43dc81e90ea5)) (q (w 0x6a406580aa8f73 0xb5a41dc42105ea 0x39aa16bc5b50c66 0xf041df81dd09a6) (w 0x45c4b041dd98da 0xb2e16587029083 0x2aa381c6251825 0x213673988478246))) (q (q (w 0x18d61c381630c69 0x1d82428c3870b8d 0x215620e83ad02ce 0x188c2248c3b0d81) (w 0x104c1bc876090bb 0x42c5484861871e 0x398a437c3b510db 0xb141d647238e46)) (q (w 0xeec0df840690f7 0x16ac19c87d0910f 0x101219cc14b0d36 0x221c35783b91976) (w 0x8c454246af8b1a 0x7244f04889847e 0x55a445c13b026e 0x2c3c27b488d8ece)))) (q (q (q (w 0x22ae28f8ece913f 0x22be02f83e50e29 0x12b245ac05f02ad 0x3a478544ad82c6) (w 0x22fe05e88dc9177 0x231e5428c11114d 0x102618783bf0811 0x2d8a465cefd1375)) (q (w 0x246c0a648d98702 0x172609185c8829b 0x1d4c16381671039 0xf8c34542c78ea2) (w 0x238e3288676903b 0x23be027800112cd 0x24fa47bc7f11715 0x150a47fcaa91a16))) (q (q (w 0xd6a2a1c0d700ca 0x2364542490183f6 0x243e0fd8d9a91b3 0x1a1a48ac5dd1339) (w 0x9e410c49178b6a 0x167c7b785a0924f 0xdca496c6670c92 0x3b0c1aa492f87ca)) (q (w 0x250e1bf83549263 0x1e6a4a3c2071e69 0x2e8c76148cb9196 0x1f3411e8b0106ae) (w 0x24c409589a69293 0x1e6c4a488cb06fe 0x4d2095c7cd047a 0x311211ec12910b2)))))) (q (q (q (q (w 0x101c66b853b0342 0x20cc11e8a110816 0x1e6c09587e301d2 0x182c5d9412b9602) (w 0x122c59d88730772 0x8f66218ef71066 0x149c42cc20d08a9 0x8f41dc8f671197)) (q (w 0x122c59d88791226 0x3bdc41986571102 0xad430782da847b 0xb6c78f8a0085b7) (w 0x3acc542807b0886 0x1f3411e880904ee 0x23943e6423d8252 0x24c644987e291cb))) (q (q (w 0x1f3412088e5047a 0x34dc37b423d8256 0x261c11086490caa 0x1f8c77489631886) (w 0x4ac41988271126 0x3342413c23d1096 0x258c36288e5893a 0x8a411086490b3e)) (q (w 0x1b163038ee90cce 0x20cc41384571262 0x4ae11e884b0256 0x8f66ce8d3505a5) (w 0x4aa413cf2f0f99 0x1f32095c7cd1112 0x3bf470748899112 0x4fa498c8090fee)))) (q (q (q (w 0x2c5a4a4c4011c3a 0xee47b5879b0fbe 0x2204245819501be 0x236404d87e30662) (w 0x24c4738826f1292 0x22243e6883304a6 0x261c42586690a5a 0x1dfc09f88090cae)) (q (w 0x368a245c4010256 0x25243fb8efd066e 0x20cc245829d00be 0x19a433384a31112) (w 0x4ac3bf88090cae 0xdc414a85ac8917 0x10143fb83b50246 0x4ac3bf8809091e))) (q (q (w 0xc6c05583091112 0x212c24587cd0646 0x195c33385ff130e 0x3bf472742959012) (w 0xe341c387e30fee 0x4ac3bf8833052a 0x387214ac8090cae 0xb2c1b2448b80be)) (w 0xb2e19789e3068e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1918641547994135150596),(3,9445602261634724995232),(4,128106527785063),(5,1327236),(20,125357748953229),(25,128108407095399),(26,130857454583910),(27,127556637737062),(28,1071984267951915110),(33,255044967790932804413021413417),(42,59243748495756043683463301),(46,7416370333286044696709),(51,756688309946753156),(52,900803498022609028),(53,900812294115631236),(54,1044961021121601638),(56,69218235057809073017856133),(59,130855172620390),(60,8154348190872022229128),(65,108312365498509),(75,1824000733125787664),(76,819750800901554279),(79,9445602263284059545757),(80,131407344418919),(81,100067035111527),(83,4685752250338071846933),(84,436899747295633425),(85,11678236816),(93,69825297080375),(94,128108474212454),(99,9371954901325375021183),(107,128106594902118),(108,3246771087006041800723),(120,4095641094161493803030),(128,105563652882473),(146,10604445847),(147,12215107735),(149,1008899231706521625),(151,1771072099553774870551),(159,139653010686105),(160,455615133428830169469295992983),(164,572010485164728393),(165,128108473950310),(166,1008905833944350816),(177,100616656707686),(178,1058471819668267181),(186,105007051849750),(189,7121285480700766822549),(191,547231461933678811951114969221),(192,6510092305),(194,147019098369007654363368279152015016402960),(202,549474892626935839),(214,140203773485158),(216,12550750364),(218,101167352037535),(232,38386973837479377149435933),(238,2877984839714596003869),(240,237708063957665923211175624720),(258,3579064697305511960596),(259,140200014946461),(264,486445391383642117),(267,7010605021756537356391),(271,59380406231075),(281,12148088997),(286,505132735147832843853550944389),(289,12148056104),(290,125906229436456),(295,129757741490309),(296,3579091737044815364113),(310,92919941062758),(312,96218610196582),(313,140203772993638),(315,102815948365981),(316,100616522457190),(317,842273747377504358),(318,819750800968704165),(319,12483657820),(320,131407277252710),(330,1008908582454558785),(331,534841180249096177520994607154),(332,69823149596725),(335,564556274995850791849297059943),(347,842269348928454819),(349,129205569806511),(351,633883637795493608715499864216),(353,60476360892425),(354,106115691405456),(355,8117436689976502100125),(356,125907571605606),(357,351316509224001589),(358,3800358072196287201305),(359,237708971094869586091347935236),(360,8781397832704889380886),(363,591788537934720968390391930983),(365,8671001141774105477260),(372,237708063773230008221093273604),(377,29319698103928238987485204),(379,14646840908510499323908),(381,100067035119783),(383,8412616126399956435046),(384,102816082641063),(385,8560181062994285076582),(396,23576414886428376922570768),(404,423386749323091987),(405,574462213456943489783199744164),(406,58035339221018021035573392),(412,129757741391974),(414,92919605436553),(429,869295343665283174),(437,14647264262819464634372),(444,7010591510957521100953),(468,727939573032759270589312852002),(472,9371774751293301792894),(491,3800466176732373262404),(496,454892702778204165),(498,106115691372688),(510,855784545454309478),(511,1764747920343815086853295607848976),(516,35737819275296),(525,1967586869847562073697512176467986),(541,69823350923317),(543,8707800064223880511621),(544,1044961021390069893),(546,6899870508621260685452),(549,179226167279687),(550,179227241021511),(551,179227241136199),(552,1638599),(553,128106528039079),(554,549471593689333786),(568,114912388055181),(569,1153061705292832870),(571,1031417234541813862),(572,1031433177661751398),(580,1824016129241759820),(581,1148518521636069513),(583,35738087776304),(584,1917132),(589,6778748964),(592,9445602263283522674841),(597,842268249416818790),(598,8449437548707537297510),(600,477902285892876022681290571817),(603,396364600662482969),(608,3800425643785031442457),(609,1842001386934575125),(610,69823350923296),(611,436900846807654432),(617,218256615219229),(620,12396644407632368042000),(623,28110772063615235758661640),(625,123159329734856),(626,114912656949392),(627,123159329734800),(628,824258248953725061),(630,6494033130149181694050),(634,4685738737340166479893),(645,94019519832167),(660,130853226463334),(661,436899197002973211),(664,1941563),(667,6899870508621260488837),(673,7416460412975978848358),(677,1031432078418583654),(684,14757827656764711682078),(685,12913288357932669026334),(686,12913288357382577635358),(688,15034212510),(689,17047478430),(691,1148547110884655206),(697,3579091739247529959453),(702,630813),(712,9445881489759491432608),(715,14905446649199623692322),(718,454901499743821865),(724,9445881512849839677542),(730,16040419431),(733,1153061708111528038),(739,855785096552456294),(740,4381495706021814930979194659872912),(741,1071982616738316390),(742,828762947690102886),(743,7121267468501817434214),(744,828762947690086502),(745,62870636617056572025176197),(746,8449433037409784758374),(747,7010605022307299950695),(748,6899906528620911394918),(749,70124191570778093102628966),(751,125907571744870),(752,3247018800379112661012),(753,1031433178601300070),(762,1071984266005733478),(763,7969822202239789465736),(768,1783485382601162830),(772,69823350824992),(778,15906668716),(780,824258248953847960),(784,59380808933417),(787,69822679736361),(790,13503584176538450182190),(791,855784545856962662),(793,131407545745511),(794,7416415369282788204646),(795,139654017663150),(825,314470321249045597488540811294),(840,3689528979070252105732),(841,1751958535203831884),(842,216056316706820),(843,27202085455049552476389380),(844,218255339962372),(845,1062975417483559014),(846,1806001730732277836),(847,1783468336479453200),(848,32040297805993100722716676),(849,1842015131635269648),(852,3252489),(853,3318025),(854,3350793),(855,255046176347718447929500082192),(856,3350797),(857,1751943139087859728),(858,1765453937969971216),(859,15053020601789300105250),(860,1805986334616305680),(861,14647192232167689969698),(862,2231320101671632306830275789438992),(864,455617248938158356702622834761),(865,3252501),(866,454906448150175769),(867,3350805),(869,3252503),(871,3350807),(872,3219739),(873,819744746271850524),(875,3350811),(879,3219749),(880,3252517),(882,3350821),(884,3252519),(886,3350823),(887,53330676260889),(890,3350827),(891,6778798148),(894,842273747243344016),(895,1153061705091604636),(896,3350847),(897,56631426015279),(899,3219781),(900,3252549),(903,3252551),(904,3285319),(906,855784545856987280),(907,1769972933713313868),(908,112713432015001),(909,32040076413534073967443996),(910,140200551866512),(911,1837526928123871308),(913,14462742802528689586192),(916,125907840114851),(921,13355991172),(922,140200551833744),(923,10872717391),(924,12819243169),(925,15637995689),(927,109962035494984),(930,92369849450536),(931,139648849444990),(932,125355198283876),(933,7121285486199130292377),(934,89070911914012),(935,7121285481251126616208),(936,7121285482900595490973),(937,106114751766686),(938,9445602261634725028000),(939,15369347237),(940,106114550341789),(941,77378373727311667429384349),(942,1153027619761234077),(943,240188176235921611682650202128),(944,106114751733918),(945,193140711054053807001964789769),(946,12148031637),(947,106114550341785),(948,15369412756),(957,139654017663147),(961,972881985667440797),(970,42884510588957),(971,8560230603689764896913),(975,8634107671771513987225),(983,12550774947),(984,70124486718683272657010846),(988,9445602263284059578521),(996,112162938249389),(1000,13221798050),(1006,445690453997712922066603458576),(1007,95668317429913),(1011,7121285480700766822554),(1016,1630311),(1017,118761014403205),(1021,71335294196275308827746444),(1025,29319919509883773121773585),(1026,61963942288379895728021637),(1030,1144009973669503121),(1033,14610393306415956697104),(1034,6862909458232288379020),(1038,1157548262490103995),(1041,1787984580960264210),(1043,1008909131405361248),(1045,32644539188210306969206808),(1048,9445602263284059578528),(1050,8006756223334684565657),(1052,62871263824369477196325004),(1053,77378373754333815217905815),(1054,828762947555868816),(1055,38386641751037957797814297),(1056,572004985391734809),(1059,824254399589310608),(1062,455617249233495442757501714565),(1064,855784545856987238),(1066,58337681401428164039934109),(1067,29319919509901367455547409),(1068,4501271295502686904346),(1069,15034024025),(1070,55617339782617703163551817),(1071,8449388001413779628165),(1072,77680605177708426292412569),(1073,56631425949743),(1074,436896997308817433),(1075,4685936919364143300646),(1076,54429986775078),(1077,495452588020785193),(1078,83017289097269),(1079,105013494341685),(1080,224852409729028),(1081,884795),(1082,32039854985043495507607556),(1083,3691421716),(1084,3959857188),(1085,106115422699664),(1086,9445602264933125718185),(1087,869299193969369241),(1088,3959857172),(1089,53330676531225),(1090,55528894382121),(1091,35738087579677),(1093,14623090117770467655061559169777729540),(1094,65289115531160426537730184),(1095,1810540),(1096,495452587550883862),(1097,12148048029),(1098,193140408490553001469529890820),(1099,617041529609068566),(1100,129757943210021),(1101,8560118009301033877541),(1102,101167217803417),(1103,990910678431080498),(1104,1941626),(1105,13423018073),(1106,436900846807425041),(1107,101167217803397),(1108,495452590436704297),(1109,125907571646617),(1110,572010484896292886),(1111,869295344739098761),(1112,129757741818020),(1113,29017208250474767954706456),(1114,65288783422205408773849233),(1115,698125016612954162),(1116,129757741351045),(1117,8264961052934175694873),(1118,12349513881),(1119,129757741654118),(1120,125905692557461),(1121,828762948092846232),(1122,32039854985043496313012240),(1123,8264970106870460334176),(1124,14966554779),(1125,36875669002503905045946403),(1126,6899915548465892229272),(1127,833265447134036008),(1128,7416419879478747119752),(1129,990910678432129177),(1130,8412440461270913384512),(1131,1062975419631304873),(1133,105563988983872),(1134,129757943210185),(1135,127558718398628),(1136,125907571646628),(1137,8523726910),(1138,3431418694818580283396),(1139,11544051844),(1140,98966919217204),(1141,7121258459103539544200),(1142,99517144998041),(1143,46196027622608640075604737008626434057),(1144,129757741654180),(1145,140200686084250),(1146,101167217844387),(1147,1031434826929086567),(1148,8560158545546373832840),(1149,869295345141883030),(1150,828762948092846230),(1151,9408681751889541677208),(1152,869295344202227814),(1153,7010591510957722460310),(1154,57430765657770061112615070),(1155,869294245496037529),(1156,1153061708312879287),(1157,56631627382820),(1158,30240126828564),(1159,65289115531157677758644369),(1160,55617339989819574940057736),(1161,753723),(1162,1031434826929176709),(1163,1148539963522244711),(1164,101167217877155),(1165,99517413482644),(1166,12819243073),(1167,70126146975197199200444552),(1168,12550676639),(1169,10182760370069404033028),(1170,8707705475438841536675),(1171,824252201304350822),(1172,869297544769233046),(1173,8560118009301034098824),(1174,486444290328297501),(1175,869295895434543248),(1177,6051266209990364848183),(1178,1031445275444060308),(1179,7416311779893550694536),(1180,6899911046515867852950),(1181,140200283332778),(1182,15905841244),(1183,1148520721666203798),(1184,572024229395619902),(1185,824258248953856148),(1186,9371810715761507786807),(1187,9408654723692961996825),(1190,102816619552941),(1193,127558718398591),(1194,572016533216960585),(1197,753715),(1198,14831886372),(1199,6899798442230055862412),(1200,69822948237334),(1201,3556974611),(1202,69825297104947),(1203,84023517550922875531362322),(1204,60480052568102),(1205,396356904081195025),(1207,1040492),(1208,10872717398),(1209,60480388079689),(1210,59380540940324),(1211,1044945627757355141),(1214,11073396786),(1216,127558718136453),(1218,1254504710997364850692),(1219,999525),(1220,193137991266184148706750873616),(1221,311984466277949306299178270736),(1222,106115422937242),(1223,463901000940683272),(1224,7248584740),(1226,1143983578275848215),(1227,463904850171019305),(1228,436897547266080776),(1229,59380406648868),(1231,328785314464317460),(1232,15302230123),(1233,128655344099495),(1234,8707786537483153735837),(1235,855785096552456355),(1236,869299194036486193),(1237,770182610449481754),(1240,572013781216206870),(1241,3246955742287815188500),(1243,4362412064),(1244,6899911046515465175184),(1245,35738288889881),(1246,1783483732595425356),(1247,17614238555782713299949877798247997456),(1249,125906229502100),(1250,125907034874025),(1251,53330676416541),(1253,1053944579265757355),(1254,8707786535833684967581),(1255,14966800539),(1256,12349513885),(1257,436899746289025049),(1258,3579082729849251667993),(1260,463924643527991334),(1261,15705350341),(1262,391847256133091353),(1264,193135270555792614949463916548),(1265,3691421732),(1266,31133492715770148257153028),(1267,1008905833944424544),(1268,827484),(1269,855785096552505513),(1270,827451),(1271,1805986334817722398),(1272,3557105699),(1273,1787970838340345893),(1274,391848905669009433),(1275,30240126844950),(1276,454892702644117512),(1277,869294245496037524),(1278,8188076061),(1279,6510043165),(1281,53330676359197),(1282,83019034189894),(1283,3247018800378709966856),(1284,213857293451268),(1285,8117346601489669456017),(1286,8523595838),(1287,436899197540294726),(1288,6174449684),(1289,70125113957525223174881425),(1290,99517413359749),(1291,6899875012220888047756),(1292,131403183644834),(1293,1040476),(1294,59380138057776),(1295,62870636635070971071570060),(1296,869297544702009501),(1297,83019436851287),(1298,131400163344446),(1299,55529028624425),(1300,9445602257235738886297),(1301,9445881489759692783776),(1303,463904850171043881),(1304,1026915276597567525),(1305,477902285856014068528362815640),(1306,311984466314865314643757482000),(1307,38084041293694983343513630),(1311,237708063293524588113074257936),(1312,193137990638882247014594314256),(1313,16039903312),(1314,38387305910397901178519568),(1315,65288857168646558186635400),(1316,15906676909),(1318,1153061708246114494),(1319,8412471985915394564120),(1320,8523710556),(1321,129205368479917),(1322,65289410679062857581273236),(1324,7099155351487940967603626408411166),(1326,127558718169252),(1328,1058441031329284259),(1329,104466155413667),(1330,91819354808370),(1331,218256615178269),(1332,140203706007647),(1333,6789181034780523896965),(1334,391843407506751513),(1335,314473646274754956178328305705),(1336,218256615219220),(1338,423386749323370521),(1341,69825901404198),(1343,1148548761762881719),(1344,100066430844982),(1345,89070643478552),(1346,123156175028320),(1347,53332488560672),(1348,8449491596850666700864),(1349,2211045117290069390397512467234820),(1350,1031432627436093468),(1351,34088551882790),(1352,34088551882774),(1353,8412471988114417819676),(1354,55617303037778584380014728),(1355,217710550695965),(1356,1026915284315185189),(1357,125355600748584),(1358,67077390770226),(1359,252568181017997329591599218704),(1360,62870636635070970534658181),(1361,140200283398314),(1362,218256615301124),(1365,109961364119641),(1366,123158725328985),(1367,1144024266716463193),(1368,900819991233503286),(1370,463042773812107392659949158533),(1371,7121298991500185829529),(1373,842273747243442339),(1376,9999671349),(1377,29319329110498870263422992),(1378,105564190449728),(1380,12215083159),(1381,436884899929210900),(1382,32439284391977),(1383,3763523139640452431888),(1384,193135270371347692210505252868),(1385,217903743633500854668237119492),(1386,436889300727308313),(1388,3910916932851065831428),(1390,3911146642273739325470),(1391,184668477859241989),(1392,14623090117770467913338498048474644484),(1393,328789163828871193),(1394,3579064680812099280904),(1395,3579064689608527872017),(1396,38387305919409498479771664),(1397,56631627399206),(1398,463926291654434857),(1399,3763460089245669244944),(1400,69827176489022),(1401,896264709727658052),(1402,314469414554689901962386063390),(1403,16039903280),(1405,3910916932851267158020),(1406,69825901060151),(1407,128656552149046),(1411,455617249491385008288717545480),(1412,128656552132660),(1414,14610393306415957008400),(1415,9999654962),(1416,128656552230976),(1417,57430728336364073327468552),(1418,104466155241623),(1421,69822948040727),(1422,7181475876),(1423,69827176489054),(1424,69825901109307),(1425,69825297129531),(1426,828761848849571973),(1427,128656552034344),(1428,314473646127099945392227467280),(1429,8523309103),(1430,69825498406943),(1431,70125113998057619821199513),(1433,69827175915551),(1434,292768063391211537),(1435,4685869343927108313108),(1436,35738087710761),(1437,35738087579673),(1438,97309530832932),(1439,1008905833407086688),(1440,53332220174368),(1441,828761848581095510),(1442,106115154485396),(1443,328785315336847385),(1444,26391030841349),(1445,53330676531229),(1446,549473243359518746),(1448,3246919713490326421521),(1449,396351403905458196),(1450,106115154485412),(1451,14462819353826146312208),(1452,105564659392553),(1453,1153027620230922289),(1455,3246811620502199762961),(1456,4362584105),(1458,1148524020201087142),(1459,4095663629204879687726),(1460,32439284260889),(1461,88859811120687052333850632),(1462,26391030816776),(1464,2760969),(1465,14610172622886114959385),(1466,9445881489759424389280),(1467,34088820334614),(1468,193137386508090400267556749316),(1469,564532698138107373520033136656),(1470,51987721358538431929761808),(1471,884815),(1472,4501271293853754974231),(1473,1512804170622910521365),(1474,125906229493925),(1475,15369412773),(1476,125907034890421),(1477,1031434828875374745),(1478,8188035149),(1479,67073565040675),(1480,3246955758233149841433),(1481,3579064697305511960584),(1482,35736879570961),(1483,698235057715132394369278246930),(1484,69826370822199),(1485,463906499706937385),(1486,4685909892270431592473),(1487,423386749323436063),(1490,5923146977392594690244548810153988),(1491,69823350825001),(1492,30529029805962833669799940),(1493,59380809375812),(1494,110621361551682785256013870),(1495,722987208006798498413974454276),(1497,554629177676250378731163729936),(1498,14610172621787475927056),(1499,67077659254834),(1500,35736879603737),(1501,3763586204331034501173),(1502,572024230268117079),(1503,463901001410486280),(1504,1153061708111528111),(1505,12148048025),(1506,391847256132993049),(1507,1193495687527440388),(1509,215425142586392244015402713092),(1510,1058448727910678691),(1513,32439150026777),(1514,3246811622151735681029),(1515,38387305919409498479984711),(1516,396351403905458184),(1517,571992890495377430),(1518,128654404575399),(1520,215510050996295),(1521,3173164278886158188548),(1522,53330676531231),(1523,53330676473887),(1524,102266796204086),(1528,3579064689608527888401),(1530,837726160439271482),(1531,328789163828887577),(1532,463919145969852438),(1533,463918595274367001),(1535,9445602261633785397393),(1536,69822948237350),(1537,53330676416537),(1538,101167217672229),(1539,60479649685552),(1540,32040113239454482073870352),(1541,53330676359193),(1543,69826371108955),(1546,38387933023129164310626320),(1547,53330676359185),(1548,14647169698224553762867),(1549,495452589698654246),(1550,653654103178505948025053118473),(1551,436897547266039837),(1552,436900846807621664),(1553,129757741613093),(1554,104466155430061),(1557,7248568412),(1558,1810554),(1559,1040485),(1560,1031425481885720729),(1561,3800425643785501351944),(1562,69825901346854),(1563,56630217932847),(1564,3800425643785031327761),(1566,436900846807261209),(1567,4685972943763988004880),(1568,29319845619332932587167760),(1569,107),(1570,3320765255824458522654),(1571,314468809833471633321965903888),(1572,69825901322327),(1573,11788391926418074075545604),(1574,454892702644117542),(1575,30239120105491),(1576,65289410742128095838478472),(1577,1787996128852484100),(1578,837725059920863261),(1579,59380406648900),(1580,855785096552390815),(1581,59380406329380),(1582,193134666092882810383789850628),(1583,218256615178265),(1585,125907235610661),(1586,32040113316027771239383056),(1587,262472608100391528860559532080),(1588,6778552356),(1589,864780199165861952),(1591,14610298741271021862988),(1592,1783492529762345038),(1593,794701),(1594,59380137795601),(1595,794715),(1596,118760410349661),(1598,7248552027),(1599,990910678431932569),(1600,884787),(1601,17248551009),(1604,217894071489105704831718440980),(1605,193135270371347694958948777988),(1606,3579064707200713932817),(1607,100617462030484),(1608,14462814860124271362078),(1609,1955584570788981940228),(1610,3246987285079943028753),(1611,4021795574920461557790),(1612,900816142943199364),(1613,35738087776297),(1614,29140413898787),(1615,549499084701319205),(1616,463922444571959369),(1617,436900846807162889),(1618,1459221259950268425),(1619,7247896585),(1620,65288783422201560281809029),(1621,990910678767403141),(1622,12148088985),(1623,1787984580960362514),(1624,55529901039652),(1625,855784545856987286),(1626,837717913430867999),(1627,3557007379),(1628,55531981414441),(1629,56631425900591),(1630,680118866185289753),(1631,252563344060155608334577418256),(1632,119687235224578136406892576),(1633,7969822189595405746312),(1634,10805059632),(1635,65288746528717261757423752),(1636,4362338321),(1637,4362313745),(1638,6174449700),(1639,53329871011869),(1640,2804229396312455528452),(1642,454906446874968093),(1643,745501),(1645,50581091885081),(1646,53329870954521),(1647,6778789917),(1648,1044961021390069924),(1649,436900847076180041),(1650,6789194545579271716903),(1651,876645),(1652,1947304460243504520857998739079192),(1654,7379517383582249967668),(1656,125906430894243),(1657,923325895078477964),(1658,6899897527468902645788),(1659,572013784035156041),(1661,128656551936028),(1663,8523620381),(1664,8560118005452542083217),(1667,3246955748884884955141),(1668,990902432094724249),(1669,10403119255),(1670,4685909886771397091381),(1671,6913040420),(1673,9408839381174296338594),(1674,1144013822497169534),(1675,125907571744937),(1676,8523669566),(1677,8449514110450958409861),(1678,572024229798092847),(1679,8449545644995675234437),(1680,7121298999197774045336),(1681,8560118007651766509701),(1682,127558718095469),(1683,1148519072331587753),(1686,815240603197677592),(1687,684603773108674584),(1688,1153061708312830135),(1689,8523726942),(1691,262473817026211141840735059986),(1692,1783492529426800718),(1693,463926292795432998),(1694,55617340003333672759754888),(1697,1810491),(1698,7379508347242648707124),(1699,810737003905851444),(1700,842274297670394025),(1701,869297544769233062),(1702,3246811620502199779345),(1703,6198678022550444384296),(1705,572024226845179951),(1708,114912388489360),(1709,139653681873022),(1710,454917443333562373),(1711,65288783480757152201777297),(1712,1941596),(1714,436897547266080836),(1716,129205368479907),(1717,67076987699237),(1718,11878801470),(1720,119687235161515096971542558),(1721,628940037776913478527738871934),(1722,128656552181818),(1723,15705145516),(1724,56630217924649),(1725,386269332112014665571836854288),(1726,628911625031406149845175746576),(1729,1787958191875989522),(1730,6778478645),(1731,14462598670296438546457),(1732,6778789965),(1733,212949262803023434589264822288),(1735,571991241227771935),(1737,6899875013320668119180),(1738,125906229371013),(1739,7379517314305567694857),(1741,65288783422205408773832849),(1742,8707655931444424056965),(1743,15705120965),(1744,32040076413527476763066395),(1745,2878034384808659345458),(1746,98531217830747366064988228),(1748,140200686084266),(1750,66498447125092136012382340),(1751,4685963940414098202712),(1752,38387305919409498479796265),(1753,8523653212),(1754,7248551965),(1755,100617462030500),(1756,495452590638030889),(1757,99517413482653),(1758,42885316042807),(1759,314468810017979609205023555600),(1760,391847256133115929),(1761,67626743660580),(1762,69825498636350),(1763,1008898681950707761),(1764,810740296265924657),(1765,67076786446355),(1767,247725469846380563),(1768,100617462063273),(1769,57430765657765662059315344),(1770,1148520721598955670),(1771,69825565515829),(1773,1941631),(1774,4685765761137155211288),(1775,3431490758462818295878),(1776,351322556739338269),(1777,990887036516016261),(1778,1026922973514604573),(1779,125359358951520),(1780,463904850170945558),(1781,463914746849394727),(1783,9371680162503832543252),(1785,495449290224181289),(1787,12282405017),(1788,7181492294),(1789,65289410679056260041703569),(1790,855784545857069209),(1791,463897153052680200),(1793,824258248618221716),(1794,905319193217540233),(1795,869294244891959449),(1796,729669461565677620),(1797,1810559),(1798,7969822190145161535621),(1800,12349513768),(1801,10604470301),(1802,6778429481),(1803,7121298997547969519769),(1804,12953493657),(1805,125354795442204),(1806,1148518521636069520),(1807,262459308292904642023077879826),(1810,1071986469458206883),(1812,824251651682672790),(1813,7969880750134926712968),(1815,55616971036922052972101768),(1818,4362526767),(1820,94561691181079),(1821,65289410679057909309145233),(1823,129757741424773),(1825,8523358270),(1827,237713202408993703785947955224),(1829,14610307753418347462734),(1830,653658939804252231110171492356),(1832,14646958014196714102818),(1835,729669461565677654),(1836,1067479017849200692),(1839,1769948742108233732),(1840,35737349365777),(1841,12396707466273219805200),(1843,7379400247656378327068),(1845,14610172622886114959389),(1846,237708063293524588113074257929),(1847,4685824311230846017565),(1848,77075773301490041740353689),(1849,55617007930405251917725829),(1850,788225053687054499),(1852,267424064476407505281335132184),(1854,16321753078515690612342788),(1855,29319919509883773121757201),(1856,56629546967087),(1857,99517413531796),(1860,10805772439),(1861,729669461498568728),(1863,55616823408919120069165201),(1864,1031445275443667077),(1865,35736879603729),(1866,990910678767444101),(1869,16322195845417702990692356),(1870,65288709594695617777664136),(1871,56524071293054690513903766),(1873,418884799030812742),(1876,463924642386845731),(1877,815240603466113052),(1878,396364600662204435),(1879,69825498636310),(1880,6778429460),(1881,1008895387510153312),(1883,91817744588901),(1884,218256615219225),(1885,4021714505177285935108),(1886,864760954356506688),(1887,56221692011957276891422772),(1888,815241702708314136),(1889,1008905833206161504),(1892,391847256401567769),(1893,55529297059881),(1894,8412165691662844444697),(1896,15302230143),(1898,267426181867488269157762564120),(1901,572010484828921881),(1902,7084369478954062643348),(1904,55529901039657),(1907,26598175997108993214586902),(1908,827428),(1910,633902376145720155115045011610),(1911,9408911437119804899483),(1912,6577414194),(1913,131403183644837),(1915,4362280977),(1917,436899747295658001),(1919,58035449928507909146345622),(1920,1144015472569950334),(1921,1148520721666203814),(1924,102266795630643),(1926,827443),(1929,125907236135076),(1930,1148518522038853782),(1933,3689528980169965060100),(1934,1783483733065187404),(1935,15705284765),(1936,130307833176236),(1937,129758077427876),(1938,30240126771225),(1939,1148520721666203800),(1941,77076031263133510375383072),(1942,1058473471150235812),(1944,32439149993989),(1946,1148517972080861209),(1947,869299193969549478),(1949,427876053152079903),(1952,237708063920772435063622270985),(1953,4685909892270431715350),(1954,842262751053283352),(1955,8523358267),(1957,7181475932),(1958,32039854985043496514428958),(1961,77077802506344009185148950),(1964,6577152050),(1967,22542538645512),(1968,40134926188561),(1969,56629546836009),(1970,6789226069122295193670),(1972,102266795630628),(1973,351316508150054941),(1974,42885316010013),(1976,1026875694313054231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22263038caf1321 0x34c4542890505ad 0x35240b181231c3a 0xfcc49f8abb1e06) (w 0x1a3c7b687f7070e 0xa543e688330f36 0x1004095877f027e 0x111419180aa827f)) (q (w 0x16403d8ab512be 0x4fc07c8827047e 0x1f34095877f052a 0x182c3018da08257) (w 0xb5415484550cd2 0x17fc303884b0482 0x20640b683211066 0x21cc32b87cd0256))) (q (q (w 0x1f8c08289fa827f 0x1f340958819027e 0xba4465871a827f 0x180c07588791226) (w 0x195c33383470c16 0xb4c15a8f1e852b 0x2a1411f807b1bc6 0x1f3413b88190642)) (q (w 0x5f429b8a8485af 0x1f3413b87590fce 0x206409f880905ae 0x207440c413f8256) (w 0xe0c45d42d78256 0xb5c55b841d0efe 0x4ac40c87cd0642 0x22ea16bc13f0f36)))) (q (q (q (w 0x1284211877f07ba 0x4fc3cd832105ae 0xb5e09588190f9a 0x4fc3cd88bb0efd) (w 0xebc09f816885d3 0x7a43b38415055e 0x1f3419082e90942 0x5a616b812b1032)) (q (w 0x3bba0f4c66f0d15 0x7a442788f30142 0x171c529813f013a 0xe0c19083dd083e) (w 0x7a609588190f9a 0x7a462c87150405 0xb5c0b483dd0706 0x5a60958819027e))) (q (q (w 0x5a43f18389118d 0x213a0b4c12b1032 0xac46d482d51bb6 0x206419081690462) (w 0x21f20b4c7cd0256 0x216411641e98642 0x21e444080ed02e2 0x241c3f142038cae)) (q (w 0x335c4de86e10406 0x181c30586030cd2 0xa0c3e688330cce 0x202432b812b1032) (w 0x80e09f879b02d2 0x1f8c1c48cf1118d 0x1dfc4c3884b17a6 0x195c09588190406))))) (q (q (q (q (w 0x4fc3cd81691012 0x9bc0a088fa8257 0xc6c055413f8ece 0xf7c20f41418646) (w 0x20c40f287590ea6 0x1d643a98d9282d3 0x1d44169420383ca 0xba675c8b7285af)) (q (w 0x27e4425824d05b5 0x1ec78f82e91cda 0x6ec13b8a851bc6 0x102c71a88090782) (w 0x371c3e68c9b16c2 0x4ac3da81dd0f36 0xb6c78f41dd9066 0x1f344138de300f6))) (q (q (w 0x3db44f3879a85d3 0x1f3441981dd0fc6 0x3acc662819083bb 0x1bf413b8f1f00ea) (w 0x12861f987cd14a6 0x86c5e187950fc5 0x6644c582ed0516 0x2ee4202840b0efe)) (q (w 0x19bc250879b1d26 0x7743fb8dc71066 0x128609587b50736 0x286c0dd852d1bc5) (w 0x2ee43cd88270816 0x1f3442780c70efe 0x4ac6e384010f6a 0x261c59f40c78942)))) (q (q (q (w 0x195c1c080ff06aa 0x7743fb80c71012 0x12845dc877e8943 0x20cc3cd87950fc6) (w 0x213a250c12b0f6a 0x2229bc2071e8e 0x16c42d686bb086e 0x115432782ab0de2)) (q (w 0x17fc305871b0a4e 0x19a4333821b043a 0x212c0b688791886 0xee432b8331130e) (w 0x128429b87e316c2 0x20cc3da81dd0fee 0x31e06388090256 0x16c427f843710b5))) (q (q (w 0x1c6c29280d31086 0x180c14a8669130a 0x20cc33385ff0c16 0x195c19889871096) (w 0x87410d8881002e 0x1e5409587b510f2 0x77609587b51066 0xba214ac50f1865)) (q (w 0x209c03d824d0406 0x1e543cd42038f9a 0x202470a884b0406 0x4ac3da883303ba) (w 0x1d620eec0c71032 0x246a101cde3184a 0x1f8c3e682371182 0x19446f38a8503ba)))))) (q (q (q (q (q (w 0x2a141588da9109e 0xba606388190f9a 0xba4250c1071429 0xba63e681dd0fc6) (w 0x2ecc21b8aad16bd 0x2b345b48cd70b62 0x181c30586031096 0x2d543fb86670bfe)) (q (w 0x3b0c3cd877f046e 0x1f3406f810501fe 0x7743f180c71032 0x202432b812b0f6a) (w 0x7743f1814d05d2 0x89466a40c78f9a 0x263c22c8aec8257 0x14d42bb414d9216))) (q (q (w 0x339c72541dd8996 0x15c405c8c6485d3 0x1445ec44cb8aee 0x26fc62280eb0d52) (w 0x102c44182f31e3a 0x14bc29a81d91682 0x310229bc5170302 0x1a3e0ec8883182e)) (q (w 0x19b435dc63f0aed 0x145c0ec840b0a6e 0x330429a8c6e8de3 0x12fc2df47519682) (w 0x13f4417477f8976 0x1e6e2868ca08f2b 0x21dc1a280170459 0x20843cd882e8f6b)))) (q (q (q (w 0x93411c87368f9b 0x19042ff85b10f8e 0x20dc25f84b9086e 0x12f43e6877f0b1a) (w 0x12f425d87948973 0x146402584668977 0x12ec286882e897b 0x1b606b806c8977)) (q (w 0x12fe052809b0e9d 0x31a28dc51b018d 0x1a2406341f983f2 0x147628e80c68d13) (w 0x31a2bcc579018d 0x7cc06341f783ee 0x15062a080c683e7 0x31a26dc4db018d))) (q (q (w 0x157c063453f8a7e 0x15ee2bd80c68abf 0x31a270c4e1018d 0x1484063457f8afe) (w 0x7fe0ff80c68a43 0x31a0f6c1ed018d 0x79c06341eb83d6 0x80610080c683cf)) (q (w 0x31a0fec1fd018d 0x1604063458b8b16 0x16162c280c68b03 0x31a2c3c587018d) (w 0x162406345838b06 0x15862b28560818f 0x139a271c56509c5 0x159429144e78aca))))) (q (q (q (q (w 0x151e2b285468a47 0x3a522b2c5650d15 0x27440645898a3e 0x1e1c180068d17) (w 0x243a39bc1fb1071 0x6ac62c474f871e 0x1e561f98eec8eff 0x4fa3e3c5151919)) (q (w 0x6646c7413f871e 0x1f8e32e8d528f9b 0x2b8a3f3c6071259 0x3342c047f78626) (w 0x22fc5bd45818b0a 0x24c04785ff0c0e 0x1214241847d012a 0x2dfc25d88210972))) (q (q (w 0x24e0ff8152811f 0x37e204ac66f0d19 0x1cb438787170896 0x11f62ae808f0e5e) (w 0x1d52241c4d108d1 0xd7c4ec44858eb6 0xd7c2e144b98c9a 0x5b4084435f8c9a)) (q (w 0x6760ce8e7c8213 0x225225dc1630b95 0x23c4c545cb811e 0x1d6e04789e08e5f) (w 0x28da404c08f13c9 0x23c54b480d811e 0x20760478c969033 0x2b82410c08f1515)))) (q (q (q (w 0x23c34f4827811e 0x20be04789bc8d3f 0x1aca419c08f15a1 0x23c04b46b3811e) (w 0x1ad604786b4812f 0x1a8a35cc08f0d71 0x23c38f46a3811e 0x1c5e04787168e3f)) (q (w 0x1a4a34ec08f0d39 0x23c2444693811e 0x1c6e047871a8913 0x2d5a41bc08f1189) (w 0x23c5864839811e 0x212e0478b789087 0x2ed20f0c08f03c1 0x23c57a484f811e))) (q (q (w 0x1af604786bc90b3 0x28d242dc08f1795 0x23c561487d811e 0x22ee0478c66912b) (w 0x322a462c08f18b9 0x23c63848c7811e 0x23660478c449197 0x34da482c08f19a9)) (q (w 0x23c69c4907811e 0x24b60478d70921f 0x28fa18cc08f0631 0x23c7354931811e) (w 0x252e0478d0c9293 0x26224a7c08f1481 0x23c5d44951811e 0x25660478e6e92af))))))) (q (q (q (q (q (q (w 0x362a4b6c08f1829 0x23c7234979811e 0x25fe0478b7292f7 0x1d8a4c1c08f1b0d) (w 0x23c6234763811e 0x21d604788749313 0x37824c5c08f1b45 0x23c7b5498f811e)) (q (w 0x26760478f409327 0x18024d6c08f1e99 0x23c4f74601811e 0x26d60478cbe935f) (w 0xbca021c08f0085 0x23c20d42f3811e 0x26f60478c088837 0x2eea4dfc08f1b79))) (q (q (w 0x23c0c249c1811e 0x27260478b66830b 0x3db24ebc08f19d1 0x23c0e849df811e) (w 0x204e047881283a3 0x1aba41fc08f107d 0x23c44546af811e 0x1f9e04787e69117)) (q (w 0xb2a362c08f0d89 0x23c09542cb811e 0x27860478f1c8257 0x782047c08f05d1) (w 0x186c01a42e9815e 0x279e383842e93cb 0x20ba4f7cbc700a1 0x280621789fb8e12)))) (q (q (q (w 0x203a388c7110e61 0xe2c0a94a158cae 0x26c2e44a2d81fe 0x3fc5c383548b93) (w 0x10dc2a08d08946b 0x28e610a87d0946f 0x193a51dc0c50155 0x28f624485978b2e)) (q (w 0x193a51fc82f154a 0x166e657859b066a 0x20c420f82010589 0xa8603182a09483) (w 0x108a17ec2fd0155 0x8040554a4b83f2 0x6ac17e41ed83da 0x6ae16e82d5017e))) (q (q (w 0x158217ec3bb17c9 0x24843b04a578366 0x24861c4841f0842 0x34ea52dc44700ed) (w 0xb141d54a5f84ba 0x29de0fb80aa94e7 0x16fa53cc3b70595 0x5c34c4a7d8892)) (q (w 0x258c170820d12fe 0x101420388791102 0x1a7a542c331073e 0x2a2e657897f1992) (w 0xa4254bc6b70c9d 0x20da01ec315007a 0xefc2024aa78a5e 0x2f9c60b869f0616))))) (q (q (q (q (w 0x2ab607a87469553 0x2ace00d80190695 0x2e2c2928ca11059 0x1c1442487f10d26) (w 0x2acc24e85990866 0x2af634580aa9573 0x207a55fce830fa5 0x34544494ac393be)) (q (w 0xe247804ac78f42 0x4d406f8abe95a3 0x1ff442481170a22 0x2b1a55fccad0f0a) (w 0x2b4440f8abf0396 0x1d1a55fccad0f0a 0x32b44a181071186 0x2afe68a8abf06fe))) (q (q (w 0x250c08386190015 0x17ac2f48a7c958f 0x2b4662186f08bd7 0x2b5e55f87e90506) (w 0x2b6e32985eb0ccd 0x5c756820b1d35 0xd141a38cbb13b2 0x2b86224864b0c92)) (q (w 0x2b843348ab91ac9 0x2e2c416844915b6 0x1fc42848ad70f0a 0x1fa41ac82831092) (w 0x3a043974ab9957e 0x20b42248adb137a 0x1e140ed81c71716 0x2ae456b840b080a)))) (q (q (q (w 0x2ae61ac88490fe2 0xbe40a084770655 0x12ec0a584ad036a 0x100455c82f982c6) (w 0x12744838cd08657 0xd1c2cf866d01ca 0x192c32486530caa 0x88411484ad8cce)) (q (w 0x3d7a25dc6071dd2 0x89c56f4ab9808a 0x2b7e2a28d5a95af 0x1d641ef82030e8d) (w 0x80e56f82771ae6 0xabc25480d10155 0xac402801f05ba 0x1fc0c681670e8e))) (q (q (w 0x80c0bd8d5b04ee 0x316a00fcadf058e 0x183c429821b0bfe 0xb5c12487e90ff6) (w 0x7c3a382b500f6 0xc94041401f84ee 0x183c16d82d50b62 0x6f44634083856a)) (q (w 0x222c41980e10272 0x3ac48640e184aa 0x58c6a5417b8446 0x30644f042038706) (w 0x264430283451962 0x14742a08c7e85af 0x92445347fb8852 0x1a742ac48058e9a)))))) (q (q (q (q (q (w 0x30fc1e986768ab3 0x4d409b80af03c2 0x4da2f0c1170bc2 0x2efa174c13505d2) (w 0x246440243118622 0x20161e18e428d3b 0x200c452c54f1149 0x253c61048038a9e)) (q (w 0x45c1b08803114f 0xf4c1ea85090a9e 0x14242a784ff0786 0x21d400d803c95bf) (w 0x15bc234849d12da 0xbbc12a876315ba 0x196408d811906c6 0x13fc33d89650cb6))) (q (q (w 0x153c2848adf1282 0x46e05b856e807b 0x196e3db88ed0f01 0x5623b1c61b12e5) (w 0x1f924b2c0650a3e 0x1dc43d287db1716 0x19242db8bbc92e7 0x2b7e2a784fd0b6f)) (q (w 0x219c1aec35d09fd 0x229473f4ae195be 0x522571c54f0a12 0xf544b68a9f0946) (w 0x14242a78dc507a6 0x153c0e888a695db 0x229e2a78a9f03a3 0x245208dc11b0ae1)))) (q (q (q (w 0xe243b64915848e 0x124257ac8cf0eee 0x2e743b84af9895e 0x294429c878b1a12) (w 0x142405e88dd0bfe 0x9745704b01886e 0x2b866e2854f0a12 0xd7428180f11779)) (q (w 0x1fc45708973022e 0x19446e2854f0a12 0x2374296893c81e3 0x115c07880bd1602) (w 0x181c42c40f18b32 0x14bc29a8c3f114a 0xf542848bbd1b66 0x1f943288dc507a6))) (q (q (w 0xc7c3b340f181e2 0x46c53a894e91bb 0xf0c2a785090ae2 0x25ce6e283d307aa) (w 0x1ef2570c5e90ccd 0x19cc0dd8423058e 0x14b429c878b177a 0x3c43ed85650292)) (q (w 0x19bc3eb87d90ca2 0xf341e183b50a12 0x3c66e283d307aa 0x2b8c12286070cb5) (w 0x22940eb821b10b2 0x14bc29a8b291126 0x37141e983d50a12 0x916284854f1842))))) (q (q (q (q (w 0x1e4401e89210f0d 0x37141e183b5048a 0x1dd40eb8b28807b 0x10841c5852f0a6a) (w 0xf0c1da803d0ffe 0x6ec6e283d5079a 0x187c284854f1842 0x15946e286710292)) (q (w 0x2294576403d8cde 0x13445de86450c82 0xf6284803d19ee 0xf2122c38b1c2d) (w 0x16f4433403d99fe 0xf4c1ea8aef15be 0x13f4163c54f06ba 0x153c078811b007a))) (q (q (w 0x153c6998dc50a12 0xb1c281465b8a72 0x9462a7811704a2 0x17c4226870f105d) (w 0x14d4297864f0b6e 0x3c401e82c70236 0x34cc6e2835d0ca2 0x1e42226c54f0a12)) (q (w 0x8ec54141018202 0x200c61f45039b2a 0x140c3c08db30a6a 0x4041c5876b1d82) (w 0x3d0c507836115ea 0x14246998251089a 0xf54078803d0cb6 0xf62a78dc50786)))) (q (q (q (w 0x3d0a128c9d10ed5 0x22f41288117089a 0x196c0788509007a 0x1dac7a28e8a807b) (w 0x2b0401e42518eea 0x1db440188a6889b 0xf4c1ea83c301ae 0x3abc1b08edb0a12)) (q (w 0x131c61f45039b8a 0x153c163894f141e 0xb1e1e983d50786 0x28ca2dbcae115b9) (w 0x59c05582f504e2 0x16dc2ba81bb0316 0x9c630d83410072 0x9c217ac44709f9))) (q (q (w 0x19441e983d50a06 0x2b417a852f076a 0x1ddc1e687750ed6 0xb1c08d852d0786) (w 0x37141ac8d3319fe 0xf42268edb0ef2 0x193a138c5090a9e 0x1944197827115be)) (q (w 0x742138c03d0a12 0x153c28484d110ae 0x148c29684f70852 0x3b6c138845712e6) (w 0xf4c1ea83c3089a 0x15c20e8ccff1b8a 0x3ba08dc11b129e 0x17a438f86c70652)))))))) (q (q (q (q (q (q (q (w 0xd141a3896f002e 0xb1e08c84fe84e3 0x46c29a852f04e1 0x7440948d3319fe) (w 0xf541e9803d065e 0x14242a78dc50786 0x1e7c04187908237 0xcbc27a88050f1e)) (q (w 0x30b443b821b0f12 0x194408d851d13c6 0x9c4513879c84e3 0x21e4053888084e3) (w 0xcbc3c780a7879a 0x14743a782c485eb 0x37c3c48321083a 0x7fc17a832f068e))) (q (q (w 0x20143c842f5871e 0x46c138878705ea 0xbd634e878884e3 0x2a194c52114a9) (w 0xd5c3c4891b0492 0x9c6138878b01fe 0x181c3ce89c30f11 0x189c4d88a9e889b)) (q (w 0x1e1c022804b0aaa 0x37c4e281370bc2 0x181c305844d0f3a 0x199c08b87910ca2) (w 0x1dac32885110236 0x1e72226c80504e2 0x140473388e1185e 0x1b9c13287870436)))) (q (q (q (w 0x3ac10580e30d2a 0xf541e98bdb05d2 0x11343c58a9113ee 0x9c43b581170a22) (w 0x127c21942658236 0x1e4c23486510cce 0x1e7409c82c9016e 0x994513804504ba)) (q (w 0x82c261870b118a 0xba407589f70436 0x2f6c54883d507a6 0x1dac08d81170a22) (w 0xd14226878b04e2 0x996226878b065e 0x16e07e805b02a1 0x27344d280c90659))) (q (q (w 0xb6c2488611087e 0x9c6221807b0062 0x2aa16dc1630a51 0x1fc42ea432d89c2) (w 0x3d92226c0651716 0xe1c17c826b0892 0x140e0f580aa85f3 0x1264230452983fa)) (q (w 0x91c45c4499893e 0x178611a88e08b6f 0x181416b859b1195 0xb5e33485350cce) (w 0x49a2f8cb530e5d 0x3240ac8151070a 0x196e27b8d590136 0x1472339c4510bc5))))) (q (q (q (q (w 0xb6c31b848d09c6 0xac0138aa102b2 0x2742e785430016 0x21441f4835b03f6) (w 0x19743e04027870e 0x28544c342db8cee 0x175410187cf185e 0x21441f480270462)) (q (w 0x150e02f835a804f 0x150c14e4027804e 0xe1c0b185cf004e 0x150e2b08686804f) (w 0x1d1a2e7c5b70015 0x17564b8873f19ee 0x1a7669d8cf710a5 0x2a8427184a90b61))) (q (q (w 0x53c005802d004a 0xa9c135836f0066 0x10741f2805f053a 0x9c28f8835070e) (w 0xc9c209871486df 0x3392193c51d06de 0x22bc14e436f80be 0x54a209c38710c2)) (q (w 0x1d9c1c3874f108e 0x20d607e89709007 0x200c13580fd0015 0xc9e209826f064e) (w 0x4fa209c50d17f1 0x153c61a413f91ba 0xc9c09f80069007 0x1942908156800f)))) (q (q (q (w 0x23ec3b3814e827f 0x23ec4464327870e 0x8d4019802690af 0x14740ac4859800e) (w 0x91c019486183fe 0x1b02433c027000e 0x90447346c18a1a 0x1c43388590066)) (q (w 0x129c2734859804e 0x1624430874f08ea 0x1fc4017802b0a3e 0x160c3448562805f) (w 0x7fc66380790b16 0xf9420e4589870e 0x259407c80890e6e 0x19745de4089870e))) (q (q (w 0x242c42988451016 0xf94183861b0756 0x86c04481fb0ece 0x269a044c027000e) (w 0x8c42c4808907d2 0x1f442358435042a 0x1c149829b0852 0x2261c3851f0bba)) (q (w 0x215a0fdc38716c9 0x1384497429b870e 0x1fc428f8475070e 0x188c16d4307804e) (w 0x37f41da83dd0fa6 0xb6e00380270462 0xb6c4b88eaf0e8d 0xa6c085830703f6)))))) (q (q (q (q (q (w 0x2164017851f0112 0x9c00383870526 0x2c3b0892a805f 0xe1c28f8977198e) (w 0x9c3f888f90ece 0x1d841f383788113 0x1c1c382131256 0x1f2c20987c483f7)) (q (w 0xac11f83270216 0x1c01380890016 0x1e457802f03f6 0x1f12013c0fb09d1) (w 0x204459088011576 0x22b428e402f800e 0x53c0ac810b0a0a 0x9bc40185028113))) (q (q (w 0x22434589b904a6 0x16407e8b211002 0x19bc412802f0e7e 0xbe0038811070e) (w 0x110c01880c11c39 0xa74017882d01fa 0x2261c382a30066 0x16c427884eb02b1)) (q (w 0xc8c4e580fb8bf2 0x86470e8f030e72 0xcc044873f134e 0x20b41c3829d0546) (w 0x348c3e24089805e 0x1cc3e241fb8066 0x3f40fd84430062 0x224135873f1c3a)))) (q (q (q (w 0x226017882d070e 0x1f120fdc23f0f89 0x2240fd873f0462 0xbe017882d0916) (w 0x2d32044c31b1a79 0x1a420fdc65d077a 0xa4e4ec8d3b0b2a 0x21e475680171896)) (q (w 0xa6e28684491102 0x50423084c91541 0x257c21487df0156 0x8fc03d80310112) (w 0x2aec3a38aad00b2 0xa0c3e9829b101e 0x11243d083870252 0xfc4055429b8a1a))) (q (q (w 0xbbc74d42db9272 0xc6e53e89d9060f 0x1a7214dc29b1091 0x374c12981eb0656) (w 0x2814345838706e2 0x11240dd8407076a 0xccc18d43278a1a 0x53c06f83470c9a)) (q (w 0x16419385010216 0xe1c1ac8283001a 0xc6e2868cb70892 0x1d1c502838711f9) (w 0x2124224850d0636 0x2204403429b8536 0x3b44b8826b1e06 0x104c14d8387001a))))) (q (q (q (q (w 0x2243e5429b8216 0xe1c0ac81fd0156 0x308218dc48b0a3a 0x9455043278a26) (w 0x7f42bc857b02b2 0x15242058309064e 0x943128948804b 0xe1c30d86871a62)) (q (w 0x94c4b885c107e6 0x201c1f98f03134e 0x19341988aa51c3a 0xc6a012c48b070e) (w 0xd1410d809b13fa 0xc9e70e834701be 0xe1c28e8cc30635 0x3cac2e0431b8916))) (q (q (w 0xed4324829d04a6 0x74c5a583270612 0x86c18d89c70a26 0xe1c1a380df068a) (w 0x24fa18dc48b005e 0xcc401288070536 0x19bc01783870636 0x25c441a8ca8804b)) (q (w 0x220416d88068537 0x55c0a9805f01be 0x240c1da84070376 0x220214dc3870536) (w 0x5be26281fb02de 0x5bc4038abb0f95 0x1a2c6a480aa83f7 0x25c441a805902b2)))) (q (q (q (w 0xe1c14d812303f6 0x5be424816f100e 0x24fc345877f1ba5 0xcf40a741fb870e) (w 0xed4481883503f6 0x25c20fdc3871696 0x3a3c73980ab1d3e 0xa6e1c3893901f2)) (q (w 0x7ee14d81fb0f31 0x140a14dc007102e 0x14740aa815300be 0xa6e1c389390536) (w 0x1a2c0ab81fb0a39 0x240c1f880ab00be 0x24fc49c829b106a 0x7ee0038817070e))) (q (q (w 0x21240b78cff0a39 0x2d0a0b7c007102e 0xe1c0b787e101fe 0x5bc476879882df) (w 0x378c03c80308537 0x9dc4b8807b047e 0x7ec0a181470f96 0xe1c28e894b100e)) (q (w 0x212407c829b0fc2 0x5bc3cc8007102e 0x1fcc11f823c80f3 0x48c4b8814100f6) (w 0x201c3e581fb04ee 0x4a414d87e11bba 0x1e6400388171092 0x1c203cc07902de))))))) (q (q (q (q (q (q (w 0x25c470e8e570886 0x1e41c383f3134e 0x346c0678d1e8287 0x1f840a18799004a) (w 0x269c3f88971004e 0xe1c1f98e1d10a2 0x33e03c8007102e 0x110c03880250f31)) (q (w 0x1e40038817106a 0x9c3f084510bc6 0x9e1c3884c804b 0x25c403c80251c39) (w 0xb0406580fa804b 0x6d410c8e2f053a 0x8d42458e1d1a4e 0x1e41c3802504d6))) (q (q (w 0x25c2012c44d019e 0x17c3e589111a46 0x1e41c38e1d0136 0x211422b87e680e3) (w 0x37ec27340cf804a 0x33c3cc80f90e32 0x19439d838708ea 0x147c03880250066)) (q (w 0x33e03880250066 0x148423a84e11c39 0xcc032873b00f2 0x1c6067802500e2) (w 0x6d4535891112e1 0x1e41c3848b1c3a 0x1f2c0388163019f 0xc5c73086ae80e3)))) (q (q (q (w 0x205c6e887e10d5e 0x201c0128845000e 0x232448b40fb82c6 0x50e1f983ab075a) (w 0x1e40b1816d01f6 0x11bc01940fb8f96 0x1f7c01381591a46 0x940b180fb0f32)) (q (w 0x1c401683870112 0x963e580790916 0x29ac0a0873506f1 0x1f440058025053a) (w 0x1c403c83870916 0x33c3e540258f96 0x3a3a012c02504d6 0x55a013c78b1c12))) (q (q (w 0x1fa2016c05f03fa 0x53a038c0251d7e 0x16407e83f1157a 0x9bc1c388e900e2) (w 0xe8a038ce2904d6 0x1e6170839d0c96 0x33e32686490741 0x16544ec40fb93b2)) (q (w 0x104c07d815d033a 0x3f40aa851f0fb6 0x4a41ac88e9001a 0x58c12983b5004a) (w 0x9c02f893f0fae 0x38a413580710e6a 0x91c018400d870e 0x3465940278886))))) (q (q (q (q (w 0x29ac48888e8801b 0x1c6091838700be 0xcc3de81631c3a 0x86c7384033801a) (w 0x10a421c890b11d2 0x19406580cd08ea 0x24443de40cb8a3e 0x32c70688e901f7)) (q (w 0x19428f80d71c3a 0x48c1c3873b0066 0x1e5a019c7e5001a 0x25dc23d88e904d6) (w 0x32e02f83870a3e 0x94c0a3c0710f79 0x1fc406587db1a76 0x32e3f28025001a))) (q (q (w 0x340658163028d 0x32019ce1d0066 0x1fa42a785091446 0x178a019c0250066) (w 0x113422887db0826 0x94006810b0066 0x147471585b0801b 0x7f403882c10bf2)) (q (w 0x3874781821900be 0x23a447e82351a4e 0xce00683870fd2 0xce019826b11d1) (w 0x178c038c50d10b9 0xe1c22684510fb6 0x3242019c033004a 0x183c04340cb8e2e)))) (q (q (q (w 0x14fc2a081fd0922 0x3a440ac80271162 0x164123851d01fa 0xce00683870066) (w 0x7f470e8c2f0fd1 0xcc3f2838702b2 0x39d2043c00d0a3a 0x1ef4474826f0462)) (q (w 0x54a02cc08700b2 0x164055812303d6 0x14741c3808700be 0x1bb438f4059801a) (w 0x18a42158263010f 0x2bac2df84650c56 0x11242868ca10aaa 0x38742e887e90b1a))) (q (q (w 0x19402f813d0fb6 0xe1c1ac82830076 0x82401987e5004a 0xce02c80fd11d2) (w 0xe1c016883d02ad 0x36019800d0a3a 0x23a4006812301f5 0xcc1c3805901fa)) (q (w 0x94209802e801b 0x92411b800a805b 0x13dc214890a8067 0x3ee228807680b3) (w 0x147c21c8c511c19 0xf943b08a12828f 0x35c2e3838307ce 0x7b20aac38302c6)))))) (q (q (q (q (q (w 0x55e20e841f0aca 0x3242049c51d0125 0x14046508717022a 0x57628784491d46) (w 0x27da0b7c10711cd 0xcdc3e0419d84ba 0x7ee05683e483d7 0x1840f78127126d)) (q (w 0x49c1198396824f 0x274420883f70e3a 0x15842a041fd840e 0x1f4450c84f70d0e) (w 0xeb41d58167042a 0x344a11ec10503fa 0xeac0b382150ac2 0x146c0fe829b875a))) (q (q (w 0x251c3e141fd847a 0x147c14d876f07c6 0x251c3b7423d8a36 0xf8c38e87c3024e) (w 0xeaa160c20707ee 0x7f416086811de6 0x13dc51c83aa83fb 0xb866e2854085b7)) (q (w 0x17f218dcdc31281 0x168c2ff8649144a 0x1f446cf82150b4a 0x177c3e784f70852) (w 0x1f0a10ac1050436 0xc9e3df837d1106 0x146c28f811b0ede 0x1f2c4e882e1042a)))) (q (q (q (w 0x1f2a0fec1fd0fa6 0x1663e7805905c2 0xf8c38e8127072d 0x274416d823307ee) (w 0xa6a093c207020a 0x1f4c09385410582 0x41410d876900b2 0x8f43e9412783fa)) (q (w 0x7f40e8832683fb 0x146c28f876f0f96 0xe5a093c9d1024e 0x7e40fb8e890bb2) (w 0xa418d819103e6 0x16417084f70852 0x9f202cc7cb0f9e 0x7f617f82fb0602))) (q (q (w 0x1f4c10387bf029a 0x8cc121845100b2 0x2744082821b0f9e 0x1665c281270f8a) (w 0x81c3df8a5f03f9 0x11443e587cf0f8a 0x241a0a6c2430466 0x95c327850101b6)) (q (w 0x163448584490c52 0x12c146825300ee 0x19dc2aa876f0c36 0x37143288a0d0a3a) (w 0x90c0a687d30a0a 0x1f3c02c87c50436 0x2e1409384510f96 0x36e6fb87bc80b3))))) (q (q (q (q (w 0x1f4c3e18f470f81 0xb6c605851a824f 0x1641da8a1b0a5a 0x41444987d3024e) (w 0x36c3b787bd040e 0x1e22093c7a30f86 0x1dbc3d181271772 0x323a06dc7c301b6)) (q (w 0x36c1bf88f502de 0x224c3c440db8f7a 0x1d941ab41279772 0x3fc4618764829b) (w 0x7f61bf823306aa 0x1dbc3d181270f85 0x49c10d87f6824f 0x7f43d18df70ede))) (q (q (w 0x36c3e287bd0f86 0x49e02c889281b7 0x1ef43c48b851125 0x16dc10488e6842b) (w 0x1e8c6c287cf0d22 0xcc41a380e301d6 0x195c33385ff10f2 0x1e212bc0db0f82)) (q (w 0x10140ea88c50d2e 0x26ec5428661080e 0xcc41a380e301d6 0xee454540799676) (w 0x3c6c149407980f2 0x27b43e041d59d5a 0xd1400b81d48537 0x14342f183470892)))) (q (q (q (w 0x1f3c22687c508a2 0x95c3b780250536 0x36c3e083310f46 0x17c6b6829c83ab) (w 0x58c42889b9076a 0x1e8c1c381d50f86 0x29f4756830684af 0x95c2c68d3b0892)) (q (w 0xd1400b821b0442 0x942868359068e 0x29f214dc0db0f46 0x1802160cd3b060e) (w 0x1f4c62d84ff0aaa 0xddc781821b0216 0x1a64160816304ae 0x193419983351aba))) (q (q (w 0xe1c0ea83590536 0x36c3d180250a1a 0x269c0a388e684af 0xe1c0ea83f31c3a) (w 0x1fc412b87c500ca 0x2acc75d41478f46 0x32c462d8333066a 0x3944421429b868a)) (q (w 0x101432280b7078a 0x88414e83090816 0x29ec311829b0436 0xd640a387d31d6e) (w 0x1941c387c301b6 0x51e3d182570f8a 0x35c428891d0549 0x1f14032814702c6))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c1c387c304ae 0x26e423b8d00828f 0x95e1c3814b02c6 0x340448f824711cd) (w 0x7541c389b900be 0xa960a387cf0f46 0xa942ee86c10f89 0x941c38f030fa6)) (q (w 0x7540a387cf04ae 0x21743e942a58f46 0xb4286810b127e 0x941c385dd0f8a) (w 0x7540a387cf04ae 0x2604473402d8f46 0xa9413581470f9e 0x29fa016c02d0f46))) (q (q (w 0x4942f181b70142 0x238415b8dd508a2 0x51e11a826b179a 0x29fc0858f150c65) (w 0x11243cd85490a02 0x114422185e30b62 0x239c3e587c51146 0xb43e9814711c2)) (q (w 0x32720dbc7a303aa 0x8d64b18e9b0666 0x51c0db82470015 0xb40ea87a30fa6) (w 0x149429b871a828f 0xf144c98b1f1436 0x199c68c8603078e 0x317c0a58898836f)))) (q (q (q (w 0x17fc3058813036e 0x1e8c328896f1dee 0xb43b780db0f86 0xbbc1314147828e) (w 0x10120dbc5bf0b86 0x36a0eac2f105ce 0x1f3c016876f0d8a 0x58a123c457028e)) (q (w 0x167a152c25312d2 0x192432a8221120e 0xade4c38ee90c0e 0x91c3e28ce712c6) (w 0xb43b781470f9e 0x210c397402d81b6 0x6640578aa505da 0x26dc1a28b611566))) (q (q (w 0x2d644fc8c4d1dc2 0x36c1ac82251d96 0x13a0a3c02d0f86 0x1c2c50486ad12c6) (w 0x127c22e84310e0a 0xa2c3218645043a 0x91e55982ed05e2 0x116450e84991949)) (q (w 0x4c40ef804f0a26 0x1aa42698a710db2 0x91c34f86b30e12 0x2bc5b081991566) (w 0x11243e54247936e 0x17a4230862d0583 0x37cc50e84d10a26 0x1aa43a1804f133a))))) (q (q (q (q (w 0x88c6c1813101ca 0x21e4440869f0d46 0x2bc5b081991672 0x51c5ac8247136e) (w 0x91e3e180db005a 0x29c46c18ead0f95 0x47428087ca85c3 0x77c65b86950d92)) (q (w 0x117c22d82e10db6 0xbc43228b491be6 0x1cbc176828b043a 0x2bc0cc8359048e) (w 0x1f0c5ac8b61136e 0x1f1208ec0db005a 0x51c3e7811d11e2 0x17fc176828b0436))) (q (q (w 0x91c39782f10c86 0x26dc057819906b2 0x1f0c0168b5916c2 0x12c34a8722823b) (w 0x87408e89631816 0xbb4178828b1692 0x2d641ac82470e5e 0x26dc0578b610332)) (q (w 0x47601680db0f86 0x17a431186710b2d 0x13c0018df3143a 0x4c40ef8aa501de) (w 0x1b0c53886d9001e 0x210c35980970d52 0x2bc08e8959174e 0x26dc0cc8b59028e)))) (q (q (q (w 0x1f0c06d802d16c2 0x1dc2868c32823b 0x191430d87cb08a2 0x37ca098c457016e) (w 0x24c428989990b7a 0xd1c0728131136a 0x26dc0cc8359066a 0xa3c176825316da)) (q (w 0xb45b08b59023a 0x118a098c7c301b6 0x17fc2de85b30852 0x2dc76a80090c8a) (w 0x1ad44a4826703b6 0x4c434a86990dce 0x1f3c141835908ae 0x2db44db8199028e))) (q (q (w 0x86c5b0828f05da 0x2d6408e82910446 0x4c606d802d0f86 0x76c0e78a370f11) (w 0x358445841df936e 0x91e28f89350a5a 0x77c34f8a7101be 0x1f3c3b781310f8a)) (q (w 0xbb44db8199028e 0xa4410d8b61051e 0xb43e18b59023a 0x2e54462413181b6) (w 0xbb41118131028f 0x474147829116da 0x2d644db8b610332 0xb606d87c3005a)))))) (q (q (q (q (q (w 0x21e206dc50b11fd 0x310c417411d9846 0x472098ccd709a6 0x77e32b86670bfe) (w 0x17fc133c5cf0f9d 0x269c32b8873130e 0xa4601683e90706 0x21e454c89db03bd)) (q (w 0x342a148c48d0522 0x2f741b9837b070a 0x12341f4898d1546 0xa4601682910f82) (w 0x242d489c10d11 0x21e421b821b0b5a 0x199c3e785ff03be 0xb46bb865713da))) (q (q (w 0x26c0d9887a85c3 0x242434386890ac2 0xb41f48da90bf6 0xb8614882e10f82) (w 0x35da17fc57d0261 0x1e52148c29105c2 0x1e2466e86891a16 0x1c3b78a21127e)) (q (w 0xb41f48383134e 0x17fc303826685c3 0xb41c189a70cce 0xfa417087c10cae) (w 0x2b62133c291005a 0x12c3b7429192c6 0x2f414688610f8a 0x16ac10d802b0042)))) (q (q (q (w 0x110c7578ddb0b62 0x9e408587a311ce 0xdcc1ba85c704a6 0x1f12010c7cb005a) (w 0x86c05e828d0096 0x239c22185b10b56 0xb8612982791bb6 0x220410784c30d6d)) (q (w 0xecc3e08dd710f2 0x29431b85fb0bce 0x42c685812505a2 0x1dbc28882e106f6) (w 0x841c183850f46 0x16643e9802d0f96 0x19444398a6e8043 0x4744c687c0814b))) (q (q (w 0x14445fc87c5086e 0x42c01687cb1a16 0x1e8c05285ff0ede 0xdcc1bd8383070a) (w 0x188c016840106b2 0x142c1d587c0814b 0x1f1421b88d7023a 0x376c2e287cb0892)) (q (w 0x8431180a504a6 0x2e418c40218fa6 0x3b441338020814b 0x1f02010c2670fa6) (w 0xb41da83dd0532 0x8613380210fa6 0x2d140b78af10b99 0x19741da837d117a))))) (q (q (q (q (w 0xfa43e983dd0f82 0x49601087bd005a 0x2d145aa821302dd 0x3cdc01087bd005a) (w 0xb401087bd024a 0xb641d841e8043 0xa8a092c8391095 0x1774032813f14ca)) (q (w 0x190c0528640827f 0x5be19d8dce814b 0x84e00780170519 0x99e3298655105d) (w 0x1ef419784f510f1 0x1dba151c0210f7e 0x1f2a170c7cb17f6 0x14343e5430197f6))) (q (q (w 0xc6e2868500860f 0x1ef2193c53f1aed 0x37c07f832b90ee 0x1e6a19ec0210f7e) (w 0x163431643558a92 0x19021bcc59f1756 0xe762ff85a713ca 0x86c5c289e30f79)) (q (w 0x31921d1c0210f7e 0x27246508c33194e 0x2874320853505ce 0xe8c2d885ff0cda) (w 0x1f2c27b851d09a2 0xe8e1838c43067a 0x241a1d9c65b0b15 0x14742808a0f0232)))) (q (q (q (w 0x97c6fc842909ee 0x163469d84490dee 0x287417389c887cf 0xf9c30384d10c82) (w 0x1efc18387cb067a 0x19244c343e78042 0x10c621483f18dee 0x1f3c1f3851d09ee)) (q (w 0x12fc2b143e7867a 0x196c15e85830362 0x201427a87c30f82 0x1efc19788e70fa6) (w 0x277c4c241b18042 0x152434482c70f86 0x843df85830b16 0x26c0648e9c857b))) (q (q (w 0x4a40d882bd09ca 0x8447382090f96 0x277c3c441b1802e 0x7fc0f987c3057b) (w 0xcf44f188770362 0x6c601087bf0f7a 0x6b42b3839d1c49 0x13443e984610892)) (q (w 0x276c3b481b10236 0x13dc214843d11ce 0x115c22887cb1d22 0x843df8307067a) (w 0x6cc2a141b187ce 0xe8c1f342c78d0e 0x267a0d8c1b109d6 0x1ef44e287a31c72))))))) (q (q (q (q (q (q (w 0x1efc0d8876f10ee 0x1da43de433d8042 0xcf619e80df01d2 0x26ea1d1c1b10ede) (w 0x1dbc1d187c30786 0xe8e01087bf0362 0x1e2406f81050655 0xb42195c0210f7e)) (q (w 0xed412983ab0ef6 0x1da43de8dc113ee 0x1efc3e581170cde 0xcac28084490042) (w 0xc1c1d187cb022e 0x843df81b10ede 0x26dc75c897e8657 0x11e434487a30f86))) (q (q (w 0xed417682530d06 0x1efc08b8dc113ee 0x4143b443e78042 0x301a22fc7bd086b) (w 0xf9c30d87a3101a 0x15240d282d108f2 0x140427f82530892 0x11443e98dc113ee)) (q (w 0x1efc3e5811708ae 0x117c168c39b0042 0xcac0d8876f060e 0x277c19e87c28657) (w 0x6c43b7832b0f12 0x16c2195c0210f7e 0x276c450833d970e 0xf9e19587c10cae)))) (q (q (q (w 0x1ef2231c9dd0f95 0x1f044ed83e703be 0x6942ad432b8656 0x1cb408b89dd09fe) (w 0x167c21587170f96 0x199c32586490caa 0x1f3c18389a112de 0x1efc0d8876f0656)) (q (w 0x39c07043e78042 0x2da4566836703c2 0x38609c8137066e 0xcac3e7860707cd) (w 0xe241418e1087cf 0x2c741428c4e88d7 0x10b4215871f0d2a 0x2e4c23486a30d6a))) (q (q (w 0x1e8c025821f062a 0x287432082e708d6 0xc1c30384d118fa 0x6c43b7832b0f9e) (w 0x11ae1f380210f7e 0x11be32082e70631 0x21223bc65705ad 0x14243e5401d803a)) (q (w 0x1236436814e88f7 0x1efc49a8a270f9d 0xaec702449f8042 0x35dc48987c112be) (w 0x184042849f0a5a 0x147c38c805b126e 0x3e41c787a303e2 0x158202dc38b0f7a))))) (q (q (q (q (w 0x6b417d8687097e 0x10c3e983e30ace 0x1e8c01087bf0236 0x244c3e080618f96) (w 0xf8c42a4085871e 0x1f4c48987c100c2 0x843df87cb0236 0x14b42a28d77010a)) (q (w 0x14743e284510362 0x1860f885050a3e 0x10742a280c10039 0x2a441da818b030e) (w 0x1ef200ec0210f7e 0x84564801d06a6 0x1840a9810b02b2 0x21200ec1f101f2))) (q (q (w 0x142402d87c508a2 0x150400e81450f96 0x3d4a02dc5451aee 0x9742b381ad088e) (w 0x2a444fb83b504a6 0x1efc284811b0fa6 0x54408587cb0042 0x15042a28d7700b6)) (q (w 0x1e8c03080f903e2 0x741c587bd071e 0x1f3c518829a80b7 0x6c427b87c5086e) (w 0x18407c805b010b 0xe2c3de838f0f46 0x14b4042405b803a 0xe2c3d187bd00b6)))) (q (q (q (w 0x3e4030801d071e 0x16e2fd8076803b 0x1643e0833708c5 0x843df801d0ede) (w 0x2192030c893076a 0x1ef41218bf107fe 0x1efc08b833716d2 0x14143e584570042)) (q (w 0x224c28d801d0ede 0x8f444940858f7a 0x7443e980850f82 0x743de851b0f96) (w 0xb6a042c0210f7e 0x1da41da87cf12ba 0x414449821b00b2 0x26fc3df40598f7a))) (q (q (w 0x37043e540c18042 0x64009813a828b 0x100c1654187885e 0x8f660e828e83a3) (w 0x21a216dc1db1df5 0x9864318261077e 0x1dba1ffc5f3176d 0x277c3c48d091e6a)) (q (w 0x1efc3e5811b0fa6 0x1f4a231c4370042 0x133c574849f9e6a 0x76420485770ae2) (w 0x843df82db0ede 0x278c631866c85b7 0x179c16d851f00b2 0x277c3c485451aee)))))) (q (q (q (q (q (w 0x843df80c10f82 0xb6e231852d086e 0x195440e860b1175 0x2f9c33686690bda) (w 0x102601087bf0a5a 0x1dbc44183c3093d 0xb6c3e284090362 0xb6e23d80210f7e)) (q (w 0x102601089df0f7d 0xb6c51b84638f12 0x6c42a082bc88f7 0x843df847b0f8a) (w 0x2b0427b447b85b6 0x10243c4854100b2 0x843df851b086e 0xb6e16d80c10f82))) (q (q (w 0x1dbc22f880505a1 0x1f1401087bf060e 0x11ec06087c105b6 0xaf601087bf057a) (w 0x20da16dc5290b05 0xb2c3de4409837e 0x118c06087c1024e 0x2df2060c0210f7e)) (q (w 0x1954336859f093a 0x1f3c4c386070c92 0x268406083bf0782 0xc5c01087bf057a) (w 0xaf44f487ce8183 0x191c24b871a824f 0x1f3c4c386070caa 0xaf44d0846302da)))) (q (q (q (w 0x22ea231c1270182 0x49c23185350a5e 0x1efc15e89a10182 0x327c1a240c18042) (w 0x843df832f12de 0x1a5409241278ca2 0x2b41048691024b 0xaec0b380ab11ce)) (q (w 0x3a407187891b5a 0x1f1419581b10ede 0x16c421e8443086e 0x86c00b87c10a5a) (w 0x37c1a282a31436 0x1f3c4b788770bfe 0xd0406087c3024e 0x49e01087bf065e))) (q (q (w 0x4b40258f1b06cd 0xd1400b83f10906 0x4b643b80e3065e 0x1efc3e281b105c1) (w 0x15043c442a38042 0x10cc3b780e9025a 0x19a432a882f0e12 0x21dc00b860b1886)) (q (w 0x19b4303832f068a 0x1efc3e283070a5a 0xb04726412d8042 0x4a400e87890262) (w 0x1ab43848433025a 0x181c305871f105e 0x14b4334866d0caa 0x5c06087c30546))))) (q (q (q (q (w 0x310c197834510ee 0x843df87c5060e 0xa8e29184f6825b 0x1f3c6c1869b0f45) (w 0x199c4c388cb0bfe 0xcbc1a2821b025a 0xaee01087bf1886 0x6c43b7830705a1)) (q (w 0xfc215ec6570f82 0xaf43e78221120e 0xd140938c770576 0x1dbc0718c43065e) (w 0x1efc3e288770362 0xed40a242bb8042 0xaec34483e70b76 0x843df81b10ede))) (q (q (w 0x4b43e280c10f86 0x1f3a093c1270fa6 0x19b42ff86071162 0xd1410d81270a5a) (w 0x49e01087bf065e 0x1dbc096c1170339 0x238428f87cb0f46 0x843df82c9126a)) (q (w 0x74071876e828b 0x19543c4849d10ea 0x261c3f383f10442 0x1f0c29681450f9e) (w 0x37c09384570182 0xd1c1a280170436 0x843df8c43065e 0x181c47887ce803b)))) (q (q (q (w 0x86c00e866d0bfe 0x843df832f068a 0x157c196401d824e 0x49e0f685850b16) (w 0x6cc47988730f81 0x51606087c30ac2 0x41c23a8d1700cd 0x13dc3f8809d01fe)) (q (w 0x10dc28d85df024e 0x17fc0a2868280cf 0x3c8430b84a900ce 0x3043e18615149a) (w 0x512033c01d0f7a 0x1a0c45f87cf0c0e 0x27cc047414580ce 0x19b463e859f0a6a))) (q (q (w 0xaee303858d1a1e 0x1f044798a570d05 0xaec3e7821513fe 0x115c06087c3028a) (w 0x41c0404145803a 0x13dc25a809d020a 0x367c29f84db024e 0x146c06087c31aee)) (q (w 0x146c5e081268103 0x2324479827e813b 0x27429685410d06 0x1f0c03381450102) (w 0x19e00e87bd0182 0xfac28d8c2d024d 0x19c1f187c10cae 0x1e22040c0c10f86)))))))) (q (q (q (q (q (q (w 0x3043e189fd00c2 0x195c040801d0f7a 0x1f0c03383e30f82 0x7ac4ee40618182) (w 0x3043e183b507c6 0x1f3a033c0210f7e 0x195c4ff8987042a 0x1f0c0308689003a)) (q (w 0xbb456e40818182 0x15dc2a889dd06ce 0x14e40e68c3d12b6 0x1f2c08b80850f12) (w 0x310c28b8c77003a 0x18401087bf0d12 0x1da2042c0c10f86 0x1f9c0bb87cf01be))) (q (q (w 0x1e240ad8539039a 0x743de805911e6 0x1f0c030868908ae 0x1f0202cc0850182) (w 0x1dba02cc0590102 0x1f0c02c80619c32 0x16600e87bd0182 0x2060608e190f85)) (q (w 0x20da042c01d0f7a 0xf54292825d1572 0x2bc458f87a307a6 0x1f3c2ef8d171436) (w 0x199c30386030c16 0x1dbc02c87d30ca2 0x1ef401087bf010a 0x2f544134059803a)))) (q (q (q (w 0x2f141ae8366810b 0x1f0c193846a813b 0xe8c3c441278182 0x7461787cf08be) (w 0x16ea0a2c0590f8a 0x1a2401087bf0602 0x1f2a010c0c10f86 0x5143e9802100ce)) (q (w 0x1f1409381b10ede 0x19e00e87bd00b2 0x1f041f1802100c1 0x19a450d86570fa6) (w 0x1f0c09380670a5a 0x1f1400e87bd0182 0x14e44ea402180b2 0x1f3c10d8ee880c3))) (q (q (w 0x1843c4845f1126 0x743de80810ede 0x1f14183802109a2 0x734543401d80b2) (w 0x1661f186808043 0x1eca033c0f10fc1 0x16c10c4081804a 0x2c228800904f2)) (q (w 0x16c44ed84370886 0x29da02dcb870b5a 0x1aac37540c183ce 0x1ad2078c1b71c9a) (w 0x15d2093c1c703b6 0x153460741458a4a 0x5160a2857682ef 0x10ca0d8c3ff0e2d))))) (q (q (q (q (w 0x2f4c6f241eb93f6 0x9fe1328798842b 0x35c15042bb8f1a 0x109c1f68760857b) (w 0x261c3ce42c18842 0x82443842d18cae 0xc7c20f42e18e3e 0xe3c160876707d6)) (q (w 0xc06387869e8583 0x1be03786b10e3d 0x1e2a183cd470f15 0xc7e29685391a12) (w 0x15ca193c3790c85 0x11243f0432b8a72 0xd763038a1c865b 0x19e21d1c7550039))) (q (q (w 0x14443f043d38aae 0x4c1ae81ea87ab 0x113c4b584670162 0x134438b88370e1a) (w 0xffe29a8b8c87cf 0x117e2978daf18f9 0x2e7a231c0b71929 0x1a24212446b8aa2)) (q (w 0x365c3d3447583fe 0x120e120801c88f7 0x24d224fc7830039 0x8e400e44b595f2) (w 0x119c65284608473 0x15046f18748897f 0x2f5c7b144c384ee 0x154c35e859315d2)))) (q (q (q (w 0x134426b84cf0a9e 0x11ac5f044c58c46 0x19644b685bf0e2e 0x19ec33a825b0c92) (w 0x133c0bb84c5186a 0x5de31184d109ae 0x9062ee8241165d 0x1902269c00d0fa9)) (q (w 0x134450e82e785ce 0xb9c32344db8c0e 0xd44562835285cf 0x2e9c5538a1a89cb) (w 0x182c30181db038e 0x20da273c96f0816 0xf0c57844eb9886 0x286c292871a89e3))) (q (q (w 0xf1c4c98503963e 0x34643058603078a 0x7f43b8450b92de 0x15360b2801c8a87) (w 0x264a2a7c9190039 0xf1c4c94551837e 0x390a2a8c551080e 0x25ec33c455b878a)) (q (w 0x1fcc2bf843e8ae3 0x9dc03f8a830322 0xef43ba82510f92 0x15443b58571076a) (w 0x25bc29685ff0ab6 0x154600e86510cd2 0x15a44c485e91a65 0x14d4202840b03b6)))))) (q (q (q (q (w 0x100c2b4867883b7 0x10fc06686fc8ad3 0x1f2403f800b0322 0x1dcc3ba825104ee) (w 0x101c1da83c3077a 0x17fc00e81db0ad2 0x19a44b7876b0a5a 0x19442a889fd18ee)) (q (w 0x76e2ff833c819b 0xcf64e18a630ec9 0x1a7a21fc3e5083d 0x60417e892d061e) (w 0xa8610d82a08aa3 0x1dda10bcd0b042d 0x2c402640cd819a 0x113c2308467085a))) (q (q (w 0x1914300870f0d52 0x13e43be444f8c82 0x13e612e88910b8a 0x15a629c84350ed5) (w 0x15a42d885ff1855 0x10dc3b48d2d0476 0x1e043be80430ef2 0x8ee27c88a91b72)) (q (w 0xb9426c86a30e4d 0x190432184970172 0x115c21b81db1856 0x2e469787788173) (w 0xd9c2e281a10476 0x1e04454864d132e 0x261205cc25d1b72 0x13e6109823b82de)))) (q (q (w 0x22a410985951309 0x9740ce834701a6 0x2e43b88569865e 0x2e605c877105fe) (w 0x2f8a2b8c5111089 0x22422b9cbf71692 0x2e412e8db91ee2 0x44c18683008af3)) (w 0x22442ca85730896 0x2ae462788a90b8a 0x30184ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1918641547994135150596),(3,106115154387097),(4,128106527785063),(5,1327236),(6,6752319071829623316532),(14,172),(15,9371815286988483043454),(16,436899746289000473),(18,100616656592982),(19,8449369975469257064581),(20,125357748953229),(22,9445602264933326971031),(23,7379521881134630494280),(25,12148121765),(26,130857454583910),(27,127556637737062),(28,1071984267951915110),(30,572010484828921908),(33,31133418919791601765507113),(42,59243748495756043683463301),(44,1153061708312879291),(45,1062975418423222440),(46,7416370333286044696709),(48,436897547735506969),(51,810717758425063476),(52,900803498022609028),(53,900812294115631236),(54,125907571646566),(55,3911115109375403991044),(56,6789226047682825085001),(59,130855172620390),(60,2048684320007537173093882729275410),(64,100615582302248),(65,71032841380442767019507868),(66,1784988232429828100859858172190740),(67,162185079373900),(68,55617339998828973620756616),(71,1783484832845406298),(73,7121271958906030162016),(74,17248551039),(75,222654191878160),(76,819750800901554279),(78,28413003779744165188018198),(79,9445602263284059545757),(80,131407344418919),(81,100067035111527),(82,4058770120163316793374),(83,571989591960494130),(84,436899747295633425),(85,11678236816),(92,5608305650995254599704),(93,69825297080375),(94,128108474212454),(96,95668317429856),(99,9445732883617782431840),(101,38085074460002242498494494),(102,105563317854232),(103,54429986807834),(107,128106594902118),(108,3246771087006041800723),(109,631405944106836994339579822183),(112,15952520959938270535537492487036862472),(120,140212619999407817692146916392277771485188),(125,130855306838118),(128,105557411569692),(132,810731505810702365),(141,69825498636343),(142,1062975419294638133),(146,2576002208181169067004581118083076),(147,1765464384605634593),(149,55528894308381),(150,3800421122591875735577),(151,1771072099553774870551),(152,41784998961181),(159,38053228599286568471778065979737038898),(160,97318390276254),(161,1148520721598873703),(162,436899197540237344),(163,160948225071494450633163087876),(164,572010485164728393),(165,128108473950310),(166,12148048034),(170,905329640255856742),(171,9371815288638488838318),(174,2555846084481821022857084961103897),(177,100616656707686),(178,1058471819668267181),(180,9445602263284059578525),(183,30239120072723),(186,105007051849750),(187,4685936918816065462313),(189,247727119315181573),(191,547231461933678811951114969221),(192,6510092305),(194,17946667281368168721481961443686555664),(195,97926238358055094761816089),(202,549474892626935839),(206,463901001746030614),(213,8707723487088370548897),(214,140203773485158),(216,1769975682492366898),(218,101167352037535),(219,88859848212345678522023970),(232,292764215906017313),(234,7449616431),(237,125907236200557),(238,436897547534540832),(239,125907235201077),(240,29016581061176261829951504),(243,88521357631584),(244,9445602264933125693609),(245,3911160153072286081028),(246,106114550341728),(249,88521223381088),(251,88521223315552),(252,106113677893728),(253,106115691372561),(254,12282405033),(255,106113677860960),(256,106113677795424),(257,869297544702009446),(258,3579064697305511960596),(259,140200014946461),(264,486445391383642117),(265,22542538678277),(266,1026922973178863641),(267,57430876338229554359500903),(271,59380406231075),(281,12148088997),(282,16322454126856882780053508),(284,15369281699),(285,16624132125388535182303236),(286,79791760641907464358526992),(288,69218419633346648208646297),(289,12148056104),(290,7121298995898702078105),(291,1031434826593542292),(295,129757741490309),(296,684629060869128216),(299,8449451059505949515878),(304,56629211357231),(306,702631366697082908),(307,26576117836),(310,92919941062758),(312,4645147224734983510237807119597701),(313,140203772993638),(315,102815948365981),(316,100616522457190),(317,842273747377504358),(318,819750800968704165),(319,85770430242844),(320,131407277252710),(328,32038489781848710983131140),(329,255041944922769754453662908420),(330,3800421136337113128968),(331,534841180249096177520994607154),(332,69823149596725),(333,55530169475108),(335,564556274995850791849297059943),(336,70125113921492577663721509),(337,8117468220120018092129),(338,824251651749429349),(347,477437090737856530),(349,100066028150812),(350,60755016450748669288915046),(351,633883637795493608715499864216),(352,1153061705292783769),(353,60476360892425),(354,106115691405456),(355,1148548759615135841),(356,125907571605606),(357,35738289102901),(358,3800358072196287201305),(359,237708971094869586091347935236),(360,125354795032604),(363,549494686386561077),(365,67103500528896231798415456),(368,6014115999072938770436),(371,7248412719),(372,1947329218741984937039550105174036),(377,3579064702804546494484),(378,101167217737756),(379,14646840908510499323908),(380,4645147223525910094146538186661961),(381,100067035119783),(382,53330676506655),(383,3557105693),(384,33249260456030640535838745),(385,8560181062994285076582),(387,810737003368185884),(392,3800322043399268081672),(396,2361403943108015800336),(397,47833655328790),(399,60755754370044062249754676),(403,110621361560689433949634606),(404,60755311598650549368684640),(405,436900846270685213),(406,810704562675048500),(412,129757741391974),(414,1031428780823322797),(426,122602459422793),(429,869295343665283174),(430,55531847360560),(431,463909248217538583),(437,14647264262819464634372),(439,55617081717385395046588455),(444,110621361574204083337199662),(462,8744788124117867741264),(465,1153027619828457632),(468,727939573032759270589312852002),(472,9371774751293301792894),(473,5192841617441487021953610480255072),(489,572024228724326431),(490,98962019614745),(491,3800466176732373262404),(496,454892702778204165),(498,106115691372688),(499,17614339990117279485678096982382854174),(504,827460),(510,855784545454309478),(511,8188076109),(516,262470491963639805905658421264),(521,56630687899670),(525,240180014842887025074968444946),(536,1613925),(538,15369412765),(541,69823350923317),(543,9445602261634725052560),(544,1044961021390069893),(546,6899870508621260685452),(549,179226167279687),(550,1031434827868741785),(551,18278953997913257736413044910739226648),(552,1638599),(553,128106528039079),(554,549471593689333786),(559,69825498669144),(561,396356904080908305),(565,436897548205547551),(567,32643948896904098116517904),(568,114912388055181),(569,1153061705292832870),(570,77076142299430157857005664),(571,454916893577797685),(572,1031433177661751398),(573,7379517376978602893321),(574,311992023245057651231206998046),(577,15369314469),(578,9445602261634725027997),(580,222658218901580),(581,1148518521636069513),(582,455610297135174820400791478325),(583,35738087776304),(584,1917132),(588,490940743062986822),(589,6778748964),(591,118760008016029),(592,12148121733),(597,842268249416818790),(598,3984951612622967644164),(600,477902285892876022681290571817),(602,8744810659159710703764),(603,396364600662482969),(604,3800421132487614685207),(605,6778429469),(606,360328107062009881),(607,97926681133960457836109894),(608,3800425643785031442457),(609,68915671579528137332785248),(610,4685936918816535224361),(611,436900846807654432),(613,2150175606163239298660135277543456),(617,6641589058989466239028),(620,12396644407632368042000),(621,55531847360559),(623,28110772063615235758661640),(624,114912455172192),(625,114912656949345),(626,105565465780288),(627,572010483352469545),(628,824258248953725061),(629,405365750992453648),(630,6494033130149181694050),(632,572024229798092855),(634,4685738737340166479893),(636,16624242823870674752438293),(641,38387896255756653220691996),(645,572024229798346817),(653,14564270176),(654,14563876960),(656,119310501748832),(657,119310434631777),(660,95668317397088),(661,436899197002973211),(664,1941563),(667,32040113307008475813183513),(671,14832738400),(672,14832345184),(673,824251650742321176),(675,121509726355553),(677,1031432078418583654),(678,129207985799349),(679,12349513891),(680,217709812391995),(684,32040076422541273759055902),(685,8523358255),(686,12913288357382577635358),(687,140202699120736),(688,14966571105),(689,17047478430),(690,17249058913),(691,1148547110884655206),(692,33249260316408605787258904),(696,125351037181977),(700,8412399905234968043561),(702,630813),(704,9445732885817342435424),(705,8191345279406278180960),(706,9445732885817342558304),(707,9445732885816805687392),(709,9445723876418527690848),(712,9445881489759491432608),(717,14647264293610085326885),(718,454901499743821865),(730,16040419431),(739,855785096552456294),(740,534850550051491080441796223129),(741,21762362033678585266511876),(743,129757741392034),(745,62870636617056572025176197),(746,9371846798439227383905),(747,7010605022307299950695),(749,70124191570778093102628966),(751,125907571744870),(752,125907571646627),(753,1031433178601300070),(757,490951190168395849),(760,2555801506549746424808366040842256),(762,1071984266005733478),(763,7969822202239789465736),(772,69823350824992),(780,824258248953847960),(784,59380808933417),(787,69822679736361),(790,13503584176538450182190),(791,855784545856962662),(794,7416415369282788204646),(795,139654017663150),(813,544758906991466359780726218900),(825,1031434278112927846),(836,141304358510688),(839,436899745752227865),(840,3689528979070252105732),(841,213862125879372),(842,216056316706820),(844,218255339962372),(845,1062975417483559014),(847,217706389553168),(848,32040297805993100722716676),(849,224853215133712),(852,3252489),(854,3350793),(857,213858098855952),(858,215507366297616),(859,15053020601789300105250),(860,220455168622608),(861,4021827107815978049568),(865,3252501),(866,55530169475097),(867,3350805),(869,3252503),(871,3350807),(872,3219739),(873,819744746271850524),(875,3350811),(879,3219749),(880,3252517),(882,3350821),(884,3252519),(887,53330676260889),(888,3911146628527964880921),(890,3350827),(894,842273747243344016),(895,1153061705091604636),(896,3350847),(897,56631426015279),(899,3219781),(900,3252549),(904,2875719),(906,855784545856987280),(907,216061149134924),(909,3911142140323983622172),(910,140200551866512),(911,224307486343244),(916,125907840114851),(919,38083487868852574695440400),(921,13355991172),(923,7674714822310257369228),(924,12819243169),(927,109962035494984),(930,92369849450536),(931,139648849444990),(932,125355198283876),(933,7121285486199130292377),(934,89070911914012),(935,7969862727489610219665),(936,119687567288489461315674144),(937,106114751766686),(939,15369347237),(940,106114550341789),(941,16624427273292065200537604),(942,1153027619761234077),(943,240188176235921611682650202128),(944,106114751733918),(945,131398888071241),(946,12148031637),(947,106114550341785),(948,15369412756),(973,56631157776457),(975,8634107671771513987225),(983,12550774947),(984,70124486718683272657010846),(986,88255274428409791583158306),(988,9445602263284059578521),(995,436889297707253777),(998,69822679621663),(1006,445690453997712922066603458576),(1009,69822948196399),(1011,6778585117),(1019,328798509677707289),(1021,86321931223109),(1026,8523358263),(1028,3800475185030400983044),(1030,4648863265240457224222),(1034,6862909458232288379020),(1036,26575994909),(1040,269902968419026785197199867908),(1041,1787984580960264210),(1045,32644539188210306969206808),(1047,217710416576588),(1048,9445602263284059578528),(1049,16624242828369326241873924),(1051,3911115109377417396240),(1055,4685869347227119624217),(1056,572004985391734809),(1057,1783495275789672464),(1059,824254399589310608),(1063,1783460091014864912),(1069,26295833830209098598187012),(1070,55617339782617703163551817),(1071,8449388001413779628165),(1072,7121271958905895845984),(1073,56631425949743),(1077,495452588020785193),(1079,105013494341685),(1080,224852409729028),(1081,884795),(1082,3911115109376611991556),(1083,3691421716),(1084,3959857188),(1086,38083524784860919274651664),(1087,869299193969369241),(1088,3959857172),(1089,53330676531225),(1090,55528894382121),(1091,35738087579677),(1092,218259836542994),(1093,1784988232429569823920979206799364),(1095,1810540),(1096,495452587550883862),(1097,12148048029),(1098,3578961118913739759632),(1099,617041529609068566),(1101,8560118009301033877541),(1102,101167217803417),(1103,990910678431080498),(1105,13423018073),(1108,495452590436704297),(1109,125907571646617),(1113,29017208250474767954706456),(1114,65288783422205408773849233),(1115,698125016612954162),(1117,32040113293503725050454064),(1119,129757741654118),(1120,125905692557461),(1122,16019964363487499526471684),(1123,16624242828372074685399044),(1125,217711490449505),(1126,6899915548465892229272),(1127,833265447134036008),(1128,7416419879478747119752),(1129,990910678432129177),(1130,8412440461270913384512),(1132,405365752267677726),(1133,105563988983872),(1135,127558718398628),(1136,125907571646628),(1137,8523726910),(1138,3431418694818580283396),(1140,98966919217204),(1141,7121258459103539544200),(1143,46196027622608640075604737008626434057),(1145,140200686084250),(1147,1031434826929086567),(1152,869295344202227814),(1154,55528894267421),(1158,30240126828564),(1159,217711490408545),(1160,55617339989819574940057736),(1161,753723),(1162,125907571646597),(1165,99517413482644),(1168,9445602264933528412329),(1169,10182760370069404033028),(1170,8707705475438841536675),(1171,824252201304350822),(1172,869297544769233046),(1176,29015916919841163728584720),(1177,6051266209990364848183),(1178,1031445275444060308),(1179,7416311779893550694536),(1181,140200283332778),(1182,15905841244),(1185,824258248953856148),(1186,9371810715761507786807),(1189,572010483352559669),(1190,102816619552941),(1191,19344510362924130330935312),(1192,19345137664825822487494672),(1193,127558718398591),(1194,572016533216960585),(1195,3726688208735562776580),(1196,571992890361061405),(1197,753715),(1200,69822948237334),(1201,3556974611),(1202,7416419872882147139732),(1203,84023517550922875531362322),(1207,1040492),(1208,10872717398),(1210,59380540940324),(1212,25993897577256564964868112),(1214,11073396786),(1215,1783461189653897241),(1216,127558718136453),(1217,1765446791144415257),(1218,1254504710997364850692),(1219,999525),(1220,38387305887873854989656080),(1221,342309309969293362),(1222,106115422937242),(1223,41785804439581),(1224,7248584740),(1225,35737215156253),(1226,1143983578275848215),(1227,463904850171019305),(1229,59380406648868),(1230,29016544167688114276597769),(1231,328785314464317460),(1233,128655344099495),(1236,869299194036486193),(1237,770182610449481754),(1238,3911115109377618812958),(1239,220455370039326),(1241,3246955742287815188500),(1243,4362412064),(1245,35738288889881),(1246,3911146628528636125200),(1247,4362559543),(1251,53330676416541),(1252,499958939111923758),(1255,14966800539),(1257,436899746289025049),(1259,237704134358433848958984093720),(1260,463924643527991334),(1261,15705350341),(1262,391847256133091353),(1263,4362526749),(1264,217710416633932),(1265,3691421732),(1267,1769956439830863876),(1268,827484),(1269,855785096552505513),(1270,827451),(1271,22972247214594934089785348),(1272,3557105699),(1274,391848905669009433),(1275,30240126844950),(1277,178677753790540),(1278,8188076061),(1279,6510043165),(1280,3911115109379162546180),(1281,53330676359197),(1283,3247018800378709966856),(1284,213857293451268),(1285,8117346601489669456017),(1288,6174449684),(1291,6899875012220888047756),(1293,1040476),(1294,59380138057776),(1295,62870636635070971071570060),(1299,55529028624425),(1300,9445602257235738886297),(1301,9445881489759692783776),(1302,7969862734087149789334),(1303,463904850171043881),(1306,125906430894233),(1307,1031434826123780192),(1309,95668317438089),(1310,302089409883438775231125536802),(1311,2474716445765130446693380598808580),(1312,77378373740823016268734560),(1313,16039903312),(1314,38387305910397901178519568),(1315,65288857168646558186635400),(1316,15906676909),(1317,9445602264932790018144),(1319,8412471985915394564120),(1320,8523710556),(1321,129205368479917),(1323,14966546529),(1324,7099155351487940967603626408411166),(1325,130853024612423),(1326,127558718169252),(1328,1058441031329284259),(1329,104466155413667),(1331,218256615178269),(1332,140203706007647),(1334,391843407506751513),(1336,218256615219220),(1337,106115422830736),(1338,423386749323370521),(1340,35738087776309),(1342,495452590436966473),(1344,100066430844982),(1345,89070643478552),(1346,4501298322049729994777),(1347,53332488560672),(1348,8449491596850666700864),(1350,1031432627436093468),(1351,34088551882790),(1352,34088551882774),(1353,8412471988114417819676),(1354,55617303037778584380014728),(1355,123314935083683803256209442),(1357,125355600748584),(1358,67077390770226),(1360,62870636635070970534658181),(1361,140200283398314),(1362,218256615301124),(1364,1783478783115190313),(1365,109961364119641),(1367,1144024266716463193),(1368,900819991233503286),(1369,4630945797),(1370,463042773812107392659949158533),(1371,7121298991500185829529),(1372,22542538711057),(1373,842273747243442339),(1375,139650124816510),(1376,9999671349),(1377,1144019866924539933),(1379,824258248953856152),(1380,12215083159),(1381,436884899929210900),(1382,32439284391977),(1383,3763523139640452431888),(1384,436884901539938329),(1385,217903743633500854668237119492),(1386,436889300727308313),(1387,454886104903131141),(1388,3910916932851065831428),(1389,58830785011785),(1394,3579064680812099280904),(1395,3579064689608527872017),(1399,3763460089245669244944),(1400,69827176489022),(1401,896264709727658052),(1403,16039903280),(1405,3910916932851267158020),(1406,69825901060151),(1407,128656552149046),(1411,455617249491385008288717545480),(1412,128656552132660),(1415,9999654962),(1416,128656552230976),(1417,57430728336364073327468552),(1418,104466155241623),(1421,69822948040727),(1422,7181475876),(1423,69827176489054),(1425,69825297129531),(1426,828761848849571973),(1427,128656552034344),(1429,8523309103),(1430,69825498406943),(1433,69827175915551),(1434,292768063391211537),(1435,4685869343927108313108),(1436,35738087710761),(1437,35738087579673),(1438,97309530832932),(1442,106115154485396),(1443,328785315336847385),(1444,26391030841349),(1445,53330676531229),(1448,3246919713490326421521),(1449,396351403905458196),(1450,106115154485412),(1452,105564659392553),(1453,1153027620230922289),(1455,3246811620502199762961),(1456,4362584105),(1460,32439284260889),(1461,88859811120687052333850632),(1462,26391030816776),(1464,2760969),(1466,9445881489759424389280),(1467,34088820334614),(1472,4501271293853754974231),(1473,1512804170622910521365),(1475,15369412773),(1476,125907034890421),(1479,67073565040675),(1480,3246955758233149841433),(1481,3579064697305511960584),(1482,35736879570961),(1483,698235057715132394369278246930),(1484,69826370822199),(1485,463906499706937385),(1490,5923146977392594690244548810153988),(1493,59380809375812),(1494,110621361551682785256013870),(1495,722987208006798498413974454276),(1500,35736879603737),(1502,572024230268117079),(1505,12148048025),(1510,1058448727910678691),(1513,32439150026777),(1514,3246811622151735681029),(1516,396351403905458184),(1523,53330676473887),(1524,102266796204086),(1528,3579064689608527888401),(1530,837726160439271482),(1531,328789163828887577),(1532,463919145969852438),(1535,9445602261633785397393),(1536,69822948237350),(1537,53330676416537),(1538,101167217672229),(1539,60479649685552),(1541,53330676359193),(1547,53330676359185),(1549,495452589698654246),(1551,436897547266039837),(1552,436900846807621664),(1557,7248568412),(1559,1040485),(1560,1031425481885720729),(1561,3800425643785501351944),(1562,69825901346854),(1563,56630217932847),(1564,3800425643785031327761),(1566,436900846807261209),(1567,4685972943763988004880),(1569,107),(1572,69825901322327),(1575,30239120105491),(1577,1787996128852484100),(1578,837725059920863261),(1579,59380406648900),(1581,59380406329380),(1583,218256615178265),(1586,32040113316027771239383056),(1588,6778552356),(1589,864780199165861952),(1593,794701),(1594,59380137795601),(1595,794715),(1596,118760410349661),(1598,7248552027),(1600,884787),(1601,17248551009),(1604,217894071489105704831718440980),(1609,1955584570788981940228),(1612,900816142943199364),(1616,463922444571959369),(1617,436900846807162889),(1619,7247896585),(1621,990910678767403141),(1622,12148088985),(1623,1787984580960362514),(1624,55529901039652),(1626,837717913430867999),(1627,3557007379),(1628,55531981414441),(1629,56631425900591),(1630,680118866185289753),(1635,65288746528717261757423752),(1636,4362338321),(1637,4362313745),(1638,6174449700),(1639,53329871011869),(1640,2804229396312455528452),(1643,745501),(1645,50581091885081),(1646,53329870954521),(1647,6778789917),(1648,1044961021390069924),(1649,436900847076180041),(1651,876645),(1654,7379517383582249967668),(1656,125906430894243),(1657,923325895078477964),(1658,6899897527468902645788),(1661,128656551936028),(1663,8523620381),(1667,3246955748884884955141),(1669,10403119255),(1671,6913040420),(1676,8523669566),(1678,572024229798092847),(1680,7121298999197774045336),(1682,127558718095469),(1686,815240603197677592),(1689,8523726942),(1697,1810491),(1698,7379508347242648707124),(1700,842274297670394025),(1702,3246811620502199779345),(1703,6198678022550444384296),(1710,454917443333562373),(1711,65288783480757152201777297),(1716,129205368479907),(1717,67076987699237),(1721,628940037776913478527738871934),(1722,128656552181818),(1724,56630217924649),(1725,386269332112014665571836854288),(1726,628911625031406149845175746576),(1729,1787958191875989522),(1730,6778478645),(1732,6778789965),(1741,65288783422205408773832849),(1742,8707655931444424056965),(1746,98531217830747366064988228),(1748,140200686084266),(1752,38387305919409498479796265),(1754,7248551965),(1755,100617462030500),(1756,495452590638030889),(1757,99517413482653),(1759,314468810017979609205023555600),(1760,391847256133115929),(1764,810740296265924657),(1765,67076786446355),(1769,57430765657765662059315344),(1773,1941631),(1775,3431490758462818295878),(1777,990887036516016261),(1780,463904850170945558),(1781,463914746849394727),(1783,9371680162503832543252),(1785,495449290224181289),(1787,12282405017),(1788,7181492294),(1791,463897153052680200),(1793,824258248618221716),(1795,869294244891959449),(1797,1810559),(1798,7969822190145161535621),(1800,12349513768),(1801,10604470301),(1802,6778429481),(1804,12953493657),(1805,125354795442204),(1806,1148518521636069520),(1807,262459308292904642023077879826),(1815,55616971036922052972101768),(1818,4362526767),(1821,65289410679057909309145233),(1823,129757741424773),(1825,8523358270),(1836,1067479017849200692),(1839,1769948742108233732),(1841,12396707466273219805200),(1843,7379400247656378327068),(1852,267424064476407505281335132184),(1857,99517413531796),(1864,1031445275443667077),(1865,35736879603729),(1869,16322195845417702990692356),(1873,418884799030812742),(1876,463924642386845731),(1877,815240603466113052),(1878,396364600662204435),(1880,6778429460),(1884,218256615219225),(1886,864760954356506688),(1888,815241702708314136),(1892,391847256401567769),(1893,55529297059881),(1894,8412165691662844444697),(1898,267426181867488269157762564120),(1902,7084369478954062643348),(1904,55529901039657),(1907,26598175997108993214586902),(1908,827428),(1912,6577414194),(1915,4362280977),(1919,58035449928507909146345622),(1921,1148520721666203814),(1924,102266795630643),(1926,827443),(1929,125907236135076),(1937,129758077427876),(1938,30240126771225),(1939,1148520721666203800),(1942,1058473471150235812),(1944,32439149993989),(1947,869299193969549478),(1949,427876053152079903),(1955,8523358267),(1957,7181475932),(1964,6577152050),(1968,40134926188561),(1969,56629546836009),(1970,6789226069122295193670),(1972,102266795630628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c2b9ca5d0039 0xc0422b82cd0012 0xb3605c85790506 0xb3412e81171121) (w 0x128c41b40b98172 0x199c63b8669182e 0x97444881a1077e 0x21ac45485930c92)) (q (w 0x91410d8b3c859b 0x1e743f282459c0e 0xb3440d89fd0ad2 0x9746dc80b90252) (w 0x21ac1da88a90c92 0x33c4127800a8603 0x10dc18f424f8716 0x93c3f080430fb6))) (q (q (w 0x19a433381010bfe 0x22a432480b913fa 0x360c46543018602 0xc0443b834502de) (w 0x164c324864d04ba 0x1ab411e43019152 0x191422584d70e26 0x3494320431f980e)) (q (w 0x112c22b84d10012 0xb9418a86a30e26 0x15d218fc283063e 0x1c44225456994b2) (w 0xc4405980490ad2 0x422d8bae8623 0x1c4c2b489670896 0x1a8c39886cd0dc6)))) (q (q (q (w 0x97418886b9012e 0x2d2436f822e8af3 0x15e420181270516 0x100e1df83c304ba) (w 0x2aa41a3816f0d31 0x21da0b7c1d11692 0x1ae4366896701a6 0x68412e816f0622)) (q (w 0x4a420183bf0786 0x6842e28db90172 0x1654326825d1122 0x5be43583011152) (w 0xa3c34c8ca30d3d 0x46427d83131692 0x165418083bf02de 0x22a42e2886b0342))) (q (q (w 0x1a7a0b7c25d1122 0xe2c51a41d18d52 0x243410d831e8603 0x211440b83010fc2) (w 0x21ac0d08db9059a 0x1c4c367896701a6 0x4a428985c50896 0x1424454864d0172)) (q (w 0x5be12e889102de 0x1f6a166cf130039 0x8f2188c7e11836 0xa3c059845b03a2) (w 0x7461df83130c8a 0x92c18fc4371511 0x203414488790fb2 0x2cc167440396b2))))) (q (q (q (q (w 0x190c3228b490c16 0x2d62059c8110806 0xa34147821b063e 0x13ec40886750166) (w 0x205c40d8c1b0232 0x16543248db902de 0x22440d081d11152 0x2e4094886b0b8a)) (q (w 0xc0472c40b384ba 0x11d20e8c4370b62 0x1f9442982cf8716 0xc44167882c863f) (w 0x360c33a831f03a2 0x2e460d811909f6 0x19241da8db902de 0xa3410d80b31152))) (q (q (w 0xc5434f801d0612 0xc3443588910342 0x74612e85c5051e 0x40698877045d) (w 0x1b3437081d112ce 0xc544d7830d0d3e 0x19346dc828d051e 0x22440d088a90b2a)) (q (w 0x2e412e812910d6 0x7461c58c308003 0xa2400e890d0fc2 0xb0a167c45b0c8a) (w 0x2dc411e42c3862a 0x1914305845b09b2 0x1fa2188c2c30c86 0x108c20e86890716)))) (q (q (q (w 0x84c27d890d186a 0x7fc1da804f0896 0x1a8c38982890612 0xc4418686b30d4a) (w 0x171405c812902de 0x97444881a10586 0x34c167404f90d6 0x13c224884512ce)) (q (w 0x418889af0d9a 0x224432681a10166 0x21ac6dc88a90b8a 0x5bc05c812904ba) (w 0x16c430784b48003 0xd1443b821b01be 0xe2c2c8404f886e 0x2e61db89448167))) (q (q (w 0x1e620b7c7530845 0x292c109c76b022e 0x1a24342855f0ea6 0x335c2be88368587) (w 0x45c55c88170586 0x34b449a42cf803a 0x21d43bc82090a36 0x2d247b087710232)) (q (w 0x4c43be87810a5a 0x261c33489ad106e 0x1ddc1618cd70afa 0x97430e801d059e) (w 0x2b345cd86570c36 0xd9c4cb83cb076a 0x1e1208cc25d066e 0x30040008119132a)))))) (q (q (q (q (q (w 0x46619b825d06ce 0x7409881d10fd1 0x195c4c3857d10a6 0x88c10e823a83a3) (w 0x1fa411dc88110f2 0x2e40e887a1048a 0x2e609483b51802 0x11b4064802300d5)) (q (w 0x3e42c584f702a2 0x1e2a0e8c51d0a82 0x7fc28e81d1145a 0x36ec5ac41d18d12) (w 0xec011800b051e 0x15040f984f702a2 0x1f643c880f70a3a 0x42c141823b03a2))) (q (q (w 0x746094833706ce 0x2d243728b8f045d 0x18ec098871f0516 0x261c3338c430afa) (w 0x46405c81d119ae 0x265c5cd80010cae 0x7205cc33704ba 0x27fc05c411982de)) (q (w 0x31f429a8d7a82df 0x18ec097856883a3 0x1c5c3988c7d0c72 0x195c35a86b907fe) (w 0x428b861d1572 0x265c1e58c01159a 0x97419b8367022e 0x2d4147412f8172)))) (q (q (q (w 0x1dc2117c94f015e 0x1dac10d823b1126 0x4bc12e828d0587 0x31942ba42cf82de) (w 0x187431e83ff0ad2 0x195c18fc6b90e62 0x144c28488ee876f 0x213c35486cb076e)) (q (w 0x2e460080010162 0xf2c0b7812f045e 0x2e6c5668337132e 0xa2a167c2cf04ba) (w 0x97409782cf0586 0x14d40d8412f82de 0x15a42bb81450e5a 0x5bc0804145822e))) (q (q (w 0x8ec3f041b19736 0xcdc4cb83b5048a 0x1e64161c12904ba 0x301414642cf8a12) (w 0x10c3c988d10076 0x1e2c1c580ff0f32 0xcdc1b3810b0476 0xa36167812904ba)) (q (w 0xa3c32b8315063d 0x42c60089370076 0x2b341e58129045e 0xd9c4cb81f11736) (w 0x1f6a18fc25d066e 0x10c161423b8476 0xa34122831f0476 0xcdc4cb83b50002))))) (q (q (q (q (w 0x6c4167812904ba 0x10e05c812f02de 0x16c20b7c3d50ee1 0x3fc21b8165096a) (w 0x188c00041658496 0x8ee01287f48363 0x9163f680250f55 0x1fd2125c2d30039)) (q (w 0x1b1c077428d8a12 0xb3e0d28f3a8587 0xb4e17782f1151d 0x862157c2af0039) (w 0x11e2134c2690572 0x1f467942b98892 0xc14050407d8206 0xc16492801c85df))) (q (q (w 0x7218fc8210959 0xc8c00e4325864a 0x936126801c8647 0x72124c2490039) (w 0x8c400e4237846e 0x8fe11f801c8463 0x7216ec2dd0039 0x184400e42d585aa)) (q (w 0x1fe03f801c876f 0x7216cc2d90039 0xac400e43218642 0x1ee03d801c8563) (w 0x72201c60f0039 0xad400e42b38566 0xc7618e801c856b 0x72156c2ad0039)))) (q (q (q (w 0x1d400e407380e6 0x112e475801c80eb 0x7222dc6fd0039 0x253400e44759236) (w 0x12d6505801c895b 0x7226cca530039 0x1d2c00e4569942e 0x15ee55d801c8af3)) (q (w 0x722bfc7530039 0x1d5c00e4589956e 0x164e394801c8b23 0x722cbca630039) (w 0x13b400e45a39ae6 0x16a66dd801c89db 0x722d9ca490039 0x9dc00e44418882))) (q (q (w 0x16de670801c84ef 0x722ddce2f0039 0x367400e45bd8f3e 0x170e796801c8b7f) (w 0x722e6c7b10039 0x15400e4445888a 0x174655a801c80ab 0x722eccedd0039)) (q (w 0x244400e45ed94c2 0x5fe0bf801c8be7 0x72258c4b10039 0x378c00e45fb9062) (w 0xafe15f801c8c03 0x72255c4ab0039 0x230400e45db8bb6 0x152e2a5801c8c1f))))))) (q (q (q (q (q (q (w 0x720f4c1e90039 0x50400e4485890a 0x18463d7801c8283 0x72250c4a10039) (w 0x2c9400e461590be 0x18ae3dc801c8c2f 0x720b4c1690039 0x9c400e41ab8356)) (q (w 0x17602e801c84e3 0x72319ce3f0039 0x20c00e43b18762 0x18f6520801c8107) (w 0x7200fc01f0039 0x22400e46599d06 0x197672c801c8113 0x72019c0330039))) (q (q (w 0x90400e44c38986 0xcf619e801c8483 0x72027c04f0039 0x59400e40b38166) (w 0x1284308800a803b 0x198629f8b1082cb 0x11d41ab82490015 0x536019814c8ce3)) (q (w 0x19de00587651955 0x276a33dc0ff1a59 0x414338468b8b86 0x1a763038c568d2f) (w 0x185e23a86170e91 0x1152159c2b30bf9 0x14fc24846a38bde 0x243c6c482668d57)))) (q (q (q (w 0x1242357c8230d5b 0x258c35746b189b2 0x1af600f880e8d5f 0x8dc3a346c19102) (w 0x1b265a28b55020e 0xe5c1a9854f0ec9 0x1ff41be8b068a9f 0x2afc3dd828f118e)) (q (w 0x1fa46f787468db3 0x1b6e06f8103020a 0x1e4a166c2390599 0x6420b4c80102d2) (w 0x24042bc46df80fe 0x83c4ab86908ddb 0x1bf6158874c8def 0x191a385c4f910ed))) (q (q (w 0x71441b470d816a 0x1c461858dfe8e1f 0x101c172846b0d69 0xf0441b446b8816) (w 0x197e32f8a9c8e33 0x387424583230539 0x1e82245c163070e 0x7fc2bc427f84fe)) (q (w 0xf8c34486fe8af3 0x1c8e26a84688dff 0x2ce34481ff0165 0x1e32120c3210481) (w 0x305c41b472784fe 0x10bc1bc472998ee 0x18b43ce84810bd2 0xfc3c98e630bbe))))) (q (q (q (q (w 0x1d043908b6b0096 0x25c35987070dd2 0x300c5ca898312fe 0xef41dd83810ed6) (w 0x123c2028b390f1a 0x19c201fc313136e 0x11d43a6409781fe 0xbd401f878e86f3)) (q (w 0xac4493403f8f22 0xd3407f8765072e 0xa0c01f84a106f2 0x12ac3b2403f85ea) (w 0x27d43cc43798cb2 0x1dac3c683790f1e 0xfc3c3838d06fe 0x1e3a01fc79105ea))) (q (q (w 0xde63c5843b0956 0x1dac4b18b3b00f1 0x1e743c6848b00f3 0x824228847914f2) (w 0xe0643c821b04da 0x29e43c6863500f1 0x86c1c082c90f3a 0x1e84255878f10f2)) (q (w 0x1e4401f878b06f2 0x17b467d40798412 0x164c53c878d04f2 0x21e410d8ecb0f3a) (w 0xe06774879c86f3 0x1c2a21dc21b0472 0x2a4c16487930096 0x9e4147828b0f1a)))) (q (q (q (w 0x10ec158821904a6 0x1e1c1bc878f0626 0xfc3c5820900f2 0x287441540798f22) (w 0x17fc1898b61136e 0xa0c549874d0c66 0x2a4c164879300f2 0x86c01f878b0506)) (q (w 0xddc3c6428b8f22 0x267c5a8810b1066 0x25fa1bcc2530a32 0x2d844db8d8305da) (w 0xe64147837901c6 0x88c14581290096 0x2a4c18982c90f26 0x86c01f878b0506))) (q (q (w 0x16dc67d428b8f22 0x113a1bcc14b0b86 0x144c4e484d108d6 0x258c26d8181024e) (w 0x21d438d87171402 0xfc43368655093a 0x884303898719ce 0x1e2c1bc879d0452)) (q (w 0x1e1c10d8791007e 0x18cc005428b8516 0x192c33383798bfe 0x1e2c1458079068a) (w 0xa2c774403f807e 0x377a01fc03f0f3a 0x1e6751871b092e 0x33ea145c5970b9d)))))) (q (q (q (q (q (w 0xa2c21dc3b70806 0x29e43c782cb076a 0xa2e3c887690f16 0x2c67d826b0bd9) (w 0x113e241843d0886 0x113c24185310b61 0x20da227c28b0f1a 0x2c7c29781a50302)) (q (w 0x286c68c860b0a16 0x310c4b786510ab6 0x11ae3c8803f0f42 0x11d6268851308d1) (w 0x149423cc79b0f31 0x2844333860b0e36 0x12061a3864b1886 0x17c3a68073004d))) (q (q (w 0x21d2013c57b1c3a 0xd1430589d90416 0x256c33686490caa 0x3ac73380790cd2) (w 0x1e4c28c84810f32 0x1bc447089631886 0x11ac62180270ed6 0x1e4401f844f0f1e)) (q (w 0x1da43c584830506 0x2a013c28b0f1a 0x2e543ad428b8b2e 0xefc10e822309f2) (w 0x278c12e82cb033a 0x2d843c3444f90ee 0x3c0a240c791004e 0x3bc438f40db81b6)))) (q (q (q (w 0x88c30585b9154a 0x191414786fb0e02 0x2bc1ed89d71daa 0xc4c0468181016e) (w 0x19a21edc1991886 0x1c4432483110ada 0x1c0c17882ed1ec6 0xc4c1ed872f1af2)) (q (w 0x36a188c9b70332 0xd0418881290732 0xfc3c3844f0f1a 0x11ac337839b0f22) (w 0x51a06dc0270902 0x88c10e8b391676 0x37ac11e414790f2 0x3ab427f84490ad6))) (q (q (w 0x26dc18989310a12 0xc4634f86a901a6 0xc6e3c98e670635 0x26140698799048e) (w 0x87411181470ed6 0x1e3c44088790436 0x9c3c3803f01b6 0x1da43c540278f22)) (q (w 0x2e1c3074027804e 0x9c2c8860e81b7 0x9c758879c804f 0xd0c23c829a848f) (w 0x195433485250c9e 0x9c3ce803f0b1a 0x9c70d4343848e 0x19b424e871a87b7))))) (q (q (q (q (w 0x16341a183db0b3e 0x1e743c58ce7007e 0xc6c3cc4343804e 0x32bc50080d308ae) (w 0x16342d082110b3e 0x1e746738247007e 0x166c14d4247804e 0x1ab4123866305ae)) (q (w 0x9c3ce8d8918ee 0x1e743c5834313d2 0xb5e5e18247804e 0x4d4217870912fd) (w 0x1e1c5a8885b133e 0x994288878d03fa 0x3474332849d0f32 0x16342cf82110ca2))) (q (q (w 0x82406f82d70ed6 0x25d410d83570eca 0x91c013879d007e 0x2b40c2431b8f22) (w 0xe5c1da871d0506 0x1e8455185970f1a 0x1d9410482b10636 0x1e3c16b83570ed6)) (q (w 0xfc4ba88730436 0xbd41a080270f3a 0x9c3ce8607048e 0x1d3421d8632804f) (w 0x61621b803f859a 0x91e12682390e99 0x1d3216bc1a30271 0xc9416a431b8c66)))) (q (q (q (w 0xc6c1a1c2b114e6 0x115218dc247004e 0x1bcc06a8d790556 0x13442448875147a) (w 0x27c400b83ff0c06 0x21e4439833118ee 0xc6c3c788810cae 0xc6e0c287930b32)) (q (w 0x8b435186e11195 0x21cc32b800301aa 0x202432743db802e 0x31dc00b84a307b6) (w 0x21e443989130662 0x10be3c786571102 0x1e2c227c38905e9 0x9c3c38339085e))) (q (q (w 0x10a423a442f8b32 0xe2c3b585b10096 0x10bc18d878b05ea 0x91c0c28793004e) (w 0xedc67d41858876 0x9c0c28083085f 0x3aac1ab443b848e 0x10ec1a1831b0f16)) (q (w 0xc6e0c28247004e 0x1e1c12383430b9d 0x10bc01381850636 0x9c12381850106) (w 0x13fc06986a08107 0x87438d85250c9e 0x1e1c3cc850d1886 0x128c164869b0f26)))))))) (q (q (q (q (q (q (q (w 0xcc400b821b0bfe 0x220443c88731226 0x1e3c04185990cae 0x94c2b38cfa81a7) (w 0xcdc0ed8367087a 0x11445ba878d0426 0x17fc239824f03da 0x1e3c32b86890cce)) (q (w 0x1bfc069878b0bbe 0x2a320c2c083004e 0x34c01fc03f0c22 0x2d543c640d38f16) (w 0x34c3cc8b8704ca 0x34e0c287a1004e 0x9c4b786ff0f41 0x1643d041858106))) (q (q (w 0x1e1c00081b10c36 0x1e3c344878d004e 0x1e1c0d880b90f42 0x1e340698083004e) (w 0x2e63448a2a80b3 0x2e43d086510a05 0x182c16a82af03da 0x34c04181850bfe)) (q (w 0x9c19084831886 0x149c4d582d48173 0x199c251871b0bfe 0x1e3c32b83370cd2) (w 0x16424183210172 0x310c04180270f1a 0x1494650879880b3 0x1e4c305871b0a32)))) (q (q (q (w 0x1dac47088731226 0x120c05c80070f1e 0x16462180d30106 0x243454083804e) (w 0x77c43c84370436 0x2e401f878e8173 0x1645c4878b0106 0xe7201fc0d3004e)) (q (w 0x36a202cc42915e6 0xe3c45a4083855e 0x2ddc3c640d38a3a 0xed41f183e90f1e) (w 0x166c3564185804e 0x91e43c86570cce 0x93e17a837d0575 0x190c17182e5151d))) (q (q (w 0x186c163426585a6 0x181c1418401014a 0xb1e013803f0f3a 0x8140718889011d) (w 0x181c63e8265058e 0x1e7428b82bb0f42 0x9a047c78d007e 0xb443c7827f0dfe)) (q (w 0x23e3c6808f007e 0xc84137814302ad 0x23c101838306e6 0x9c01f82d10f1e) (w 0xb441d6878e811f 0xf743934143807e 0x23c0a1415787c6 0xfc168878f02ae))))) (q (q (q (q (w 0x42c069408f804e 0xb1420a8a910aca 0x1592069c3b507c6 0x16240ff87670106) (w 0xe3c3c6862b01a6 0x1e3c047876b000e 0x20e01f802705a2 0xfc0418a930701)) (q (w 0x1e2c12780268107 0xdf417a408f8106 0x50e041878b004e 0x313c56b86990d59) (w 0xe2c3b58607043e 0x1e740a1878d05ea 0x9c041878b007e 0x199432f81d082af))) (q (q (w 0x181c32b833716d2 0xe2c3b5815704b2 0x1e740a1878d05ea 0x9c041878b007e) (w 0x36a425086fc82af 0x1e843c581570f1e 0x31d40138083011e 0x55e01f879d0c0e)) (q (w 0x20c3c5844f004d 0x157c0f6811883a3 0x36a41f18683055e 0x144427f41198d12) (w 0x1dac2a487990426 0x23c3d081570166 0x1e3401380830f16 0x80e0e887870286)))) (q (q (q (w 0x9cc32181ed16b5 0x81634486850c36 0x80c10282130309 0x2cc08c878f025e) (w 0x1e1c0a181570f1a 0x23c3d0860703a2 0xfc3ce80830f16 0x3b2c62a4027804e)) (q (w 0x20e34b8026807f 0x9a047c38b0761 0x53422b85a90fce 0x4660fc80268167) (w 0x19c2059c0b310a5 0xc3436c412f81be 0x44c08781c91116 0x4144cf89b3004e))) (q (q (w 0x87c216867101be 0x2cc416804b0c0e 0xfc44298abf0f76 0x1e1455786c90ffa) (w 0x44e04780b310a6 0x44c1ac80970a9d 0x224c0134097957e 0x1fdc5dc821b0287)) (q (w 0x2afc3dd80b3105a 0x1ff2059c113103e 0x2cc3c28df7012e 0x2ce0828026812f) (w 0x4160138435012d 0x20b455784290e45 0x35f42ef81db008a 0x21cc66b857d1886)))))) (q (q (q (q (q (w 0x203c5b48acd0086 0x1e14082809702ca 0x1ff455f87bb011e 0x414561808f8d92) (w 0x37dc5dc8784812f 0x23c40f80970ffa 0x23e55f87bb020a 0x25e04782ff0fd1)) (q (w 0x2a5a082c50707ad 0x21e410e88710172 0x214c40783310cae 0x3ac70a8c43003e) (w 0x1fa4360828312c6 0x160a00fc027011e 0x28dc03585630192 0x14742a084f70046))) (q (q (w 0x8c77088528047 0x24c27b81230852 0xa0c43085410a3a 0x23c3f486c101be) (w 0x1212011c1f1070a 0x1e141c280230aca 0x12c2011c027003e 0x7c407c84b507ca)) (q (w 0x1ff4011881e8173 0x38543f44023812e 0x110c0184113811e 0xc603a824d00a6) (w 0xc43a382771029 0x9c04d81ef00ea 0x9d415682188063 0x24c4188841a8137)))) (q (q (q (w 0x2ce443c8b610332 0x19142dc8f58829b 0x53405780b7051e 0x220419883130816) (w 0xff4424808f0fd2 0x4a404d80ab0246 0x86c5b083b50062 0x1d1c04787e910f2)) (q (w 0x203c13b87468063 0x9c2018c0270062 0x472057c24d0506 0x1fa443985ff0886) (w 0xc4057880f011e 0x214c013840101f2 0x8c04b87fd0226 0x14b434785408063))) (q (q (w 0x203c0dd85a2815f 0x2bc18981470816 0x2be04787e90db6 0x8c0188785004e) (w 0x3a40134023812e 0x25e0ae88488063 0x5640a9805f108d 0x36143f440b78a52)) (q (w 0xbe42e74113811e 0x20b428686670bfe 0x44c4298657004a 0x8c3dd87fd000e) (w 0x1eec0898853089a 0x2da089c7fd0046 0x1504013411d9a92 0xe1c28e811c82af))))) (q (q (q (q (w 0x1eec06f8113101e 0x168a089c7fd0046 0x3e42d1411d8a82 0x1fa425d802703e6) (w 0x3a8c0434185811e 0x95c2248adb036e 0x203c251818510a6 0xccc198852d0cce)) (q (w 0xd1c508864b0c9a 0x1eec012882d0a1a 0x23c3f487fd0046 0x11343fe40878226) (w 0x44e01187bb010e 0x9c0f980f90651 0x21c08988530976 0x8c3dd87fd070e))) (q (q (w 0x1fa2043c08f0fd2 0x2a089c08f0d8a 0x214c2ee89810bc2 0x21c3c284570226) (w 0x4820c2c0230f76 0xce40de813702ba 0x199c68380410bfe 0x20bc32586cb154a)) (q (w 0x335c2be83471422 0x258c41687bb01d2 0x1fa40c28aaf1886 0x8c0438785011e) (w 0x199c25180968393 0x310c1a38a110c96 0x168a04bc08f0fd2 0x244c407845b03ee)))) (q (q (q (w 0x37c424844900f2 0x1ff404b80270a82 0x6145578c43105a 0x19cc0e480870f0a) (w 0x61401187bb0ffa 0x25c15b8852812f 0x61441689631886 0x23c3f480870f0a)) (q (w 0x33743ae8026810f 0x1e1404787e90aca 0x8c3fe87bb000e 0x8c5684097810e) (w 0x1fa404b881f010e 0x15ec3a34185811e 0x361407c880f00ba 0x113442984bb004e))) (q (q (w 0x6143c2808f0fd2 0x17601187bb0ffa 0x12d470684f300a9 0x116c3a381ef00ea) (w 0xe1c23b880f0af6 0x8c3dd805d105a 0x23c3f480870ffa 0x7260c2878501f2)) (q (w 0x178c30a857b0ba9 0x77c40741d188a2 0x178c1eb81d10852 0x20b428481c910a6) (w 0x1e14012805d08a2 0x1ff401187bb030a 0x72604787e9010e 0x194c0ee82e50995))))))) (q (q (q (q (q (q (w 0x74c4e38b4b0a72 0x20b40e4802713fa 0x1e14012850900ba 0x8c3dd87fd030a) (w 0x8e0438097103e 0x2f9c6218c731af9 0x8c63b81811c6a 0x244c315880e80bb)) (q (w 0x203c1ed80ee810f 0x9c349809f0d7e 0x310c04385390a6a 0x159402e881f071e) (w 0x5c63b82830252 0x8c1978347068a 0x1af204bc08f0fd2 0x7c44b2882d08ee))) (q (q (w 0x3e402e881f071e 0x1fa404b84bb004e 0x9dc013405d811e 0x7fc5618026812f) (w 0x27e02e802303e6 0x277c407811d004d 0x5641c7881f14f2 0x8c197834701be)) (q (w 0x27c04787e900ba 0x47602e851c81df 0x203c1da849f004d 0x1fa453c82cb13be) (w 0xeca0c2c023011e 0x207c1c780870a5a 0x1941a380df030a 0xcbc04f811d01de)))) (q (q (q (w 0x23c3f4805d0046 0xfc43fd8026810f 0x23c3f4805d0976 0x143415c850081df) (w 0xa5c41684510216 0x86c06f813f02a6 0x8c197834510ee 0x27c04787e900ba)) (q (w 0x21c346838f023a 0x17642480ef10a6 0x13dc3a385ed13b5 0x21e28e85411d22) (w 0x287423a860b03d5 0xa14143808718ee 0x310c01384f904a6 0x289c429812905fe))) (q (q (w 0xd1410e82230436 0x8c43b80df065e 0x1743dd808f0fd2 0x20b428f804e810f) (w 0x289c429832f010e 0x1fa402e87bb0046 0x7c40f404f811e 0x24345c189f6803f)) (q (w 0x314a02ec21d04aa 0x329c09d40878dee 0x2bc00f409f83ae 0x45c4fb820b0d22) (w 0x5c07480271092 0xcbc1a2887712c6 0x1fa402787850046 0x38c43a401f811e))))) (q (q (q (q (w 0x10ac32a86530442 0x199c77483470036 0xcbc089860707e2 0x7c011808f0fd2) (w 0x172a00fc04f0f0a 0x65c5484023994e 0x23e08185d0809f 0x13dc057c0f9004d)) (q (w 0x2a077c52d0a72 0xc8421340f98472 0x4766a787ac8227 0x2b6209fc1f3004d) (w 0x1f3461041858bde 0x122437941c9859e 0x76e21b82cc83a3 0x9a0eec10b0825))) (q (q (w 0x10043778397040e 0x5fc36f41f38eda 0x1d6467a8b270e8a 0xac415a88f302da) (w 0x266a0bfcda9055e 0xd5c3db8a9b0436 0x9c29c833d0eca 0x36a41f182b102fe)) (q (w 0x19c44ff80b282ff 0x1eac0bf87a903f3 0xf43d9417f83e6 0x1bbc0a1403d8f4e) (w 0x90c01e837d0f56 0x1db41a0817f003e 0x5fe11f8444807b 0x92a0f9c1010f55)))) (q (q (q (w 0x28a2101c141047e 0x18bc77f420583fe 0xaac0af81d0840f 0x1f5a0afc39f0742) (w 0x18cc4b8421393da 0x1654754421983b6 0xabc0f682be849f 0x9c609488a284af)) (q (w 0xd6a053c32f014d 0x92a13ac3851c1a 0x9fe22583211346 0x2112142c6511779) (w 0xae63fc82b78236 0x18ca15dc2fb0bf9 0x164416442c78806 0x62e0c5802685a3))) (q (q (w 0xb8e45d830b106d 0x5420c8c191004d 0xc8412542f59592 0x44e1c7811285f3) (w 0x27fc29680b9004d 0x2e600387b71226 0x1c3fc88770fc9 0xc4406f85f68623)) (q (w 0x1c28f8065071e 0x2a1c0dd85888623 0x14e41f183111052 0xc461608689004e) (w 0x9c18889ff1015 0x2e92188c2c10d12 0x122434986e30d7e 0x31dc00b8c4318e6)))))) (q (q (q (q (q (w 0xc440b68877068a 0x4a400f82c10d12 0x1fe43f2832f0506 0x34c40542c1800e) (w 0x1fe42c48113014e 0xb043f281f1000e 0x24c437858881a7 0x33fc46a887701be)) (q (w 0xe3c20080d3004e 0x1c3fc87e50582 0x34e0a085be8127 0x3322089c6571509) (w 0x1b5436886b91306 0x128c38d42c182c2 0xe9218dc8730623 0xcc4001820d0582))) (q (q (w 0x2202001c3b90776 0x3cc4001869101c6 0x44c43c816d0cae 0xb0637a86b68007) (w 0x193c1d2820f0521 0x195c33485271e62 0x21e41dc84870662 0x9a089c1130523)) (q (w 0x102c0dd81cb0986 0x44c40583131816 0x79c06987488653 0x335c01382770986) (w 0x195433385ff18ee 0x44c40583290f6e 0x199c2ff821881a7 0x44e13885110caa)))) (q (q (q (w 0x7541768bf71cc5 0x26dc75c872512fe 0xca677b831316c2 0x7c3d38f270f51) (w 0xcf61e28e350772 0x3bdc397850b040d 0x4a41a08399067a 0x45c3d381150216)) (q (w 0x10043d9852509fe 0x44c1948669076a 0x31dc32a898701a6 0x220470f83a4840f) (w 0x1a7c62f82070662 0xcf43d984ff022a 0x4a420083410732 0x14942938ef7090e))) (q (q (w 0x44c19489630cd2 0x31dc32a898701a6 0xd141078690840f 0x17046d2420f8c9e) (w 0x13fc028863b0c7e 0x6845ec87130816 0x10cc46288710386 0x8d450486a50e0a)) (q (w 0x83c3268333065e 0x83e4b18ef701d6 0x2d4c397850b0671 0x3bdc23f820f10ee) (w 0x199c2ff86690a4a 0x261c06981130652 0xa441038c770caa 0xbb42e08338841f))))) (q (q (q (q (w 0x17fc103820f03aa 0x34c33383470c9a 0x2bba11ac655130e 0x1ba427e82630b82) (w 0x18fc4bf897908d2 0x8d4202830f0c76 0x6c09d81370386 0x193419986910022)) (q (w 0x3bdc1a3834b10ee 0x199c4b186690a4a 0x261c06981130652 0x317a089cc770caa) (w 0x70c4bf88c506d6 0x3bdc2028407061e 0x70e32a811301d6 0x19342ca86910689))) (q (q (w 0x75417683390b82 0x3ac0e18207041e 0x199c2ff83290226 0x31dc4c380d312c6) (w 0x89441041138caa 0x12741f841c38442 0x19540e1866d0e36 0x5b41a283e11ad6)) (q (w 0xd1c0188ce712c6 0x16b2018c6af1e1a 0xad42fe41c38906 0x25fc421840683ab) (w 0x81e2ad8b951d72 0x1ca20dac1b50281 0xd12107cb3905fa 0x1ba11ac34b1926)))) (q (q (q (w 0x1be66b8ce71b12 0x12148c2af1275 0x12ac2c689750422 0x1702002c2830412) (w 0xb41ba42118b2a 0x21d2016c37d1e6e 0xb8a19ec0ed01ca 0x28ea171cd8918ee)) (q (w 0x1ec125808f055e 0xc42d98570811f 0x1444018884486b7 0x9c4288835b0432) (w 0xc3c19885f08433 0x3bdc41f89bb068e 0x3c940e580e90816 0x5fc06042198432))) (q (q (w 0x9dc3a4807b0c02 0x34c3db80031016 0x8640138541040e 0x16fc3a44003803e) (w 0x81c4b787b70bfe 0x102c405830904ee 0x9c00181d91296 0xe018801f0432)) (q (w 0x34e30082910181 0x51c43c8b8f0d21 0x3ac4b186570662 0x81e018851705e6) (w 0x1f40c781a7011d 0xb742fc8491095e 0x1eda03ec07b0496 0x1d2403e823f1816))))))))) (q (q (q (q (q (q (q (q (w 0x37c103880b04ee 0x145c205830905e6 0xc410c802703b2 0x9dc069874880fb) (w 0x1b5c395408f8a82 0xe94293853d02c2 0x3ac34884a3041a 0x51c43c891310e6)) (q (w 0x195c1988b3b1102 0x1f44b1808f1016 0x86401380030062 0xd1c2ff8c808007) (w 0x1f618d89128063 0x192c4ad83110ccd 0x824005408f9886 0x16c4221869101a7))) (q (q (w 0xd14075821b0b66 0x44c194808f068e 0x8644b180030b32 0x302c29b875e8007) (w 0x300c1728ef71886 0xe001888318ee 0xb8a047ca69003d 0x18ca089cce717ce)) (q (w 0x30401341478b66 0x63e15a83ae8183 0x2e920d3c8d91175 0xd1436186e1002e) (w 0xcc40018551068e 0x86628e88d2840f 0x27628881170139 0x13a213bc0c308e1)))) (q (q (q (w 0x1cc02a4291820e 0x6ae39c81aa80ab 0xbe204dc2390135 0x14644d942e38466) (w 0x4e00989ee85e7 0x7217cc2390ae5 0xe1c05b401d8a3e 0xc6e11c8342816f)) (q (w 0x7a194c32f0f69 0x19f400f434387e6 0xd9e1f4801e86b7 0x7a1b5c3e3003d) (w 0xfec00f427384e6 0xe761fc801e8703 0x7a1cfc3eb003d 0xfdc00f43b187da))) (q (q (w 0xf161fa801e8767 0x7a1ebc631003d 0x1a2400f41ad835a 0xf8e2af801e87b7) (w 0x7a1f4c685003d 0x1a0c00f43eb8d02 0xfce33f801e87db 0x18da00fc687003d)) (q (w 0x19bc2b243f58cde 0x5f60be802687ef 0x9a0b3c167004d 0x151401341838306) (w 0x1fe03f802687f3 0x9a07bc0f7004d 0x7bc01341f183e2 0x7d60fa802683df))))) (q (q (q (q (w 0x9a081c103004d 0x1ec01340f581ea 0x1d603a802680f7 0x9a0f2c1e5004d) (w 0x7dc01341e383c6 0x79e0f3802683ef 0x9a0c4c189004d 0x5b42a34027831a)) (q (w 0x16040f380aa82db 0x88418f418d8b0a 0x339c482812b196e 0xfcc17783ec83cf) (w 0xc7e11f88da85df 0x1d6c5488b5305d1 0x3ee0d680fa87f7 0xfa2209c3430bad))) (q (q (w 0x66c11744158c36 0x8be2b083f28337 0xfce30d854907e5 0x20dc020801915c9) (w 0xd0c00f404183d6 0x10be52b83ac8837 0x236a219c50f140d 0xeba148c2910c32)) (q (w 0x17e416e443582ce 0x106c2da83aa8877 0x55c27b441b8686 0xd0c1f5443d815e) (w 0x113608288168897 0x11920e1c5ff0385 0x2a227c4490a1e 0x186c052445b812e)))) (q (q (q (w 0x11c6081800a88d7 0x11ce29680af0321 0xa0615982810bd9 0x11d2080c2ff0201) (w 0x9a23bc019001e 0x1ce41b8402780ea 0x16ec14e8123198e 0xdc6135851f00ca)) (q (w 0xddc091813d0be5 0x48e1c38c6b04d6 0x109a09ec42b106d 0xfb223cc38f03e2) (w 0xe7c055447f86ce 0x120602f839f8762 0x1e9c3d98ec90f51 0x121e08087aa890b))) (q (q (w 0xbca014c0290321 0x122e06f80b30396 0x123e32c85970ec9 0x125e0258b13168d) (w 0x10f224ac4951401 0x357414d40298052 0xabc1d54235846a 0x1ec07a81908537)) (q (w 0xd9c1ed842481eb 0x15c26e80d0893f 0x129c2e982dc80af 0x1da039c073095e) (w 0x11d215dc1ad0576 0xc3f044af8096 0x26fc3fc44b1902e 0x10ee21d824a896b)))))) (q (q (q (q (q (w 0xfb207bc0f7069d 0x18cc474434f87c6 0x127452844c38cba 0x11840248a450932) (w 0x1d4055404988ce 0xeb60b383ac8933 0x132e0c8807b0e91 0xeb214dc3c50535)) (q (w 0x8dc3a444db8766 0x3fc70182378492 0x72c4db87b68493 0x202a124c2490f02) (w 0x92404144dd82ca 0x92425a84dc8493 0xddc08581328493 0x72c0da829d0076))) (q (q (w 0x3fc3b2878104d6 0x12d41bf894301be 0x92411981651016 0x4ce12482330286) (w 0xdd20a1c39d06e5 0xed41f641b58686 0x9ae1008bfe8493 0xdce40583371d99)) (q (w 0x107c210831d03d9 0x180c305815e86ef 0x1944600866704aa 0x7d4055437f866e) (w 0x8de11b835089bb 0x7940fa857f087d 0xd9c01643518746 0xba45998134805b)))) (q (q (q (w 0x92c259861285d3 0xc1618282b11ad2 0x202c1bfc3cd06fd 0xd340838749060a) (w 0x189c04181078ce2 0x1edc1be87f907b6 0x4cc40d84190712 0x1fc0c84305846e)) (q (w 0x12843a4407f87f2 0x7e41a6c80b0b2e 0xdf415c41f9860a 0xae6099881b046e) (w 0xd32182c27307d5 0x15fc1a7862706fe 0x1edc1be87f90846 0x20c0fc82370712))) (q (q (w 0x1fe21a6c1331036 0xe243db837d020e 0x41e099881b046e 0xa6c40580430609) (w 0x1edc1be87f9020e 0x4cc40d82370712 0xd3420b81ed05be 0x206c04181f9046e)) (q (w 0xadc1f641078266 0x41c28b8c3d0a92 0x206c11b837d0ff2 0x41e04181f90266) (w 0xdca0fcc0df05d1 0x1fe415c82e986d6 0x4cc40d823706fa 0x1fe215cc107076a))))) (q (q (q (q (w 0x41c1da837d05d2 0xba611b81331036 0xe417d827d0495 0x17940258467088e) (w 0x1384061882904e2 0x75201cc7b70992 0x14fc52884910bfe 0xf7c01c85870a5a)) (q (w 0x20c1bf880b058a 0x186c2a48af10c4e 0xba432888e30cf2 0x1044206840f0572) (w 0xe243db8107076a 0x206c11b837d0ff2 0xe2c30b40398266 0xe43c081331036))) (q (q (w 0xe601c878101fe 0x102c1df83c11cf1 0x15fa083c0030596 0x4ce1f6842307c6) (w 0xeb42bf423786d6 0x18443a4427d8846 0x2a15cc1910206 0x64430882e980f6)) (q (w 0x4fc0ab80af05f7 0x9a182c0030f02 0x1d415c416b82d6 0xae4162827c8573) (w 0x9f640d811902ae 0x62a013c8b7004d 0x14740578585139e 0x3704422434d82ae)))) (q (q (q (w 0xed41a68781069f 0x1f9440d811904fa 0x2bc014434d8072 0x642014c1570a3a) (w 0x1fe41f28075161e 0xe43f28331069a 0x46413e880b02ae 0x146c13b434d9036)) (q (w 0x6440d98587031a 0xc741a380df0316 0x55c1a684230afe 0x46413e880b0662) (w 0x63601c87e51036 0x202a0d9c0970995 0x55c05781b314f2 0x6340018781027e))) (q (q (w 0x62213bc0390fca 0x2ac03a80c9148e 0x2c8c0dc813f073a 0x15242c582770ff2) (w 0x14740d9880b0b0a 0x1e0409f8157015e 0xe43f2818d0006 0x1edc0a689b68313)) (q (w 0x2ac05b8881015a 0x12441f581ad07ae 0xc3c083e3108a 0x1fe459180390fca) (w 0x6cc405818904ee 0x16142c58549094a 0x55c28e80af087a 0x6340018781027e))))))) (q (q (q (q (q (q (w 0xb120a6c0390fca 0x273c2c141898572 0xa40ac818b08da 0x55c28e80af087a) (w 0xe41a787e4831b 0x9c1f241b38f02 0xcc40c681b30ff2 0xed420881891016)) (q (w 0x194408c80390fca 0x55c0a6881b07b6 0x6ce0818748804f 0x4642cb81b98996) (w 0x9e01381571036 0x6341c280a70ff1 0xf6c08c80390fca 0x9c405814d1036))) (q (q (w 0x9de32883a0831b 0x9f60ad8b0f0315 0xe43f2833104ee 0xe9457d834484ef) (w 0x25bc07180eb0c06 0x1f941988651068e 0xe0c20e42b98072 0x9f415c431d8642)) (q (w 0x6343c08277079e 0x55c013880b0662 0x1f9440d811907b6 0xc14013c14d0072) (w 0x5620c6c0390fca 0x2ac064815106da 0x160c25a8381073a 0xc3c0813f06b6)))) (q (q (q (w 0x1c52064c0390fca 0xb020a8c3871b36 0xe9432782ab0b72 0x244c03e86450a4e) (w 0x180c459828f16da 0x102c1dd83b9133a 0x1edc1898b610cce 0x53406484b502a2)) (q (w 0x202c32b8331027e 0x2bc0ab851d031a 0x1f9401380030f02 0x9c20080950072) (w 0xec42bf4027829a 0x3262138421012b 0x15fc2488167031d 0x206c21181b907f2))) (q (q (w 0x54614d80aa829b 0x6120acc1f503ca 0xdac3584185841a 0x28fa0c6c81b00fe) (w 0xd1463b8017043a 0x1fe430586030086 0x24c3db80b90cce 0xe43f286570662)) (q (w 0xe9410688748173 0x14d40c5815b1886 0x3ac3348c770a5a 0x2e43c0834501c6) (w 0x63440583310cae 0x9c01c87e501be 0x6cc0c6418f9036 0x63640d836b0b2e))))) (q (q (q (q (w 0x63c0c688811015 0x2e5a0c6c0390fca 0x21d438f820d0dae 0x31dc4b18c4301d6) (w 0x195c440887907fe 0x2ac14d880b0662 0x7c40fa81e50f02 0x9c01c87e5031a)) (q (w 0xac421a418d9036 0x206c211814d0afe 0xad449e82d8829b 0x14b41fc849100ea) (w 0x5340c482c5081a 0x5360c6881b0bf6 0x206c01380b9068d 0x2e601c87e50662))) (q (q (w 0x62c0ad81850749 0x38c07587e312de 0x286c1a3852d01be 0xcc405c8781068a) (w 0xe43f2814d1016 0x1d2205cc18d0ca2 0x5f4466817f0ad2 0xb14157841f075e)) (q (w 0x2ac2bf81f10072 0x206c05c81f503ca 0x8746218874829b 0x1fe41a883830f6e) (w 0x38c07584f50a6a 0xd141a38a1b18ee 0x1e040a6880b0662 0xe43f280b903e2)))) (q (q (q (w 0x2e60c6881b004e 0x2e40c683f7004d 0x5361a184d88173 0x5fe0f781e302a1) (w 0x1d240b381830405 0x59e24882b5075e 0xe440b383b50595 0x2bc03f84010ff2)) (q (w 0x6e43f280030f02 0x53405c8039012e 0x1e04057807f0922 0x2e401c87e50006) (w 0x2ac02f87b68307 0xecc1e28b61091a 0x1f940018781076a 0x40d641858072))) (q (q (w 0x59c1f587b70c36 0x1fe42008c83030a 0x2bc03f8491029a 0x6e43f280030f02) (w 0x2e401c8027012e 0xc3c0817f0306 0x59e05c80390fca 0x6540c08b3909d5)) (q (w 0x19a463b82070a6a 0x2e401386570662 0x59c40580390fca 0x60e18984e682cf) (w 0x390c29a81811311 0xa1430f866918ee 0x1fe40c187b7004a 0x1f940018781056e)))))) (q (q (q (q (q (w 0x9c0b386510072 0xbfc3db40278172 0x2e601380390fca 0xe7a0b3c9df004d) (w 0x235428e84250e9e 0x37c0748781071e 0x2e401380390fca 0xc8443b881b07b6)) (q (w 0x1f940b3881b0172 0xdd20c1c7f90072 0x263c1da85c703ba 0x941c380270afa) (w 0x1f9441480030f02 0x60c0c2c0b90072 0xc8431e82148313 0xe43f283db0706))) (q (q (w 0x206c0038781004e 0x60c05c8189031b 0x8c411f87488313 0x1d2407e80b6831f) (w 0x14840c783710112 0xc3c0838700ca 0x2e401c87e500cb 0x7b20c4c1890306)) (q (w 0x63e1b3838313d6 0x1d840cac3e308fd 0xe0c1ed818f093e 0x60c0c4818c8367) (w 0x201440d41838172 0xe405c81830126 0x3c943c041838ff2 0x9c01c87e50306)))) (q (q (q (w 0x6160c281838ff2 0x1a4418e81bb1a0d 0x202c1a583dd0506 0x32dc1a383310666) (w 0x1c3c080e904e2 0x20a405c81851036 0x60c01c87e5004e 0x1f94032881a830b)) (q (w 0x6140c180b90072 0x1c10a878080cb 0x1f940c180b900ca 0x7b20c2c0270072) (w 0xe0c1ee831d1a92 0x2e403281850313 0x59c3fc40658306 0x18fc20541679036))) (q (q (w 0x946da85090aee 0xc0e9878102ce 0x14e401c87e51036 0x9605c802700ca) (w 0x19466e80930f01 0xe43f280270172 0x9e70a8025804a 0x10f421483f10049)) (q (w 0x12640c840398a3a 0x23a2032c4db0536 0x2e60818093812e 0x2ac03a81f70322) (w 0x1f5c0b3c29b09b6 0x60e0ab860710e6 0x61601280831c2a 0x8940018cb90469))))) (q (q (q (q (w 0x6e622882ba831b 0x77600187f70fb5 0x1db400180830f49 0x6160c287ab0072) (w 0x920f1c2ff0fb1 0x80e29681ef93d2 0x80c01284310431 0x165a101c18503c6)) (q (w 0xe5c46d820d8686 0x21cc3ff84a109ca 0x614101860703c6 0x16742044203804a) (w 0xfc45b089b70afa 0x8566738cd71d26 0x8d60df83c1080d 0x92095c12b0fa9))) (q (q (w 0x80e1018185042a 0x85629d860d0cd9 0x31a11fcb39106d 0x27b43ba427787c6) (w 0xac64df877484fb 0xcf2145c4a10515 0x8643d242b799ae 0x10b432a852d03ce)) (q (w 0xfc44c3866d0852 0x80c0c286070fce 0x27b43d44185804a 0x9400187a502ca) (w 0x80c3d581850eda 0x2f6423583ea830b 0xed4141829d0076 0x80e04b831e83cf)))) (q (q (q (w 0x191c0c984d510f9 0x80c0f383090282 0x1ffc4ee8a6d04a6 0x40c0c841e78a32) (w 0x2ac03a81f711b6 0x25c0ab84ad09b6 0x21f426a870c8433 0x50215cc13917b2)) (q (w 0x11c14e887d0326 0x94c10182b90076 0x205c4ee8a6d022e 0x1fb4132832f0a32) (w 0x239201dc7ff0432 0xfc433689630442 0xcbc1f0803b1dd2 0x1ffc10c87ed0726))) (q (q (w 0x1ddc3ec860710e6 0xee01281850072 0xea023c26f0285 0xee01287d90976) (w 0xa0c0a1c8cf1139 0x43c0ba4219830a 0x1fb400285970676 0x1ffc25081fd11b6)) (q (w 0x16303834110e6 0x8cc01282190eee 0x1f6201dc1850076 0xe3407b410f8976) (w 0x136c0a840f78466 0x5d630d801e82a3 0x17620fbc1f70321 0x277c01c42198166)))))))) (q (q (q (q (q (q (w 0x32b40c240398076 0x192c296889e8573 0xfc44c389e90852 0x134c28e80250583) (w 0xec0c282b90072 0xc5c18787188073 0xb2c24e86550ca6 0x261c4f489df020e)) (q (w 0xec012860707e2 0x1dc44ef8082820f 0x41e01d8039020e 0x9440a8807503ed) (w 0x9f20fbc1570eea 0x150c25d81f70736 0x61401c81070ee6 0x7f410c4039804a))) (q (q (w 0x940c28183020f 0xec01c80030252 0x1904127862c8307 0x1d0422e84590456) (w 0x6c3f38bd90dc2 0x264c40c89910912 0x339c303857d07e2 0x102c4dd82e519ae)) (q (w 0x72c001812902de 0x123c65a41f78506 0x101c38b83b50d6a 0x194c1878317042a) (w 0x261c20586550cae 0x14643f341fd8396 0x61401d81f703fa 0xe60c18039004a)))) (q (q (q (w 0x8da01dc38506a1 0x11b417a418387b6 0xa421e858b0316 0x4641ed851d015e) (w 0x109a014c1570072 0xa41ca82bf012a 0xe408c808307b6 0x2560ca857e8053)) (q (w 0xdac14d81ed0265 0x7b4211413387b6 0x65632f8836830b 0x137a0fbc095093d) (w 0x7f608b84330a1e 0x15fc32183e30829 0xd6401442198612 0xfe01f87d68457))) (q (q (w 0x191c2bf84c904ed 0x7fc28e8b5b0846 0xfc1b58377072a 0xd641ed860710e6) (w 0x8ac01c8025046f 0x9dc25d87a484ef 0x322115c22b004a 0x3261ed81ff0716)) (q (w 0x94115813304fa 0x6b41f5422b8072 0x15e443987d684ef 0x181c0648e150faa) (w 0x2bda064c039004a 0x15fc1f183e90c0e 0x108a13ec3db0612 0x9f425d82b98232))))) (q (q (q (q (w 0x1dcc1b3802d0ee2 0xe41ed80250192 0x7fc0fb40c98456 0x1e9c3b681f7870a) (w 0x21fc2bf427d87b6 0xe4064827c85b3 0x2fa44c340c98456 0x201c2888a748457)) (q (w 0x10ec6ba427d8a92 0x161425380c30066 0x27a2061c201018e 0x201c400804b03fa) (w 0x21cc13e80c30a36 0x9430383db0052 0xec42bf839f06d6 0xdac109822b0072))) (q (q (w 0x3240138039004a 0x96409780848187 0x108c288809d0376 0x15241f1857f100e) (w 0x612042c13307b6 0x190c6dc830904e6 0x21cc04283e90c36 0x181c1ed8237043e)) (q (w 0x214099822a810b 0x32401c80c30052 0xf6c10c4029804a 0xfc2568184810b) (w 0xb404282b910e6 0xf6c303802906ce 0x7b2014c0250072 0xb61ed84230536)))) (q (q (q (w 0xed41b583670909 0x21cc3d4403f8072 0xfc3038085005a 0x3240148039004a) (w 0x5c4296818a8053 0xe8433580df02b6 0x357a016c6571102 0xfe100851d071e)) (q (w 0x2161ed82570755 0x3152061c3db07d9 0x201a063c21313da 0x195c5f480c993ba) (w 0x3c24016412f8c96 0x5aa0b8c7710eea 0x5c409786650a5a 0x8041da80250c0e))) (q (q (w 0x9ac1c48761040a 0xec41b3836b07b6 0x4be01c839f0052 0x941358389018d) (w 0xe7c1b5802907b6 0x1f5a097c12f0072 0xf8c061416b98aa 0xf6c15c80c38ec2)) (q (w 0x24841c78084830b 0xc8431e408587b6 0x31a042c3db010a 0x940c2808503d2) (w 0x4bc014803907b6 0x152453a87e0810b 0x63c061849e818f 0xe409780850706)))))) (q (q (q (q (q (w 0x218c41b40298052 0x1f640b287fe8073 0xa401284bb13fe 0x44c540408583e6) (w 0x5440568a9500a6 0x14e057809709b6 0x221411a83bf0fb9 0x85460b8cd712b6)) (q (w 0x14e40958b4b1e96 0x30c0bf80528187 0x1f5476587ea80a7 0x289c4df87d68257) (w 0x6343b8412b8256 0xe44061812b00a6 0x1c7c29c82c280a7 0x31dc19a895b0032))) (q (q (w 0x1834442834b1962 0x30e11289910c0a 0x5fc0a6807f1611 0x54037412f815e) (w 0x20dc0cf8acb02f2 0x102c60b8d890616 0x74c5a58cd71e96 0xbf441b40158a72)) (q (w 0x339c6c48c771672 0x5409787d7182e 0x1be01480250186 0x14c03780c30ee1) (w 0x14e0428029004a 0x9402980150105 0x2c9a00ac0850052 0xd0c26c817f00fe)))) (q (q (q (w 0xf040d34053815e 0xb2c32a86530a6a 0x542037c98713d2 0x38ec0a840c3815a) (w 0x4be057851f02fe 0x5e63d2806f0f4d 0x5e412380530f51 0x1db43d284bb0f4a)) (q (w 0x2140148015004a 0x3fc121835680a7 0x5600a876d00a6 0x14d42c789fb030d) (w 0x31f44cd85a50b42 0x125462b40538a2e 0x5e663e85771e96 0x4ac0a880ad0225))) (q (q (w 0x2c52089c0030faa 0x4ae09481b50686 0x339c6c48b3b047d 0x4ac3eb8b9518ee) (w 0xc09483990226 0x21401480250106 0x14e40f74085802a 0x2ca042c0850052)) (q (w 0x1e9401e83530dde 0x4a404287ab0006 0x19200ac029002a 0x6b40ea406582fe) (w 0x2a1c2968064810b 0x54421c80548167 0x15604b80af0016 0x253c0cc819706c9))))) (q (w 0x1fb2089c32f04ca 0x2d430d81130896 0x287426880b30c82 0x1ffc05780551022) (w 0x1f64303877710e6 0x19205acc83021e 0x10f815e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,60480052191273),(1,4362510361),(2,7084364968752532946969),(3,106115154387097),(4,128106527785063),(5,1327236),(6,6752319071829623316532),(9,2804229396312858165257),(10,125357211844734),(14,125907571744921),(15,130856783429758),(16,436899746289000473),(17,32643653667929176997437444),(18,1867876),(19,15301255209),(20,15301853280),(22,5903444526435632848946),(23,7379521881134630494280),(24,15905234964),(25,1482917),(26,130857454583910),(27,127556637737062),(28,262474421784322899178531569680),(29,1153027619761102876),(30,6826110551174266232872),(31,7121262960503069745248),(32,144296340892041807317337796133443174907929),(33,56628808704041),(35,828762948495548542),(36,21103644603738733601760446495787958313),(39,279253417023774751),(41,32644723808786625736212505),(42,7416433383680559267868),(43,61964864639088881522802821),(44,71637304308217745167220809),(45,1062975418423222440),(46,247727119315263513),(48,436897547735506969),(50,8117409649685093662748),(51,810717758425063476),(52,900803498022609028),(53,900812294115631236),(54,125907571646566),(55,454916893040894005),(56,6789226047682825085001),(57,8154384215270994616453),(58,9731940380),(59,130855172620390),(60,262472305979662131689647816732),(61,9463439388),(62,477434343099686940),(63,112710680477724),(64,100615582302248),(65,1482780),(66,1062978717226090598),(67,8052418697222933876235267395960836),(68,6789226074075533967496),(71,130854635421791),(73,842272095223578652),(74,9445602261084566175840),(75,12550692892),(76,819750800901554279),(77,125906363736227),(78,423386197419933721),(79,3984933617465307594769),(80,131407344418919),(81,100067035111527),(82,4058770120163316793374),(83,69822948237365),(84,436899747295633425),(85,11678236816),(87,10268876828),(89,463035821566136235080494088220),(90,475423382983035689872849895448),(91,65288746551240207293907040),(92,842272096364429340),(93,69825297080375),(94,128108474212454),(96,95668316930076),(97,102812793143313),(99,8228058553189589745689),(100,6862468050486378774553),(101,38085074460002242498494494),(102,105563317854232),(103,54429986807834),(105,1081379),(107,128106594902118),(108,3246771087006041800723),(109,15369412757),(112,15952520959938270535537492487036862472),(119,972885281920000093),(120,140212619999407817692146916392277771485188),(122,990879889220476956),(123,99517144965148),(124,15369281668),(125,1058455874735947878),(128,105557411668009),(129,10000310300),(130,463924093772177476),(131,864790645600092188),(132,810731505810702365),(135,990894732627394588),(140,106113677393948),(141,69825498636343),(142,7379454304047120261160),(145,7084373975955278045248),(146,2576002208181169067004581118083076),(147,1765464384605634593),(150,3800421122591875735577),(151,7416433391926896476188),(152,41784998961181),(153,106115422470240),(158,262473817026188621642031415312),(159,88520954478620),(160,11879653534),(161,815241702775717928),(162,171520757934206134474949359858105301803031),(163,1876101),(164,572010485164728393),(165,128108473950310),(166,129205167120510),(168,102814001905692),(170,905329640255856742),(171,14831845404),(172,869297543225262108),(174,2555846084481821022857084961103897),(175,2474716437905710527022806467887133),(177,100616656707686),(178,1532085),(179,66497819971805380583260188),(180,77378632022261638986416156),(181,837768493515882525),(182,121509725872157),(183,98966247776308),(184,460568707380502453935873179672),(186,122058542399599),(187,4685936918816065462313),(188,267425577441670138613586984964),(189,247727119315181573),(190,88521089064988),(191,842261651273007132),(192,6510092305),(193,869297543158153312),(196,869297544702009440),(197,990879889287708700),(200,990879888884989980),(202,250091091570758983758798635024),(205,235227951974621209556565590040),(206,463901001746030614),(213,129755191214241),(214,131407411134566),(216,69825901027369),(217,869295344738877536),(219,88859848212345678522023970),(220,71335294227797757104472166),(225,127558718136429),(228,38386973837471679024373791),(232,164384102629452),(237,15369576611),(238,7379508313153626996761),(239,125907235201077),(240,29016581061176261829951504),(241,864790088796938269),(242,106113677910044),(243,1569419122112779781834337118680023348152026447057776771097),(244,1153027620231094441),(245,3911160153072286081028),(248,106113677860892),(249,105564391079964),(250,106113677795356),(251,9445602261082955563104),(252,24759447589600108947195998613893488662),(253,106115691372561),(254,28110735368301965088071688),(255,106113677860960),(257,7084391990354592137244),(259,30226724451482443949867036),(262,102816619454590),(263,3911146634576084295721),(264,60480052052003),(267,57430876338229554359500903),(271,59380406231075),(279,1153052357094785121),(280,11342749859),(281,12148088997),(284,15369281699),(285,92919000907830),(286,79791760641907464358526992),(288,1031434828539830425),(290,7084238822330750910504),(291,55531847245877),(292,140752387555391),(293,96768433094796),(294,15369281669),(295,56629546754083),(296,684629060869128216),(304,56629211357231),(306,59377319321647),(307,26576117836),(308,1058442131042238627),(310,92919941062758),(312,13422501913),(314,65289115526649130328825958),(315,1153050709974827110),(316,100616522457190),(317,842273747377504358),(319,579414275919358414382716518536),(320,8707921676807452254310),(322,69826371133527),(325,12752216245),(326,100062068416566),(328,7084373982553421578304),(329,255041944922769754453662908420),(330,3800421136337113128968),(331,534841180249096177520994607154),(332,69823149596725),(333,12550791294),(335,564556274995850791849297059943),(336,70125113921492577663721509),(337,8117468220120018092129),(338,824251651749429349),(342,11745452195),(343,12550791339),(344,837753097937149976),(345,130857723322531),(346,15772115115),(347,3911052046337445175317),(348,9445602264932789518364),(349,71335294218790557849731174),(350,60755016450748669288915046),(351,77378373754332715907547288),(352,14496342069),(354,106115691405456),(355,15772459141),(356,125907571605606),(358,15369535651),(359,52230493741087),(360,15369576550),(361,61026586763311),(362,129754184630436),(363,3505277708366290034696),(364,869299193969516697),(365,67103500528896231798415456),(366,129754184581260),(368,6014115999072938770436),(369,869294245294710924),(371,7248412719),(372,10872791068),(375,1153050162366496871),(377,328785314934104084),(379,14646840908510499323908),(380,15571132579),(381,990894733097336860),(383,3557105693),(384,125907034874009),(385,8560181062994285076582),(387,810737003368185884),(392,4021867642411983519772),(396,2361403943108015800336),(397,1062975419094360227),(398,869299193969451168),(400,12953460905),(401,11879653521),(402,12953460881),(403,110621361560689433949634606),(404,10773348929249242054690),(405,436900846270685213),(406,810704562675048500),(412,129757741391974),(417,105015911309438),(424,1153027619828457500),(426,122602459422793),(430,55531847360560),(431,463909248217538583),(435,106115691372670),(437,106115691405438),(439,55617081717385395046588455),(444,15369257069),(463,106115691053182),(468,727939573032759270589312852002),(473,105015911112830),(475,15906676941),(489,572024228724326431),(490,98962019614745),(493,141300197212256),(496,454892702778204165),(498,106115691372688),(499,17614339990117279485678096982382854174),(500,1153052361390276734),(501,140753461821566),(502,140752388079742),(504,827460),(505,140745944981599),(506,131407344418943),(507,17248018529),(508,14832738332),(509,1070555559557565711175929475733299837630808068),(510,855784545454309478),(511,8188076109),(513,15906726117),(521,6899911046515397738599),(525,999901933895401575),(535,122608298713185),(537,3210062261836507676680),(542,972885281919991836),(544,127558718431365),(546,842269348928454796),(549,1153052359041409150),(550,7084013648397300432960),(551,3800421132488486887432),(552,1638599),(553,128106528039079),(554,549471593689333786),(557,12550438940),(559,69825498669144),(561,396356904080908305),(567,32643948896904098116517904),(568,10872856604),(569,720660062414807068),(570,53331213451272),(571,53331213066245),(572,9445602257235738828828),(573,7379517376978602893321),(574,311992023245057651231206998046),(576,7121303492899716014206),(577,15369314469),(579,105564391079989),(580,222658218901580),(581,6678392431163872714777),(583,104466155479209),(584,1917132),(587,470472526531647616034493693977),(589,6778748964),(591,58337460022480482365063264),(592,1482885),(597,102815679930470),(598,12550856879),(599,436889300593090585),(600,105565196566553),(603,396364600662482969),(604,3800421132487614685207),(605,6778429469),(606,360328107062009881),(607,97926681133960457836109894),(608,3800425643785031442457),(609,125906162303028),(610,4685936918816535224361),(611,436900846807654432),(617,6641589058989466239028),(620,15772139707),(621,102815008538652),(622,869290396399943708),(625,114912656949345),(629,405365750992453648),(630,792727002301636706),(632,572024229798092855),(636,16624242823870674752438293),(653,14564270176),(654,14563876960),(657,119310434631777),(660,95668317397088),(661,436899197002973211),(677,125907236102246),(678,129207985799349),(679,864791196161343640),(684,32040076422541273759055902),(686,12913288357382577635358),(697,15571132580),(701,102816619503779),(702,630813),(703,12953460894),(705,8191345279406278180960),(708,869299193029853337),(712,1876133),(713,15369609379),(715,12752216227),(729,1941733),(731,127558718431396),(734,1053968221651796121),(737,129208187396260),(740,534850550051491080441796223129),(742,8560118005452542083230),(747,7010605022307299950695),(749,8560081976655321563238),(751,125907571744870),(752,125907571646627),(757,490951190168395849),(758,129203757678755),(762,1071984266005733478),(772,69823350824992),(775,15369273493),(784,59380808933417),(787,69822679736361),(793,15839568005),(813,544758906991466359780726218900),(814,130307497295924),(816,1053963821725253696),(824,1482900),(825,1031434278112927846),(827,990910678767673506),(829,99516675170328),(840,3689528979070252105732),(841,213862125879372),(842,216056316706820),(844,218255339962372),(846,6778748996),(852,3252489),(853,15705284704),(856,13691764923),(858,215507366297616),(860,220455168622608),(861,4021827107815978049568),(865,3252501),(867,3350805),(869,3252503),(871,3350807),(873,819744746271850524),(875,3350811),(880,3252517),(882,3350821),(884,3252519),(886,869297544701878374),(887,53330676260889),(890,3350827),(897,56631426015279),(903,262472608100382505166482645008),(907,216061149134924),(909,3911142140323983622172),(911,224307486343244),(919,38083487868852574695440400),(921,13355991172),(923,7674714822310257369228),(927,109962035494984),(930,92369849450536),(936,119687567288489461315674144),(941,16624427273292065200537604),(945,131398888071241),(947,106114550341785),(948,15369412756),(973,56631157776457),(995,436889297707253777),(1011,6778585117),(1026,8523358263),(1047,217710416576588),(1051,3911115109377417396240),(1056,572004985391734809),(1070,55617339782617703163551817),(1081,884795),(1082,3911115109376611991556),(1083,3691421716),(1084,3959857188),(1086,38083524784860919274651664),(1088,3959857172),(1089,53330676531225),(1091,35738087579677),(1095,1810540),(1098,3578961118913739759632),(1099,617041529609068566),(1101,8560118009301033877541),(1105,13423018073),(1109,125907571646617),(1117,32040113293503725050454064),(1119,129757741654118),(1122,16019964363487499526471684),(1123,16624242828372074685399044),(1125,217711490449505),(1132,405365752267677726),(1133,105563988983872),(1135,127558718398628),(1137,8523726910),(1140,98966919217204),(1147,1031434826929086567),(1158,30240126828564),(1161,753723),(1162,125907571646597),(1169,10182760370069404033028),(1172,869297544769233046),(1177,6051266209990364848183),(1178,1031445275444060308),(1192,19345137664825822487494672),(1193,127558718398591),(1194,572016533216960585),(1195,3726688208735562776580),(1196,571992890361061405),(1197,753715),(1200,69822948237334),(1201,3556974611),(1202,7416419872882147139732),(1203,84023517550922875531362322),(1207,1040492),(1208,10872717398),(1214,11073396786),(1216,127558718136453),(1221,342309309969293362),(1222,106115422937242),(1224,7248584740),(1225,35737215156253),(1227,463904850171019305),(1229,59380406648868),(1231,328785314464317460),(1236,869299194036486193),(1238,3911115109377618812958),(1243,4362412064),(1245,35738288889881),(1246,3911146628528636125200),(1247,4362559543),(1251,53330676416541),(1252,499958939111923758),(1255,14966800539),(1257,436899746289025049),(1260,463924643527991334),(1261,15705350341),(1262,391847256133091353),(1263,4362526749),(1264,217710416633932),(1265,3691421732),(1267,1769956439830863876),(1268,827484),(1270,827451),(1272,3557105699),(1278,8188076061),(1279,6510043165),(1280,3911115109379162546180),(1281,53330676359197),(1288,6174449684),(1293,1040476),(1294,59380138057776),(1295,62870636635070971071570060),(1303,463904850171043881),(1310,302089409883438775231125536802),(1311,2474716445765130446693380598808580),(1313,16039903312),(1319,8412471985915394564120),(1323,14966546529),(1325,130853024612423),(1331,218256615178269),(1334,391843407506751513),(1336,218256615219220),(1342,495452590436966473),(1344,100066430844982),(1345,89070643478552),(1347,53332488560672),(1351,34088551882790),(1357,125355600748584),(1360,62870636635070970534658181),(1365,109961364119641),(1368,900819991233503286),(1369,4630945797),(1376,9999671349),(1379,824258248953856152),(1381,436884899929210900),(1382,32439284391977),(1383,3763523139640452431888),(1385,217903743633500854668237119492),(1386,436889300727308313),(1395,3579064689608527872017),(1400,69827176489022),(1406,69825901060151),(1407,128656552149046),(1412,128656552132660),(1415,9999654962),(1416,128656552230976),(1421,69822948040727),(1422,7181475876),(1423,69827176489054),(1427,128656552034344),(1429,8523309103),(1430,69825498406943),(1434,292768063391211537),(1435,4685869343927108313108),(1443,328785315336847385),(1449,396351403905458196),(1453,1153027620230922289),(1455,3246811620502199762961),(1456,4362584105),(1460,32439284260889),(1461,88859811120687052333850632),(1472,4501271293853754974231),(1475,15369412773),(1480,3246955758233149841433),(1481,3579064697305511960584),(1484,69826370822199),(1493,59380809375812),(1494,110621361551682785256013870),(1500,35736879603737),(1510,1058448727910678691),(1513,32439150026777),(1514,3246811622151735681029),(1516,396351403905458184),(1523,53330676473887),(1524,102266796204086),(1528,3579064689608527888401),(1530,837726160439271482),(1532,463919145969852438),(1536,69822948237350),(1539,60479649685552),(1541,53330676359193),(1551,436897547266039837),(1552,436900846807621664),(1557,7248568412),(1559,1040485),(1561,3800425643785501351944),(1563,56630217932847),(1564,3800425643785031327761),(1566,436900846807261209),(1567,4685972943763988004880),(1569,107),(1572,69825901322327),(1575,30239120105491),(1579,59380406648900),(1581,59380406329380),(1586,32040113316027771239383056),(1588,6778552356),(1593,794701),(1594,59380137795601),(1595,794715),(1596,118760410349661),(1598,7248552027),(1601,17248551009),(1604,217894071489105704831718440980),(1612,900816142943199364),(1616,463922444571959369),(1617,436900846807162889),(1619,7247896585),(1622,12148088985),(1629,56631425900591),(1630,680118866185289753),(1637,4362313745),(1638,6174449700),(1639,53329871011869),(1640,2804229396312455528452),(1643,745501),(1645,50581091885081),(1646,53329870954521),(1647,6778789917),(1649,436900847076180041),(1651,876645),(1654,7379517383582249967668),(1656,125906430894243),(1663,8523620381),(1667,3246955748884884955141),(1669,10403119255),(1671,6913040420),(1676,8523669566),(1680,7121298999197774045336),(1689,8523726942),(1697,1810491),(1698,7379508347242648707124),(1702,3246811620502199779345),(1724,56630217924649),(1730,6778478645),(1752,38387305919409498479796265),(1754,7248551965),(1755,100617462030500),(1759,314468810017979609205023555600),(1764,810740296265924657),(1765,67076786446355),(1769,57430765657765662059315344),(1773,1941631),(1780,463904850170945558),(1785,495449290224181289),(1788,7181492294),(1797,1810559),(1800,12349513768),(1801,10604470301),(1802,6778429481),(1804,12953493657),(1818,4362526767),(1825,8523358270),(1839,1769948742108233732),(1864,1031445275443667077),(1869,16322195845417702990692356),(1873,418884799030812742),(1886,864760954356506688),(1888,815241702708314136),(1907,26598175997108993214586902),(1908,827428),(1915,4362280977),(1924,102266795630643),(1937,129758077427876),(1938,30240126771225),(1955,8523358267),(1957,7181475932),(1968,40134926188561),(1969,56629546836009),(1970,6789226069122295193670),(1972,102266795630628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471599 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50a089c2470ffd 0xa0c3bb80b50466 0x75c0e2813c816b 0x145c2bb8c571e96) (w 0x4ae268860718fa 0xe4c19781e7102d 0x190430d844b0fda 0x181c00a84d105ce)) (q (w 0x33741cd80250252 0x191a09ec0290fb2 0x75c0e2814388de 0x6c5008179099e) (w 0x145c62b899b1e96 0x29200dc60718fa 0xfac2e6861b0326 0x29b41da82530406))) (q (q (w 0x35c40b828313ba 0x339c50041858fda 0xf840c2858d0b3e 0x1fb41c9832f04ca) (w 0x181c63e8cdd0252 0x1f6400d85351022 0xc8c15e41858506 0x186c0a880a1054a)) (q (w 0x53422584ad0406 0x44c09e8811030a 0x5405a87d919ba 0x140148c83004a) (w 0x940148015016a 0x2d663988d8800b 0x225438b8127080d 0x181c63e8c7319ce)))) (q (q (q (w 0x181c3238317061e 0xecc117411389a2 0x44c619823a824f 0xc3c320804d1392) (w 0x1aa450e84d10302 0x194c13385051402 0xb0429a852f0452 0x27a41f88ee90cce)) (q (w 0x2d2089c6070506 0xd743eb80b3038e 0x3dc05789ed18fa 0x2ce3038513183e) (w 0x1f6c4df80550fad 0x2cc66f80f709a6 0x1d8c22540558226 0x14d43b987751402))) (q (q (w 0x21cc11486550ca6 0xfc433389e900de 0x3b02037c6071322 0x3b02059c513183e) (w 0x1dc411980b30fce 0x9402a8c8300de 0x1560028029002a 0x134461083f30c81)) (q (w 0x35c031889a80df 0x181c03787db00a6 0x86c14f40638a2e 0xe4c0318d0f0132) (w 0x4a400a8029004a 0x58c06b82a080c7 0x1bc05087db00a6 0x504031844b029a))))) (q (q (q (q (w 0x25c26d81510536 0x320c08388730fae 0x5430386ef0a2e 0x1540ec80030252) (w 0x160028029004a 0x561a1842f0835 0x1563b980030fa9 0x2592031c12707d5)) (q (w 0x3c943f7406f815e 0x397c35a40998ef2 0x7d41cf40b390fa 0x108205ac41f084e) (w 0x137206bc39f03ca 0x15b402940f783ca 0x45c3f041079336 0x49e19084788227))) (q (q (w 0x7940fa80470155 0x11e1b38383063a 0x9fa09ec29312cd 0x2fc06282e30bf2) (w 0x109c1b5839f0356 0x8cc190838903d2 0x3161928150817f 0x13b20b1c36b0846)) (q (w 0x2c9c15a874500f6 0x1064032852d1856 0x21cc3d4809702c6 0x7c4057807f1536) (w 0x58e0028025071e 0x61606f888104a1 0xdac0ac807f0d61 0x1dc40c282470eea)))) (q (q (q (w 0xa4002802502c6 0x138c03a873682c7 0x2bc037839f00fe 0x7c43d2806f8b12) (w 0x1be0f8806e830f 0x10743d683091439 0x1bc3d4836b025e 0x181c0c38d8503e2)) (q (w 0xdac0ac841c80df 0x4bc6c28774825f 0x1bc3b8876d0642 0x14014802502c6) (w 0x1be014802519be 0x2e0406e4027804e 0xc9c07982ab135a 0x1c7c39e86c30dea))) (q (q (w 0x2eac4ab8717105e 0x7a06ec21f0b3e 0x1f6c52b84d11486 0x37421480ef0a3e) (w 0x1f5c32b8337159a 0xe7c0c5815b0126 0x11cc03a807b015e 0x89c4f4852d0a6a)) (q (w 0x1f543038c7d1dd2 0x141c281f1004e 0x7e012806f0052 0x23a2013c2251999) (w 0x124c0b640dd81fa 0x115c28f8a0109ee 0x7044d640ef8852 0x1f6c50e8a870856)))))) (q (q (q (q (q (w 0x89c06ec0dd01de 0x181c24d869d18fa 0x5ac1b58597004e 0x7c29c89ff1e96) (w 0x1bc0128029000a 0x1cc1288190803f 0xc9403a81f50016 0x1dd404b81510d62)) (q (w 0xe5425d836710f2 0x1400f8771149e 0x7e03780250506 0x1d450e839f1351) (w 0x37c00c81911402 0x14b429a864d0692 0x31a458e8c7d0b42 0x8940f886070936))) (q (q (w 0x9e062812e8033 0x89443c80190eea 0x1aa00cc225199e 0x6bc0a9814f0a3e) (w 0xe7c0c5841d0afe 0x11cc03a807b015e 0x1072035c1f10a5a 0x1ac4f4407385b2)) (q (w 0x37434e40c58506 0x89c3038c7d1e96 0xdac2cb85390936 0x1dc406289ff0fae) (w 0x94037801f0032 0x1fa00cc0050052 0x35c2bf401f8206 0x2ca037c0b5064a)))) (q (q (q (w 0x51409c40b58eb6 0x2d40eb84d7194e 0x4c1f840b5814a 0x7145c984c71842) (w 0x88405a808b059e 0x3c2413283e118b6 0x145c3038d850fd6 0x1420081510027)) (q (w 0x316a045c0250052 0x2a8400540c58c0e 0x92c15a86130952 0x25c045807505ba) (w 0x10041ca83210026 0x14062821b0252 0x22e01280290032 0x534593801f0e89))) (q (q (w 0x22c1c187a9012e 0x7e01280051b0a 0x1114157817d075d 0x86c09483950026) (w 0x5643d4408b818a 0x103c055808b0706 0x100400f81e503ea 0x9400280191b0a)) (q (w 0x7e0128e150052 0x64c169832f0169 0xc842bf86430f4e 0x88409784010612) (w 0x100400980c50452 0x4e28b86071b0a 0x2ac6e98cbd0111 0x6ec0f281f50436))))) (q (q (q (q (w 0x145c3d4831d018a 0x4c1b38d211b0a 0xa400f8e150252 0x337400c8025000a) (w 0x20da009c0190052 0x41c58e81d705ce 0x7e3038c7d00a6 0x22e0eb856d0285)) (q (w 0x4e41e480170045 0x7c0898365026a 0x199404583ff066e 0x5bc3ea8b690cae) (w 0xc62011c6070252 0xb9c32081450f8e 0x22c0118a1d09a2 0x195c19b8b690cca))) (q (q (w 0x1f54094816f0c0e 0x22e0e2808a8047 0xc1c0c8807b0125 0x2ae04b852d02b2) (w 0x6c26882e70255 0x100401187d70156 0x4c3d280470c0e 0x9401480050032)) (q (w 0x44c5f881948047 0xcdc5668b6907fe 0x5bc3038c7d0cae 0x1f5a055c7d50252) (w 0xa0c0948395004e 0x279c5d540278156 0xb9c055c8370d6a 0x36205ac1d70ada)))) (q (q (q (w 0xbc419f83a701aa 0x1884321887505d6 0x89c05a80ab061a 0x31d463e821f003e) (w 0x181c32b866507fe 0x15d414482d6803f 0xc9a055c1c50c8e 0x280439e810d1dce)) (q (w 0x24410f871710ea 0x372c6684091844e 0x89c048858f1756 0xffc00f81c500a6) (w 0x181c63e821f0cae 0x1d40fa8056803f 0x5445848093064a 0x1f6c00f87d7029a))) (q (q (w 0x7e013812902de 0x111c4d6861d0069 0x2ac24b40358c36 0xd42688607038a) (w 0x2b5421585e50c82 0x115c25784d106ba 0x31f40138367003e 0x1430380230506)) (q (w 0x64094816f004a 0x6a00fc0290026 0x6e0e68539150e 0x263420e81a91c25) (w 0x8e1b383211252 0x14200801b0049 0x6e014801f0032 0x2f543038a8702f1))))))) (q (q (q (q (q (q (w 0x14e40e6801b004f 0x4a4009816f003e 0x4e01280290032 0x19ec1ab40198106) (w 0x165c303899b0436 0x3864489877506d6 0x9401480190a72 0xf200dc0050026)) (q (w 0xa400fce110712 0x6c09480050026 0x14e40e68026800b 0x6c00285170032) (w 0x492002c0250052 0x4e197805d02f6 0x1f6200cc4c10fc1 0x236a00dc7d7077a))) (q (q (w 0x40c54040278942 0xd617481908053 0x9ec1f78d0b075d 0x30bc002403d855e) (w 0x1fc2484005804a 0xd425680c0804b 0x15e0b2877480a7 0x24608c815705f5)) (q (w 0x20da049c6d31501 0x2a3a055cb5f166e 0x16241da82c506de 0xaaa05ac38f0642) (w 0x9540af40c183a2 0x11418a8b6a818b 0x49a06bc6e70d6a 0x7942bf40d987ee)))) (q (q (q (w 0x3be2ff82dc81bb 0x12079c54f0f49 0x134402c41078b32 0x1e943ed83390a96) (w 0x177c32e410d800a 0xce2092c005117e 0x143d2812b8cba 0x70c4b741358106)) (q (w 0x143d281438296 0x50e0a18004828b 0x12843a28ddb0635 0x143d988410f52) (w 0x5160a281430f4e 0x1e94010806d0fb5 0x4a400f80050a72 0xdac06383ec803f))) (q (q (w 0x52c0e188730fae 0xf6c3ea87a507aa 0xea404e406d800a 0x1ecc37582091266) (w 0x18cc244800b0196 0x14cc2ff860316d2 0x195c33486670a76 0x2fc09987a70f52)) (q (w 0x1b400283db170e 0x7e09a8145003e 0xc0c22384b70fc1 0xf5414182c9017a) (w 0xa3a036c0050faa 0x130a04ec259061a 0x12bc21480bf859a 0x31e002806d0fb6))))) (q (q (q (q (w 0x146c08981f91269 0x32e002815707aa 0x10cc3eb80df0121 0x1f6c02587e11082) (w 0x100432886270196 0xf6c03740918faa 0xe5406380910197 0x1f6a048c1290506)) (q (w 0x8629c802100da 0x1b600280bd12a5 0x12c3f081fd1435 0x2ca036c06d0fb6) (w 0x38409c80e7037a 0x12c08b84331a9a 0x1f6c025809d0fc2 0x244010806d024a))) (q (q (w 0x8620087d507aa 0x1b6319831b0015 0x24633880db0009 0x23a200fc01f0042) (w 0x140a589810956 0x77400b88c68043 0x10cc1e983690676 0x12c4025811713ba)) (q (w 0xf0c59a81250fb6 0x1f5c01080f30ca2 0x4a43ec87d5137e 0x2142c98490813b) (w 0x2ce0a385b311d2 0x1f544df87d7013a 0x204204ec0050fb2 0x1bbc0e68539150e)))) (q (q (q (w 0x2e1c0a58572818f 0x4a42a740db800a 0x7e00f809d01b6 0x160a04ec12b0009) (w 0x62c17d89cf0cb6 0x7fc28e80af02ae 0x1b6036800481c3 0xf34600860b0189)) (q (w 0x1b43eb896f066e 0x19742d889db0bce 0x1f543d286270ca2 0x49404e80e1000a) (w 0x2762c8800480db 0x19e3ea806700da 0x9043ed85130219 0x22fa036c0050506))) (q (q (w 0x1242062c0050cba 0x1144002865d0576 0x31405781f100fe 0xdac2cb84c281cf) (w 0x1407389ff0fae 0x1204212406d80da 0x120c190838f054e 0x3ea073c0050296)) (q (w 0x16b44ed82bb08a6 0x3e4079c0050b62 0x39c002865d0c66 0x31403681ff07b6) (w 0x20143ec406780ce 0x144c141810c80db 0x186c03140e78fb6 0x39c3d28c831be6)))))) (q (q (q (q (q (w 0x1f643ea89bf0fae 0x43a031c0c50fb6 0x26fc3eb89df02ae 0x19c3ec806d00c6) (w 0x18e00f87710faa 0x26041c48cf11505 0x122033c0050296 0x1df445184fb0c72)) (q (w 0x25845cc80bb1886 0x15c313877910e6 0xb243b980670eda 0x7c70c8005170e) (w 0x17fc079404980c6 0xb243ba887300af 0x145c3816500ce 0x18c00f80490602))) (q (q (w 0x5941584049800a 0x1da2033c7730eee 0x18c00f806701fe 0x19ca00fc0050092) (w 0x522024c00502aa 0x1f6c3f0852318f2 0x1f6c25784290172 0x18e3b880490f4a)) (q (w 0x10430f86030c81 0x18c3eb8b2d1656 0x1f6c25784d100c2 0x1e9422f83ff018a) (w 0x19443b8804902de 0x19747914041820e 0x1dc1298b470436 0x1364228803d07ea)))) (q (q (q (w 0x1dc402487a507ba 0xf600281250fb6 0x1d41f283fd0015 0x62c0c88d0b00f6) (w 0x2c6c09c40638232 0x2ac38b817301ae 0x21cc66b853b0c06 0xdea033cb2b1226)) (q (w 0x9e40f0810b03f6 0xc1c179899f166e 0x350c033806301be 0x12c01e87d71656) (w 0xd6402081250fb6 0x1240b787a50802 0x834261403d8ee2 0x2fc0024041800a))) (q (q (w 0x3143ed84af0852 0xde443940638ee2 0x9dc5848593000a 0x1043eb806307b6) (w 0xf41b380490f4a 0x27f401d403d800a 0x1da01dc65707ee 0x9e404d85ed07ea)) (q (w 0x9d422888e90472 0xec28e81ff024a 0xee00286ed0fae 0xc242a48175180d) (w 0x7c4035841d0ade 0x15fa020c4d113fe 0x14740ff849f0b92 0x3143ed850d0082))))) (q (q (q (q (w 0x1bb43eb803b06ce 0xf43f083850092 0x2ee422d403b803e 0x1f5c01087a5028e) (w 0x143ec87711e8e 0x11940d68a5a8043 0x16c4129842913b6 0x774025821b051e)) (q (w 0x16cc19c87a51b92 0x1dc401081250fb6 0x8600287d902de 0x9e42c98bcd0921) (w 0x197431988e90472 0x143ec8f470fae 0x182c301820e807b 0x186c2258a1d0fae))) (q (q (w 0x1063ec8c831be6 0xaca024c0b30009 0x3a442de88e9035a 0x1f5c4398d430bfe) (w 0x3724020851d0092 0x1e9401e80c50fb6 0xec3ec8021001a 0x12006c005003e)) (q (w 0x10dc00240218bba 0xf62d880048077 0x12020c5ad0009 0x110c00240498b56) (w 0x19e1db800480c7 0x12035c1070459 0x16bc002406d8b4e 0x26e201800480ef)))) (q (q (q (w 0x12055c9810009 0x164c00240b391be 0x2ee22080048173 0x1205fc9db0009) (w 0x3a4400240c58b7a 0x39e2e1800481af 0x1207cc2cd0009 0xb2400240fb926a)) (q (w 0x2f605e80048217 0x12086c60f0009 0x41c19441138296 0x4ae47b8004824b) (w 0x28f2099c9150009 0x41c51f4135820e 0x51608386908273 0x120a3c1df0009))) (q (q (w 0x41c0f5405b80b6 0x52e2f080048293 0x120a6c65d0009 0x1534002414f8a96) (w 0x55611c800482a7 0x120adc2f90009 0x16dc002415f8b66 0x596319800482c7)) (q (w 0x12fa0b5c3390009 0x74002416d820e 0x5ce2418004803b 0x120bac24d0009) (w 0x22ac002417983b6 0x16602c800482fb 0x120c3c31b0009 0x41c103418b85a2)))))))) (q (q (q (q (q (q (q (w 0x161638004820f 0xf20c6c5ed0921 0x63e05f849100ce 0x36c0c7809b00b5) (w 0x3600f800d0066 0x17d42ed8c9907e9 0xc84073800b0226 0x1da00fc1130156)) (q (w 0x12f202dc0e7017e 0x46c1328745159e 0x145426881c9013e 0x37c12880290206) (w 0xe541fb82a302d2 0x45c64440778682 0xcbc486874512e2 0x37c12880290206))) (q (q (w 0x1dc08c88a3006a 0x17fc43986650a5a 0x62c00f8651007a 0xa4031800a8053) (w 0x376c01e4029801a 0x1db479287a6806b 0x1de50d853b0262 0x135400980e307f5)) (q (w 0x9c4257804b08d2 0x20043ba862702f6 0x2312009c0a70f52 0xf4423480eb09aa) (w 0x11ec44082991656 0x1dcc3f78ab10fd6 0xf40c384290026 0xa40af82090802)))) (q (q (q (w 0x340c5801f00ee 0x7241f34013813a 0x144c31385e708be 0x20943d9849107fe) (w 0x2bc08d865100fe 0x340858cff03e2 0xcbc009897d0286 0x44c02d401f801a)) (q (w 0x2c2f382e08053 0x286c66b80bf0a76 0x18c43b80ed01ca 0x25f408580e1006a) (w 0x4c006832f003e 0x4e423b8a70803f 0xffc62189f11196 0x117c32881270f4e))) (q (q (w 0x42c3f7828d19fe 0x5d443c809280ef 0xfdc67f80770436 0x1de00f8013001a) (w 0x24e17f80290f4d 0x1dc04e810b01c2 0x4e009800d003e 0x38200fc28709f1)) (q (w 0x1474057815701f6 0x27e0b9802880ef 0x3340018143090d 0x7ca053c00d0026) (w 0x33fc02d8113100a 0x30fa06dc013013a 0xf1c3fa82850302 0x19a463b8e430a6a))))) (q (q (q (q (w 0x4c32880db0fda 0x16c0af828081b7 0x14740ab800b018a 0x44c4028486818b) (w 0x38e04e805a81c3 0x25f40708ddb0081 0x5ac3d340e1865e 0x3144b789590bfe)) (q (w 0x3843f6803500c6 0x5540ba8a80806b 0x36c04e8034818b 0x4e053800d0026) (w 0x44c05580d30249 0x42c29140358506 0x2fc03681b8814f 0x15c336406d89ee))) (q (q (w 0x29c02d806d0a5a 0x31cc34986dd006a 0x2c3c0858c771886 0xd60068013065e) (w 0x5540b987330605 0x86c4f1405782ea 0x13aa01ac00d006a 0x2f9c0c08c7718e6)) (q (w 0x53a069ce35014f 0x1faa02cc16b00b2 0x28744398309025e 0x12bc214803d0bfe) (w 0x134402c83950f4e 0x1543f6877319ba 0x42c3f7828d0682 0x340098035018a)))) (q (q (q (w 0xdc136800a806b 0xe5422881130156 0xde1ed810b00de 0x21dc07482ff0ed9) (w 0x1661a080370052 0xbea055c003090d 0x26fc4db87750376 0x2ac3bb81850eda)) (q (w 0xd402c81570052 0x121a055c00d0026 0x164055802913be 0xa601a800d0026) (w 0x1543f68093006d 0x4c00680290682 0x2f402b4029806a 0x1fb417f80ca806f))) (q (q (w 0xe544f180550f4e 0x34009834102e6 0xa6014821b006a 0xa8a01ac0370215) (w 0x63201bc0630206 0x15e05c827902aa 0xf202cc1650015 0x2a049c4ef013a)) (q (w 0x57c02bc16500ae 0x1242014c029013b 0x17fc02b40ab80ce 0x2eb2009c01312de) (w 0x11d4026808d0162 0x1c5c0a486a70e7a 0x31dc6218c73002e 0xa409489e310ee)))))) (q (q (q (q (q (w 0x15e3d387ad09a2 0x43a046c09f006a 0x17fc336852d0a72 0xdac2cb805980b2) (w 0x7c23a40b18052 0x2fa432b880105fe 0x310c6398149026a 0x3da41a38223043a)) (q (w 0x4a463b80b11e12 0x7e04680350052 0x17fc43c821b01e5 0xbfc3d486570cce) (w 0x7c0ff80770306 0x7e014809f006a 0x166014809700b1 0x121c02c8a0300ad))) (q (q (w 0x262a02bc01f013e 0xc4c45d4059937a 0x31cc02c87a90fd6 0x121c0c08c771886) (w 0x62c02b8f09013e 0x7e0068013003e 0x21405f80f90015 0x1ea202bc15f02ca)) (q (w 0x350c0ab805985fe 0x86c06f805b00da 0x15c7848f69068e 0x7c28e809f006a) (w 0x3600680130052 0x4e00280ab02c9 0x1e92006c09d0019 0x7e3b887db15aa)))) (q (q (q (w 0xb3c1e5804f1841 0x50403a80ee8053 0x192c26d81510cce 0x3d4474403582e6) (w 0x2ec248404f812e 0x1b667187ac80af 0x8601081730165 0x3e4009c0130015)) (q (w 0x10c3eb40858076 0x23600687d50f4a 0x27600682171319 0xa3c3a8862907b1) (w 0x1a6402281d70df2 0xb4c0d0875b0d2a 0x4517819d189e 0x340bd805d04ba))) (q (q (w 0x1760d0887c808b 0x55c0bc847109ed 0xae204fc03b0a36 0x2561ed8367012a) (w 0x175a055cafd0019 0xf2058c00d06ce 0x4cc01587a50062 0xec07d80df0212)) (q (w 0x6c43ea402b8a36 0x99405240318f4a 0x1df45e988068167 0xc6018800c8177) (w 0x4a05ec1770c89 0x2942ff82d5055a 0x154c15f80f705be 0x100468c8d33076a))))) (q (q (q (q (w 0x5cc19086230506 0x31667f83f7001a 0x312065c44902d9 0x107a062ccff01b2) (w 0x34641da82bf01ba 0x33fc00683f7072a 0x143a240d9818a 0x13143d64005964e)) (q (w 0x191206dc00d09a2 0xfdc1da80db16b6 0x19443118d19163e 0x314006808503e2) (w 0xd42062ccff01b2 0x3141c183f719fe 0x1060aa8040818b 0x301c6d8860312a9))) (q (q (w 0x34cc1ff811d104a 0x188c0428651050a 0x32062c0c5001a 0xabc3b340d99942) (w 0x10c02240db85aa 0x33743b64045801a 0x38666e877881bb 0x3be1798ae70e1d)) (q (w 0x144c3ea80190ee1 0x6600680850fb6 0x1d414e80a30495 0x7c42c4839f00be) (w 0x341908173071e 0x6ec1b5858880bf 0x14e448985770fae 0x1f6c268851300be)))) (q (q (q (w 0x66c2b740a3810a 0x7c4027852d0aee 0x47a027c1290802 0x265c6f4833b0972) (w 0x70435c887d0d9a 0x3d8402785390aee 0x1e941cd8d7904ba 0x6409480a3011a)) (q (w 0x1f6c3ea851309a2 0x3406280850802 0xb7403d873e8033 0x2140af859702e6) (w 0x3ac043404f8642 0x310c63b89631196 0x195c440887918e6 0x20041b5804e80f7))) (q (q (w 0xa0c042877900f6 0x5cc17482dc809f 0x15ba046c5970642 0x22e2688c210116) (w 0x17fc320861b011e 0x13441418401011a 0xa0c03d84c1100e 0x26c57f407b801a)) (q (w 0x21a047c08d00ce 0x31dc4b188cb08ee 0xffc44088791886 0x23c5f487eb010f) (w 0x225a03dc28300f6 0xc6406881c50346 0x191c173808b09c6 0x1d416e85ff00ce))))))) (q (q (q (q (q (q (w 0x1ec1cf80ad03ea 0x5cc14180850802 0xbda033c4d10642 0x232c22a847701aa) (w 0x1ee32b88811886 0xaa403d808d0ee9 0x23e190817305aa 0x1dd40ac81850049)) (q (w 0x962ff809b10e6 0xb740478075073d 0x5cc0278067004a 0x70401c40258642) (w 0x2a454387730c92 0x31cc4fe8c4318ee 0x3429c80e119ba 0x1eb2012c085004a))) (q (q (w 0x10043bc87ef008a 0x1143d9404f810a 0x11600684010982 0x11423d8c330fe9) (w 0x13c00684d1010a 0x3d8402e4045804a 0x974021819d145e 0x1dcc3b68d7900bb)) (q (w 0x13c2688045001a 0x2142008aab004a 0x1622012c019018a 0x19b41b585ff01b6) (w 0x17c4ff85391002 0x11604281730642 0x70441b8cbb186d 0x27f405485770c92)))) (q (q (q (w 0x14e46398c4318ee 0x13e006851309a2 0x21f2022c04500be 0x189440081a10186) (w 0x4021819d145e 0x10043f787ad05fe 0x12021c00d010a 0xdac2cb80af00fe)) (q (w 0x1574651405f83e2 0x11d4082872d009a 0x11dc0a487170d52 0x31cc6218c771196) (w 0x1ea432b88810052 0x144c09487a700be 0x165c0094029801a 0x174006404d86d6))) (q (q (w 0x18c0208a8080bb 0x1fac43981470bfe 0xa46bc804d00ba 0xa600684d10802) (w 0x1e9c32482cf0071 0x31dc4fe806d0152 0x14e417f8c731886 0x10c2898029001a)) (q (w 0x6401280450012 0x6600680c5010a 0x224296803700d1 0x6ec0fa80f713a6) (w 0x1840b98321083a 0xd9c3ed877109a2 0x1c5558383018a 0x11a012c0850032))))) (q (q (q (q (w 0x1dd2014c019018a 0xa401189ff19ba 0x3140038383004a 0x11dc0a440078032) (w 0x35e46218c7701de 0x7a011c00d09a2 0x21400387db065a 0xd9c04e401f801a)) (q (w 0x27c40758874804b 0x31cc6218c7712c6 0x1eb401288011102 0x8a014c0850ef2) (w 0x2b52011c4af18e6 0x343d4877517ea 0x8c32b8086806f 0x27c46bc80c08047))) (q (q (w 0x1db46398c4318ee 0x9401b802300f6 0x7c006802909a2 0x2aac0038019018a) (w 0x1344030401f810a 0x372011c7db0ee2 0x2aac00f802305fe 0x1ca00fc007010a)) (q (w 0x2c43eb89ff03e2 0x1ca011c38506ce 0x961b381f1070a 0x162014c2ff0f59) (w 0x8c01280b113fe 0x314003801f070a 0xed42c440078032 0x7e0d285588033)))) (q (q (q (w 0x2cc40385ff0119 0x46418e87f515fa 0x34641da87b30c46 0x1fd2011c00d0802) (w 0x8c05d8f250312 0x194468c8675034a 0x343be87b30c46 0x7a011c7e1000e)) (q (w 0x2c7c66b8c430afa 0x34328862311c6 0x201c0b980b4803f 0x7fc3d9823b15fa) (w 0x3400387e10046 0x1f541c180708047 0x1e943b88bf9022e 0x3404288a30fb6))) (q (q (w 0x182c38d8a1a804b 0x188c20080b30c06 0x118c6834037801a 0x1f41768e9b12a2) (w 0x37e42e281110b2a 0x1fbc2248bf914fa 0x46418e80370ee6 0x188c47183b50802)) (q (w 0x194458f85570aaa 0xde00680851146 0x34092825f0421 0x10632683468073) (w 0x1dcc3f780e914fa 0x2f4c4004043801a 0xe0c0c4885d0ef2 0x10c00680851146)))))) (q (q (q (q (q (w 0x15f441786e10072 0x2c7c2aa80371886 0x1c01286230ca2 0x960068023010a) (w 0xde373860b0e2d 0x16541768263014a 0x37e42e28117022a 0x11246248bf914fa)) (q (w 0x943d6876d11c6 0x8c45184010c46 0x3462012c00d010a 0x217200cc00d0032) (w 0x17141b087a7070a 0x14342248af117f2 0x21432880190f5a 0x940ff800d0c46))) (q (q (w 0x2a00cc0070046 0x136424880570172 0x149430585588047 0x201c48988731886) (w 0x241da81a50046 0x19440038d19163e 0x3404280190506 0x1ad426687168047)) (q (w 0x30e425e8df91ec6 0x228c3ed87710892 0xc444b74025801a 0x1c32886691886) (w 0x8c3288b1f0aaa 0x155c01282ff001a 0x19440118b1f0aaa 0x8e0068019010a)))) (q (q (q (w 0x30e46fc8f631b7d 0x12c224829501b2 0x1c400f4025801a 0xc41c28077001a) (w 0xe614180850fb6 0xe4021c2ff00ed 0x660118019000e 0x8e006808519d9)) (q (w 0x5c401680c90fd5 0xe7c03a82dd0bfe 0xc840b98f09076a 0x1bc1ca8183057e) (w 0x464011801907b6 0x574508402d800e 0x3c9407487f50073 0x93c15b4045801a))) (q (q (w 0x1df443b89e30892 0x310c04c80450ee6 0x64011802d0afa 0x8e0068085000e) (w 0x11245c884290091 0x2143ed88a30fc2 0x1e94004800d0ee2 0x8c042814d0366)) (q (w 0xb60068019000e 0x8c00c80070129 0x1ecc0748038808b 0xa417f800d0eda) (w 0xb40228c430afa 0x6cc04280070032 0x8e00380190046 0xd8c1da835507d1))))) (q (q (q (q (w 0x1124286850106be 0xe7a014c7e1001a 0xf6c1908425007e 0xa2016c38f03fe) (w 0x1e9412e80010c36 0x2143ed87d5005a 0x16a000c00d07b6 0xa619783450436)) (q (w 0xb401480430f4d 0x214000802d0012 0x3400380230032 0x41ed81f68003) (w 0x600380190046 0x2003c4c10019 0xc40840018122 0x1f6200cc0010fb6))) (q (q (w 0x343f687ab025a 0xa1425840238002 0x3400080cd0c46 0x1fb426084b08053) (w 0xe6000800d005b 0x30ac176803704c5 0x37e42e280790b2a 0x12c4624844914fa)) (q (w 0x1944578803906b2 0xde000800d0c46 0x1f542bd847100a5 0xdc00184f10036) (w 0x55c138801915e2 0x19441418029013e 0x6e0068001019a 0xc6e480bd0f49)))) (q (q (q (w 0x34311851703e6 0x217425840298002 0xde00680010072 0xc01880710961) (w 0x27c1388019006e 0x33400d83990052 0x6e041800d0002 0xac3268a7d0031)) (q (w 0x336c296801f068e 0x6c074862319ba 0x400680cd0fb2 0x475e401f8506) (w 0x123c3ff4029801a 0x5cc6db87ed0156 0x340008d19076a 0x40f1401f803e))) (q (q (w 0x204401288168063 0x19da012c00104e2 0x146c0bc81530cc2 0xc401480250076) (w 0x33400f87ab0002 0x346200fc0010036 0x72c3048993078e 0x3400d80cd003e)) (q (w 0x4148401b8002 0x1ddc28b802c803f 0x96000800d1022 0xa6006801b05dd) (w 0x401e84290899 0x1ffa016c09b001a 0x112c1728cbb019e 0x18940b080a10c8a))))))))) (q (q (q (q (q (q (w 0x20dc4b186d705be 0x14bc29a86030e3e 0x15bc04581c503ae 0xb401485491842) (w 0x145c00d87d9004a 0x320c0b982830eee 0x4010881109a2 0x40f98083001a)) (q (w 0x9e0a58026804b 0x466e87d9018e 0x205c00a8022805b 0xb43ec8bd30ffe) (w 0xa200ac001001a 0x30f401d854902a6 0x145c00a8c83018e 0x400d8777004a))) (q (q (w 0x4e04b8012802b 0x1e400089130ffe 0x204440b84491bf2 0x4006809f04e2) (w 0x8e00080150eee 0x4dc22781bd0241 0x1b3c13888110276 0x1c7c01580111566)) (q (w 0x335c2be852d028a 0xcd4508834b1886 0x5443b83470666 0x1ddc01187d901d2) (w 0x8c17f8001001a 0x9a008c0010fb2 0x7c3f640158002 0x9c44088817000e)))) (q (q (q (w 0x40088777002a 0xec0a9818e800f 0x58c58840158066 0x1c00a800901ce) (w 0x400680110066 0x46209800c800f 0x30842a482491105 0x320c00d80210032)) (q (w 0x400381d90a2e 0x7c60587a4803f 0x1aa00fc0070006 0xd1c1a280171246) (w 0xa0c0838775006a 0x278437086c30036 0x8e0038c731886 0x26f402a80110ee9))) (q (q (w 0xe641898b611176 0x31dc62180230eda 0x7c3b8818118e6 0x4600080070036) (w 0xc0ab801b02cd 0x244c3eb401b800e 0x11246fc80790036 0x228c00180190962)) (q (w 0x340038011013e 0x3a8c38d40198002 0x21cc48985eb0946 0x1dd200dc00d0892) (w 0x1de43be801b0026 0x4404f88a30032 0x14465084b08023 0x2d4c0d286a9001e))))) (q (q (q (q (w 0x15f44c9882f17b2 0xb945dc8ef71886 0x5bc20589bb19ae 0x1c00880030396) (w 0x6da001c00d0002 0x112412782b70082 0x299c01087790efa 0x310c2be882f0dd2)) (q (w 0x277c17f876d19ae 0x4400380030ee2 0x3e0418003801a 0x192432b87030e5d) (w 0x277c3f54011801a 0x244c29d88d88027 0x2b1c2478013110e 0x335c0e5840b0066))) (q (q (w 0x3c00189bb076a 0xa2c0014013800e 0x1c5dc87ac8033 0x1ea444389928037) (w 0x7c2458356803f 0xb9400980190036 0x72c20589bb076a 0x540198007001e)) (q (w 0x277c3b940138006 0xc0198007158e 0x644db876c8033 0x6e0098007001e) (w 0x6c0df8f631325 0x1df422480190eda 0xc00a800f0ef2 0xe00680070026)))) (q (q (q (w 0x4ac40840078252 0x4001800d0f56 0x4e0aa810c801f 0x21dc09284771245) (w 0x1c140b68449048a 0x1c7c34986c70dca 0x13446218c7318ee 0x340008003000e)) (q (w 0x13c000800f0fb2 0x138c50f4015801e 0x5fc191807507f2 0x1f5c6a2815100ca) (w 0x4ac26989bf13be 0x6600680030f4a 0x6e001817d0f65 0xc04080d30fe9))) (q (q (w 0x25c1fc8004803f 0x147c0a384f70f52 0x16001803b02fa 0x34010c02f0fdd) (w 0x134406540238006 0x843d64025801a 0x1a4c0698705004a 0x31cc621801f000a)) (q (w 0x16001800d18ee 0x74c6da86bb138d 0x5400c80050a72 0x8c13080a6800b) (w 0x144c00d800f0f5a 0x1600680050a12 0x5600081010fb1 0x189412d8df30479)))))) (q (q (q (q (q (w 0xc4c4f088370d52 0x60463b8c731886 0x3400389b7038e 0x1fb2002c005002a) (w 0x121c00acac10246 0x6600180010fb2 0x67c67f8c6508f9 0x180c565832b0a56)) (q (w 0xc5c187863f0c16 0x101c543840b0cda 0x2bc29c801903a6 0xc006800501be) (w 0x147c07d40058122 0x134c3d240198006 0x5c569401b8006 0x2dc3f6887713c6))) (q (q (w 0x1124104823104d2 0x35c05f800b0a1a 0x1eac0ab843d102e 0x1428e87d9001e) (w 0xc000800d000e 0x39412f813c802f 0xcbc43b812501da 0x3d9200fc00d000e)) (q (w 0xe1c286844904de 0x7c3f68245016e 0x20bc36586e114ce 0x1eac621857d19ae) (w 0x1428e87d9001e 0x4001800d002e 0x43d587d9002a 0x24071400f8006)))) (q (q (q (w 0xa0c3ec82ff013e 0x40068005001e 0x240ad800a8003 0xbea007c01901ae) (w 0x277c3eb8157027e 0x560018005137e 0x9a429482970bd9 0x35c27b800b017e)) (q (w 0xc19780050a3a 0x5c4ef8156802f 0x544f1821b000a 0x152416d40158002) (w 0x11843cd82690992 0x2fc118850d0892 0x13dc005823b0852 0x8c002851d01ae))) (q (q (w 0x2e00680030256 0x1434224820b01e1 0x19240a4823b13b2 0x335c076857d068a) (w 0x310c508895b0cd2 0x400d812b0046 0x3400281570a5a 0x540058003000e)) (q (w 0x1428e800e800f 0x24a005c003001a 0x1c005888f0bfe 0x1c141800a800f) (w 0x382c0088668801f 0x664665852d13be 0x140ab84050816 0x1c00780010626))))) (q (q (w 0x3e4ef801a800f 0x3c1a5821b0219 0x1c057800101be 0x4c474400f8006) (w 0x46001800701fa 0x2d8438189590e5d 0x102c32681bf039e 0x44440834710ee)) (q (w 0x37c057800f0626 0xc0068001000e 0x1e65680028003 0x2c00480e70d55) (w 0x3fc002801d0066 0x340018001000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h22 h28 h30 h33 h52 h56 h58 h59 h60 h62 h64 h73 h94 h105 h107 h109
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471599 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4053,(R u1 Z5 1),(R u1 Z5 1)⟩,Z804,Z1606,(R u56 Z2754 56)⟩,⟨(R Z294 u69 69),Z969,(R u37 Z1876 37),(R (R Z3259 u123 123) u125 125)⟩,⟨Z483,(R u71 Z1172 71),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3612⟩,⟨Z685,Z1423,Z2482,Z3954⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,Z873,(R Z1655 u94 94),(R u56 Z2810 56)⟩,⟨(R u71 Z327 71),Z1019,(R u37 Z1912 37),Z3327⟩,⟨(R Z519 u3 3),Z1219,Z2267,Z3689⟩,⟨(R u7 Z722 7),(R (R Z1470 u30 30) u157 157),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3979⟩⟩,⟨⟨⟨Z156,Z4131,Z156,Z156⟩,Z903,Z1757,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 Z363 71),(R Z1073 u69 69),(R u101 (R u71 Z1988 71) 101),Z3413⟩,⟨Z577,Z1288,(R u106 Z2368 106),Z3824⟩,⟨Z762,Z1559,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4001 u22 22)⟩⟩,⟨⟨Z185,Z935,(R (R Z1839 u52 52) u164 164),(R u57 Z3124 57)⟩,⟨Z441,(R u7 Z1132 7),Z2055,Z3491⟩,⟨(R Z621 u5 5),Z1358,(R (R Z2430 u107 107) u109 109),(R Z3924 u107 107)⟩,⟨Z782,Z1582,(R (R Z2695 u120 120) u124 124),(R Z4026 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u56 Z2765 56)⟩,⟨(R Z298 u69 69),Z982,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3300⟩,⟨(R Z487 u73 73),Z1182,(R u60 Z2229 60),Z3635⟩,⟨Z700,Z1431,Z2486,(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,Z884,Z1712,Z2817⟩,⟨(R u71 Z332 71),Z1023,(R u101 Z1934 101),Z3353⟩,⟨Z546,(R Z1231 u120 120),(R u37 Z2290 37),Z3746⟩,⟨(R u71 Z736 71),Z1487,Z2583,Z3983⟩⟩,⟨⟨⟨Z160,(R Z4146 u107 107),Z160,Z160⟩,Z907,Z1773,(R u57 Z2923 57)⟩,⟨(R u71 Z367 71),Z1108,Z2011,Z3424⟩,⟨Z587,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3868⟩,⟨Z769,Z1564,Z2630,(R Z4007 u22 22)⟩⟩,⟨⟨Z189,Z944,(R (R Z1844 u52 52) u164 164),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z452,(R u7 Z1143 7),(R u106 (R u105 Z2144 105) 106),Z3501⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2439,Z3938⟩,⟨Z790,Z1586,(R u37 Z2703 37),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4067,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z827 1),Z1639,Z2798⟩,⟨(R u7 Z314 7),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3317⟩,⟨Z497,Z1199,(R u60 Z2233 60),Z3647⟩,⟨(R Z704 u94 94),(R Z1442 u124 124),(R u57 Z2497 57),Z3965⟩⟩,⟨⟨⟨Z87,(R Z4117 u107 107),Z87,Z87⟩,Z891,(R Z1735 u33 33),Z2847⟩,⟨(R u7 Z340 7),Z1054,(R u101 Z1940 101),Z3380⟩,⟨Z557,(R u57 Z1242 57),Z2333,Z3754⟩,⟨(R u71 Z745 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2592 u113 113) u122 122),Z3989⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4153,(R Z164 u3 3),(R Z164 u3 3)⟩,Z913,(R (R Z1813 u97 97) u107 107),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z386,Z1121,(R u56 Z2028 56),Z3443⟩,⟨Z594,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2389,(R Z3902 u22 22)⟩,⟨Z773,Z1569,(R (R Z2644 u113 113) u123 123),(R Z4012 u22 22)⟩⟩,⟨⟨Z284,Z950,Z1860,Z3226⟩,⟨(R Z465 u42 42),(R u7 Z1149 7),(R u106 (R u105 Z2152 105) 106),Z3521⟩,⟨Z659,(R Z1388 u89 89),(R (R Z2458 u64 64) u176 176),Z3942⟩,⟨Z796,Z1591,(R u37 Z2712 37),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z859 u89 89) u113 113),Z1650,(R (R Z2805 u120 120) u126 126)⟩,⟨(R u71 Z319 71),Z1005,(R u37 Z1908 37),Z3322⟩,⟨Z509,(R Z1203 u22 22),(R u60 Z2243 60),Z3665⟩,⟨(R u7 Z713 7),(R Z1446 u124 124),Z2541,(R Z3972 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4121,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z897,(R u106 Z1753 106),(R u56 Z2862 56)⟩,⟨(R u7 Z344 7),Z1062,(R u37 (R u7 Z1962 7) 37),Z3386⟩,⟨(R (R Z571 u28 28) u140 140),(R u57 Z1250 57),(R u62 Z2345 62),Z3773⟩,⟨(R u71 Z751 71),Z1555,Z2607,Z3994⟩⟩,⟨⟨Z181,Z922,Z1822,(R u57 Z3116 57)⟩,⟨(R u1 Z398 1),(R Z1126 u94 94),Z2033,Z3469⟩,⟨Z598,Z1341,Z2404,Z3910⟩,⟨Z777,Z1577,Z2677,Z4019⟩⟩,⟨⟨Z289,Z958,Z1868,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z479 106),(R u71 Z1165 71),Z2179,Z3608⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1392 u123 123),Z2467,Z3948⟩,⟨Z800,Z1597,(R u101 Z2736 101),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,Z806,Z1614,(R u62 (R u56 Z2755 56) 62)⟩,⟨(R Z295 u69 69),Z970,(R u37 Z1879 37),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u106 Z484 106),(R u71 Z1174 71),(R (R Z2195 u59 59) u171 171),Z3613⟩,⟨Z687,Z1425,Z2483,Z3955⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,Z878,(R Z1656 u94 94),(R u56 Z2811 56)⟩,⟨(R u71 Z328 71),Z1020,(R u37 Z1913 37),Z3328⟩,⟨Z525,Z1220,(R (R Z2274 u107 107) u124 124),Z3690⟩,⟨(R u7 Z723 7),(R (R Z1471 u30 30) u157 157),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z157,(R Z4140 u107 107),Z157,Z157⟩,Z904,(R u106 Z1758 106),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 Z364 71),(R Z1075 u69 69),(R u101 (R u71 Z1997 71) 101),Z3415⟩,⟨Z579,Z1296,Z2370,Z3825⟩,⟨Z764,Z1560,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4002 u22 22)⟩⟩,⟨⟨Z186,(R Z938 u3 3),(R (R Z1841 u52 52) u164 164),(R u62 Z3166 62)⟩,⟨Z443,(R u7 Z1135 7),(R Z2058 u120 120),Z3495⟩,⟨(R Z623 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2434 u107 107) u109 109),Z3926⟩,⟨Z785,Z1583,(R (R Z2698 u120 120) u124 124),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z4059,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u1 Z814 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u62 (R u56 Z2767 56) 62)⟩,⟨(R u7 Z304 7),(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1889 101),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z493,Z1187,Z2230,Z3641⟩,⟨(R Z701 u94 94),Z1432,Z2487,Z3962⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4109,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z885 u22 22),Z1724,Z2824⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1046 u5 5) u22 22),(R u101 Z1935 101),Z3357⟩,⟨Z547,(R Z1232 u120 120),(R u37 Z2291 37),Z3749⟩,⟨(R u71 Z739 71),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z2588 u113 113) u122 122),Z3984⟩⟩,⟨⟨⟨Z161,Z4147,Z161,Z161⟩,Z908,(R (R Z1787 u3 3) u33 33),(R u57 Z2925 57)⟩,⟨(R u71 Z368 71),Z1109,Z2022,Z3425⟩,⟨Z588,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2383,Z3896⟩,⟨Z770,Z1565,(R (R Z2641 u113 113) u123 123),(R (R Z4009 u22 22) u107 107)⟩⟩,⟨⟨Z190,Z945,Z1856,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z454,(R u7 Z1145 7),(R u106 (R u105 Z2145 105) 106),Z3505⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1372,Z2444,Z3939⟩,⟨Z791,Z1588,(R u37 Z2706 37),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4068,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z840 65),Z1641,(R (R Z2800 u120 120) u126 126)⟩,⟨(R u7 Z315 7),Z1000,Z1905,Z3318⟩,⟨Z499,(R u56 Z1200 56),(R u60 Z2240 60),Z3651⟩,⟨Z705,(R Z1443 u124 124),(R u57 Z2499 57),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4118,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z892,(R (R Z1737 u33 33) u42 42),Z2850⟩,⟨(R u7 Z341 7),Z1056,(R u101 Z1941 101),Z3382⟩,⟨(R (R Z567 u28 28) u140 140),(R u57 Z1244 57),(R u62 Z2339 62),Z3756⟩,⟨(R u71 Z746 71),(R (R Z1499 u89 89) u125 125),(R Z2593 u122 122),(R Z3991 u107 107)⟩⟩,⟨⟨⟨Z178,Z4157,Z178,Z178⟩,Z917,(R Z1814 u97 97),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u1 Z389 1),(R Z1123 u94 94),Z2029,Z3445⟩,⟨Z595,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2392,Z3904⟩,⟨Z774,Z1571,(R Z2645 u123 123),(R Z4016 u22 22)⟩⟩,⟨⟨Z285,Z952,Z1865,Z3231⟩,⟨(R Z466 u42 42),(R u71 Z1158 71),(R u106 Z2154 106),Z3524⟩,⟨Z665,(R (R Z1389 u89 89) u123 123),(R (R Z2459 u64 64) u176 176),Z3943⟩,⟨Z797,Z1592,(R u37 Z2714 37),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,Z1651,Z2806⟩,⟨(R u71 Z320 71),Z1009,(R u37 Z1909 37),Z3323⟩,⟨Z512,Z1209,(R u106 Z2260 106),Z3666⟩,⟨(R u7 Z714 7),Z1447,Z2548,Z3973⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z899,Z1754,(R u56 Z2863 56)⟩,⟨(R Z360 u136 136),Z1064,(R u37 (R u7 Z1971 7) 37),Z3388⟩,⟨(R (R Z572 u28 28) u140 140),(R u57 Z1251 57),(R u62 Z2349 62),Z3774⟩,⟨Z758,Z1556,Z2610,Z3998⟩⟩,⟨⟨Z182,Z924,Z1825,(R u57 Z3117 57)⟩,⟨(R u1 Z401 1),(R Z1127 u94 94),Z2048,Z3471⟩,⟨Z599,Z1352,Z2406,Z3916⟩,⟨Z778,Z1579,Z2683,Z4022⟩⟩,⟨⟨Z290,Z961,Z1869,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z480,(R u71 Z1167 71),Z2188,Z3609⟩,⟨Z679,(R (R Z1393 u89 89) u123 123),Z2469,Z3950⟩,⟨Z801,Z1598,(R u101 Z2742 101),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4055,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z808,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u62 Z2758 62)⟩,⟨(R Z296 u69 69),Z971,(R u37 Z1880 37),(R Z3262 u123 123)⟩,⟨(R u106 Z485 106),(R u71 Z1175 71),Z2223,Z3632⟩,⟨Z693,Z1426,Z2484,Z3959⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4106 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,Z879,Z1657,(R u56 Z2813 56)⟩,⟨(R u71 Z330 71),Z1021,(R u101 Z1932 101),Z3351⟩,⟨(R (R Z541 u73 73) u107 107),Z1222,(R u37 Z2278 37),Z3691⟩,⟨(R u7 Z725 7),(R (R Z1472 u30 30) u157 157),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3981⟩⟩,⟨⟨⟨Z158,(R Z4141 u107 107),Z158,Z158⟩,Z905,(R Z1761 u97 97),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 Z365 71),Z1103,(R u101 (R u71 Z1999 71) 101),Z3417⟩,⟨Z580,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u106 Z2373 106),Z3854⟩,⟨Z765,Z1562,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4005 u22 22)⟩⟩,⟨⟨Z187,(R Z940 u3 3),(R (R Z1842 u52 52) u164 164),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z446,(R u7 Z1137 7),(R Z2060 u120 120),Z3496⟩,⟨(R Z625 u5 5),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2435,Z3928⟩,⟨Z787,Z1584,(R (R Z2699 u120 120) u124 124),Z4028⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u1 Z817 1),Z1637,(R u62 Z2770 62)⟩,⟨(R u7 Z305 7),(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1892 101),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z494,(R u56 Z1189 56),(R u60 Z2231 60),Z3644⟩,⟨(R Z702 u94 94),Z1434,(R u57 Z2490 57),Z3963⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z887 u22 22),Z1728,Z2832⟩,⟨Z334,Z1050,(R u101 Z1938 101),Z3359⟩,⟨Z548,(R Z1233 u120 120),Z2329,Z3752⟩,⟨(R u71 Z740 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2589 u113 113) u122 122),Z3987⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4148,(R Z162 u3 3),(R Z162 u3 3)⟩,Z909,(R (R Z1788 u3 3) u33 33),(R u57 Z2927 57)⟩,⟨(R u71 Z369 71),Z1112,(R u56 Z2023 56),Z3427⟩,⟨Z591,Z1328,Z2385,Z3898⟩,⟨Z771,Z1566,(R (R Z2642 u113 113) u123 123),(R Z4010 u22 22)⟩⟩,⟨⟨Z247,Z947,Z1857,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z457,(R u7 Z1146 7),(R u106 (R u105 Z2147 105) 106),Z3506⟩,⟨Z652,Z1373,Z2450,Z3940⟩,⟨Z794,Z1589,(R u37 Z2708 37),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4069,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z843 65),Z1642,(R (R Z2801 u120 120) u126 126)⟩,⟨(R u7 Z316 7),Z1003,(R u37 Z1906 37),Z3319⟩,⟨Z500,(R u56 Z1201 56),Z2241,Z3661⟩,⟨(R u7 Z707 7),(R Z1444 u124 124),(R u57 Z2503 57),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4119,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z894,(R u106 Z1749 106),(R Z2855 u120 120)⟩,⟨(R u7 Z342 7),Z1058,Z1957,Z3384⟩,⟨(R (R Z569 u28 28) u140 140),(R u57 Z1245 57),(R u62 Z2343 62),Z3757⟩,⟨(R u71 Z748 71),Z1553,Z2594,Z3992⟩⟩,⟨⟨⟨Z179,Z4161,Z179,Z179⟩,Z919,(R (R Z1817 u97 97) u107 107),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u1 Z392 1),(R Z1124 u94 94),(R u56 Z2030 56),Z3446⟩,⟨Z596,(R (R Z1338 u89 89) u122 122),Z2394,Z3906⟩,⟨Z775,Z1572,(R (R Z2646 u113 113) u123 123),Z4017⟩⟩,⟨⟨Z287,Z954,Z1866,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z477,(R u71 Z1161 71),(R u106 Z2161 106),Z3525⟩,⟨(R Z674 u142 142),(R (R Z1390 u89 89) u123 123),(R (R Z2460 u64 64) u176 176),Z3944⟩,⟨Z798,Z1594,(R u37 Z2716 37),(R Z4042 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4074,(R u65 Z62 65),(R u65 Z62 65)⟩,Z866,(R Z1653 u94 94),(R u56 Z2807 56)⟩,⟨(R u71 Z321 71),Z1017,(R u37 Z1910 37),Z3324⟩,⟨(R Z514 u3 3),Z1210,(R u106 Z2262 106),Z3668⟩,⟨(R u7 Z716 7),(R (R Z1468 u30 30) u157 157),Z2560,Z3974⟩⟩,⟨⟨⟨Z153,Z4123,Z153,Z153⟩,Z901,(R u106 Z1755 106),(R u56 Z2869 56)⟩,⟨(R u71 Z361 71),Z1067,(R u37 (R u7 Z1973 7) 37),Z3390⟩,⟨Z574,(R u57 Z1253 57),(R Z2351 u42 42),Z3820⟩,⟨Z759,Z1557,Z2613,(R Z3999 u22 22)⟩⟩,⟨⟨Z183,Z926,Z1831,(R u57 Z3118 57)⟩,⟨(R (R Z410 u41 41) u137 137),(R Z1128 u94 94),Z2050,Z3488⟩,⟨Z605,Z1353,Z2408,Z3919⟩,⟨Z779,Z1580,Z2689,Z4023⟩⟩,⟨⟨Z291,Z964,(R u37 Z1873 37),Z3247⟩,⟨(R u106 Z481 106),(R u71 Z1169 71),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3610⟩,⟨Z680,Z1421,Z2473,(R Z3952 u107 107)⟩,⟨Z802,Z1603,(R (R Z2748 u113 113) u125 125),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4057 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,Z809,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u62 (R u56 Z2764 56) 62)⟩,⟨(R Z297 u69 69),Z973,(R u37 Z1885 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u106 Z486 106),Z1177,Z2228,Z3633⟩,⟨(R Z699 u94 94),Z1428,Z2485,Z3960⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,Z880,(R Z1658 u94 94),(R u56 Z2815 56)⟩,⟨(R u71 Z331 71),Z1022,(R u101 Z1933 101),Z3352⟩,⟨(R (R Z545 u73 73) u107 107),Z1225,(R u37 Z2285 37),Z3696⟩,⟨(R u71 Z733 71),(R Z1473 u157 157),Z2579,Z3982⟩⟩,⟨⟨⟨Z159,(R Z4142 u107 107),Z159,Z159⟩,Z906,Z1765,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 Z366 71),Z1105,(R u101 (R u71 Z2000 71) 101),Z3420⟩,⟨Z581,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2379 u109 109) u126 126),Z3866⟩,⟨Z768,Z1563,Z2627,(R Z4006 u22 22)⟩⟩,⟨⟨Z188,(R Z943 u3 3),(R (R Z1843 u52 52) u164 164),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z451,(R u7 Z1139 7),(R Z2061 u120 120),Z3500⟩,⟨Z628,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2437,Z3930⟩,⟨Z788,Z1585,Z2700,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z821 1),Z1638,Z2786⟩,⟨(R u7 Z306 7),(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z496,(R u56 Z1191 56),Z2232,Z3645⟩,⟨(R Z703 u94 94),Z1437,(R u57 Z2493 57),Z3964⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4116 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z889 u22 22),(R (R Z1734 u33 33) u42 42),Z2843⟩,⟨(R u7 Z339 7),Z1051,(R u101 Z1939 101),Z3372⟩,⟨Z551,(R u57 Z1239 57),(R u62 Z2332 62),Z3753⟩,⟨(R u71 Z742 71),(R (R Z1497 u94 94) u125 125),(R (R Z2591 u113 113) u122 122),Z3988⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4152,(R Z163 u3 3),(R Z163 u3 3)⟩,Z910,(R (R Z1791 u3 3) u33 33),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z370 71),Z1115,(R u56 Z2025 56),Z3430⟩,⟨Z593,(R (R Z1335 u89 89) u94 94),Z2388,Z3900⟩,⟨Z772,Z1568,(R Z2643 u113 113),(R Z4011 u22 22)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z948,Z1858,Z3211⟩,⟨(R Z462 u42 42),(R u7 Z1148 7),(R u106 (R u105 Z2148 105) 106),Z3519⟩,⟨Z653,Z1384,(R (R Z2456 u64 64) u176 176),(R Z3941 u22 22)⟩,⟨Z795,Z1590,(R u37 Z2710 37),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4071 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z849 65),Z1649,(R (R Z2803 u120 120) u126 126)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1004,(R u37 Z1907 37),Z3321⟩,⟨Z503,(R u56 Z1202 56),(R u60 Z2242 60),Z3663⟩,⟨(R u7 Z710 7),(R Z1445 u124 124),(R Z2511 u33 33),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4120,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z895,(R u106 Z1752 106),(R Z2856 u120 120)⟩,⟨(R u7 Z343 7),Z1060,Z1958,Z3385⟩,⟨(R (R Z570 u28 28) u140 140),(R u57 Z1248 57),Z2344,Z3769⟩,⟨(R u71 Z749 71),Z1554,Z2606,Z3993⟩⟩,⟨⟨Z180,Z921,Z1818,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u1 Z395 1),Z1125,(R u56 Z2031 56),Z3449⟩,⟨Z597,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2401,Z3908⟩,⟨Z776,Z1574,Z2676,Z4018⟩⟩,⟨⟨Z288,Z956,Z1867,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z478,(R u71 Z1163 71),(R (R u106 Z2169 106) u122 122),Z3545⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1391 u89 89) u123 123),(R (R Z2461 u64 64) u176 176),Z3945⟩,⟨Z799,Z1595,(R u101 Z2729 101),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,Z868,(R Z1654 u94 94),(R u56 Z2808 56)⟩,⟨(R u71 Z322 71),Z1018,(R u37 Z1911 37),Z3325⟩,⟨(R Z515 u3 3),Z1213,(R u106 Z2264 106),Z3670⟩,⟨(R u7 Z719 7),(R (R Z1469 u30 30) u157 157),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3975⟩⟩,⟨⟨⟨Z155,Z4130,Z155,Z155⟩,Z902,(R u106 Z1756 106),(R u56 Z2875 56)⟩,⟨(R u71 Z362 71),(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),Z3412⟩,⟨Z575,(R u57 Z1254 57),(R u106 Z2366 106),Z3823⟩,⟨Z761,Z1558,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4000 u22 22)⟩⟩,⟨⟨Z184,Z932,Z1836,(R u57 Z3123 57)⟩,⟨Z440,Z1129,Z2052,Z3489⟩,⟨Z609,Z1355,Z2418,Z3920⟩,⟨Z780,Z1581,(R (R Z2694 u120 120) u124 124),Z4024⟩⟩,⟨⟨Z293,Z966,(R u37 Z1875 37),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u106 Z482 106),(R u71 Z1171 71),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3611⟩,⟨Z682,Z1422,Z2479,Z3953⟩,⟨Z803,Z1604,Z2753,Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
