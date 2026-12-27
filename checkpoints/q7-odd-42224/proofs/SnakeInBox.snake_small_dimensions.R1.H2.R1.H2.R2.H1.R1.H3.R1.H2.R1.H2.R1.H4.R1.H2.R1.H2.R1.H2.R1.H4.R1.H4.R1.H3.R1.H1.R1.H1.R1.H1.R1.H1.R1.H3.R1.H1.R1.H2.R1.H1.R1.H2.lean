import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506547) (lf 286725) (lf 286725)) (lf 88255274378863047984037892) (lf 1630279) (lf 7181459499)) (node (lf 3288473609) (lf 1044928033423917192) (lf 1008921229187940496) (lf 2056419)) (node (lf 86871620378770) (lf 106114751783081) (lf 14967070931) (lf 3277079)) (node (lf 10671579287) (lf 1414164371814563866) (lf 7181492323) (lf 3162439))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 114912455614601) (lf 13429720636300764741676)) (node (lf 3422740499) (lf 129205167022243) (lf 121510599237843) (lf 25502392428)) (node (lf 119307280490633) (lf 3557187619) (lf 8389402717) (lf 3227943)) (node (lf 6509830161) (lf 4228341815) (lf 13134550210374361710628) (lf 3342673))) (node (node (node (lf 9740205143287027277828) (lf 1638472) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144912193109418018) (lf 5436448837) (lf 139104127393965)) (node (lf 5704458261) (lf 8707655931444491223180) (lf 1540282755513466950) (lf 3195139)) (node (lf 120409073868947) (lf 12550824083) (lf 1135030266232471756) (lf 3457325)) (node (lf 1335331) (lf 1441187619047604256) (lf 13208364209366475784230) (lf 3408225))) (node (node (lf 5167489029) (lf 57727112241189) (lf 14832738445) (lf 15906709681)) (node (lf 954846693886673028) (lf 16040452267) (lf 123709622493385) (lf 3227913)) (node (lf 1302559) (lf 1396146124410372118) (lf 12986944728738332016672) (lf 3522871)) (node (lf 24741763391523) (lf 46734412128261) (lf 1621353597059760200) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 99517413499043) (lf 1884359) (lf 15906726059)) (node (lf 82209907429036952849055752) (lf 32438747504683) (lf 5704933395) (lf 1859763)) (node (lf 10330573015638421454868) (lf 97318390276241) (lf 9224371956933029675162) (lf 3490073)) (node (lf 14966579351) (lf 1126004372998078618) (lf 15772459235) (lf 3424585))) (node (node (node (lf 13221798021) (lf 102264782405656) (lf 13221798021) (lf 13221798021)) (lf 8412526040113556504708) (lf 7969930299079227113608) (lf 139104127639781)) (node (lf 14161191059) (lf 26941055131685) (lf 121510599237781) (lf 139105000063196)) (node (lf 972861642219094152) (lf 3691405331) (lf 8389369933) (lf 3375401)) (node (lf 53330676293657) (lf 106115691405495) (lf 1062977070778040516) (lf 3473749))) (node (node (node (lf 110512261111941) (lf 1884262) (lf 110512261111941) (lf 110512261111941)) (lf 127005338443943) (lf 5167947789) (lf 7449927727)) (node (lf 3556941829) (lf 4228259887) (lf 1540282755110715414) (lf 3326211)) (node (lf 1812111373) (lf 1387137825643986964) (lf 794719) (lf 3227955)) (node (lf 3422871587) (lf 12953567408) (lf 135805189808295) (lf 3539297))) (node (node (lf 112161729937549) (lf 10920688686960707141640) (lf 44535388905489) (lf 1071986469257216176)) (node (lf 1237015) (lf 1450033) (lf 123159866671304) (lf 3211535)) (node (lf 6375612447) (lf 100617327796375) (lf 123709890896033) (lf 3473723)) (node (lf 55528357404707) (lf 11953940561512800755716) (lf 15638257865) (lf 3228009)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 99135754527527676485877828) (lf 1941613)) (node (lf 14026940553) (lf 58827831877675) (lf 14295916691) (lf 16577773750)) (node (lf 88520954929301) (lf 11879686289) (lf 6510321755) (lf 3277083)) (node (lf 4362346527) (lf 1564735) (lf 15772442787) (lf 3162443))) (node (node (node (lf 22541666164741) (lf 1409068) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 8560262142083443753096) (lf 15906676941)) (node (lf 1677893651) (lf 11068262641749675245580) (lf 990910679573217428) (lf 16980476124)) (node (lf 2080595987) (lf 12282405043) (lf 123709890928845) (lf 3506473)) (node (lf 123708011454623) (lf 106115691372703) (lf 1062977070777794724) (lf 3408215))) (node (node (lf 110512261243017) (lf 127005875298467) (lf 100344827939109294114897932) (lf 16040911023)) (node (lf 99516071190675) (lf 7449468967) (lf 5973385241) (lf 3449251)) (node (lf 6241394701) (lf 12148162708) (lf 123710025195679) (lf 3473717)) (node (lf 87650737709102135901454371) (lf 12953452704) (lf 9076843046387410583718) (lf 3391845))) (node (node (lf 1302673) (lf 10920940892388331929608) (lf 1513262256791027728) (lf 811091)) (node (lf 2080579607) (lf 35737416605737) (lf 1794139) (lf 3326223)) (node (lf 4228112407) (lf 1107989974220161190) (lf 1013431976714764448) (lf 3408193)) (node (lf 55528357437477) (lf 125908377215173) (lf 15638241449) (lf 3244399)))) (node (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 114912455614661) (lf 68726792429645)) (node (lf 7674638256168252833928) (lf 102816082665643) (lf 12544200349672429731860) (lf 16846250171)) (node (lf 119307817394327) (lf 12953460881) (lf 53332555767885) (lf 3277089)) (node (lf 2214797329) (lf 4362592311) (lf 59930162520101) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 1490998) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137507) (lf 1925325) (lf 15906480301)) (node (lf 5704425491) (lf 11068532859376786243596) (lf 6376071239) (lf 25636356158)) (node (lf 10404369013426501148690) (lf 12550856883) (lf 1008927827197329612) (lf 3326251)) (node (lf 123708011454609) (lf 860289795624386718) (lf 13208364209916567371846) (lf 3539287))) (node (node (lf 900812294652502148) (lf 1035927981531652258) (lf 14832738501) (lf 16040960209)) (node (lf 117108257235077) (lf 12819243183) (lf 53332287332425) (lf 3522821)) (node (lf 1279072873855795220) (lf 1499191) (lf 53332690051105) (lf 3408183)) (node (lf 11476983971) (lf 55531042054213) (lf 57731273498697) (lf 3539301))) (node (node (lf 1187857) (lf 128104447402149) (lf 15101206729) (lf 2056439)) (node (lf 87421443301523) (lf 11215841098488869093392) (lf 14967087323) (lf 3490067)) (node (lf 10805829787) (lf 9076653868811560468630) (lf 1859683) (lf 3547567)) (node (lf 29140078338053) (lf 125908377182341) (lf 7449976939) (lf 3482023))))) (node (node (node (node (node (lf 286739) (lf 3539315) (lf 286739) (lf 286739)) (lf 95119098552483) (lf 6912811079) (lf 16040960235)) (node (lf 5435957257) (lf 1044931881915957384) (lf 1728595) (lf 2056403)) (node (lf 100066162565266) (lf 11879702697) (lf 16846151899) (lf 3375385)) (node (lf 12819095707) (lf 1414162721943142426) (lf 6913024035) (lf 3227975))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (lf 6641602578041397330052) (lf 119310502125705) (lf 15906726117)) (node (lf 82814444134824463330082835) (lf 1053937981860438178) (lf 121510330785989) (lf 25502392412)) (node (lf 720660063086346376) (lf 3557187603) (lf 68725718556749) (lf 3260711)) (node (lf 6510092321) (lf 4228341791) (lf 13134568224772871192612) (lf 3375445))) (node (node (node (lf 84122371432581) (lf 1736788) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 6241787981) (lf 9298226494919463764140)) (node (lf 29138736029701) (lf 1062946280693907596) (lf 1540282755513466902) (lf 3227907)) (node (lf 102265185853586) (lf 1482805) (lf 1826911) (lf 3522861)) (node (lf 2617548835) (lf 1441187619047604256) (lf 131407143526599) (lf 3440993))) (node (node (lf 5167751181) (lf 57727649128487) (lf 15906480269) (lf 15906513073)) (node (lf 954862087250813074) (lf 12819226791) (lf 123709622493337) (lf 3178765)) (node (lf 2214846491) (lf 1396149973036613654) (lf 12986944727638820388896) (lf 3359035)) (node (lf 29139809902627) (lf 55530505150469) (lf 15638257893) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 125905692565667) (lf 1646665) (lf 16846282987)) (node (lf 10805715085) (lf 58827026571307) (lf 745555) (lf 1728691)) (node (lf 10330573011789929414664) (lf 11879686313) (lf 1810525) (lf 3522841)) (node (lf 14966841503) (lf 1126004372998013082) (lf 15369789603) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 1245208) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855876) (lf 8560226109437932765320) (lf 130307900350637)) (node (lf 14161207443) (lf 59926672416811) (lf 119311307415701) (lf 16980590828)) (node (lf 972865490711134344) (lf 3959840803) (lf 123709890978005) (lf 3408169)) (node (lf 87046201075363972919787536) (lf 106115691405487) (lf 1062977070778040484) (lf 3490133))) (node (node (node (lf 92919001391241) (lf 2064508) (lf 92919001391241) (lf 92919001391241)) (lf 127005875314855) (lf 7315628109) (lf 1648378493627318318)) (node (lf 5704425477) (lf 7449485359) (lf 1777753) (lf 3350935)) (node (lf 6241345557) (lf 1387137825643986964) (lf 6510338079) (lf 3375413)) (node (lf 6644097059) (lf 12953567392) (lf 9076870068535266394310) (lf 3228003))) (node (node (lf 112161729912964) (lf 10920940892388331929636) (lf 53331750363153) (lf 130857723101360)) (node (lf 30238247673875) (lf 26941189365801) (lf 123159866671256) (lf 3244303)) (node (lf 2080595991) (lf 105015642742935) (lf 123709622460577) (lf 3522875)) (node (lf 55528894275619) (lf 117111747322053) (lf 15638257833) (lf 3309933)))) (node (node (node (node (lf 2483134469) (lf 3441021) (lf 2483134469) (lf 2483134469)) (lf 125905692598437) (lf 99135754527523827993837576) (lf 68726792478821)) (node (lf 11879587985) (lf 10994736874783114616866) (lf 14698569875) (lf 16980599019)) (node (lf 84122774184073) (lf 106114751733905) (lf 68725718605909) (lf 3391773)) (node (lf 6509830175) (lf 35738356244535) (lf 1876069) (lf 3195211))) (node (node (node (lf 40133852209157) (lf 116560312827956) (lf 40133852209157) (lf 40133852209157)) (lf 30239724216359) (lf 876635) (lf 15906676909)) (node (lf 29138736029715) (lf 11068532859376786292772) (lf 972894631594852500) (lf 7449862207)) (node (lf 3959676955) (lf 12550840499) (lf 139103322218709) (lf 3522857)) (node (lf 106113677861009) (lf 105015911309487) (lf 1892455) (lf 3424599))) (node (node (lf 756688309946753156) (lf 127005875364007) (lf 14027432133) (lf 131407411994799)) (node (lf 117108257235091) (lf 7449600047) (lf 6510288969) (lf 3457285)) (node (lf 6241296397) (lf 99517749035156) (lf 15034212510) (lf 3506485)) (node (lf 11208532131) (lf 1613893) (lf 9076870068535266164902) (lf 3424613))) (node (node (lf 1433745) (lf 10920940892388331913224) (lf 14027432137) (lf 811059)) (node (lf 3691192343) (lf 26941055115281) (lf 6376104027) (lf 3440913)) (node (lf 6375596055) (lf 1107989974220161174) (lf 1013431976714698912) (lf 3440961)) (node (lf 29139809902597) (lf 117111478853765) (lf 128108474212521) (lf 3285391)))) (node (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 119310502125765) (lf 68726792429613)) (node (lf 1204243) (lf 102815948431523) (lf 12544182333624451366932) (lf 16846119099)) (node (lf 119307280507017) (lf 1466419) (lf 68725987057749) (lf 3359011)) (node (lf 4362346521) (lf 4362592303) (lf 59930162274341) (lf 3490125))) (node (node (node (lf 40134926016521) (lf 1523770) (lf 40134926016521) (lf 40134926016521)) (lf 56628540203047) (lf 1925339) (lf 139104127590605)) (node (lf 46732801122323) (lf 130303739125925) (lf 6376022039) (lf 210014103650366)) (node (lf 102815008776339) (lf 12282388643) (lf 1135030266232520916) (lf 3375405)) (node (lf 864779649745617040) (lf 1581121) (lf 13208364209916567371814) (lf 3359067))) (node (node (lf 3020038157) (lf 1384489) (lf 15906480325) (lf 16040960177)) (node (lf 117110136316053) (lf 16040468655) (lf 53332287332377) (lf 3547567)) (node (lf 1279072873855795212) (lf 34638307581975) (lf 12986944728738600517712) (lf 3424567)) (node (lf 12013854883) (lf 46734143692805) (lf 57731273498665) (lf 3359079))) (node (node (lf 3288473613) (lf 792726454291169416) (lf 123709085524113) (lf 2023651)) (node (lf 100615582834835) (lf 11215908654132681342992) (lf 14832853203) (lf 3522835)) (node (lf 10805829783) (lf 1531963) (lf 6913040483) (lf 3178821)) (node (lf 55528894341157) (lf 954875284611965060) (lf 7315742763) (lf 3359091))))) (node (node (node (node (node (lf 141839281831940) (lf 3252619) (lf 141839281831940) (lf 141839281831940)) (lf 99517145063587) (lf 179227241021511) (lf 15906726115)) (node (lf 3288604689) (lf 1044931881915941000) (lf 696403) (lf 2056371)) (node (lf 1253401) (lf 12953460911) (lf 14698569883) (lf 3408153)) (node (lf 14966579355) (lf 855786745484361882) (lf 13060772241828668530722) (lf 3375433))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855906) (lf 114912455598217) (lf 16980484331)) (node (lf 10134659219) (lf 1053944579064422562) (lf 121510330785941) (lf 208915598770268)) (node (lf 7969714099905612644488) (lf 3959873587) (lf 6241820749) (lf 3309863)) (node (lf 35736342700049) (lf 4228309039) (lf 13134568226422339960868) (lf 3391829))) (node (node (node (lf 92919001325701) (lf 1835104) (lf 92919001325701) (lf 92919001325701)) (lf 127004935774371) (lf 7315529805) (lf 1957999)) (node (lf 46730922074117) (lf 1062946280693858444) (lf 1540279456575832086) (lf 3252619)) (node (lf 119857371898002) (lf 169328347856932) (lf 6510338139) (lf 3309873)) (node (lf 3422855203) (lf 175926222913568) (lf 135805726941383) (lf 3490145))) (node (node (lf 9887797121270329483268) (lf 57727112241161) (lf 1712209) (lf 130857723298000)) (node (lf 954862087049461892) (lf 16040452263) (lf 119311307448473) (lf 3195149)) (node (lf 2214846487) (lf 11437260579116744491030) (lf 123710025179345) (lf 3391803)) (node (lf 55528088969251) (lf 55531042021381) (lf 128108608659657) (lf 3178857)))) (node (node (node (node (lf 10872832132) (lf 3375485) (lf 10872832132) (lf 10872832132)) (lf 125906229436579) (lf 44535120453701) (lf 16040943787)) (node (lf 10805715081) (lf 32438613270563) (lf 679955) (lf 1126035161941164210)) (node (lf 10330573015638421454856) (lf 106114751766673) (lf 53332555817045) (lf 3195163)) (node (lf 1318945) (lf 1126002723126591642) (lf 15772475619) (lf 3490121))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 8560262138234951729288) (lf 139104127639725)) (node (lf 7748434236364146507923) (lf 59926403964965) (lf 121510330671253) (lf 16980590812)) (node (lf 972865490711117960) (lf 3959840787) (lf 139103322218715) (lf 3424553)) (node (lf 106113677910169) (lf 106115691405471) (lf 1044961022799544484) (lf 3539285))) (node (node (lf 110511187435657) (lf 100617059360931) (lf 6241755149) (lf 16040943847)) (node (lf 5704687637) (lf 3154468903) (lf 6510288981) (lf 3391749)) (node (lf 2214764557) (lf 169328347742228) (lf 778331) (lf 3391797)) (node (lf 3422904355) (lf 106115624206496) (lf 9076870068535266394278) (lf 3342691))) (node (node (lf 385055) (lf 89464347790445215167578120) (lf 1513254010118275088) (lf 130857454665904)) (node (lf 1677910035) (lf 35737416622125) (lf 119311240331416) (lf 3260687)) (node (lf 4228112411) (lf 135801968320663) (lf 1013431976714764496) (lf 3350935)) (node (lf 29140078370853) (lf 125907840344261) (lf 128108608430249) (lf 3162479)))) (node (node (node (node (lf 4630618117) (lf 3473789) (lf 4630618117) (lf 4630618117)) (lf 99517145063557) (lf 99135754527527676485877768) (lf 59930565189677)) (node (lf 14027071633) (lf 10994736881380318601250) (lf 1744981) (lf 16980599003)) (node (lf 119307280507029) (lf 12953460905) (lf 6241869909) (lf 3522845)) (node (lf 35736342749209) (lf 35738356244511) (lf 57731139264581) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 123157382692916) (lf 40134925950981) (lf 40134925950981)) (lf 56628003282983) (lf 181426532859980) (lf 16980484301)) (node (lf 46730922074131) (lf 11068532859376786292748) (lf 990909030104334484) (lf 25636487262)) (node (lf 3959644179) (lf 12148170915) (lf 139103322218701) (lf 3244331)) (node (lf 123705863905425) (lf 105015911309471) (lf 61029942616135) (lf 3473751))) (node (node (lf 900803498022609028) (lf 819750800968704162) (lf 14832771277) (lf 131407344877742)) (node (lf 117110136283283) (lf 11879702699) (lf 6510288921) (lf 3482023)) (node (lf 1279039888104259596) (lf 99517749035156) (lf 14967062686) (lf 3522869)) (node (lf 11476967587) (lf 46734412161093) (lf 9076870067985174806694) (lf 3457381))) (node (node (lf 1433759) (lf 97318121824421) (lf 15101206733) (lf 679987)) (node (lf 3691175955) (lf 35737416605713) (lf 6241869851) (lf 3490065)) (node (lf 6375858207) (lf 1107986125593821334) (lf 1013431976446263456) (lf 3506497)) (node (lf 55528894308389) (lf 125907571875973) (lf 15638012073) (lf 3309935)))) (node (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 110514274869385) (lf 59930162339885)) (node (lf 1543675923) (lf 129205167038635) (lf 12544200348022960848916) (lf 2072701)) (node (lf 88520954912905) (lf 3691421747) (lf 6510321749) (lf 3178789)) (node (lf 6509830169) (lf 4362592287) (lf 13134568226422340206660) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 1572928) (lf 40134926082057) (lf 40134926082057)) (lf 10846928735012546469922) (lf 15705260236) (lf 139104127590573)) (node (lf 1677893637) (lf 792728653582860428) (lf 5570617367) (lf 3162371)) (node (lf 120407194820755) (lf 12282388627) (lf 1135030266232520908) (lf 3391789)) (node (lf 1008894837821472912) (lf 175926223028272) (lf 13208337187768711561254) (lf 3318163))) (node (node (lf 5167521805) (lf 26940786663461) (lf 13758931085) (lf 16040730801)) (node (lf 117110136283269) (lf 11745452199) (lf 48933972287513) (lf 3383707)) (node (lf 1279072873453092876) (lf 1396149973036711974) (lf 12986944728738600517664) (lf 3473719)) (node (lf 8338730055520019054755) (lf 55530236715013) (lf 57731273269289) (lf 3424615))) (node (node (lf 5435957261) (lf 1044931881915957412) (lf 14027399313) (lf 2023635)) (node (lf 100615985504407) (lf 106114751783085) (lf 16846135515) (lf 3211543)) (node (lf 12819112095) (lf 1414164371814629418) (lf 7181475939) (lf 3195205)) (node (lf 55528357404677) (lf 1026932878649892996) (lf 7449960547) (lf 3391859))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 125905424130211) (lf 1638599) (lf 16846266603)) (node (lf 5436088337) (lf 1400875) (lf 6107603027) (lf 1859795)) (node (lf 10330320810210796666888) (lf 106114751766697) (lf 16846119067) (lf 3424537)) (node (lf 12819095703) (lf 1126004372998078634) (lf 15504023779) (lf 3408201))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (lf 8412490009117514285188) (lf 8560262142083443769540) (lf 15906726061)) (node (lf 10403094675) (lf 1417261) (lf 121510599237829) (lf 208915598770268)) (node (lf 972865490711134356) (lf 3691405347) (lf 8389369941) (lf 3326247)) (node (lf 53328528744465) (lf 4228309023) (lf 130307497435301) (lf 3424597))) (node (node (node (lf 110511187370117) (lf 1867876) (lf 110511187370117) (lf 110511187370117)) (lf 100617059377319) (lf 7315497029) (lf 7449960551)) (node (lf 46732801155093) (lf 3288719399) (lf 1540282755513368598) (lf 3293443)) (node (lf 2214813717) (lf 169328347856916) (lf 6510338139) (lf 3195187)) (node (lf 2886000675) (lf 106115624206496) (lf 131407143297191) (lf 3514795))) (node (node (lf 112159850864772) (lf 57727112224777) (lf 53331750395977) (lf 130857723297968)) (node (lf 954862087250813060) (lf 16040583343) (lf 123709622395033) (lf 3162383)) (node (lf 4228128799) (lf 105015642841255) (lf 123709890961617) (lf 3440955)) (node (lf 29140078338083) (lf 11953868503918762827780) (lf 128108608659625) (lf 3211625)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 48933166948361) (lf 9224444023324234498218)) (node (lf 11879456905) (lf 58826892337187) (lf 14698586323) (lf 16577781943)) (node (lf 10330573015638421438472) (lf 12953460909) (lf 68725987057755) (lf 3244315)) (node (lf 2214846489) (lf 9224227823600260169882) (lf 15504007331) (lf 3539273))) (node (node (node (lf 22541129293829) (lf 1376296) (lf 22541129293829) (lf 22541129293829)) (lf 30239321546787) (lf 8560262142083443769480) (lf 16980484325)) (node (lf 1220629) (lf 59926672416805) (lf 990910679573217476) (lf 139105000063196)) (node (lf 1269787) (lf 92484965266054652776169490) (lf 139103053766869) (lf 3457321)) (node (lf 123705863954585) (lf 106115691372719) (lf 1062975421309026468) (lf 3359063))) (node (node (lf 110512261177481) (lf 127005338427555) (lf 7315496973) (lf 16040943791)) (node (lf 46732801122309) (lf 7449468971) (lf 5973385289) (lf 3416479)) (node (lf 6241394709) (lf 12148162724) (lf 778271) (lf 3424565)) (node (lf 6644129827) (lf 106115624206496) (lf 8781695141208057757862) (lf 3375461))) (node (node (lf 148437157003280) (lf 10920940888539839889416) (lf 1513262256791060496) (lf 129757943038128)) (node (lf 30238650343447) (lf 35737416622121) (lf 123159866572952) (lf 3293455)) (node (lf 6375596059) (lf 855784546461073558) (lf 8302034753247350751392) (lf 3375425)) (node (lf 24741763391493) (lf 112713432342661) (lf 15638241481) (lf 3211631)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506557) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229469349) (lf 99135754527527676485861384) (lf 68726792478765)) (node (lf 14027202705) (lf 96218878664867) (lf 12544200349672429731908) (lf 16980598971)) (node (lf 88520954929289) (lf 11879653521) (lf 8389369947) (lf 3359007)) (node (lf 53330676293663) (lf 4362592315) (lf 57731139264549) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 1474612) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 1794253) (lf 16980484269)) (node (lf 3556941843) (lf 11068532857727317475340) (lf 990910679573102740) (lf 25636487230)) (node (lf 6107389979) (lf 12148170899) (lf 139103053717709) (lf 3309867)) (node (lf 123708011454617) (lf 864796144299262110) (lf 61029808365607) (lf 3490135))) (node (node (lf 900812294115631236) (lf 1035923583082487970) (lf 15906513101) (lf 16040960233)) (node (lf 99516071190661) (lf 11879702695) (lf 5973286937) (lf 3514795)) (node (lf 10478164982626674442252) (lf 12148048020) (lf 1843297) (lf 3359031)) (node (lf 12013838499) (lf 55530505183301) (lf 1908841) (lf 3506533))) (node (node (lf 11678236816) (lf 92919941079177) (lf 14027432081) (lf 203416228479026)) (node (lf 10256632915856673923090) (lf 35737416572945) (lf 12765570287955625000986) (lf 3391763)) (node (lf 86441664369572614550798358) (lf 1107989974220062870) (lf 1013430876934635680) (lf 3522881)) (node (lf 55528088969221) (lf 125908377247941) (lf 1925227) (lf 3342703)))) (node (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 119311039013063) (lf 68726792233005)) (node (lf 1812127763) (lf 129205167055019) (lf 12544200349672429617172) (lf 208915598770268)) (node (lf 119307817394325) (lf 3959857203) (lf 6510321741) (lf 3211559)) (node (lf 4362346513) (lf 34638576148527) (lf 13134568226422340206628) (lf 3211601))) (node (node (node (lf 9740061028098951421956) (lf 116561655005256) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 10847144907794660253730) (lf 1679437) (lf 130307497500845)) (node (lf 3556974613) (lf 1062946280693907620) (lf 6375923735) (lf 3187075)) (node (lf 120409073901723) (lf 12550824099) (lf 1135028616763703500) (lf 3440941)) (node (lf 1008911880453079184) (lf 175926223028256) (lf 13208364209916567142438) (lf 3375457))) (node (node (lf 3020005381) (lf 22542605918217) (lf 15906611405) (lf 15906709713)) (node (lf 810731505810817156) (lf 12819226795) (lf 53332287234073) (lf 3178761)) (node (lf 1279072873855746060) (lf 1396149973036711958) (lf 12986944728738600452128) (lf 3506487)) (node (lf 1351717) (lf 55531042086981) (lf 57731139051561) (lf 3457383))) (node (node (lf 2214731785) (lf 8560081976655523119240) (lf 15101206673) (lf 2023603)) (node (lf 100615985488019) (lf 11879702701) (lf 14832853147) (lf 3227927)) (node (lf 14966595743) (lf 1414164371814629402) (lf 6778806307) (lf 3227973)) (node (lf 55528894275589) (lf 1026937276964839556) (lf 7449960491) (lf 3424627))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfa508c0f30215239602882828dc3201437047b38aba23943d94a0f8cf218d43544a0d860e0f22046c08d0032047402a4a0b868e227424c4a0988c2019a3ccc7990869281e1a3874d020d28161998354940708b41bc4a01821a26741e249ff8af6176c4ca89c50b3d27f608789fb8e9a0d1a4fcc31d06c127de297850891f30dd41b982e311f127d61b7827706a527ce345835493e30d4c4f7c68b096527b633986a513d71c2c2cf49e98b02160c42d49e78a3612624f2c31d068903ae07780eb0d89278e0fa831d0691270e1ec89c293c319d424c49df8d4a25564aa849893bb090c45c49db81e60d7a4ecc4030b79242e18682fd00ed1f5634f870b92161f52383c8070e0d1b6e36d870a8dd31ba403749d78e9a043a4eac4530cdd274e06d83508e5f12d41e984128dab1b5439749d188da01bc3ce88090dcd273e125837090df1a1433c800b014a21bc1ba82e306e5115e22b84550d61273643582728e5b201c39649cb842e0d3a4e4c21d06a9271e2f185aa936703044d9486b90d61cb23cac795086922860cd83be8f4b22843d249c58fa21caa4e1c57b0b3915662ac8108938303344dfc51d137126f62d08671093526e626c89b893770f6447149b987b2127a4d9c19d136526de10985aa936b13744d9c03d021d26c6063849a935f067408749ad862a19ba4d5c11704f526a62fa866e934f090c1b849a587ee16ba4d1c2dd03b20a92384c7c70e112686340858910be1aa24cfc3f50b59267643587068da31d3c36888130d49266e18f889293330cc41ba4897835e225a4cbc23706b926562ed823704d50606346838f091e06040a24993846e17741374991927e1aac22c8940930b14bc4c2498f818e0d323d7c81d0f5d08ae19c83a907110896112800904552636053898b89fe05124c4c09300ed261e1fb84ae930b123c25a49838b0e0fc42f285ac930308641fc85ac92ff1894332497d8c9a16342e5497b81fa01da4bcc399077925de24784ae92eb21c44064973860601da4b8c62312df16242d4496d81b212ca4b5c04707e610b24b4c3eb095d1e4618c830500ed1afe35f87910869259e18f834484770d7c1ae80f5047608e43624965881217b42034963863e0d2c4b0c7ab0d41257e4038812927f1ac435686250c6a24fa4aec4850985256e20980830821256606384dd068e19d424d4957906e07d4423495590261e9e40387a692a70e841af495187e216a24a7c58b0b5525363c9843492970cc41a846cf8d9e1e9424d49038756240a4a4c5490d7124a60be8928928f22bc1a8481b8a921b7636e881b0d71251612383b306dd0a5615882b90bf60a524a1c68709612506349893f8d2a10f249ec47909ce15da49dc8b3101924e62bd85a0926f0a0c0e98284926b091c03b4933913a126a498c29b057d24be1818282925b22741a5492b86820cfc006492985be01da493c207050124962c385a8924708241a7471390221c4a490c3c5123f23541a6491d8c5e16aa48dc30b0c6e19ba48cc56d0aee05fc0dd491786160a1248ac45b08b21aa2489c61b0d41244624884b2921f19ec2d5490d86e619e41c448f3857223cc350490b8ff22052484c3d102fa0f22483c3f10b592416121833b06e9219e43385a092070eb403b49018faa1fe43d448f7848e23dc1d788ff8cfe0dda47ec24306760dba47dc2d911f305f403b48f7875e0dba47ac301048e0a0a38ac6db0e2923ce40a87418ff21d02478c30100ed1f4640887d091df08141a748ed866a0d3a475c6370d5523a624784b091cf10bc216845307fd239636887c291931a1c2c588c90965238e242849a91c3149c352470d90161c3239ec8110e79237e06a88c691bb0cdc46dc0d106a12366183820f04f5235e31e86aa91ab21543b848d389ca034c094487d90fa1c4a468c333069d233e23c842e919b139c42248cb89ca210a464c0d30019231e24880ac8fa7201c3e948c5890a1272461c3150ccd230618a866c8b6f16dc35b47238fe61c8a45fc8b30f7d22f643887288eaf1d5c40e8702917701bc21a86e910161e4a45cc37106ea061c08047c58f8e1f1245bc55d101f203c40887c0916b0cdc06a83509147228c40d47dd900e1f723b0c6db0ec122ce40e881a91630cc41b948af866e0cd400648ad8a921572455c8210eb7201c3ad48a99042229e40387b2914b060c28448a3903a1dba3aac6db0ea91d363a688a190221c1244fc6110d411fee33b86a30ff62074406489d8dae1d4a44dc0d3092212c244cc5270d45225e0da80768de31fec33b46cb80de1b2c37848958a421572449c1ed068922460fd8344911f076412c488d8c221a92445c633043a16aa444c1f50689221e18f86a5068e1eae42b88128daf1b5c3d54885863e0d1a441c4850931220616282c303aa0a9243fc877077d21f6408877090f70efc43cc6a310ef1dc443ac811101d21ce2bd81f1046e167c2dd87cf0fb720743ed4871903a1d5a437c00d04ae02941ba486d800e002c113486b900e1dca434c15f02b2017c09a81330d8b001403786c110161ba2361c0050d8a1b0a433c75110cb1fe43ea4863863a0d1a3bbc6db0eed218640887a490bf14b429a843c90bb02bc1aa485b800a10d436188050f29216621d853e90af1b443a7485590221d32429c5eb04960a0a428c4c30cea0d7a427c5110a8a1572426c3f1095d) (ReplayFast.packedGroup 6 0x20543504ad18182149c568889895d70c3c1e84ae98c3629d2573c2e504a91e963d2810a95cb1674338849695c7162c44549b58182066c4da4ae1890e144c567cacf0d45238e26888e295bf2b4434f4add86620d4a56dc4d11105297e1d08a5e95b31d944094ad78f4e1f4c2d2859d03be19c41ab80af09352b5626d89e695a7124c19b868c95a3204c3d3849e959f204c3d38496959b161c4454acb8912126a1cac57d14e9058e1ca8163077d2b26195857f0de92b1e16882cb04d5058e0b1837e958b0b2c3c94ac38c8e16e2560c6710b792afe3ca857f0d852af6177839b07792aee2f48ab98d1e163c12885cc956f08741a74ab585ee22ea554caa906f91fae1d086b685f71d1417d46218c4210d43f54ab385ee06941e24a9f8afe2a7a558c039021d2a4e1e88a9307952abe0d286d295132a240864aad8bde0fea555c03103ee09ca0e1c273038609c2544ca8904e12aa619686c2954f06a41df4aa58c5e1aa2179c2f304e52a8e01b8199021d2a861d383a50dd12a7e0f2859e953b068c1df416782ce05a435c4a9b84360d5a54cc93f10952a5e0d48a95872e29dc45183be95270ec43c84a91863e295a547c5490d69150624286f487db0fb42a04a8d872e22824d8c5a10fb21f5c3aa86d7069219d44d84a8b87a20f2c1d8890a951308b40748378950f23541de4a85818e2a0e44288550ee20e5c1df4a8183da248253fc39b073a1b4a53dc57b0bb6167a4d9c0c10a3a29ec4d94a7d8fb2168253dc70510c226e231dc63b0c5210f253cc76f116629de1cb894894eb07c42cf4a7386e20dd40c38101814a0402538c3f50b5129be198834e94db1ad445484c08a330f642d0450d8a1a14643cc47838da61e0c202455981e6121426d874b0ea61ebc38486d70ab129ae11b8a698af616f22acca550ab212624dec5df07b226f2533c54314a91f2e0c1818b0a11152e3e583488a8f151c2a588ba83a30a342c181d094cb0bcc02d82b894c71d644ed4a618912126252fc32513b629763ad88211291296e45586b694b327dc4184a57818e0d1a4ffc5ff00de1fd432549f78c6e1ac240ec5ff000b001439b82928d8f0bc41de41ef8196017c1ed803503de1b1a3fcc23310390e7e1cf87f8929b0a24362481d845e03aa408c1f113fd202e01e880781e6201a404c75f0e8e1312403c10b0e0621c44a9480581e60422401c5ad0b56116c1fd4801851a0df23ffc99d021d1b9e02d846b0dcd1ff60f882728ff30c94119835c8fdb1a0c258430986720a6c101824303ba19ec1ba837101fa0ecc03b804b061209ea3f4c3a90fda0f1c17e890b01fa1fa23f6c307078d1fa619c836f06e619e434783870536095a3efc31d0f2e0d1c3e5c8550eb11f1e19083230d851ef634d871d07111eee2be86f08f6f0d0424880f9027602b23cdc68b09691e5e18e835e8ba70c741ae45cf8b9e19ec2e9471d82820032100c6bd0d861c743ca861904011e36313843c8edb1a544fb46c98eda1b2239cc76d0e711c9e3b68726886b1ef421a406f8f7a01ba002c7bd00090cbe402832e8b0b20142c2478b900a1fa2390c8050e411bfe40286fe8f0720143c146f390161bca3c4c80b12991b0640586c08efb202c3be46e590161b9236cc8090db11e0640487ec8ef320243c040a38ef2028a00bc779002d1cce3bc87328e871de43a146f7900e1bda3b2c8070f111bd640886f48dd7204437546c790221b1a3a4c8110ec911463e384508ddf1f1c37746e78f8e1b9a3a3c7c70f6d1c6e3e3878c8d9b1fe436647178ff21f7a37dc7f90f1513de40e84f683a320740e84177903a05da33bc8010ced1be640186768def1ffc33b46f58ffa19da2c2c7cb0b0913de3dd84f688a31e6c22844358f2e10d2197c749065d1bce3a3832e83a31c6c0e841778e2e05da051c6fb01451bbe37c80a28dd71bdc05140898de60222373c6f5011101be377806e8db31b9c03746d38dd601ba00bc6d9002d1b3636980168d8f1b3400b40058d8e0012364c6c900091036269840c936713644d948738bb621ca52ac4d114a9243619c890c942b17d450a49f7891e27da4b5c4e512d5251619c894492a70c944a94923866a248a447c2dd111d295624280f309850e2e1c5806e8ddb149c3764a5386460c840f986c28d831b040024a51846e09ba47dc37f0ed71de43b54763903a1d8a049c09311f5293e339859e8de3207437842ff86220bfc03b47cd800a1614364876d0f99293614d83868fdf03e424980ac8f2710d4325879310161fba525c4e708f215ba4f0c9e1068d292622f84610585291e3d5834c92ab25543514a45801e1b0a521c3390d320a741c34a4188aa117c3354a3f8c6616c251ec1db0d1928ee2a7854d1175257e1168282881b156c20684c08fe701cc03883b88ddb03344af438b8fe61bb21c2c38b0d0a0e1251cc31d132d28de27e84ff071128d60c683cc946700742d6493586e60dc407e8934946303ec0914a2f8cda19bc22f8603087928b601280e494570e44514c6450d6d289e22c8455084d28961d883af00ed288e4f686d10689288618e889291e30c4c4784a1f8872216250ec485098915062f785a88a77150421b853a92bf0d1c3a7c74f12be1a8a50dc5870b12195250cc2190b55285e14d81dc942b0c5c027828294270c7c1a545458916151426046bd90121af4002477f900a)) (q (ReplayFast.packedGroup 6 0x304629585310879303e1ee81ff0b4127ee26b89fb021130362bd85d90b3d2f361d5838d03aa0a8a3dec1410682002c003843b0f7a2f341c64c0b84961a3c58d496f97de09f4101800c8be70fc42f9896e9637179c58d4bab975601541404c098672091c1d9837094d3176453449dd80162772603c7af098114662ec857b0a313016235856093b317642bd89d898071f442d04c0187ae0f7442d4bff86ea061c1b846778e8e19da5e7c485179d2ff63a387d695cb1a9440987a70fa62b925fdc1fb069527ce24889f317f3081410a800c97ef21d43514bf5896612c41e9850b0faa16725f9c4b3096211641fe4bf183be0d4a5f7c27d00360a0a4eec33b13b92fb61088284934f0cec4d34beb84960dd25ecc31f018e146c5ec4be9838e08f25f3c39b0c921ada5f2c21905092f8e22d866e8fbb068c28e87dc91df0cd44774be1874225225e7c0c1179d2f7e0608bdd8a4e255247fc69711fd2f6e22d83fe977b2ef440f4bd98e9e0d2a5ebc81f17ab21d434f4bd3896203540064bd19026244a5e7c52713bd2f3616f82a297971d545094bc987520f225e3c4850182149c30d89de916f152445b47dd8fba15725e2c51d117d2f0e07983a1178329741b24bbb867a28945dd8076977f180c32a48b78a42067445b4bbd90ea244a1b2c32507420d925ddc0ff06e52ee60288284976f013c1424b9d83522e725dac58d0c9a17525d9c325132e25d43514bb1867609441ba44f780ae04aa264c127003204aa0b6c8b30f5e153427b84c90d7205b407b4baf803a0ffa5d6c52715b526c626e85df13612eae13e808f05012ea62a48ba783462e9629088b697470864103800c8847108c20348ff86660e221b7c8ff06dd039e20184d30a92039c3388a6c974305e44c44b9f8c6a189421e4b9d807a137c08748ed841a23b25cdc3f313e12afe24d86710b390dde2be8abe86270c4c1808a2500ee03f41bb4b9981f6234a4f5c9eb12252e5e28b86a296b70d341a280b701920c8435186c30d42145c2948b5a972b142c3584afb8d1e2bea3bdc6bd0ef60f9a5c9c0fd02552e46096817b02512e3e1258283025a04a40bd8972971b12c425780af07a6219c1a64b8b816e0d1a5c4c1eb0d852e1e2f18924959b178c56642a5858a0af431382a4970b0c5413e4b838c9a16342e64b8181f2048a4dbc5870c6626da041c08300fe1582560cac1098124ee49d86b696ff0b8c1e44b7d8c2e1a825bdc51b09b627823efc0f3017e1f7a5bcc39107912dde2a786b896eb08cc11786c488a70c3c31985a90b5619bc10f845307f52dce2ee8b0381e6135c2018b73098a19d43388361160616f25b9c7b90f6a1d8438b83610ce616f25b8c3270dd12dbe27c8a2e96db0d845b5c675098922fe35c88bf0ab92da613888bd06c502d605a80c50d81097611b8399063a174c12e87591032209c42a86a10d461adc35c88891126112c32384f30c41097618e87770eaa1d8412e83bc94b717442e5822d0c8a296c2e94b638a8a2d8c3514b678cfa12ca12ec35d04ba0d125b2c39114692d8e43a87b096c31c5c3d44b5f817e066c4ebc9d70699030e1a6834501861f1a5aec6e90da61b043e380b3068d293e527834493c3031c351881910261d543d389e096b7184c3ca49b187b226c25acc6e903e6078c19186c0926724cc1a64b5787360e7445d4a53869a294c1a349e7890a031c4f348b7916e1a8a4cec3bf133a0432407c80f0d452d5600c8025050122560ce889496a7184c35047dd8fba1f025a8c93b0d41027604e80f6969f1bfc07b4b4d85c6062c1db4b4b81b6087458a4b498a421a8a43fc6a1073221fa5a3c30b04f91f863f084c6968b1be437887550f4620341a5849d0b361a92514c8b314512d0e22c83fe9683083c1a74b2d965a16a259fc8b3151d2cf624284c096770364259801d02512ce61f9896c966f03cc26a89db0cea130a59ac6710b452cce337866505b61952598c66f0cca0b6c50d4a7b83ea29ea40dc81b0edd2cbe20084c6965b00a41fd425f8bb215ec12f4b2b880616e2444c31d11111f76430849884bf1ec43da87d10df61c5c2d0841304be16f2073c5b90fba208454740e381c6001c0734b298d261aaa3abc3610eae042a593c51d164b121424c84c110c21ec22acc0c70ab2278a480c901092d26c606389b096471bc43a54b218b1608344834b1f833a042258ec62f0d56264434085a88fc31d1c3f04b1586a627c419b833516292c6e2c385d0939b27341e24b198d1612c248ec5f112392c5e27284b2962b0fe40064197832e0efa589c89d068d26e61ec85df137224042d24b1185ba2c42526c33f14992c460ec82a292e70c5c4b9435f863a0e641af4b0f841e2342586c20f14dd256642a886112b1038601280e096170cc41b849b183ea26c4339867112660d22372c15902be05b403286e50dd126c60fa89b09613067426d88ad0a3a030458448058a3a03044028ada96131f044308ada900b136c3d686db033a2012583c47908612c1611b89970b7e2c0e38b875c960319fc34485cb0baa17b457fc1db04a92bf601880bd021d2bee512837106e6094c4bd43958c2a0e5257cc48b091a216a150c2a103b92bde19d833d00192bd607880ed0d890c9e19383290d812bce1f885ad15e31a1c25947b389b61ecc52a4aef8e0e1f0a576c30f07992056574861b10ca) (q (ReplayFast.packedGroup 6 0x1d5438b834b14d2077c48e88468d7f10d435f87450e4a1b7c17c8cef0b7a1cbc11e80af03ce0d2a677c5d70bb219a431788468e5f0d642de822d047a0dd4000867d007e1cba427c1a30a92100c42784c68e1b068c2a484030e1a209c41287770e8e1f141df8197098e13046028cee8e1b068c2a4840319fa131c2a284c1129212341ce839b151e03dc32386fd0e021c343c4838b0272147c02e844302b61c543e44cfd83461524427c7b90f5e1ddc3df83bf032e213c6028443073622ec3238a8e99f7285403b4ccf892a333a67bc243001911ae235883c920315ec1ec89010b4111ae422846b19ee33e642180db129533de235833109961524242835119eb02bc3ee4cf39646259a12fc3d904bd33c634b86aa952b2a5441d4cc985e23322677c48d169f2d3c53f4ced85ea0f124b2c2e712c933ae17883c499d333644a548838a3a03344414ce78a92092c34789490d6a0e4432283710d122592602c1a11809339617b8a7e99c706440cf86d299c330946204197873a065a59ec5491679335e19180f6988331041a24cd188b233425d8c68f176133465c3862f07f600a44e3495d99a20cc434784cb108a20f40d18cd71196152428e855d0f7e1ebc4ae80e91332094466fccd906a1335e668833119ae274c4214cdd80e205f40918cdb8036015a66cc0d101ae003266bc49509d13356043884a99a71c2c2d24cd188d620f466884e50237101c125868f0bd61744344837517fe046c6504cd1908a333e2658ac78a9232e2499c1f507b224ca435c793157a21ac5634ccd98761e4c35a4cc998520ef2235c8450a9220dc41e882f0996068c65c84e510822e942358cc9199720ec53cc39714f22a72235c54908d5332666387750f8a15742858c80998f20c442583bf198b0e445218c21190111ae0d182f103da0f14490876f0ee21dd406488b310aa1f1444985610d721f1c2358a7e997320dc421848519712a061788a8099870d4c10a8bf29983092c198858f040a0b7a65ac8ef06a232d41a74ca78b1e329a65fc01b005210aa64ac00b192932f606a80dd001932ee209895b007d32e606687dc996f009c2d64ca38496328c57b837492db0fe44b6431384960c4a65ac025001932ce18c866e98a32bdc628800c99630fe410f85ae995f06cc0d68076995b12cc655c01d17e5308e6118830995318c4311843c994325cc42949a786ea0dbc6508af692ef269c1b8800d0d162d541f984b28c7f199404bc0970ccd18ae2d7863f0c5610f42958976994f09442e849278486249a41fc4cd09a620fa021c04302593296026807699470114125836f06ea327c5aa80930245328602284c90252024c012827a958b2d4c56249658baa25942e64c9f84962fbc57b441b8962106c25a4c9d8b5a326e1fb843c99330c6423e8a2e992f1ab4624852f0879325612888b8992718d42398664992308b41c8836e991f074c12a4c8d8bf61882645c5870c662542644ca370879321e1e984b6990b1a6c21e4c83895e009c2584c218a5e14dc21e40918122025c14145038a061a323a7c74f068916362c686991841110e2ae84430ac1320642588310d2e18dc35749cb8662272a63fc3d5092d31f6089827a97e317542eb857917e2167a63dc403098125664ac881e98f3110c45d4bcd979a0e22620cc41069931de106822118eb12440064c73890a15243ee474d82161d344f141d983b20952638ca3b0d6931be07484c698db191c3104c2b873230aa635c0fb06e931a60f6834c98cf010437086d298cb08745024c63846e0d8a623c325188d318653780e11295317e2a4894916ca157262ec697070d316e0fa826e98b30c741cc835c98af17c410b8b8490ef25e443b86a08243048400c805298ab0ef443b891298a71b5c3984a87950e0d32628c25106e1313e3a681088d7b1af436f49a5818e20aa19fc245067d082e105863f13493136315863f0879312e05f819b12413126355845f0d59311e1d0835c988b0ccc1a84c43878a0efc1a6834505ee29fc620c0c90f8d1e6e1fc879a93a317bc4e84c3f83f21f1a5e8c85717a123ce30d81f111e530f6106835498771ae416986b49873069c01b810c986f01bc3fa429f87560a7c1c34c358c360f645724aad8b5e16ac22c8aac985f186c0fd8c2e9867186c3524c318c4616aa617c6d1142530b631286aa98572a9c614c6dd0edd309e3aa80c292ab149c24284cf12a90b7e5ff837103ba0b7c1db4c2583e6078c361433f867e163c1018a168ffb177c3fe4c238c721e32610c29d0c4e19343074c1f8a3a033424284cd1415307634c8609071d274634385a88b23012c09142a18b220a82043c51b0d4620344598a8f099a1ebc242854910261e9c24b88170f8a10344a482d312ba05c42ae855b010e11044e8416d891605b25c7c5eb171d26de2f189b68dcf068437349e789b6279a0e8c32b03a121be003886e8f7b1a6c3de49c38bb2270a4e3c587138d0a8619f82a087db18c41f64b878c5e2e1a3dbc0d30f6d2dc62738b06806300dc0188b708a970c74063854b06c1306e27c855496c315ec2428403099e0f642de8b61093530662678403090a15ec2ec83d90b421f3c3eb87af0e361b5c2628413093603a401680af0251305e06b821506a530561f884b2976718b43554b1f81e6135458f439387262eca5b9c23716e5304e01d80350d89) (ReplayFast.packedGroup 6 0x2e2e1918b8a999f01b441588451086136c0d48ccf0f4e1f0c4564ccf818e2b6a665c5f90f2933263878138998f186c3684c7787e2260c63b84b29627036446440bb81762c4c5654cc58c3621fa661c39910e222cc2db879709761ae21f0c3e10196127211dc32704751bb618e86ec8b6f0c741cc887111661bc42db8c5899730cdc0688352992328641fd4bd197a22242637c217162931462f3884898870d4c10b8cc298530a741614c178fa61e9c59a849697232e4441b4c058bd621225c5c0bb17152e464778cd9160b0d5c1a8833717f12b2e05d8aca82532e4408181289583100c5824823904a208c3a387171277134c2ee840315810e4e1cc83930d46192c49d4183870e060c1c64ba78a5e326a2d8c3f50b61298605d8a608307060c0a24a9b81ae2a6a455cc4711561ae25c5c489141501f62b1807d02ad1d1611b8c4685f301bc3a282f892630824498436983ee0da2573c21906a901b6422883d00da20e41cc881b15392b1e0a5849694ef0bdc0cf83c292ef0334431496580460ff24afc2f118a923ae3bb86c691b71a5c47548d3909222fe2ee88408f6f17442e581d315cd17b631e8cf08a2319141f2c22d0b9d0da61f285a0850708cc3c9421984420834006419797e600a425940a183f60d32036c83d00da0cc40cb821901420a0c028804501b60d4c102821718ea2fca141c19700da0cc446d8283108902860368331032e0864050836901b60d4c60b820500190da610c819700da21140508283837e15241988bf910860d4c2428cf4837f133442141a3842e17c41a980d71005028606880fb025101b6422883d00da065c10c884b014224e467340a1909610242a481a3169214845d3881709a61f14420855f00a211942fa842e80db20f410c819700da1a3c12589a701f615240d187b70142134c42080510bda25dc141839105d230a41e040a18a921a3c12589a701f602843df855d0a1606fc1b88c510d16320a0dfc55d0a161a3c12589a701fa3284025811300ee250c4b240a19166339a036c19704320da433e8409106e21242a487b700da210405080fb01fa01444af40a180a2234c59d812b001a23f40be88bf037d01b61ac810509a60284288806d1075257e2fa897312d62b1a41fc20704f50da610c8197107e01444af840903462e2c07d80fd180a20ec1cb8a77104e1ddc1e082e90bea0da2602cc0900ee22fe2fa88be97170144482812911a62d6606c800c86d30da4563c93700191ede3db8842907f065c1ac8105106e20fc5638849108220ec26980a0958f212442084d30a2201b6074806c907f20fc5634b4f8c5e1aaa54ac52712bb224c40c86a2928b0c7c679451f8f5e31bc28f47e193b2134c20187e0917f11f42174197908a065c41e47ed850e077239ac7ed0d59065e0cb88490e6a0cc44e9854906621a3c42181a30a3a1334242855d0f7e1ebc45984c301d20dcc1c889488e6b20bc41b895f034622fc4258735152922fe5a4881911271ddc3aa89448e6b152441b81a3117e1dc442a876f11661a741bd87dd0e6a20c466289488e6b1cd442a873d05e207b46648893073629fc190805b0529065e0cb8844928b1dec3eecce106462e2a3bdcabd19c60efc67283c4832f20f40cb8cca8e1b0884106812701f600320cbc7dd0e1a02bc06d80d901a620bc41b800d03462514425852116922fdc40c87710eaa0f1455e819712b91c3619c87dd04321dec42583510e192c9e2bd85db15d1213e1f885ef084d1c36417837b06b2041441b81a30e1a2d2442088190eee1d5462181df109e255a3bdc219067220bc1bd87dd092a04141a881a3117e1dc43ba88550fa21f143bd47dd964e02bc4218549099a12143ee4b27964e252c41b4b278686257e42185490f6d25761a6834705ee2d624a2c837015e2a04418829b06721a5c526838d076a26343564939903e21d45a4470d89a61c323bdc8430ef617742ed8841128a211a3bdc843106e0d6449c84d31082251442389570af629ec1a683450b4202dc0648321088e1dea4a2c3f1130a12cc31d89d09273068c2a4870d0aba210428584b707a60fc44238957127122fe34e8ceb198d213e2f78af28f6f133465c472f8dee1d9a38fc57b108d0da607e805112e60a0c142836b06d232fc23e89348dbf03345934219843221122a2c6c10e3e08f228fc8b30a3d11ae0438842843308642a2846a8d7f33641a94545929623bc66c4219843220f228fc7af0fb6130433886b9192216f210cc95d0996333c41b88491196210410c80e90a23100c2a484c7114e208442742198a92132c10c8ba710950866421895d1092232c420846b09960d6408280a100da20ea050c1a30a92100c1cb8a77063e22fc41388251046147c28887770ed61d1c3e2871707820dfc26384c1180a04cc04f8671043101b60d1854908060d640828339128a0284413882510461ddc3aa871b0e8e1f1438b84c70a8a1304602855d0ac2110c33a8671091a142c232806d07820e745a7406d8806096c1ac810505d20864036816100ee012c36f86450c8e1afa36fc40301ce17042eb895e843303dc37e87010f120e2c32382c70b8102864a283390a92100c1ac8105109e25241c8839d073623f41b78373045a19ec0508701071601e460280770f7e1edc3ed800d14d2211c10c891c8143100c04e80f70142123426087b90f6a)))) (q (q (ReplayFast.packedGroup 6 0x325259cc4e5167125962f18c8a8b2306cc2c8420b8b16082a22ec68f194d0b7622e896483b30b740ec4c73906231cc41b4cf58d1e2122679c19f0789004e3aa871518820d1c0aa80130f8d292619c83910d3a252c524834e8d7f0e441cb8399107620e4199868f06e60dc407d825104321afa61fc5230c321a7a4acc6b707a625624ddc4cf10c622744dd47c396fa1e243ca8c3f0e96215c459877317ce0efc0ca87c294af0c7452b4cef899e26ea11ec721047933a624286f08a8315ec19289970a821d623cfc79f08dd339629a86410d612da640688190f5e22cc3bb8b6117ce1adc1df8647034a28ea501ca030b811e3e3a786a30ce6204c3e985a08de728ec26141c98f1e209c20984bf0d7107163bb873315662af437486f3038a07241374ac58dea1fec37b8771103e148c40983bd158a1ada428c0f3007a0bc4363887716d233943b7861f0c2e08cc43887af14762142557c21b1409112626e8448936b065455744498336149c22489b4991b0df40e3823e84e300f41384a6b86fa323435046dd87321dbc43887db0dba318c25f8a6a99cf0ccc55b4ce5834a00e45004cd7833621ea660c0cd12a93286123827514f9245648a83fe94fb19b433786250ca907f602f81fd0066005c53e4c918662085c1a98c7f815e25525dbc5f512e62edc03b4b5596aa2eaa63dc21712390ab61ec857b0e921f44156837c97f3092c2f5868f16aa2bdc1ba8bff022632825a6c93f0a6a14b4563c43d173e2ca255fc897025a049c02580f900ed270e2ce8abf0ce619c4563837e855b270c15685a0959f244c30d88130fa6270a534c04b025928a6022800c8e4719e433d85f10c5e2ab448a8c908e0315ec201848506b21f6c45986f1145229a45f383210e021c8c11e4ac39092102c2eb85d9108e18bc55689a114320fec21c847516652ab62f8862f134216a2367c54f0a9a12143c48a3b0dfa256c04e86cf0f0d28a624283590f5e147c3788a1d0a9e335a507c8491082283c34783310a2a0d4c1298c6b0431283e068821914dd15e610d8209001914562738897024e04b407e8ca485bf0b7c1dd833110921a3c125837501f62fe44a588d11982336216fc40b06620eec28a88490d1e0b7c6228353043203ec4cc8aad06e50b7e2c3868f0662034466c821904a2234416f4515909220bc423833118e620c40f882f10bbe0f642058407090a133c50785a1072a16942bc86730c3a28a4622883b0a2a1e8c3d6876311661ddc1be86b70d7229dc1678a3a8a2b177c1ec85a1137a125c06580b90a2a0dda514c4cf0d1e02bc66c89bb04a21e8c51485d4955b337412983b6941f1f643eb87770dae0f0424d814f092d11a62938ace823f067c08f42d991ba086216ac56d0aea14d42968897087a2e7c32786930cd60b5c16c82d506e219ec307411f85ea0f0208ac84707b217642bd8485099e100c08a835303be168448087cf0a4a14543ed8ac30f11045626780af19b226ec54281c10f4608f44598be681131b8c31789a1081612541dd808901ae034408a82190b5e2ab41fd843708ea15b42bb81af0aa902261988c73106220bc1788471081631141a981df0432088404d80fb00ba0eec394876f07820634091802d00ae09b40398071045a0edc1b7405d8806133c24283590f5e22cc28f84c50d6e2f9c2a6854f01ee191c37e87010dfe1e241c58ce300ba11a41ea803b12b61d9404441158c5e268419880d701a2045408f821911a216bc55683fb141e11d44cc8373169a15ca639c92319bd233e2fa88ce97af2104571c4e70f4301442fa8479081210ba0d1c21706a633642c581a288e317744174451866221042f78471106216cc4068819102e22cc3bb86b717ce191c228470d8e1a0d4a238c21d15c61afa228ca770a4e1ae4371884108f2139c2ab82f10782059c36587a108e2102451d84270c3e018c1e98450954f149c53b8aa6973b1a8440987d31386211a3a3c8250e8e2d8624284cf18f5247631789a112392a9e2428a3b099e31fa542c5d916c129264258cd90d2e07541c34a4197f220ba4e7c47909ce109a4a7c57b0bb629d2440c935009606d4096440f881e127243ec68f139d20d600c8027160d206e5378831041233a23e1c1a50dd11c4e106894e8dc72114032c3bb092a01922b1c66d0cde19143088bd70d6d14e645486b885c318cc33741578b8e19a2032c06519a901f6524846114820b844404065908a14740328ce710360e5c1cc8391106a20e441d88ff02ae20bc178807c82af0cc462280a7196901f647f812f035203041e2887d02b1019640d839700ca142c672406599ce06a440d839b073a0e5c1cc839109b620d441c883b10621a5c47f86ad025e13fc29c843f01822c34417815700ca2a8c38287070e261f0c03e40658d961b643d086e308da01942b14157818206a426d84491739019636d871515fa01940ab481b90362a9c67346e585c21952224c0c10e0a1c1c38988610ee6057c24f83c5077e2af4559801508920bc4372483599ce2a1441a84db018231ca673c06d10552a16542883c8107020c086487b8a4e21ea668c22d005a09fa667caa519a22e1a61fca57187e263a316c62d053a0afa3b4c7410ed11abe32086ae8ac71f242b14a8590862a14036884510562dec4254a8580da20ac4218ccf0a1621140d48a8519cb20ec670c6970d59) (q (ReplayFast.packedGroup 6 0x1bb441c4329908e097c2d98843077620ac03683290f4220ac00a883704b6211c42083d9173a2b3c3098c19099e07fc0f580bb15c20802194c82b108e097c00a883704b6210c1dd806d0aae132c27388410bb20f645ce870108062b8430c86130f0a10444ad87890f3d097e4158015106e0eec0368843105e07d412f85db0af616cc16a884b05be1d4436a886514f6168430883d307b2210400a8837077620ac036884308f210242428429005a011c026827305d20bc4418894510761ac4672852d141230a421e42df819a0d3216ac015106e2a54421425f8bb615ec26584e71082100c1ec848504be16844808b610f9e1f5c2a6854f0fb61c6c4ec85b90822256c11a864718f108f611e8794855b0ab4351850b0d4218645a98913063e15ec5cb87950e420b543e78c0f05be07ac1008af9026a23ec37c42df8f9e1d2c50985a1015e321a16ac7630fb622cc1be89d917ce2fa2156c31f0af6203440987630fb622cc37887d306fa27645f3848d181e071c2a2423f83ea224c40c88270d422e5c35b861916a621aa021c0d90085068e44987d91032209c53d8b5316b61ae45f3861910ae28ec3b98a7682c71a641c7415d8b12188c4a84015868600541dd882b1086036c03684e302ba068c425415d90560d0c00a88430776057441c806d09c60e6406d8163105e31bc1dd806d09c6036c41789f30962142c423823b025a1a8c0c68569101a206445987770d6e0f0432282e90ac619ac2eb85eb109218442bd8bf482c720ac1a180151086036c1dd815d107201b4271839902c6211c58a8b4b043220c444d86c70a1621e20b1c15d077620ac1a180151086036c41c806d09c60e644af8831047e21240b1868b092215e41a94163873212c4285852b0a621a8c21e880d103217dc2c687630eee20ec55e8a77064a0e4c0b18c36847f0e642ed86dd157a25e41df82f7031a049c0748c630eb21d6c43a882116a61a8435186b902ce186427988ba847701440228bf2834714cc39a4191973e1aa20aec343002a33e4415414d8bb615ec2d0870b0d45035e06b822106a504560378725090a08fc0e586f6813b02b433e88f8802b0054020884a81131214397405d864a21c43b188b3188e0df435b82d10bfe323432587270fed01065a686e2802b005441d805d10720104044832510f622640c8819f101a2064438876311661ddc623837d0d6e25e416389fe8113017441c80410111005602e883900820dec04e85b310f6149c44c8191033e203440c881311661ddc38a87a70d6e25e4165838b00de1ba438887f50c9610cc2fe84850ff60ca419381390196127400a815c813b2124044c87b0a4e22640c8819f101a204c43888b30f4e1adc35c8be70c8e1ba4242823b07c228ea02ec82b106e0104198809d1076068c0a68c73109220ac19883590dc6125402e825b17ae31ec56180890e8e1ae2044c84707b2100c26784851056153c044876f0ee21d8c3d788b310c21f444e18a1d17ce125c22586150d9d02261de83bf023e0bb467186e90e42045202ec82b06621b8c41786c70ede22cc35c854300ba210423c84e705a9017641786c70ee21dbc178882b011211c4423805d065a0ab20d1c3310dc60eec2d9868f05be21042f484e7034626641b88bff01f60edc1738ab919b20034023835300522c1a0d1c25104a6336428a414d906e0104425884910560cc4371887b1132068c0cf880d1032204c41788b30eee1e9c3e986b70d722f9c3238aa714761144423857b0bb60f7c30c859c813b1b8c04e8b4d1095027641588370dc6010424a814d076a0ecc44b809d0b660b7c50788410bd2139c6528515160e035c1ff843708b21554525409d808220dc415814d07660ed403b86e3109201e4198887b0a4e22640d1809d0322203440c8813105e20c445987770f4e339c35b86b917ce211c3238aa7118a21040578514829b0cc4371881b029a16cc43e82df105e283c1788c55108d053640d809d866222640d1881911d620ba020c83707220e5c41d882b073220e440d83331492212c44c88190eee1d0c399809d10fa1afc347882f108e0dc43bd82f10c3623cc0f8822d0dc20f14532805f029a09a44aa8040813b0e5c41d8399107220ac524884b1132204c3e987a710321ddc40687af0a4e206c19984850dc60e744248409034620bc3bd82f1164e12e437f83c5108e2d8404e818d1082132c23c85ef084e0f4c24e80af0e19068e2428bd7099e2f5c24a846915c60f640d188468973226440c877709721dea04ec48517ba027426144b99132204c3d3880d0fb6149c24286e3073a0e6435985bb099612e4267884108f21c7c21383d3093a02e406586c30b0608c42e0471f8bae17bc38f85b88b771bfc44c880d0fb61ebc242882b17ba11a405c80cb013a0f4c3618a1d0b0608c420185bb1082175c4e74cff8d1e092c1bc4a81906e20bc540883097d71a3c5f54cfd8a162b6a66ec8b30d6d32de1aa8ca7996e200a651c579140932361928c8d188d32863de8218918b153445d83df11892e464178b9110552d8e13c8b6283fb02f40fe49018bb224022f3c68f0bcd220e2668882967b133459e4c8b8d1e322a156c5d905592d8e1258ca083fb0f740fe450f8a1e2d8a08dc4e7023522ae1d088aa8dbf133436f4c95830e33722f3c5e7194502ee19180ba86271a3c1894c8b8676) (ReplayFast.packedGroup 6 0xecc44b8077009604ac096836b015e0364543800d05d220fa0b6c3bb00da138c44d816d015e0364543800d05d2090c1038c7d11f9067e406881911661ddc3aa8be7077e3104671416d963205b208fc6a30a522e5c18f876311660dfc1be86b90d6e2f9c0a585ff14d628ec50988d5023d059e44b8abf145204b2042c15b1096005441b8847010a20e418e89e50e9e1d2c42b85170a5221c445987731026174c1af86b90d6e0efc5a982d102e603de0cf88ba810b211c0ad803b1082212c00a883710560eec0368359022a176420180f70a2e14a40b38b5316b61d2c42b88b30ee61ae45f383bd077e021451d41a381b212da0adc841072200ec1cb883b10560e6441c833910fa21242018015106e212c1dd806d007e138c0d1815b0a16226c0b680d9001a23f408985f1124d05b627188810cfa12c20adc39b073a0e641cb86a30e9e203440c832106461ddc3aa8715069a3104064870f14fe338c36083c50dfa01ec0b6813902b5068e420839100760e5c41d882b073220e419c887d1092100c00a883710960eec036803f09c6211c2bd85d901ee142c28b852902ce2d4c5ab8079126a19f45c641678bb215ec406881910261f6c3aa87d30b7231046658c0c81ef1a8c3c7874f101a0f5c1ee8321064627b43e386c10c261e5437e816c8077212c00a8837105e00ec07b81259126206441386a10d462e5c35b844b0bf21e543ee88570ee61b1c31040f7807620bc42588410bbe005441b81a3047d00ee00a8837109620bc44988190d42184409285290a2e20ac01f80f7077601b4271850b1136164c420839910720e6c1ce840704be212446981670b0200ea12fc5870bc6271c2d4845d039f00a40064167802a20dc425882f1126206435087e3024a14a428b80f70b2621041cd839d1092234c20185b90c8e00ee31082f10075049600a882f106e257442540f7802a20bc420884b106e211c4ae85df07360e7444985170a5220645a98ab500772e5c45d803b033e273201fc015106e0eec415806d108600fc092884b0c5e268407b81df123a16bc4e3882f07a621240f681f3106217b441d8397063e0334442874b0ea61d543b186d706fe04dc09a81670df2127429289e882cf121442140f7824a212c01f8843002a20dc1dd882b00da18bc16f874b116603dc27385ef08f219bc33282db0c8a225c2ba85430d6903de092884b007e0eec415806d0c5e268407b85f1123a2ab450c872307f610e423a866f166609d42038b1a81ef005441b882b077601b4421812510960b7c3a58871007e18bc4d0882f02ce03dc41c8a391092178c4e38ccf0cf2101c3db40f782ce210400a88371086049442582df0e961ebc3b1803f0c5e164c1ac825f0ce609fc28586a90d261a5434b843d107610fc1bf837d099e13d430081cf0f2a1bfc2c28b610806153c50e813501ed09fe42088430ce21d4c36b874b0f5e133c5c5849707a60f541ed8b8710922d842a689e884bf005441b8843024a212c01f862f04be142c3548697107609ae242894484bf210400a883710860b7c3a986d7090a133c066849882cf210400a88371086049442582df0ea21b543a986d7007e0e5c41d85ed0d2e20c46678aa505e22124469850b019a09cc1358035007608c453f86c30912103c53041259056005441b83bb00da210c01f812502ae17bc27386ed10720b544178051119e249c00680fb0bce10220abc5ef008e0fd45b84125802a20dc4218cc11081046e0fc8b7d055e1e541de87c70dea1dc205dc6b30b7100fe1dd882b00da00fc4248125105e17ac05d811b09ce11e412f86650cda2e7c4b9852d035e24f208dc015106e210c41583bb00da00fc092882f022a20e41c98846822b21242f58cf517f2046c1258b8f0652269a05dc843007e2124092882f0bd6211c00a8837077620ac036884b076e20e41cc831d0782077c0fd883106160454308859907be166c42080bb00a211e4467815704fd045618e83990d4221dc43f880d1026021443888b30ba6059c163811487bf210c423803f109620ac00a8837077601b4092882f076e20e41cc831d07b212142678ae1158902ee00a883703fe132c05d8ae1090a2b142cc859706ee148c57243b790922fe408d8b8f00a20eda1e0c399063a27943a7874b10ae144c291887111661dcc40985d30d6e25e45a982c70f250ede4248cf517f2092c1db8b8f022e269a1dbc8490bd62fe408d8b8f024e0ca602280fb080e11740064125807e21244238843002a20dc1dd882b00da07d416a884b05be215c3b981251082139c23c85e904be19945cf86370a5a20c449e818d19d5097e3268651112e217c2bb4125908e005441b884303ea0b7c3a986d7019a33ba01fc847002a20dc1dd882b00da16cc2bd825f0652212c01f8839076e0f0402885f508f22c1c48d83d3106207ec4f2874b0ea221c4432835f0b4603a43088665166610e432783ff112e20d409243c1802a20dc1c98842876f0eec036884309ce0e4e42080cd137500fe1dd882b00da0ca4425884704be16cc571803f1056097c12d85b3002a210c41b83bb00da210456183d91832133c201870103fe07ac3c287a319762b2c35e403f9056097c12d857b0b6600544218837077601b426584e710822b0c1ec84030e021e143d187cf0826256c5658c0f0b4200fc0f586bc8653210c00a88370652))) (q (ReplayFast.packedGroup 6 0x33d41258a7317e2173a078c57b0bb22f9c4ec8c0d0c8e16740f483d7047902ee425884106720e4443e88490bb215ec00a84d708062c3c4188913101a1f6c05d851e8003210400a882f007a211c42584d7000220e4079818100290006420884b108e03c4000816682db135c01e823e82cf00540cd83bf11461ae42a686b7002a135c01e85df077e26743b88777097e21d40e4819516a61a842cd886a8003005401e88470bbe0e6c000883712ae093417b823a80030054000876f101a2acc0b64001834a33d400a84d7007a177c3d7800102cd06960cd8014800322cc00a80010ee21dcc43a870716a61a840868619097e2e5c666400191660d0c1cd839d06b200541bd8ab314fe01bc3fa818101da12fc25e81a50d6a0004325832f0f7506961cd839d00de1fd445980ed15ea12fc25e857f0d6a1bc432581c510322d4a0b3c339002a135c01e85df0aae07dc0ca81a502cd07de1cd839d0722135c01e85df032a07dc3b987070e5a1d94544835f082907de2ef803d09ae06545598166832b0f5c30c841315b21a820b3c39b073a0c2420a878710ea2d4c351816716ad03c64208847002a135c01e85df0aae212c20181f7067e1c0c3b78785082610541eb80f1032a069455e830881e304341e180f105de0d7e17b8308867f210442588470aae07dc45986b90a9a15ec20185df0fb616e432389d9046200540cd832989ae00f42ef83bf133a1ddc0768c01039107de201801509ae00f42ef839d073607dc3b78785082610541eb8ab3061107de201857b0bbe1ebc3ed89d90b7208c435986470982122c2468c0108261e1c3e8859d0b4218640fb8af886131b643ce846e85bf085c46842dd8c6216a216dc69b0d190b562a4893a80270e6c1ce8a7f002620643508b7d172e187c45d42d1833602fc54141a381e621c43d781a281671ddc3aa8ab314fe030c61280b314a508fe0cd80bf16be27f408781f3047d0abe1ce839b16b90ab648982f51032309c369420183d607fc0fd8200854318e4337427f89ae15ec20185d904ba00e413a427b83d607fc0fd819b017e0efc3b8820190aa21d41a386a116a62e5c191820084eb043c4fe87030cea1ebc3ed80bb098109761cd8af514fe1f1c4fd424d87360e7453f806f01861fd43a588571166204c3508b530c32192c638405d8bb215ec02e839b073a00e417c8c4a847f1c1c3e387730ef508ee4e68273136a1cac42a80c283bb312c44982f710322e5c5ab41d5833602fc48f83be83472dac4ed419f99062f4a0c0c19b133a280408682f70e0a21d40b6c6a116a62e5c30c8b5682cf13cc24584c082af0e643ef408581861f1c591405d8c3627aa01fc0f310e233742888362807702944a54015877620ac0368b4d0076077c41583bb00da00fc271805d002a0fc42f78157119216b200ac05d002a20dc01d81df1056211c4ab81fb105e20c402885f5122d0176425803b03be20ac1dd806d007e138c042805d0be20454608815b0b1616ac30886a1101a21c40b3827d0cc625cc0d7857682cf005441b822d0486316441c41158b1230c202ec08504b6212c00a883702ce20ec1cb8115107205b4661805c82db0e5c3a5876f101a22141df814f0d4504560b3883b072e211c042825b1082212c4158015106e0eec036803f09c60d6408a85d90559059e0428015106e00ec42381fb10620c2c0ef803f077620ac036816d02ce0604424858d182220ac01f8085067e047c2f58015107220dc1dd806d09c6250c258867d080e296a0c0c015105620dc1dd806d007e00ec0ef8085108e07ec418830b02ce20e40b6884b0af60604241819f00120a6c0d181d50a16304435182a1101a08b443885d283ab20ac1dd806d007e138c25741a385ba0ff422d82c0833f005441b83bb105601b4425808502da00fc01d81df108e07ec418830b02ce20e42bd8181090621042ec84e3023e211c25884b317ea14ac29882dd0c2210f414e82c083030c742db87fb0e961dbc431814f077d059e2718309023e059c1238c0904f619f411d416d802a20dc01d884703f620c418581df10560eec036803f09c60e441cc883906120ce408f88810cfa2fcc11d8b3b06da09ea08fc0d316b10216420884b002a20dc01d81df105e07d44ab81ed106218cc4e3884911a6100c042883b072e0492042c82b007e005441b83bb00da138c425811f0076255c04281df03da20c431989c71092097441c8af702b6162c0fa829b03ba224c11687e3103216f435086a3172e1604294862082d3241c5898af282b7021444d800c823f005441b884b0a16257207bc24d06dd02161fc81a280770eec415806d169a005441b884b007620e41cc8084807700ec07b882b00a20eec036803f09c6233c2048bf9171d03de00a882f0076212c41b882b077601b401f84e31126206441386a10d462e5c308844b0a1603dc423812507e221341c88397113612dc343868b0cfa1a0c41d80d90b5e00340e981d503020de207bcb5316b6215c3b98abd01ee2d5c45d86b902d20efa07bc2f719e500ee0ad884b002a20dc01d8839010b0c744f2874f0e96215c28b852910e222cc3b988130ba60d7c35c86b7077e1a8416881730bf203da01dc03f010a164c0ad803b1096005441b882b077601b42718407181621240cf86a30a16226c0b6823f1076259c08f874a847f0eec03684e3076a) (q (ReplayFast.packedGroup 6 0x3c610c8982817705b4000806507e2212c270807b8d461a84285861113a22132032c01500ca20dc03d8157107101ee00a88471096019441b807b02ce01ec00a8065106e255c0ea407b802a211c4258065106e00040b684e107220e5c1ce839b033602fc078807b078a312c100877080f720bc00a80bb10620c2c00085f508f202fc0cd883b067204141dd82f900f201ec09c8819104e1a8c350850b0c2219a432286b50a8615bc0dd817b02f201d467f8655053a058a09cc7550e2a0d341a3815f02aa07fc19185170f8e3322078c837108e00544ab80b3103204e205dc0f103010196423806510720e6405d883102da00540e681951075073619988b50af20d3a032c847017620c40b6800100ca07344174065909605b405d883103ca077441d800109c20054546876f0ee21d8c45988750d6e1a8c5cb8b530a1614a40f38be700ca1ae417b8a3a83cf1e5432288490f262aec167819f07020df4248800d026a0cac522406590960054546877110ea1a8c2948b53172e10d439b87950efe1dcc39687d10ede22cc3b1816d092a0004205857b0bb62f9c555806483bb05b405d883103ca212c00084e1002a04141dd819b077e1dc443a86a30d4211e4285861103ba24c4188891883cb00042708391072e20ec5218c1103ba2934341869b095e0fac21e41dd833e124465e8ca28177212c00a81dd017620e20eec84b122620643bb816d002a07740e2882e83bb0bc40cd83c4839b083c2fa830b06620d4c13e80dd01aa33da0e1c713043216c400641a389a22f3a0b6c8431096121400a84d117bd02162a4808482a72d2405f8a4682972a5c41d41398d422d4c30c81dc80cb0f9c2d081e505262aa2000c001002a019441d8a97024b2d3442240659082005426b80010d2e049442280650352152442186ad0237142c610855d0f921ddc54e8015035215242ae87c90e2a1ddc1c8839910720ce45218389106204bc0ac83c5017e0bc441b811b105d04965a680008237152400a81c5185620e2042ca5d0a722cda01fc609071900e60fa8966800702fc4eb4001800620e41cc80150002210420380390be200fc3b788a0807f135c0d1803f0806212201cc015109620e40ab8837105e2dcc4248039159a20c201cc4d707321b1c3b7803f0bae2142001c841000204942038c0b1092005426b80030b26212c01c8837010a066c1df876f0ee222cc43a8bf70d6e1a845cb852918d902160cd80bf03aa0efc3b787710ee622cc42a887517ee1c1c35c83470d422e5c2948109097619cc08d4039800221040928003080e302c4248039108600540828217066205b201cc01509ae164c425814b0be220dc4f085130a462da435087c31062188410985f912b228fa001c001024a101c6058849108200541cb883b0672096c42581531086070c41b80031062084c20184d70722066c05f8039021e27f438187050ce619d43d787db10ea09d426084c50d42175c35980e90c22243c5014039817e066c1cd839d006600e412e8321068e215c3b982f90789004e0fc81e7055d000e26b819b017e000c08789fd16be1c1c19081f90ee633b412e4003817e066c1cd839d072e00cc01c8a7f0716097400987110006079c2c18139091602120e1c001024a00541cb883b0672041410b816d86a6037406a800d048617c45aa4153802a135c425848517bd052e648884a824b212c092883b108220bc00a84d7072e00f40cd88a1133a1dbc3b8877301da1d8c45988750e0e1ae435b8afd021e153435086a3089617e40a5879907020dfc0e686c8824b20bc0008593109605b40a98125106d054e420801509ae00f40008153106231940cd80af0ffe0efa0a9c841002a135c203803d10960bc4363876f0ee21dcc459873d10ea1c1c39686b90d6e153432281c305e2066c57e8a01021e03b436481e90d4e14a40a987990bfe0ad20f4c61f0c2e1e620e1c1e1038609a42eb83e511a5069612f884882db20bc0d281e9106e00540b6884083d300041c881f703d220c20fbcc6501ba0354521800d0416321452641e985e2210400a84d7007a212c0cd8a01078a03b43b887730e7a21d4383872d021e2bf435086a316fa2e5c30f81530f321b240f08269038e0ac20d2c841002a210c4258449105d017610a80dd06a5000600a884b0002211442084df1751000600a800110760e5c02e8839032b0c944ed88710ede2a3202ec001107600540ca884700ba06940e4c843038b0cc445a8cb4834b212c420801509ba0f64568405d9082212c000883b105e005402e8846832b0b4441b405d8336005426b803d072e0efc4ce876f0ee222cc43a86b916a61a8c27984bb15920ca2000c0150002017441c819502ae20da0cac0151072212c4238333032a20c410781a51086066c1aa80dd01aa21fc0068611061624c20d2c8390732005466b884a832b005405dc19b198901760008847002a02ec41b825b1096210402e81668303244c0fd8c55101a0bb415688b316ed059e13d81d480bb005412d84d706720e4402e884919fe03a40cd80bf02121c1442a82010699017600a825b080617642bd84d7033602fc13a803300ba07ac13f40f187360e7448981fb10320ab43bb8755078a030e06189b4817702ec19c835904b6212c4208015020a101c58788310c36244c40688130fb622cc3e986b90d6e153432280f11092) (ReplayFast.packedGroup 6 0x9146028b848b1b0c94378458b836629a216bc2d7191d16260d984088b0f0cc447b8591195e28944fa81228b07092c18a8a15144a0ac22c0c0cd0a4e282a2b7c58b0019158e07e827e89e712ac1a940f181e2035427944c7898e06b60d68790899329bc4a580250ac621b41138c61022213222b1c36b1639035e19880d684571a5c5e483a904560f2c1808ba08ac3010415043af8cfa1a2c65781b3075e24d2075c10f02160664075455d880e0e6a2a7c9030711131e54983c9075e32ba1fdc2b1009628921b8ca25079d0b2612883fb14560dc2067cacb019e0dda0b8c3cb05ae05ec4c44081846e0c741b08a3902e2265462d82c90102319a14dc30d055a06b4485418380160a6c0c140838a92155c04280f3074a0e9c26384c301061e0c241840b09de12ba2a6ccf506f114e616b8254829717d423e814a8a6702fc43145258a4e033428f86d10695147e33a89de865f16cc19742f58b660bd228ac5b30dc90ac6158884881e303c4424451392fa2122288c5b314f913de5f5884889eb302c42444f398ee2122273cccf1091137e3db884889932ec442443138626212225fcc8b109112f664f884888bb117442444b992ca212223bc58d109111be5da884888db2b3442444698b662cca228c9b71091112e492884888932e0c4244443938e2122219cb871091103e580884888132bec42443ff957621221fdcab910910fae2d9886e87cf260c424424f849e2122129c25310910926124884887cb171c4244245848a2122128c25110910f86328884887bf193442443db8b8621221e2c65310910f0e2c788488497092c42443c18b9221221dfc5e510910ef62f48848876f16cc44742578b66095a12cc5b304b10ed62ea88488767173c424439d8b9a21221cdc5d110910e662e58848872f171442443938b0e21221c0c5b308110dee2d9865486db214c424436b8bc621221afc5b30d210cfe3118664829f053c08641a7807a2942041c1a701050cbe17386548657149c446432987520ce41c34119995e046447b416382c61e52186c3d107960c344814321819a24b44e04311913a284a0f0c1e106890be61e583d105ef0c6448140b3817e02ca17ac47d00e617d43368bbf02a90bc60228be4840302bc06c834d1192215c10085a882d30fc4272816885df17bc4a842ed866e035409788c685c30cdc46f410981de063c08442dd86ae0d3c3448ca6807f0ccc62288d1075a263401f8bcc85a30f441e583b111e10b2e0688a30856b0c7c37842b18bd6327c43e42af927e05b60b6869318410ab61e883c90366240a150c37f06fa04cc09a894c84ff132427b427b977a252213ac25f03a109c6593825f8c361f5212ec9391291093606d8126848707ec0fc834b07ae0f743a58af9180d08fe11a85be847b0c745e8423b8bde2c72105c5dd04e10806409888c81eb100c2ee8237063a0d143a5875110e21f6c36a899706c216f44c983a7074a03d42c18c1283f3219c1a541e190ae07e2062c1ed03c1019628d8549090a021407987b314aa0e9c1d281a70f721ec4374876110c22b54062806483f3204c5a441f788fa19b20f3c549098d0796192876b0ec20d741be822d0fd9078601e89d683bb189459441d5886e10ec32141d18bbe2ba20e5c0d5140906ee2f882e08353085c2f8828482e705cc3cb406d836a32bc036419b83ea09ca0cac6310cdd060664d82dc82db30b464b41678c3607ec60640b38166218a0b1c1ff17110576382810c82af03045d6415588fa26a20a5c04f085504e618f8a0a8187078411881d0816b11dc18882a080cb02d419380650de902ce0798c4e80f73134418406583960d82020c32b100100fe34c803e802b2cb42d54013863e2c8c4424001800220e41cc801500ca021442240018082004c03d8001106204e429b894111ad000600a81050002004c020807b016621140d482a7018620dc09c852f184218ec05f85f31501030e00a81050002004c020807b016621140d481c5105e0bc41e287750f8a030c09cc015020a0004009804100f602cc42286ad0d2e052a059c3f10a661384059884d096e1a2c33e8491091e18ec2d78025001a074c539411b8ce6168a03dc8470082004c34e80150336019403d8837017e2a0c41d811b106232046108a4307220ed40ea82ff03be18b208dc84700ca01ec41b8845002a066c05f8001081607ec1a6892103aa1d4c17a82ed073a1f1436c879d09aa15242b0844308d901ee42280150336004c0208001027220c4586882f023601ec28585370a5e30844a0814b10620cc4422858d053a21240c1857b0bb6035424884b306aa0f4c0ef80bb18061f0203dc07b0d59046e00980150336010434e84cb0a9229e441d86970236320209cc845002a066c0098041038a20bc17883c50eea1f1449f80c38a1602ee26a88ac80f71a0c4b4894080cb2d340094041802601044214013802a212c009884509aa2ea2009c013027220da009c013002a00040b6806501660fc405d880d103217bc45987770eaa16b435b83bf077a077c16580c2802700040b6806501660fc4270801300f620c441782130c5502ce27086870b123044426407b82da0004270806507e2212c00a80b3103201ea009c0bb10321ddc3aa8015033602fc1e2834d05ea004a09cc065000205b427084790bde213c09c815d182104e642684090922))))) (q (q (q (ReplayFast.packedGroup 6 0x441e8583062a09f45f78cf513ba101c27a822882f320bc02885ba8287101c1da411f86de0dcc12b8cf4813b01c40bc809c8233052c0148bb6822704dc09988ba822311fc04c40fd808a2fb2068c47f0aed029e0db84e30259014612d82d1014e290441b8ba3108e0c4c2bd81df00a220ec068826b1085034616880fd1082125408880d10821044607e884109ca1114123859680a3029c07e884105a204440e7800d00a20094272844516ce3022028c2d1014e0ea412d8a4101fa21040288a2d022623dc6578122822703f44208843090a096c16880a7148220dc0748113037e130a089c051036e23342c5411185a203f442080d183a6165a053c0fd1082014416881df01a22e6407d8837108623dc6578301024602bc05388830f5a1d54509883b0752243207ec2d103be0c4c1ac825b023e03a407d81110996290420188371746211c2bd85d90226210c27180fd001a070410188310a92079c3f087b10f6a1f4437d87170b3e303c0da85b90c2a192457c85c10a8a20ec19180b7026a1baa07ec2d1042220c400781110626077c08f80e9099603ec5d188470226210c271825b148220dc201811901fa23c40f387b90ed617041e7883b0722289418f80790ac1044e2018a1d17fa1462088c113028632bc47a811f02220ebc0db80fb05a20c4c12d8a41106e100c20585490dbe210c2f881968227047c07d840b05a2077c189801b0096044c5128af7001a24d4103867d108e2fcc60c884282871bdc096831305a20094057811f01fa23c407d80e903be0d6412d84d31482003420188370382080c10389370a92079c41888470bae1ec43da857b0fc21f4438b859f181e16e42fc864904860c8c2a2411f91ee32bc396812b0dee0b4447b8caf0e5a048c20584e90952047c0698203040e241447e8831108e19e41c883b1075209ec2a9814310961db40c8472d85a209dc0258a2506dd0fee542884086030144466812a85a30b4418083fa8b17162c1e74729810e10422c5cb9311e11116657858b12f6049a208c11f10850db657b840886270c4c1b641b5888e111420841af836a06bc03b47278eaa259a392c5730ae211e4276472389c21c7e23c85768e2311e4387c5c70ae51c3609f83848e0f11e43324701860a3014124827c86030c0465746ff89ca21321adc22d06b62cbc1d946fd872616aa325c5f90c951be60db83ce8def0c5435f83c8834f07c459389c5034d1bd620383b28dd308bc07587f9016204340c78b74868302f4551413b8682153c09d80768dcb32bc09646e38da22222370c387071a0eb44c546dd813201da2c3c39114710c0e003800b01aa067c25a84e107f90bc610b8114850309244974259842e002402282f101ae0a04181825881a3034407d8586805f00bc13946d987420c94002837c8aaf2a4c5e485570f211b3e48183868d8f16ac33382e514351b0602b8b8085eb0c5c17a46bf944a06e416846bd8ec6158235cc135026e216a35ac40707311ace107824b180a2d1a045c2c5057e022c49442ff85fe19aa354c1b1037201da348c1ef15491a3e0f78b4e8ad701cc240437188fe15ac1b84683846e0c940d388bd06b919d618a83c88b9317d42e4430d861a0f240dc89028cab1fc432544e783de139a329c39307e218b41f689710879158e03885628ca3036c0cb812d195627c2327c4790b8f06e40d885c68c9b045464e462d891e14ac426462b89f613fc2d6820d001a0cdc0564629866233d4346433f87be0cfa312c1b906320f322fec485099e12622d7c9a51085130e2a484c30f62218444141ef83de20dc31789410b960abc2d781df0d2e20ec421831f0bef03341a585f38ea61b5c441425783a6095a2f6c4750aed17ae003800b0445141e20384f487d706e451241ef8a0e17a458e85af043a085c0ef8219105e20c446e882b07d620e40f781a706d507be46e882b0d2e20ec1d083250d0a0d4439887090e521d8c39584dd015e2a8c0f7856087d7252c1f5836a8a0f141c58e45e9855e210a2d7c9410d021a5431d85af08b21ac22f3cc4706c203cc41445e591662f82283c5ef1081131e2638a928a07140428145058a0a141c34645e3836201da2eac217197117460db81268b9f11e406d81b7024e15dc0c4852b0f2228ba078c4e101e117361df839312a1172e29a86b08b9311e4337417f8ada15dc0bf81b90b8f01dc3c883e10cd916f646681b70aed069e2ee81a6830310dc0c045978bea16f22abc17d0b2d01b6039806c89d3155c27444eb8aae13aa0dec557037914f62ab853c89df155c27744818aae12022a9c5570aa514ee2ab853a8aeb15d442245738ae621122b8c571108915b62b688448aef15dc42241b5836a21120dcc1b9108906be0d78844836306c4422452d8a5a2112295c52b108906de0db88448acb159442245698ad221122b3c567108915ae2b5884488ff11fc422447b88f6211223cc479108915462a8884488eb11d442245318a62211229ac5351089138e271884489c3138442245c587be25fa2e1c62912a1170618a82ac8b7f0c541e645bd862a23922ddc0011079058e0b186208b6f107c20c84b2800707d400141e5874207922d9c3f109ca23222d8c0dd155d16763a58871188d166e3a986d702ad0fee6578247135623da1b6c3fb06d9165e0bd8179121916462fa8bb88b1f0cf46354205840a) (q (ReplayFast.packedGroup 6 0x1d3204fc23d108d005e22283b5046e000441e826304c208bc119822d04b605ac00b883b013e05be418830f0619027e41d8001107a175c153816f013e04fc421832b052a234441b432b854e328441b8295863a0d1442b881311c104fe1c981fd0a56123c09f83f90b5a009425a413f8a5610dc20383b300d60f8432d86590d5215dc2b984e30aa2016436e409f854e1a6c04f8837063a0d143a888570e82204c15986a5050e142c22586fd005224ac0c8847908fe240c1c78407027e0ecc1f080768323171c33785730aa21e420b7c2a7107613c42c985d70c2207a430b861f0e721e542c2809f106e0c741a2874b0ea21bc43a0829500be2be204fcca10df9005e22283b509e208dc1c9826504c609842eb822f064a0e840b7880d103221c43b187550e86254c4b380e9106e222c418837f025e027c19582b90c2207a422586fd0d920f4c10c8017066e124c05780ac82df0e84192816b088a0ed427882370726164c132826304c2175c117823302de21c43b18953032220c4445883712ce0df41bf8751013e113435285fb0c421b64223844f01921b32226c8b3000220f44188633061e199c32286bb0726222c41b84f10b2611343008486889b14a425d419190e2254c3b183a1064a13c42c98001107a06441be88370522259c3a887410976187c15c844d0d4912ee45987950f26161435d848789760ad20b7c3a1064a05ac22283b509e210dc11b83930b26000441e826304c2175c381873b0e96259c41b888b106206444a987590eb61d24410837d052205bc19582b90c22187c38986fd0f2a08643c584930bc2102c00a852b033d05be2228325074208dc1c985d7111620c41bf837d052205ac1da84f1086e098c130822f046605bc1a0c32b057105be26583930b26175c30881e90c3e1bf43ca879304321e2c35d809b0bc205bc364840b0d9600541a084e310550cae1d0805a832310dc074839301e620ac0db84870322049c42188cd06560052243c0db19b2210c195871282d711141da84f1046e0e4c2c9826504c609842eb8233090e222c41884bd10760e84192852109d207a430b861f0f2a1e4c3c586b7104e20943b0876b0bc21b9c4a9837f02d61b2a274c3a10d4e130e40688190ec61d0c02d82b8897b1ef410c88d0890f20dc0f0c31d03c10ed62eb8237045a0ed41fdc393195225441fd43b5876a210c043844488ab1c4c46e844b039e1bf2222c5d708232c7442543b5846e08b41da8393000220f42eb8ca9082210f41f684750cde1e442e384e71096210c1c9844b0dfa11642b9857703120614265840709da0e6c242867f0cfa111441b8713043233640564445863a1602208c39308720cfc23c8014876b175c11b822d076a32a41fdc44b19360f7c37a43b589c2194a1d7c48f10990dd647688dd19b20dbe10c835686c7222c418436187860032193c31f183d084e1098830835f06bc2ba4323864a0e841be4313947e20c2180ca8b10610ac65ba836305620d8217ac80f0ab509ce174827285a30c3c41842b1864e2a8213cc8370bee210a13bc0bf014109ae244848710b500ee01d883884a30dfc02086b8812f025c24041438786094467a83ff0285020e26a874b0ea61ebc38487c50105092e03c8838848f07ec2d24243919a06dc096422b8922040a114c0db009a1b9210ac3f301ba12ca0b6c16d040f193c39141fd89c218b20fcc39306d616b20e4c3cb03920f220f3cc1b0aed05c60b883c8839306c43c841c591a220ea0c8c4e30ba1016e02f805b02f30c942b04091905e22d44778a41197a0d5a03cc5bb105e1bdc03c882f012200ec0bc8381045a272c537884704ee09e410a81c51296210c27580af11ce0fea03cc82f02f200ec0c885bb00f2024204ec0e3109501e64158079013905ee27080e3840620aa04ec8430dee0abc101884a80f301e442580870ded01e624a8837048e20ac07181c91062027403c8162813b031c115883b039220c40f38495048e01e428883cf012a01dc0bd81f9108e18bc3638ba3067a02720fcc31f03f617da0f3c31f0bae17d42f88841108e15ec1ec824280f308ac41d8391144a01e417a884103fa211c2f886910c5e144431f8455143600520e4ca0d0c6e2a2c512808b012a2d8a0b1c2290bc60f3a048c82f007606442dd81c9106e081c42181790b5e0f244158163075220ec18f8a250122285442388410af617641ec8243106207e4545863703be022a0b1c837075220ec18f8a251096092c42084dd03ce211c2bd85d907b207e40ef816304f9079e2f881e704fa077c5ec424b942a28920b1c1630a361bda121c1fb03f1058e42085d7108e15ec61783d9168a2b940fc84870912184c30c8162840f081c108422983720f3a108c2af109502462f8862f012219ba0fec0bf063e15ec0fd85d9069607f435e874a840f20bc2dd819107920e4412e86be8407135445b41e78be211fc336866f0c060cba0e4c82f039220bc2dd8a6f148205e441584d1129602941b783910dee15240ce8bc4836b13445e34191905e0c542dd40ab89da15da01dccf5105e092c0bc8c0500761acc1858837000220f42c1896f097a09f415888410a0e0dd41c88a73080e211c05583b30c8a1bdc2a484ef0d76065c40f88430b5e2184677403b905e301467a824b03220cc427b8bff12e609f401d8a40832320bc602824b02f2) (ReplayFast.packedGroup 6 0x31c293849f113a295a2d8c6cb03d1033e06782b48a830f4404583c889e713cc2d6411b83f6186c3d687a90eaa219408d8bfa85f3240c0dc82f885ef0e842a0426b8c2209aa0d6c1ad05ee0ab22ccc61b0a49165e670803f19e1162e00380570149161623f81e783ce15d2118c071030e09fa0d6c3cb035a0ab20aac5dd1655052e2bd85db080627642dc82310bf22be208cc07102aa052c08c8bda893317c408a4489891202e424c40bb833a02ec5778b1e8b03037410d8b9a8af3086c1048c748ab71e8c0ab45118d261442257c209039d116e22d845f095d154e2838cb880fb01f441842a7854e328209fc2a7027d03f607e883085ff0bfc41845478d5e20c2186c30d1061151665888308a77236c418408b811620c214dc29b106114d654d88308a5b16c44184183830620c228cc2a70bd5132615384c8807f0a9c01f4511976620c223bc477106111b62368830897312e441841d5854e0752283c2a710d906ee0dd8830839b0734418445188a220c227bc9c9106113d6526883089d30a9c3de44cd941a20c2261cb411061114e229883089830a9c58844bd95da20c225dcab71061121e3f48830889f23644184297852e20c217ec2fd106101ae153806a853b0a74418444d854e190a183c3071061089e153822684470a9c1114069854e01a2151c2a705450b06160883085870b0c4184225854e089215fc2bf10610b161628830865b189c418430b8c7220c2179c63710610af631e883084130824418421b843620c210fc21f10610ac61858830841f083c418426b90c21f4424c867114e900de01b82f283ff30e415841eb8a4e127c3d687a70eaa204c0f58a1281470cb409a80b1091a028c3dc84c483d707ac2cc88e083d71e9c40987a303d607fc18f88e10de2184c30c826a85331f643d680cd137905d614c883082e705d40b9412b857a20c2052c12b014a04b2222c1b708372bac41843bf88f217bc337438b8d0e2ce42d9436181b608644f842fb87de2452037c06f05f50c3e19a8c3c80fb1904187807d13ed0cae33b84c0857711e41de85c6854b1d6442a8976843b0874418427984420efc4cf4265924620c2131c6331061098623e804d086106be23c81ae83570e2c38c81aa840f0eb438641cb88f223342e3814186b613e42ba40eb88661a445d384e6813f0c643344065988a20ea02dc4850a921334536401784c2175c11b8001107a005c42385df1082016c418830f00ca20dc18e809f105603ac42581e108f206dc466835b16de15d2075c32b055e09e204fc837000220f41878b79063a276c3ac875b10aa20844b38949061a20ea032c017108e016c41885df108209942eb8237045a096c032809f11ba20ac003883b07420c94000883d061e0d6408289db0eb6208407583b30c8a1aec2a1854908f2171c2ba83cd0ae613843f98b4300a610aa075c9db0eb62084000883d061e1004075884301aa12442db841b129219bc298852b0f19027e11b85d704ca005c42385df1082016c032883b07420c944188001107a0c3c1178233045a15e404f86890cfe0cd4457839b073a003c54d840107c220ac15280f313b603ac00f80230ebe210c4f887090996138461c86e8813f15e441d83a1013e248c00640eb890a03cc4ed84d1101102d60c583b8813f20ec1928a9b1056276c3af8709001e00241aa80af197a03ac268884280cb20c4000883d045a0a6c199882b013e15e405a81410b62210c03288db109505060068361142d02d623b830f08f2171c33786370c72212c21e80b5108614ac391409f9062000441e829b10560ccc23b830f013e11e433786370c72212c21e869b02820e3415d81cb108602d629380c10889027e4188001107a0a6c415830f013e0f340c6854909aa03cc086870310e21ebc4598263166d027e4188001107a0a6c415833308ee0c3c1c8890308fa02d4337866d087a191434d8141071a0aec35b81cb140a209c42180af0db6136c4d7405b802e211c2ef88410bae08dc04f805b040d111e1d0827a840f20dc000883d1532081c415835b010e210c46589d301b62c621adc4790b790ae634483c319bd081e4238001107a06d44218203040d098e2a484d5151e19141ad416b87be10f202dc50b002e211c131826102d620ec1d0805b1096186c2618c3280b705ac41d83a10bae08dc11682af1086016c35586810cf225041cd839d0b9610043228549167a018e45486ba80b7005c42382af02d620ec1d083250a16098c1308237046618445cf84f10a5a111c148844d14ca0ae4031805b0f26151c3a4881f0d75113642183250e761cfc24281bf0de2165460b444786fa1da4159416b813e20dc1998001107a142c1538017108e098c130816b0f721ec43a188751866212c34b8cf10c222e7c15987bd050e1b820b5c09f106e0ccc000883d0a16005c42385df1082099413182610bae08dc119822d02d6210c4e982af1056212c30d86a510321b6c3a18a6505720acc02f82870dd213542958531193210f434c86ce82d7000441e816b08f2171c17c444581e613443d28ada82d71254000883d0a9214ec59e8a55080220ac67883b30cb60ab204fc017013e212c2f48001107a005c42382370bae177c420809f10960c74132816b183e0caa1dacb9f0d550cae23c81b7119a17142bb82958a5a14d421e416b892a20ac2d780f309a2))) (q (ReplayFast.packedGroup 6 0x139412d842d085e0fc423e884701d60e641d986810d120f0c0068409113620e40ec8255040213fc1718447071e20ea075c64512722a3a05ec2af0139020e000883d012e175c33f80eb19ea20e40418847027e02f41084175906e167444440bd908e33d441c867f017a186c29080bb0d3e20ac40c87551442274c41b40bd838a33d441c86790cfa19fc10080bb10562ce45a4880d11662f844a48a8f10760e443228183070e027c0068175027502ee290854909aa03cc05d8085112a02f405883a70f7e1f2443886db03fd08064238549107213c410086130c3224e466641c58d3a33d441c86790cfa19fc30881c503aa0806290869f101a22cc5f0894910760e4427a83890e3a2ce407141c59846211c34e8cf5107219e433e867f092a0714226845b1196038a0e2c4471076182413d8391070d04fe27082bb08f205b439181e70aea212c285852b0a6206140c58a2f087a0ba416883df0c3607c433286a5183a203440c883b0ec61d0c1a0408399ea0f9c2e681df0c22020c07881fd0c76071442540838b9a0f9c1f88cf5107219f433d813f1096170c15e863b1842261437f80af1056297c041883b18d20a9c41b413f8b9a18441f383f119ea080410e813f1951080630881df038903ae33e867b012e175c2ed884707e22544483862f1952077c42580eb06c21bfc2728b17106e142c10040eb9056080c0fe4097886600042eb825b107a22fc1c980eb0dfa112c0ef8097106e0b84103864507be326c24782ed06ce036441d8a8f0e4e209a1b3c2ed0866175c45f80eb04b61bf41c984ae85db10cc2eb88bf01d6096c000883d012e081c32282e1106e1bf40ef8cf510722a3c413875513c9081e170844b07ee1bf41768cf5080e081c1d942ed87261ad2170c6fd072603fc20382ec81ff112c1fc86fd07260f841ef86a91936123c295819108fe197403b85510ae212ac20382e119ea2bdc0d280ff0a0a02b2170c4df0cf218fc0b140978866175c45f80eb08960fe437e8393000220f412d820d043231d465e809703b614ac25881910aca101c23f82ed07c201dc09e850905c20d9633c80ff09bd0bb633383b3073233d416b40978866175c45f80eb08960fdc176809719350bb621988bf0bae03ac37e820d197a112c1fc8c75115e08641c983670bae10cc45f839306c603ac37e82a71076086441c801707420c945f088270ec21dac1b2837f01d20bb2257c40709bd0d9e67a86290a0a13f417084b101f613ba0edc44b0726326c1fd83df03b6101c289420785ae15ac64741db8cf233d40ec860e82230e4c2038399076619e467a822d022104fe2478393041a0a9c65e883b096a142c27e86a70c5220342f2883881d710cc654848f04c6184445f8393000220f407585d703b619fc33c8cf51072005c09f81df0b4e0714110820d054e32f441d84b5074214ac31580e91781071641c883712c2279209fc83904c6044441b81ed13ca215c409843482230e4c2d683f9107232a4420825b038a127402c882b09ae00f4088883b10ba201a088c3930b5a0fe41318631027e01ac0ec82070d9e1e440dc8110838b152445581c483b710cc45f8001107a03ac2eb84071952123c308839304b60e641cd865b03b6077c2d384df03a6036441d84af06ce0f22257c48f0d1a13f425a80af197a258c41b41db87260e6432c83e10c8a0e6c654848f0c2216b41fc81db15ee1a3428184fd0e1e07965a88a8e83b7123c12d883904aa076c346869b1076079441387ea886721042ef884681d7175c45f884b024a10cc31780eb07ee025e1ef8097067d127606d84e3162910d644f8442813f11f404f42db88f20cfc1c983ed039610f2114c4e50451086e25785790965036619c82da803f086c5828019003e113c18389a30255010e06c8043025a102400e89ee86fb14c44c3429386fa0dfc1498137086907ae31989668237033442140cf819e03343d18cef1081033e42083d9024a212c2db882b019e142c066811b0b760a6c41d84cf03d5046e066861b03f6028408d8751093a219459a40cf8b6e20ac3d780cf107616ec0db8125109603342cc8543090a2d8426789bb126600ea2ccc5730ae211fc2658903068f166425e40cf863e033c06683468c6f0c5431b40cf90ae204c3a986d7024a212c1ec84f1187e121467784cf019d16de1ec8125109626c426e80790b6e20e2321c3e10ccd190606080bf106518fe2a888a48c7b0e843ef4639851a0a4442d4637836e0f42319c74b0ec60c8a2e4c3150b9118562be86150b3d044e1be837f0512044a28fc0c709a2121428f8a0a8c5b1a2400d8a3288470f8433f8689049230141ce4229866208a420442fb884e10bc17d8bae8247049c21181228b631e4437c41338ece204c1be837f0d4a0a2409b81330b61189e05789be8993178c2648a92893719c42ca849a8b3307ec2cc462198761952050c0cd014110d621a87368c2f306c2ba446788ce22ea008c01118b5180627082bb0e3d178e29d85e2807300e441d42f985f207221b0c3f109ca036c4888360845301cc11445f984c6110a2fbc39102c502a61c981ef14de252c31480a9043117ae19884088b13121c19c85888bc70bcc35580010d2620f403e89408ad715ac33445d18c362f522e5c3a90979170604c8a248b7b03742a2868909ed16e619b80d509ed065623a81948b6f) (q (ReplayFast.packedGroup 6 0x20f421985af03ea031c15d81251096121409784d1107204ec41d80130b2a075a09dc3a9068d031e0058843020a16bc5bd884b018e14ec63487530dae002c4418842818f00ac423800b108604142d784db03ea20ec18f83490e961d4c36b849b19d1031634b8339075233846248c88805704ec41c800b108600ac000883d117e21042eb8b1d109603140bd8836818b210c42080c5098e20aa062c39309ba031c2298a93031a03120bdc83918fe252a09dc02b117e002c2eb8017163a212c0bd88430a4e0e4c09d861119521a94406881910e21d546238a21107620dc19982a7196d04ee0e282e9163a212c42185271082110c22581df07a6076441584550275076601e84dd018209a4629849e838b0e4c22589d5002905ee421846d02771bb441b413986fe04dc02080cb01720a8436481e914c9027e1528c4681070b64468402b800220f4041800b0bae00ac421813b05b500ae20580830b2617843f28779080a00ac41c800b108620ac26880f3143a1a3c3d8884b00b721840ab402b813e175c0418cf5000220f41c9840b0b26002c2f087e70fca1df43bc8781080a00ac1cc845d034a19640068cbf133d00ae1c983ed108604e401584fb0a02016c317884b010e0aec23c857280b71bf422581cf08320ffc0c8864500b504e6654843d0dfa112c1ef8143039d00ae67a88430726036441d817b024a072c425802b0d0a0762015c843105613442428cf50726102c2c9868d0c522bdc0158837001e098c2d7813903da148c1f481d682f733d41c981ef0d1a00ac3178cd4813f175c0418cf50016210c000883d0726102c2c9833d02f610042f087e50f02027c249868d03de076204fc39307da33d4654843d07be071404f8bba83df2cf445388210f6221d40f7884b00b6146c4a482d30c961a7a0ecc39307da11e419f843d0a0613f438741d7908620ac2d7831111c5071667a8253078a0e720bdc33d010633d40058843000220f42eb839307321914205859307da144c2f0843d0fca124c28187790d1a101427e805b0e2104be18e8017018e03cc268854b04ce1d5a05ec4e91075020e04185d7000220f400580bd025e210c09dc68f19a904be421812f08f21a3c425825b0a4e05ec0e183bf166216ac2d4816908d2199419b8791060a0b441f6825707a6287c305835b0aee15cc09d882b099606240c5883b0182127c1bc87a3107221c43a2417b8a4e11e430886a510261e9c0ab817b105623340f3412f88f21a3c425818d036e06c4354882b0f2203041df866d0a4e18443118515065e0b9458586a51072203440c88710e2a1d140ac883b025e0e1205ec001107a02f40b6835e83071a944ba874482f7149c23c861119521a942a888130aea1e9c4668157105505b654983eb039102f634780bd109504ee153843d053e04ea0b4c47d196502f6005846a8107002c4218001107a175c208869d0106021c23c81b7119a0d6c2ba84f91952287c2344083906e002c4218001107a20ac2d7808309a2146c2a489e7164a1e8c2da8b3e8107134404182d1012f07b42cd898e81070efc308826303da1492015c68914e22bda005c5d7012e002c2ed884707e225c40158083109630843484083892a0e0442788cb02f500ae00585db108e175c04b83f112e2020c232847908e610f4247802b0d1e212c5908cbd182a12d4265850b0a920bd2015c3f112e211cc21e84790056212c0b4826306260bbc0ef821f0b6602f44154169906e123c12d81ed017a20ac1c581691672060c37f40bd82a620da015c52f0d21002e000883d012e002c05e8479005502f62958600805700ac4158097001613840418001107a175c05e82bb02da194c3918a2f03ce15d442588470a160b441d881890c361a9440c8755116204fe13b8836817b025c0058083000220f42eb883909c2096c15d86530e4628bc4238531060a04fc05e843c8057025c00584e10106000441e85d704b606dc015883908f2194c1ad81cb108e079c298843d027e01d405ecaff089100ae0058001107a06dc04b84e100862bdc204807108f6079a005c097001601b4015884680db32a42e6402b8056025c000883d055e212c05e806d106e244c40c8755111203ae263883880db0d8411480db108e20e42238064805702f401588370a6a09940ec402b855e212c04b84b9108e002c6118001107a0b4405e84e50bae2d24406881911661d5454788890c8a20e404f8669081211cc3458af70a7a320a005c25b012e000441e8083017a07142eb82af01d6002c015826512ae20dc004884b03ae0b4403683c707220972015c097017a123c272802b042a076645a800c8057025c05e82af10961ca4041825b038a139441b895700560764036804d02590766000883d03af0db4034c1e1107100ae2478b388017211c247843709ca212c12d81d500161ca40eb83f3042a011c130822500d200aa0ebc8470c36096c0068553106e1a84406881911661d5454788890c8a20e404f836c8017139400581d7106e08a406d8b17083a04a20ebc61b0d42203440c88b30eaa2a3c444864507fe20e20e2c48f09ca0e4c1f384b906c20ebc4b68183844613f40eb868c81d7096c4b580eb108e0e4c1f384b906c20e6c0e9822281d7212c2c980eb1096060c026848f04b60e641d986810d120f0c20487290a72080458b81d5084a19a20c1c96b091e) (ReplayFast.packedGroup 6 0x2e603186950d5a13ec27f82f300be10ec157823b077a049418a8319060a196c05c8119023633d4074411b8232046c1ce86890a9e023208dc10709820954194808c82330384344867f06620cd412a839c81c30d3c1a8850701c102e63c8830500c61a54356850b005210041578125195e0f2c0c38123015e210c04ac549037e2c92014c0630d2a0abc02f823b077a04940148cf50d56071403e82fb09d606b465783d1062a04ec046407d88fa198c05c402980c61a5421d82af00be0ef435586ad05e613ec03e84c1012a041c08c8329024a131c11d84eb05f611f451280290119046602f83bd038a0952083c3c31479025603e82af00be08ec1248095023201da04ac315012a19d203ec0630d2a017c11d82af077a1aac1d9865905f6049403e84c709d501f6031869500be0ef435583b30d5a13fc1cd868905e610ec1e183e105460e3432d807d0173242403b409582fa0f42046c84310760c9c41b407d80e20ee41e4406380be0ef403e808d000e018c0ee843d08e618d464981690d6207041f084590856014c26382550d561a0433c839a80c7017c1de81dd087a11cc31a81690d6219bc332845905a20e5c62486850d2e018a03ec3b50786017c11d83bd0d0a19e434b8693087a11cc31a807d02d226440e0866500c61174213842b0736137c090822d0172211c417883b02ea20e2031c645055e049420083e500c50236157805f077a0494006808d03ba10f4239863507de05a4337866505a2191462486810d0a19e434b839b0802018e0318a2500520252031c843107620e42a48b3d0742018a074c837108e210c417882b0ab220e204ac05f04760abc1de8125098e2894415854d09d6067432080e9086200b4083870510aa04fc423408d811a11cc563408d877a04942e2843d0c6a0fbc0e0866f0cca14e41f284c709d6109a02fc2af00be210408d808d086e139c0928847105e00ec18a817b0382120404a83d082f70c74092884305e607ec190408d8236017c34a8837105e01e42f186ad0d560c5413483d1011a0f240be8093007e0ee208dc84100be1a5427381250d3a096c219811b1086136410080cb018220dc423817b1056178c1ec8839035a07640f88ad710761d9c39f83a114ca05e2100c1251086147409288470bc607c40ec89b88237049408d884309b2211c4d8820104ce20aa135c5e30d5a1aac285826a84d30c544a58c4507a20d441e4842302fa0ee202fc1dd00bd099e3aa89e301d5017e133843d1086139c092843f0c6a115c6248b9519e21a14420884710760704417805f136620aa02fc847024a0d4431387a30f5a1ea43b1871510ca017a0e0cc051359017e05785e3108e0d0c0928105098e33645c88839038210cc1ca83250742017c0d0811284cf210441b884309ce211c21e83d9024a18d44e080cd0f5a1ea43aa886504ce24fc168845708c219bc16285d703be1684339834884cf04944e087ad0eaa02820fbc3bd03ed097e1de870684b3100c26b841284af14ac474423189ae2842112c50b0ba1087e43887af16d902060fa8080842b0cec1644119862e0462103c4e50b9d028e07680a2840307d414c41ff93e6310a0fec17d046106be46681ae83b717c412c41bb89220c0a0b0c20f02c101f621c807c833f0e4c13c417186d60cfa0afc5f105e1024e60282808117024c0454159856206ea088cc7517a50376167881c815b14dc2a3405f82b2057c02f86b880530cc4585817106e5008e41783d303de02b400480dd003a00a401183f90866067c08885c70cda15cc04c83e107be01dc2a8843c833f211c092884b0a1614ac21e83df0cce184461181f104be1692088c46515ba20e4420882f033e132c271882b01e600f420b878510e2254c502883a815b07bc41788af07fa02b465e84ab095a1c4c106817f0cb20442056c1ef07fa22bc1a982190726169c333866f03b60f8423f852b11d201dc2b2813d080e02b41b2850883df11d45f141e9850a0d4c00e88ae83cf07ec66389e483b3184430d86ab109505064668479036e05020c0c4390301075e1db82c0839707f427083f10bde25c421e81810d0e0df20d5c0bf18d10586183812a818f1e4418c86c081731a141aa402b84ca336429a8946802723b466f400b800220f4009882b018e096c01588470bb6002c42184330bae02e429381ad1076021c15d8479083623341ad81cb0aea07c430d8c3303ce28bc40c816103120ba438a8743024e0acc53280af05120a340d58868817320dc42185d7109605ec0928839035a0ae441d8325037e02e420081c502761aac342867909be0d3a0e2c305025e0f2209dccaf07a2196c1d9840f05ae0d3a097c3e105c60eca05cc549090a147459e8b2506561ec405c80cb10c204ba063c013105600ac42385db0016210c000883d086603342638839002e0c744f1874b0ea6215c43886d710260d741c88883057604941ad84bd1096142c61940138002002c00980c7027620f20dac8370666212c6708cf1146e2e7a09dc8391086201417c40c7907a210c0b6851d1611004e009825b0056211c2ed800b1086000441e80c7027620e4043817b906e1324425413b818e20ec00b8c470eb620845f0412f8ce215fc2be85950d92143424b40c78056211c2ed800b1086000441e84330576049442581b50835004e082802b108e176c00588430002)))) (q (q (ReplayFast.packedGroup 6 0x44a0c1c0a1108e20dc11e824a82f722cc423857d0afe15243618621151d05e630d80cd11c21eac5fd40a1814205d62f4884a8293211c0fd8a7b02922f2c3ec4149816e032418f884703f629ec3e787d90ec6030c3a181490d862994144856107461b4a050c84b106e211c09285f301410576026836c803f20bc10784c311a2007c457414f99a227e20a4c2b702920e0a0a2c2451979050e060852709ba0f6456f413d8a6217b2097c03d0e561cc42e88709025303cc11884d7029d0486015882a82370ef41ce4119824a20b2089c563075216c2083c03d0461040e23c83bd04be00240bf40eb8d2e165a06ac30107d60352047c08f19b50386231806681ab0f241e582fd0d51033e19880e0818b163c1658253194902e616182bf0042019a053c1b70ae9018e1d0817907c6044a01dc8570fa6293a004c1251096018c65488471846184428585bb00122104022883703f6079c09e8a230bbe00ea031c5bb0012029c022884700c620da053c009024a212c308850b04c632a42958843014e011441b40a7819a1b4403ac86318d2092a004c125109618442858009106e01d465481cb0282210c28f882a80eb04944258009106e184428580750a5607540a085af05a2221c03ec30d107501d64238125109600242858c2300ea20ac663813e80eb142c092884b001220dc61181e701d5018e29580cf108500260b6850b0c22059c09d882f05f20024092884b02ea20e202ec1670276002428581250a56072c417884b184609c4423405388f204940db88cd0aea04a460d4045808a18dc02984f9098e040c41c4053808a18dc41780090a16049402940458012142c0928045108614ac0488053909632a44238841184615ec13a40458c22049404a400988be0494004885900a601141b5812508be113422280090232210a029c00902ce117c0928479077a19b4168805303aa14fa029c3bd0012210c09282db0231011602280091086059c285812500a619b42e382d10f2201740e4818b0aea132c425882f108e21042198c3480bb117c0b380530cda1e442e38009024a017429f84f90235017622f81250a7e13e4276857480a7198c2b483d0808b00240b3845f024a0c5409d866d0a7e15a421d841b028a1134022828503f2007402a400982ce002419b80d500a6017418a813b03fe159c336405d82f6002419b80d5065a188c283835280a705ec3038009066e029c304832d0c4630142a980528013029c0bd8609065a181c31180630cfe19f402e8009077a014c0db84e30ca1014e062805280bb081402e800c8013018c33f80a702f60cb4311816700120ecc20384790576138433685750f22081c0c58185183a014e41c8125109620ec19283a11056211c1128a628013029c0b383c1001214e412a866d025e15a41e64009878219fc053817b0c12181c311800903a6093c354805300ea12a41a940758cfa19fc5f98651015e031441c80b9105d014e295847909c232642ba8053085d018e053817b0c0a181c295816708be018c03a839d080e11e415d813b09c215d403e8c990012041c251812100a7081c029407d8a7201f203ac063077a101a031c0a702f6181419686070c46144c23786610cbe0ef4602807504aa323c0314075845a0b8c37c850b024a20e403a868d06360ccc2f387591096174442340758a5601d42aa84a10aea0634092884b105620bc423884101e6135c112803d02b9029e0bd86050c0e059c1988cf50c52129425184910942050c1a9800d0036008409080a7080e22e428982530cc2197c35481638b82058a0bdc45f0a5610f20bac183107505a6092884a82cf16ec0b4883908be180c21e852b108613e40928167089a196c32b81751056040c0a2804482eb184409281a3109505a6092845f0c0610f429588430c2216ec263809482cf059c0b485ba82cf0b9c0e485ba808b0a142c88cb9008a12740b341698d52106a0b3c56f1005051610b844d041d04f64258841108e20dc619870b02cd04ee2fa847911810156336828508fe015209cc25b00f104a60db857509f20624126853e824706dc51283b108fe185a081c359036e117c0928103195214fc27180db0aea0934096866308f232b41e781fd0455040e092884b035a20ec0158359036e20bc308850b0a5605040ea884310821a94406881910261d0c3d381230aea198c23f83cf04fe162c0fe810282471d8c092884b09e20c942658489090a17f42c6849701960f4c1ea89e903f20e840ef8138824311e41de8430823723b40e4817d07a20c5403a81af11ba0b74006802519290466308809481d301cc03883b90c49031622f86cf071a01c427f898d06aa051421e86230a0e0cb205cc841107620ac26b880a812b212c049c1a31055023641d8bc3105501f603e84fb020e023203ec07d011b2dfc12a407d8cda00a41e183990a7a11e42034063866a041c252835280bf10f409e87ee807f0c14321402980c61a5435582f30052018c34a805f0d5a13ec05c83d1079205f403e808d007e024c1f083db0c520ee2049c2af00be00a405c807d011a210c1e883c902fa018c34a86ad0a1610041de81250cda07dc20f8421037a289446e8129015e025203ec3d1079205f41de80c50cda1084049807c818b0f841f28cfa811b04941578063017210ec07480c5011903a602f823b055e049404682ad01d1) (q (ReplayFast.packedGroup 6 0x21044388763188e0c8c1168287089e058415f8049009e0382008c001107a003c3088010803f000441e800f0232030400f8a910ea61b5c4258cfd0075011618f800f0742027c19182cd00e500ee0078a58803f20dc4258511003d00b667a825307c2046a008c20f060e133404583d0800716ec00181b709c6003c168803b000600b4271800f008a255c41b8105108e20e4444874b0ea221c436a886500c6102c0a0857b0bb608dc04080110b41018e423802d001e000c10884e3008a20dc0db883911121d2c3b18871063a04f44ab843310820174031850b0a56288c21e861300de20ec1d081eb188e0e7c039c1c7052501be25e858708ed018e42388890e9622cc3b18871063a003c2b885770a8611fc029883b074207ac623839f0d76071c2ff829280bb18640474053920612f2022c0db11ba086c1ab4003801e0354001800f105620e4029883b0c7a20dc168804508f203a42958531001219ac05c860d0879014e007816e800700b40078003106e0484420804d1072014c41d805787420c9401e84d701e6201c4ed87590ebe1d24384837f028e0432029c00f0006073441b404d9296099465e4003908e00b40fa8433077620ac42080bf007a0d343a886d5033609bc16384d7017e211c0fa834d0ea61c240078aa30006042c0b2806e805b00b4417404589c21604168872302221aa40dc8209052e04ac15f830b00cd00ee37c8a2502460342016c5bb005a003c222402d849620ac0488837063a00ec23c84e10bea172405f80090c021c8c0c6838101e610bc0168a06807720dc415800f0562210426b803781662d943ef40319096003c2f1402185160a3c362401b808e0572007c04d108e186c007850b0d4a1c2c039400f806216ec031804d00a60174420803b00ae210c022882f086600dc41c833119ea041425f8cbd15ba141c45c82530d5208b411380210036073c01e884703e212dc25a8483001e1f64399826d05d20dc40b1400f809a014c02e8841007600c42dd80571086018c022882f086600dc41c8105097e32f456e8227001e155c41d88470c3607c404781d1072a2a7c33986b900e6145c1bb80b101da1bbc40b891280e7211c02e8841007600c42dd80571086018c022882f009a07443398433072a014c01b8839066233d408284bf197a2b7428388b904a608b4113800f0aae20ec30d81f1011e00f435285d1101a1cac3b1826d04a20ba42fb4037908e186c0f8808f09ae00f409780f301121ff401b80730ce215f417586f2811f14a41eb8cd30d49022601e81d104ea1f6436d812880e71ee43d886db02522f52022c315180a081465e8073011201142b381c0811332f44f984b503de07a40dd81ce80e727cc259819703d1018e026805d108216ec02988470af61764031882f034e00f4593827110721f3c3eb85170aae1f6c38d883b0186135c201825902aa028c3238c0080c700ec02b884304b6024202ec0310b76015c42184e100ba0aec3008103027a14ac0b5405d809a00c42dd8057108600ec02e882f09c211e40298105108e186c34e82710a161c8c2b681b10d521e442aa81d504ae19ac65e81010c8a0b9c43980f71071015e0298105009a211c30d809280a700c42dd803b105606dc03980631086138c06d824d025a04f402986510d160d4c047801b0df2015c0c3858480a7014c1ad4063806200ec039804d105e002c42381f1035a20ec30d8527186609c44f6880d1032204c3b187430fa629941ca85a507a60f640318841107223341de82610bd501ce018863680bb00c4092803b08f2172402e84e103aa1c8c2b681b10aa9019617c831508f20aec09d85c90b060f3c0b383e1016a15ca026c169006300c402680e2806301344158001107a00ec42582af0bd2136c0ce806504b600c406788388063211c01485db0686030411b82f7107606d434b839103b209ac40887590e0a0bac1ae810f021200c2032c84b000220f44178079062a0f441e480eb02fa0ee403981bc809b000441e803b108e0134425861b0a421a8c4068813102e1ebc3e987c500ca092c41c81f10016205413885a50ce2021c4218229108215242064065809a212c42385210d46204c3e988190e8620343b1861b007602240f8800b14ca16944f68615010e210c06d806500c7018c423408980760224048884281432f8441d408999aa0136000883d007600a42f481ad098e20ec41c83a1064a211c2bd804d19d21f3a026c847020a0d0c5c885db0af607c44a783690c2a1874044825080770284423861b106e07ec000883d0306044c026803b105604fc3a5875110ae21c436a874110ca204c53286a511c2142c28b8529108618044208433007a2a7c1ca824704de1ff4600879505d61c8445d8241031e0e9c0b980ef026205da01dc001107a20dc0508183009a044c42381b7098e20e418e81e702f2142c421860109c610cc423861b03f62884371803b0e961d4428585170a521cfc410887110ca15c453283950a861e2455085d305061aea0a0c4e3036e04f40a0816b0205013608988470c3607ec000883d1692148440c88130eaa1f4c0d58a21105620e40438149063619cc4f684090b46175c219804d08fa0f4c46584308293211c5a488190eaa2242089c25b108e186c000883d164e09c40a487d90a161484293883b0eaa210c0d58a21105620e41ad81b709c6) (ReplayFast.packedGroup 6 0x7405a402188f20b44024866e8017002c008c84b001f11ac004c5bb005216ec00480111096003c1a1802d0042138c0db804306da01c42c240218022014467a80d1018600c420383990042191430881e48063030c008803b09ca01b4130848f16720db2016c00900720042010c0bd0a3202e2008c00b0042003c425801106b2092c67a80d1005a184435088190eaa266c41d8031017500b607883590496096c1a180bd0a32101c05c4011801e20ac2dd884b002204640ef815280430024005c0290b7500262dd884b0016003c1a188390042030c06884e3036e04ac00480110c6e101c26f867d0112088c0e980fb076614ac07f86590aed00460608010801304ac27180c301a202f40758009014615dc2b8847f0cb215442038077049e0eca010c00f0042077c0f04021823204bc40c8755144220bc18a80d1018601ec096802d01d601cc13e82850e02123c122804b195e003403b80d301f2017c0938685094e1f2c2df400b909601a40078343019e077c41c882b13ca1d4c3a888570e121d04409810710820784005861100ae02ec00486a509e2123c29484b50fbe135c09480b3004a037c1d283a700fe00cc0a8809b1176008415b400b9082030c0ef89e50ea21b5400580c3007e1aa4068804f1186070418a83df08fe021c03b852b0aa215c42658036801720bc07f800b007a09cc3334107913e03c2067c00f107220ac299885710261d4c384874b10e202fc0678841017a184435281070186033c420831501e6053c0944107820e20ba034c00f10960464060801103be01a2007c5bb001e212a011ccf501a21572007c00f106e0cc44e98022800315bc000412f886a0002009c013000104b60c080008257072c00041238c5a0002041c083000103fe07f800080db01b4000412185b6000208ec4990001046e16f8000823317e4000411795ce0002054c0a90001000e00187cc822b0654000411389e60002088cc6f0001043e1098000821b0e2c000410b843a0002082c3750001040e1df8000820312ec00040fb87f6000207bc19f000103c62e6800081df1a3c00040ed83b60002075c64d000103a60b8800081c7057c00040e18baa000206bc0d700010366177800081ab08ec00040d187260002067c3e70001030e1b580008183114400040bd8886000205dcca9000102e60d28000816b06a400040b182b2000200ac015000102be0e18000815b045400040a382b60002050ccb70001024e10c800081231c4c000408f909e0002045c803000102264b68000810f326c000408598ae0002040c3ed000101ee4c0800080e716b4000406f84420002031c5ef000101761fa800080af169c000404f8b520002026c363000101261318000808f17c40004045842e000201dc3f10001008e000836b0726060419889cb19ea20ac10180f10046101c56e85130732086421e83e10a56140c5dd847f0e1d00e60008cf507260dac0c084b904c6101c2a281a515ee144c06980fb118e141421e4031891e0362007c837001e20ac06d800111ba0dba007c00f109500b6000836b0229003e2dd800f106e0004016803111da32f2011c001197a0834078839306d6193422185ad0a56123c25580230cc605fa018c00101e2210441c825b061e00c401c80010a56123c25a83f900ae02f4006403980020dac1fd8ca9007e0952018c001061e16e427b800d0b7a1e6c295807a805b02ec41c40118002072c1b5826305a203fc333400f800204141c98837105e31444c08217115e0f9c1a981451755000e2c980018006210c0018175005a211c0078011009a20dc03c81f5000214845a4814d101a204c40b87af0fb61f4c3e28a7b0c3200c442083dd0a92052c2064031802200b400785bb009a20dc03c8031105600045a488170f8a20643aa884703ea14840a683d3101a15ec1c0854904ba0e4401c84871076284c15a80af09062c5a01cc003119600040c6855f08ca10a4023811d022e2bdc5b383728063211c0fa8153000100b60018175001e16ec008804d106e211c03c81f5006220ac2c4883b063e00045a488190eaa0d2c05b80c910261f4c40688b3005a2104219805d02f6167c15a86130a92122c666402d908e003c2dd804d106e01e40fa858910760c7c0008b4910321d541a580af101a22cc67a80031196006c1de8b99025a08540068caf07e62bc401640318022211c007804d106e01e40fa80030002054c0ba40118006210c41c8847002220dc0018001006207d40f081748063000c2f48011106e212c0008b4910321d54299882b101a22cc41780a10b76003c18382ac803f134c62f4011801e20e409080010022212c52f808510760e442968697066623fc62e80ad09ea1c7414e843c8023003c090809101760002001c031010e00060008003108500060078001107a004414d800f002220ec000883d036e007c1808838803f003c008802b106e05a442380cd12ee149c3a588870ec6184c30c80448023003c000883d02de211c41d8011003e00ec41b80390b3620aa01dc01f001e04840d1883b003e004442386130c32003c0908001107a05b441c855b064a0e8400788710ec60e7c623822f0525007e007884b0a220a5449f4011908e007c2938011106e033444288870e96184c30c8763008a092a008c527108e000441e800f024220bc107824b060e00443528143101a))) (q (ReplayFast.packedGroup 5 0x1b12009c00305a2012402380b100a2043c07e811508fe09f403381d6801f0664558400981de33542f4800900060014425884108e2134c201854901ce19243238521174a0bd428781a10326119a004c1390bd2000c00280091096210441c882f169208dc40687af0fb60b52005c1ed01e9002618a8005109621045a48521101a205c45987c5003d001606a884b0016001409580030702002c466835b08f2018c51380a709f214fa002c003001e0014421882b001611e40318013012a055c30887a3020602bc33287af060a1e4419b86a906f610e421d80ad0a7e1c9400481890316047c41c40138006038c042813b00230b941bd4005801e002c415883710861904002859b00e9003e095800b9096000c1c0809d08d6139408685210d46152412e881707221f1406c808f08ca198c51a855e801311e45338572800b018c01040038006002c05485bb000a000c005833100250016005800306620404002801100f2096c67a80c3001201bc04980590046094c3548bbb08fe0c6404c811500d5002600580030012034456e808b004e01ca002c5bb0006002c4258005001603dc00183bd002200244218cf501a211e404080e9097e10f404a800d15a613f43088190801716ec014884b106e002c42080091982210a005c5bb0016212c00788cd0006006c0db80a504860ef400480d101ca017401280728017212c41b800b105600244218003012e01e2005c00b0b760ef4010400b906e20ac0048b7b108500161988409036601c406b8cf5077a031400285270d46203445982150019001600488428007002c09285bb000a005c00e802d0006002c0db800901a2030c05d80bd002a02440378093022a33640634003886e0024421884b000a0074293802d108220e4041883b074200ac06880c3002a1844352880d10261d8c3d38485099e010419184890bfa163414880cb000500b62dd801d001600b200ec839003a20ec1d083251056212c004884313b6016c3ac401d8b760074017800b0012034406180bb002a013c01f847508b21aa4055402f80720076002801d0666002406880c3009a02842748092803b0ef400280091086034402684e9012a18440574017800a16ec005801c800b212c41b8031006e20ec417883907420c7400488430b76002c0618527019a25dc04f88870e961d4442b8233045e005c3b186d506460dfc2fd8135026e00bc0108293000a21041ea8061006a07cc366402f83da04cc30f82ab005e18e201cc00b01a211e40748081087900de2dd800b05f100c62dd88371096002c41c8009108618dc415859b14ad00b60618120803b01140688c0500e6002403283150116) (q (ReplayFast.packedGroup 4 0x340058005105e0114023811d010a0c5405a800300aa001c00c8123022d000e0088002801b003c00680151072002c041883b000608dc2a4882317c10056001800f001a177441c8237160620aa009c003046e20ec3a283a10eb21d7434187490daa0c8c154820a801b004c000c003001620bc0708045000a011c07680010116003406d8111066a044a009c82f1072002c08d8085045a0232007c0051081002e00784c70006002441b800f1072001442080130c6e002c4174013800620e418e81b7000a2104009804905a220bc2388015107612f4029839107560eb423f8a3905fe1d641bd8855053a0d140ef82be802b000c18e874507421d6442a874910c6259c19180c9016e078c06e8ac0801f003c41b882b017e00144208079007a00540c6801703da135c4eb4017801206c43c8818d106e20ac05f8005108201e401e84d713fa0c7c03e4015800620dc41580bf001200144208079007a22fc20184d7002a07b403a89d70ea61d440c781990e361b5412c841504de110411a8308802b000c26b8403017e00f402482d10b9620ec18f888513fa1d2c3a9818f03321f6c38d8259082a1194220866b0612191411f400f906e20e44158005108214cc3a587530e12000c3d780bf080603cc26b87df0462087c2628109001e0e940198239091a) (ReplayFast.packedGroup 1 0x5bb001205b40058105000200340028841107220ac00182f90025000e005804902160b442a040018002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h28 h30 h43 h56 h58 h60 h61 h63 h64 h92 h94 h120 h122 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R u1 Z6 1),(R u1 Z6 1)⟩,Z887,Z1765,(R u37 Z2719 37)⟩,⟨(R u7 Z340 7),(R Z1020 u92 92),(R Z2059 u103 103),(R u121 Z2939 121)⟩,⟨(R (R Z541 u67 67) u107 107),Z1213,(R u101 Z2313 101),Z3427⟩,⟨(R u71 Z742 71),(R (R Z1471 u30 30) u61 61),(R u57 Z2499 57),Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,Z910,Z1851,(R Z2776 u56 56)⟩,⟨(R u1 Z401 1),Z1067,Z2144,(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨Z587,(R u57 Z1244 57),(R u14 Z2345 14),Z3501⟩,⟨(R u14 Z773 14),(R u63 Z1566 63),(R Z2565 u58 58),Z3696⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4111 u60 60) u124 124),(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z943 u3 3),(R u37 Z1906 37),Z2799⟩,⟨(R u14 Z453 14),Z1125,(R (R u43 Z2191 43) u59 59),Z3319⟩,⟨Z644,(R u121 Z1280 121),(R Z2381 u78 78),Z3531⟩,⟨Z811,(R (R Z1630 u30 30) u64 64),(R Z2620 u59 59),Z3759⟩⟩,⟨⟨(R u14 Z265 14),Z974,(R u101 Z1940 101),(R u120 Z2898 120)⟩,⟨(R Z488 u78 78),(R u71 Z1171 71),Z2260,Z3353⟩,⟨Z705,(R (R Z1365 u28 28) u59 59),(R Z2460 u64 64),Z3579⟩,⟨Z865,Z1730,(R (R Z2668 u56 56) u60 60),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z895,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u101 Z2736 101)⟩,⟨Z360,Z1025,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨(R Z569 u28 28),Z1220,Z2325,Z3437⟩,⟨(R u71 Z749 71),(R Z1496 u94 94),(R u121 Z2519 121),Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,Z915,Z1866,Z2784⟩,⟨(R u65 Z422 65),Z1077,Z2156,(R (R Z3205 u122 122) u128 128)⟩,⟨(R Z596 u92 92),(R u57 Z1251 57),(R u14 Z2349 14),Z3508⟩,⟨Z777,Z1580,(R Z2588 u122 122),Z3712⟩⟩,⟨⟨⟨Z183,(R (R Z4159 u60 60) u124 124),Z183,Z183⟩,Z950,(R u37 Z1912 37),(R u63 Z2824 63)⟩,⟨(R u14 Z457 14),(R u7 Z1137 7),(R (R u43 Z2196 43) u59 59),Z3327⟩,⟨(R u14 Z657 14),(R (R Z1312 u28 28) u58 58),(R u63 (R u43 Z2388 43) 63),Z3557⟩,⟨(R u1 Z825 1),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2640,Z3764⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z991 u28 28),Z2024,(R u120 Z2908 120)⟩,⟨Z493,Z1182,(R (R Z2270 u107 107) u124 124),Z3384⟩,⟨(R u7 Z714 7),Z1381,Z2476,Z3594⟩,⟨Z871,(R Z1735 u33 33),(R u120 Z2679 120),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,Z1839,Z2753⟩,⟨(R u71 Z367 71),Z1032,(R u121 Z2100 121),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,⟨Z573,(R u120 Z1224 120),(R u14 Z2333 14),Z3446⟩,⟨(R u14 Z761 14),Z1553,(R u121 Z2532 121),Z3661⟩⟩,⟨⟨⟨Z155,(R (R Z4014 u60 60) u124 124),Z155,Z155⟩,Z921,Z1870,(R u120 Z2791 120)⟩,⟨(R u14 Z441 14),(R Z1097 u30 30),(R Z2166 u122 122),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u14 Z600 14),(R u121 Z1265 121),Z2366,Z3514⟩,⟨Z794,Z1585,(R Z2593 u122 122),Z3718⟩⟩,⟨⟨Z187,Z958,Z1931,(R u120 Z2839 120)⟩,⟨Z469,(R u7 Z1148 7),(R u43 Z2227 43),Z3333⟩,⟨(R u14 Z667 14),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2412,Z3568⟩,⟨Z833,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2644,Z3776⟩⟩,⟨⟨(R u71 Z320 71),(R Z995 u28 28),(R (R Z2036 u39 39) u56 56),(R u57 Z2926 57)⟩,⟨(R u43 Z500 43),Z1193,Z2276,Z3390⟩,⟨(R u7 Z722 7),(R Z1389 u92 92),(R Z2484 u128 128),Z3615⟩,⟨Z877,Z1752,(R u120 Z2686 120),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1845,Z2770⟩,⟨Z386,Z1051,(R Z2140 u58 58),(R u121 Z3149 121)⟩,⟨Z579,(R u120 Z1228 120),Z2340,Z3472⟩,⟨(R u14 Z769 14),(R u63 Z1560 63),Z2548,Z3670⟩⟩,⟨⟨⟨Z159,(R (R Z4047 u60 60) u124 124),Z159,Z159⟩,Z932,(R u101 Z1892 101),(R u120 Z2795 120)⟩,⟨(R u14 Z447 14),(R Z1102 u30 30),(R u43 Z2175 43),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z625 u5 5),(R u121 Z1274 121),(R Z2377 u78 78),Z3525⟩,⟨Z804,(R Z1605 u127 127),(R Z2615 u59 59),Z3724⟩⟩,⟨⟨(R Z191 u67 67),(R Z969 u67 67),(R u101 Z1936 101),(R u120 Z2888 120)⟩,⟨Z481,(R u71 Z1163 71),Z2234,Z3338⟩,⟨(R (R u14 Z675 14) u30 30),Z1341,Z2439,Z3574⟩,⟨(R u65 Z849 65),Z1726,Z2650,Z3783⟩⟩,⟨⟨Z334,Z1000,(R u120 Z2054 120),(R u121 Z2935 121)⟩,⟨Z520,(R Z1205 u56 56),(R u101 Z2304 101),Z3408⟩,⟨(R u71 Z733 71),Z1393,Z2488,Z3620⟩,⟨Z881,Z1758,(R u37 Z2703 37),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3841,(R u1 Z15 1),(R u1 Z15 1)⟩,Z891,(R u43 Z1773 43),(R u101 Z2729 101)⟩,⟨(R u7 Z341 7),(R Z1021 u92 92),Z2064,(R u121 Z2940 121)⟩,⟨(R (R Z545 u67 67) u107 107),(R u120 Z1215 120),(R u101 Z2316 101),Z3432⟩,⟨(R u71 Z745 71),(R (R Z1472 u30 30) u61 61),(R u57 Z2503 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,Z911,Z1853,(R u120 Z2780 120)⟩,⟨Z410,(R Z1072 u69 69),Z2148,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨(R Z593 u92 92),(R u57 Z1245 57),Z2346,Z3503⟩,⟨(R u14 Z774 14),(R u63 Z1569 63),(R Z2566 u58 58),Z3707⟩⟩,⟨⟨⟨Z178,(R (R Z4137 u60 60) u124 124),Z178,Z178⟩,Z945,(R u37 Z1907 37),Z2804⟩,⟨Z454,(R Z1126 u94 94),(R (R u43 Z2193 43) u59 59),Z3321⟩,⟨(R (R Z646 u69 69) u78 78),Z1288,Z2382,Z3534⟩,⟨(R u1 Z814 1),(R (R Z1631 u28 28) u64 64),Z2632,Z3760⟩⟩,⟨⟨(R u14 Z267 14),Z977,(R u101 Z1941 101),(R u120 Z2901 120)⟩,⟨(R Z489 u78 78),(R u71 Z1172 71),Z2262,Z3372⟩,⟨(R u7 Z707 7),(R (R Z1366 u28 28) u59 59),(R Z2461 u64 64),Z3589⟩,⟨Z866,Z1731,(R u120 Z2674 120),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z897,Z1818,(R u101 Z2740 101)⟩,⟨(R u71 Z362 71),Z1027,(R u57 (R u43 Z2076 43) 57),(R u121 Z2944 121)⟩,⟨(R Z570 u28 28),(R u120 Z1221 120),Z2329,Z3439⟩,⟨(R u71 Z751 71),(R Z1497 u94 94),(R u121 Z2523 121),Z3656⟩⟩,⟨⟨⟨Z87,(R (R Z3957 u60 60) u124 124),Z87,Z87⟩,Z916,Z1867,Z2786⟩,⟨(R u65 Z428 65),Z1080,Z2158,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R Z597 u92 92),(R u57 Z1253 57),Z2356,Z3509⟩,⟨Z783,Z1581,(R Z2589 u122 122),Z3713⟩⟩,⟨⟨⟨Z184,(R (R Z4165 u60 60) u124 124),Z184,Z184⟩,Z952,(R u37 Z1913 37),(R (R Z2829 u39 39) u56 56)⟩,⟨(R u14 Z458 14),(R u7 Z1139 7),Z2223,Z3328⟩,⟨(R u14 Z659 14),(R (R Z1313 u30 30) u58 58),(R u63 Z2392 63),Z3563⟩,⟨(R u1 Z827 1),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2641,Z3769⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z992 u28 28),Z2029,(R (R u120 Z2909 120) u128 128)⟩,⟨Z496,Z1183,(R (R Z2272 u107 107) u124 124),Z3385⟩,⟨(R u7 Z716 7),Z1384,Z2479,Z3596⟩,⟨Z873,Z1749,(R u120 Z2680 120),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3876,(R u1 Z41 1),(R u1 Z41 1)⟩,Z903,Z1842,Z2758⟩,⟨(R u71 Z368 71),(R Z1046 u5 5),(R u121 Z2109 121),(R u121 Z3136 121)⟩,⟨Z574,Z1225,Z2335,Z3452⟩,⟨(R u14 Z762 14),Z1554,Z2541,Z3663⟩⟩,⟨⟨⟨Z156,Z4025,Z156,Z156⟩,Z922,(R u37 Z1885 37),(R u120 Z2792 120)⟩,⟨Z443,(R Z1098 u30 30),(R Z2167 u122 122),(R u63 Z3231 63)⟩,⟨(R u14 Z602 14),(R u121 Z1268 121),Z2367,Z3515⟩,⟨Z801,Z1590,Z2594,Z3719⟩⟩,⟨⟨(R Z188 u67 67),Z961,(R u101 Z1932 101),Z2845⟩,⟨Z470,(R u7 Z1149 7),(R u43 Z2228 43),Z3334⟩,⟨(R u14 Z670 14),(R (R Z1338 u92 92) u122 122),(R (R (R Z2433 u103 103) u107 107) u127 127),Z3569⟩,⟨(R u65 Z840 65),Z1712,Z2645,Z3778⟩⟩,⟨⟨(R u71 Z321 71),(R Z996 u28 28),(R u120 Z2049 120),(R u57 Z2927 57)⟩,⟨(R u43 Z503 43),Z1194,(R u37 Z2278 37),Z3394⟩,⟨(R u7 Z723 7),(R Z1390 u92 92),(R Z2485 u128 128),Z3616⟩,⟨Z878,Z1753,Z2689,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,Z1846,Z2771⟩,⟨Z387,Z1054,(R Z2141 u58 58),(R u121 Z3150 121)⟩,⟨Z581,Z1235,Z2341,Z3477⟩,⟨(R u14 Z770 14),(R u63 Z1562 63),Z2560,Z3677⟩⟩,⟨⟨⟨Z160,(R (R Z4062 u60 60) u124 124),Z160,Z160⟩,Z935,(R u101 Z1901 101),Z2796⟩,⟨Z450,Z1109,(R u43 Z2183 43),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z637,(R u121 Z1276 121),(R Z2378 u78 78),Z3527⟩,⟨(R Z805 u78 78),Z1606,(R Z2616 u59 59),Z3733⟩⟩,⟨⟨(R u14 Z261 14),Z970,(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨Z482,(R u71 Z1165 71),Z2236,Z3339⟩,⟨(R (R u14 Z676 14) u30 30),Z1358,(R Z2456 u64 64),Z3575⟩,⟨(R u65 Z851 65),Z1727,Z2651,Z3784⟩⟩,⟨⟨(R u7 Z337 7),(R Z1017 u92 92),Z2055,(R u121 Z2936 121)⟩,⟨Z522,(R Z1206 u56 56),(R u101 Z2307 101),Z3410⟩,⟨(R u71 Z736 71),Z1447,(R u57 Z2490 57),Z3632⟩,⟨Z882,(R Z1760 u97 97),(R u37 Z2710 37),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3854,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z892,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u101 Z2732 101)⟩,⟨(R u7 Z342 7),(R Z1022 u92 92),(R u57 (R u43 Z2067 43) 57),(R u121 Z2941 121)⟩,⟨Z546,(R u120 Z1217 120),(R u101 Z2320 101),Z3433⟩,⟨(R u71 Z746 71),(R Z1494 u94 94),(R Z2511 u33 33),Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,Z912,Z1857,(R u120 Z2781 120)⟩,⟨(R u65 Z415 65),(R Z1075 u69 69),Z2150,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨Z594,(R u57 Z1248 57),(R u14 Z2347 14),Z3505⟩,⟨Z775,(R u63 Z1571 63),(R Z2567 u58 58),Z3708⟩⟩,⟨⟨⟨Z181,(R (R Z4150 u60 60) u124 124),Z181,Z181⟩,Z947,(R u37 Z1908 37),Z2806⟩,⟨Z455,(R Z1128 u94 94),(R (R u43 Z2194 43) u59 59),Z3322⟩,⟨(R (R Z647 u69 69) u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u43 Z2383 43),Z3550⟩,⟨(R u1 Z819 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2637,Z3762⟩⟩,⟨⟨(R Z270 u5 5),Z980,Z2011,(R (R u120 Z2906 120) u128 128)⟩,⟨(R Z491 u78 78),(R u71 Z1174 71),Z2264,Z3373⟩,⟨(R u7 Z710 7),(R Z1367 u59 59),Z2466,Z3591⟩,⟨Z868,Z1732,Z2676,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3873,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z899,Z1819,(R u101 Z2742 101)⟩,⟨(R u71 Z365 71),Z1028,(R u57 (R u43 Z2080 43) 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z571 u28 28),Z1222,Z2330,Z3443⟩,⟨Z758,(R Z1498 u94 94),(R u121 Z2525 121),Z3658⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,Z917,Z1868,Z2788⟩,⟨Z436,Z1083,Z2161,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R Z598 u92 92),(R u57 Z1254 57),Z2358,Z3510⟩,⟨Z790,Z1582,(R Z2591 u122 122),Z3715⟩⟩,⟨⟨Z185,Z954,(R u37 Z1914 37),(R u120 Z2833 120)⟩,⟨(R u14 Z459 14),(R u7 Z1141 7),(R u43 Z2224 43),Z3330⟩,⟨(R u14 Z663 14),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 (R u43 Z2394 43) 63),Z3564⟩,⟨(R u1 Z828 1),(R (R Z1656 u94 94) u128 128),Z2642,Z3774⟩⟩,⟨⟨(R u7 Z314 7),Z993,(R (R Z2034 u39 39) u56 56),(R (R u120 Z2910 120) u128 128)⟩,⟨(R u43 Z497 43),Z1184,(R (R Z2273 u107 107) u124 124),Z3386⟩,⟨(R u7 Z719 7),Z1387,(R Z2482 u128 128),Z3613⟩,⟨Z875,Z1750,Z2683,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3877,(R u1 Z42 1),(R u1 Z42 1)⟩,Z904,Z1843,Z2760⟩,⟨(R u71 Z369 71),(R Z1049 u5 5),Z2117,(R u121 Z3137 121)⟩,⟨Z576,(R u120 Z1226 120),(R u14 Z2336 14),Z3458⟩,⟨Z764,Z1556,Z2544,Z3665⟩⟩,⟨⟨⟨Z157,Z4027,Z157,Z157⟩,Z924,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2793 120)⟩,⟨Z444,(R Z1100 u30 30),(R Z2168 u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u14 Z605 14),(R u121 Z1270 121),Z2369,Z3521⟩,⟨Z802,Z1591,Z2600,Z3721⟩⟩,⟨⟨(R Z189 u67 67),(R Z964 u67 67),(R u101 Z1933 101),(R (R Z2858 u103 103) u127 127)⟩,⟨Z476,(R u71 Z1158 71),(R u43 Z2230 43),Z3335⟩,⟨(R (R u14 Z673 14) u30 30),(R (R Z1339 u94 94) u122 122),(R (R (R Z2434 u103 103) u107 107) u127 127),Z3570⟩,⟨(R u65 Z843 65),Z1723,Z2646,Z3780⟩⟩,⟨⟨(R u71 Z330 71),Z997,(R u120 Z2051 120),(R u57 Z2928 57)⟩,⟨(R u43 Z509 43),Z1196,(R u37 Z2285 37),Z3397⟩,⟨(R u7 Z725 7),(R Z1391 u92 92),(R Z2486 u128 128),Z3618⟩,⟨Z879,Z1754,(R u120 Z2692 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,Z1848,Z2772⟩,⟨(R u1 Z389 1),Z1058,(R Z2142 u58 58),Z3158⟩,⟨Z583,(R u57 Z1239 57),(R u14 Z2342 14),Z3488⟩,⟨(R u14 Z771 14),(R u63 Z1563 63),(R Z2562 u58 58),Z3689⟩⟩,⟨⟨⟨Z161,(R (R Z4076 u60 60) u124 124),Z161,Z161⟩,(R Z938 u3 3),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2797⟩,⟨(R u14 Z451 14),(R Z1123 u94 94),(R u43 Z2185 43),Z3317⟩,⟨Z638,(R u121 Z1277 121),(R Z2379 u78 78),Z3528⟩,⟨(R Z806 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2618 u59 59),Z3756⟩⟩,⟨⟨(R u14 Z262 14),Z971,(R u101 Z1938 101),(R u120 Z2895 120)⟩,⟨Z486,(R u71 Z1167 71),Z2238,Z3341⟩,⟨(R (R u14 Z677 14) u30 30),(R (R Z1363 u28 28) u59 59),(R Z2458 u64 64),Z3577⟩,⟨Z859,Z1728,Z2657,Z3787⟩⟩,⟨⟨(R u7 Z338 7),(R Z1018 u92 92),(R u120 Z2056 120),(R u121 Z2937 121)⟩,⟨Z525,Z1210,(R u101 Z2310 101),Z3424⟩,⟨(R u71 Z739 71),(R (R Z1469 u30 30) u61 61),(R u57 Z2493 57),Z3633⟩,⟨Z883,(R Z1761 u97 97),(R u37 Z2712 37),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u101 Z2734 101)⟩,⟨(R u7 Z343 7),Z1023,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R Z567 u28 28),Z1219,(R u101 Z2322 101),Z3434⟩,⟨(R u71 Z748 71),(R Z1495 u94 94),(R u121 Z2516 121),Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,Z913,Z1865,(R u120 Z2783 120)⟩,⟨(R u65 Z418 65),Z1076,Z2154,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R Z595 u92 92),(R u57 Z1250 57),(R u14 Z2348 14),Z3506⟩,⟨Z776,(R u63 Z1572 63),Z2586,Z3710⟩⟩,⟨⟨⟨Z182,(R (R Z4155 u60 60) u124 124),Z182,Z182⟩,Z948,(R u37 Z1911 37),(R u63 Z2817 63)⟩,⟨Z456,(R u7 Z1135 7),(R (R u43 Z2195 43) u59 59),Z3325⟩,⟨(R u14 Z653 14),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u63 Z2385 63),Z3555⟩,⟨(R u1 Z823 1),(R (R Z1653 u92 92) u94 94),Z2639,Z3763⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z986,Z2022,(R (R u120 Z2907 120) u128 128)⟩,⟨(R Z492 u78 78),(R u71 Z1175 71),Z2267,Z3382⟩,⟨(R u7 Z713 7),Z1378,Z2472,Z3593⟩,⟨Z869,(R Z1734 u33 33),Z2677,Z3794⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,Z901,Z1833,Z2748⟩,⟨(R u71 Z366 71),Z1030,(R u121 Z2096 121),(R u121 Z3040 121)⟩,⟨(R Z572 u28 28),(R u120 Z1223 120),Z2332,Z3445⟩,⟨(R u14 Z759 14),Z1499,(R u121 Z2529 121),Z3660⟩⟩,⟨⟨⟨Z153,(R (R Z3996 u60 60) u124 124),Z153,Z153⟩,Z919,Z1869,(R u120 Z2790 120)⟩,⟨Z440,Z1089,(R Z2164 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨Z599,Z1256,Z2361,Z3512⟩,⟨Z791,Z1584,(R Z2592 u122 122),Z3716⟩⟩,⟨⟨Z186,Z956,(R u37 Z1915 37),(R u120 Z2836 120)⟩,⟨Z460,(R u7 Z1145 7),(R u43 Z2225 43),Z3331⟩,⟨(R u14 Z665 14),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u63 (R u43 Z2401 43) 63),Z3566⟩,⟨(R u1 Z830 1),(R (R Z1657 u92 92) u128 128),Z2643,Z3775⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z994 u28 28),(R (R Z2035 u39 39) u56 56),(R (R u120 Z2911 120) u128 128)⟩,⟨Z499,Z1187,(R (R Z2274 u107 107) u124 124),Z3388⟩,⟨(R u7 Z720 7),(R Z1388 u92 92),Z2483,Z3614⟩,⟨Z876,Z1751,(R u120 Z2685 120),Z3820⟩⟩⟩,⟨⟨⟨⟨Z61,Z3878,Z61,Z61⟩,Z905,Z1844,Z2762⟩,⟨(R u71 Z370 71),Z1050,(R Z2138 u58 58),(R u121 Z3138 121)⟩,⟨Z577,(R u120 Z1227 120),(R u14 Z2339 14),Z3460⟩,⟨Z768,(R u63 Z1557 63),Z2545,Z3668⟩⟩,⟨⟨⟨Z158,(R (R Z4031 u60 60) u124 124),Z158,Z158⟩,Z926,(R u101 Z1891 101),(R u120 Z2794 120)⟩,⟨(R u14 Z446 14),(R Z1101 u30 30),(R Z2169 u122 122),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u14 Z609 14),(R u121 Z1271 121),Z2372,Z3524⟩,⟨Z803,(R Z1603 u127 127),Z2607,Z3722⟩⟩,⟨⟨(R Z190 u67 67),(R Z966 u67 67),(R u101 Z1934 101),(R u120 Z2886 120)⟩,⟨Z480,(R u71 Z1161 71),(R u43 Z2232 43),Z3337⟩,⟨(R u14 Z674 14),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2435,Z3572⟩,⟨(R u65 Z845 65),Z1724,Z2647,Z3782⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z999,(R u120 Z2053 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z514 u3 3),Z1199,(R Z2299 u61 61),Z3403⟩,⟨Z728,(R Z1392 u92 92),(R Z2487 u128 128),Z3619⟩,⟨Z880,Z1755,Z2700,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,Z909,Z1849,Z2773⟩,⟨(R u1 Z398 1),Z1064,(R Z2143 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z585,(R u57 Z1242 57),(R u14 Z2344 14),Z3500⟩,⟨(R u14 Z772 14),Z1564,(R Z2563 u58 58),Z3690⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4105,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z940 u3 3),Z1905,Z2798⟩,⟨(R u14 Z452 14),(R Z1124 u94 94),(R u43 Z2188 43),Z3318⟩,⟨Z641,(R u121 Z1279 121),(R Z2380 u78 78),Z3530⟩,⟨(R Z808 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2619 u59 59),Z3758⟩⟩,⟨⟨(R u14 Z264 14),Z973,(R u101 Z1939 101),(R u120 Z2897 120)⟩,⟨(R Z487 u78 78),(R u71 Z1169 71),Z2241,Z3351⟩,⟨(R (R u14 Z678 14) u30 30),(R (R Z1364 u28 28) u59 59),(R Z2459 u64 64),Z3578⟩,⟨Z864,Z1729,Z2663,Z3789⟩⟩,⟨⟨(R u7 Z339 7),Z1019,(R u120 Z2057 120),(R u121 Z2938 121)⟩,⟨Z531,(R u120 Z1212 120),(R u101 Z2311 101),Z3425⟩,⟨(R u71 Z740 71),(R (R Z1470 u30 30) u61 61),(R u57 Z2497 57),Z3635⟩,⟨Z884,(R Z1763 u97 97),(R u37 Z2716 37),Z3837⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
