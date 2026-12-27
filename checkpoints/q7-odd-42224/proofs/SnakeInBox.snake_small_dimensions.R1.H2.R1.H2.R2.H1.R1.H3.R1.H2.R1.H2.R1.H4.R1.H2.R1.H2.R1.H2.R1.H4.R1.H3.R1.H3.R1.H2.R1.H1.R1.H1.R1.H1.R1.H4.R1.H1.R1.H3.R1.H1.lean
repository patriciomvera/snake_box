import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2486424 : Store4 := (node (node (node (node (node (lf 286739) (lf 59376849494028) (lf 14967054535) (lf 679987)) (node (lf 10537345171) (lf 3959840803) (lf 139103053652125) (lf 3187075)) (node (lf 2080595991) (lf 69823216705591) (lf 65427854647335) (lf 3195235)) (node (lf 15369314467) (lf 468422745127436296) (lf 139104396091627) (lf 15369314467))) (node (node (lf 2751668233) (lf 16040468655) (lf 123159866671256) (lf 138554908639444)) (node (lf 100615985504407) (lf 531458844581478422) (lf 1144037465621479582) (lf 3260687)) (node (lf 1318945) (lf 140200686117023) (lf 7047274597) (lf 1376296)) (node (lf 10847144912193109418018) (lf 7315496973) (lf 69826572574827) (lf 10847144912193109418018))) (node (node (lf 148437157003280) (lf 62125695672361) (lf 53332555817045) (lf 16980599019)) (node (lf 10805780631) (lf 549473243359494186) (lf 1013431976714764448) (lf 3326241)) (node (lf 53330676293649) (lf 12953575609) (lf 7449976939) (lf 2080894)) (node (lf 468400752277372936) (lf 7583965201) (lf 140203773485231) (lf 468400752277372936))) (node (node (lf 14026940553) (lf 132503030833321) (lf 105180088500219139439820828) (lf 16980484317)) (node (lf 1286173) (lf 105565599924380) (lf 15772442787) (lf 3162443)) (node (lf 123705863905425) (lf 125908377247941) (lf 68726792478821) (lf 123705863905425)) (node (lf 58827831877675) (lf 1794259) (lf 132507192074449) (lf 58827831877675)))) (node (node (node (lf 872488965) (lf 3288719399) (lf 118761350283414) (lf 2007251)) (node (lf 10470228114) (lf 12550824099) (lf 69825498701915) (lf 3285391)) (node (lf 6375596055) (lf 69823216672799) (lf 4353900032388126785574) (lf 3260783)) (node (lf 15302230178) (lf 1794253) (lf 139104396091621) (lf 15302230178))) (node (node (lf 11275468937) (lf 16040452263) (lf 6241869851) (lf 1684415537855905846)) (node (lf 10671546515) (lf 855785096552530070) (lf 53332555735073) (lf 3227927)) (node (lf 35736342749209) (lf 140200551833775) (lf 7047274537) (lf 1490998)) (node (lf 127005338443943) (lf 15906513101) (lf 69826438324327) (lf 127005338443943))) (node (node (lf 1187857) (lf 35737416572945) (lf 51133398294557) (lf 17114816731)) (node (lf 7969822190145161576584) (lf 12819325083) (lf 1859683) (lf 3326247)) (node (lf 106113677910173) (lf 12953526433) (lf 7181459499) (lf 106113677910173)) (node (lf 11879653543) (lf 123709085556881) (lf 1974385) (lf 11879653543))) (node (node (lf 7674638256168252833928) (lf 106114751733905) (lf 123709890977949) (lf 572024230805094462)) (node (lf 17594132414476) (lf 1564735) (lf 486445941139456068) (lf 3293515)) (node (lf 8265006124671490523280) (lf 21878325319) (lf 62129722662989) (lf 8265006124671490523280)) (node (lf 129204361732267) (lf 51132995625029) (lf 1085498367919390896) (lf 129204361732267)))) (node (node (node (lf 1122313) (lf 4228243499) (lf 6510288981) (lf 2056371)) (node (lf 17044108140563) (lf 34638307581975) (lf 15101321435) (lf 3326217)) (node (lf 14966595743) (lf 106115691405495) (lf 127008828350631) (lf 3228023)) (node (lf 30239321546787) (lf 1679437) (lf 139104396091565) (lf 30239321546787))) (node (node (lf 24740957888517) (lf 26941189365801) (lf 14967087323) (lf 8389615707)) (node (lf 1253401) (lf 106115288719529) (lf 436900847076114464) (lf 3195163)) (node (lf 35736342732825) (lf 9371806279240076607646) (lf 7584161833) (lf 1736788)) (node (lf 819750800968704162) (lf 8707854109071898083468) (lf 13503584176538450182190) (lf 819750800968704162))) (node (node (lf 2214731785) (lf 91882494582086001678942224) (lf 53332555767837) (lf 2072701)) (node (lf 50031738724379) (lf 16980123835) (lf 7181492323) (lf 3178801)) (node (lf 123708011454623) (lf 5704884293) (lf 16040943843) (lf 123708011454623)) (node (lf 128105521160359) (lf 131955422757008) (lf 62129722499121) (lf 128105521160359))) (node (node (lf 369322658980085779) (lf 1466419) (lf 139103322218709) (lf 4686022498755334094910)) (node (lf 1286299) (lf 69823350956091) (lf 59380608049220) (lf 3244381)) (node (lf 441380254091886627) (lf 5436399625) (lf 62129722466349) (lf 441380254091886627)) (node (lf 837765199746654370) (lf 50583239802948) (lf 974947) (lf 837765199746654370)))) (node (node (node (lf 2751537157) (lf 7449600047) (lf 15101272277) (lf 1126034062429536434)) (node (lf 1252017190694215698) (lf 279253416822489110) (lf 15101321375) (lf 3326221)) (node (lf 12819095703) (lf 106115691372719) (lf 1044962122311188646) (lf 3219847)) (node (lf 56628540153895) (lf 7315497029) (lf 139104127393965) (lf 56628540153895))) (node (node (lf 112711552868493) (lf 62125695688745) (lf 16846151899) (lf 8523833403)) (node (lf 48380659310614) (lf 105565532782744) (lf 123710025113761) (lf 3326235)) (node (lf 53330676293661) (lf 4362584112) (lf 132506789388457) (lf 1884262)) (node (lf 57727649128487) (lf 62128917192781) (lf 140203907735783) (lf 57727649128487))) (node (node (lf 5436088337) (lf 106114751783081) (lf 68725718556749) (lf 68727664902236)) (node (lf 120409073885339) (lf 12953428125) (lf 15772459235) (lf 3350935)) (node (lf 106113677893777) (lf 5704818693) (lf 1941613) (lf 106113677893777)) (node (lf 8560118009301034123400) (lf 1522266157712302098) (lf 508967238280806448) (lf 8560118009301034123400))) (node (node (lf 1728659) (lf 417811) (lf 139103322218653) (lf 140204511707326)) (node (lf 2214846491) (lf 69823350956079) (lf 1892455) (lf 3244383)) (node (lf 11476983971) (lf 468422745127436356) (lf 68726792233005) (lf 11476983971)) (node (lf 59926403964941) (lf 121510599237829) (lf 1007699) (lf 59926403964941))))) (node (node (node (node (lf 141839281831940) (lf 1417387) (lf 14966907031) (lf 549504032302579762)) (node (lf 14295441555) (lf 12550856883) (lf 8265136760400524181660) (lf 3195139)) (node (lf 4228112411) (lf 69823216705583) (lf 4353927054535982596166) (lf 3228003)) (node (lf 15369347235) (lf 468422745127419912) (lf 132507057873069) (lf 15369347235))) (node (node (lf 9740061028098951421956) (lf 11745452199) (lf 1794139) (lf 8523800679)) (node (lf 10671562903) (lf 105015642841255) (lf 1843297) (lf 3293455)) (node (lf 18144022470681) (lf 140200551866551) (lf 57731273498665) (lf 102266124582956)) (node (lf 100616656707747) (lf 3984911095072614285324) (lf 69826572574823) (lf 100616656707747))) (node (node (lf 1302673) (lf 35737416605713) (lf 68725987057755) (lf 16980599003)) (node (lf 10268893321) (lf 549473243359494170) (lf 1013431976714698912) (lf 3211559)) (node (lf 87046200935750735069642768) (lf 12953575601) (lf 7315742819) (lf 87046200935750735069642768)) (node (lf 57177356419080) (lf 62128917192721) (lf 140203773452463) (lf 57177356419080))) (node (node (lf 11879587985) (lf 106114751766673) (lf 105181121531399715726917660) (lf 1139548161054703836)) (node (lf 18143888236557) (lf 138551351525548) (lf 1053968771944571042) (lf 3195211)) (node (lf 123708011454617) (lf 14228750533) (lf 59930565189677) (lf 123708011454617)) (node (lf 58827831894059) (lf 1728659) (lf 1085498367919587536) (lf 58827831894059)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 122060287819926) (lf 2007219)) (node (lf 14228357266) (lf 12550824083) (lf 69825498701855) (lf 3293443)) (node (lf 6375858207) (lf 96114251527134608856825886) (lf 131407277777095) (lf 3285391)) (node (lf 15302230184) (lf 1925325) (lf 132507057823949) (lf 15302230184))) (node (node (lf 1155085) (lf 16040583343) (lf 6376087579) (lf 2056315)) (node (lf 12282159251) (lf 828762948696850582) (lf 436900847076180048) (lf 3277079)) (node (lf 53328528793625) (lf 140200551833759) (lf 7584161893) (lf 138550679928886)) (node (lf 127005875314855) (lf 14832738501) (lf 69826438291503) (lf 127005875314855))) (node (node (lf 1140957193) (lf 62126769446953) (lf 68725718605853) (lf 17114816699)) (node (lf 1269787) (lf 9224227823600260169882) (lf 6913040483) (lf 3195179)) (node (lf 123705863954589) (lf 12953460897) (lf 4501501009324950700074) (lf 123705863954589)) (node (lf 12416524455) (lf 132505178579089) (lf 62129856946225) (lf 12416524455))) (node (node (lf 1204243) (lf 132504104607913) (lf 139103053766869) (lf 572024230804963390)) (node (lf 50579682598938) (lf 35738356244535) (lf 59380608049250) (lf 3342667)) (node (lf 1335331) (lf 1884359) (lf 62129722662957) (lf 1335331)) (node (lf 129204227498147) (lf 414379549934633028) (lf 1085498367650955440) (lf 129204227498147)))) (node (node (node (lf 1140924421) (lf 7449468971) (lf 53332287332377) (lf 1859795)) (node (lf 30238247673875) (lf 65425170161703) (lf 140202833862875) (lf 3178765)) (node (lf 10671579287) (lf 106115691405487) (lf 131407143297191) (lf 3252619)) (node (lf 56627600613411) (lf 5436448837) (lf 132507057627309) (lf 56627600613411))) (node (node (lf 42334217805837) (lf 35737416622125) (lf 14832853203) (lf 8389615675)) (node (lf 18143619768329) (lf 106115288719513) (lf 436900846807679008) (lf 3244315)) (node (lf 53328528777241) (lf 1581121) (lf 132506789404901) (lf 1835104)) (node (lf 1035923583082487970) (lf 1712209) (lf 132507192090855) (lf 1035923583082487970))) (node (node (lf 3288473609) (lf 91882494649641645491191824) (lf 68725987057741) (lf 68727664902236)) (node (lf 10404368998033204142098) (lf 12550774941) (lf 6913024035) (lf 3309873)) (node (lf 88521223381137) (lf 6778626117) (lf 16846282987) (lf 88521223381137)) (node (lf 128104447402121) (lf 1728595) (lf 508967238281003088) (lf 128104447402121))) (node (node (lf 1237139) (lf 450611) (lf 123709890928797) (lf 140204578824383)) (node (lf 1319069) (lf 35738356211759) (lf 15638241477) (lf 3277149)) (node (lf 1368227) (lf 5973254153) (lf 68726792429645) (lf 1368227)) (node (lf 1053937981860438178) (lf 50583441154116) (lf 974931) (lf 1053937981860438178)))) (node (node (node (lf 22541666230281) (lf 4058562945784431853606) (lf 14564368537) (lf 16980549861)) (node (lf 1252030385236402194) (lf 531458844581576742) (lf 140202833862815) (lf 3162383)) (node (lf 14966579351) (lf 106115691372703) (lf 1071983720075411622) (lf 1245208)) (node (lf 56628540137507) (lf 5167947789) (lf 8855504637150434525356) (lf 56628540137507))) (node (node (lf 112711552966797) (lf 62126769446959) (lf 14967070875) (lf 8255266875)) (node (lf 48380189523976) (lf 1531963) (lf 123709890961617) (lf 3178785)) (node (lf 35736342700049) (lf 4362584096) (lf 131957033582820) (lf 1966192)) (node (lf 57727112241161) (lf 53331750395921) (lf 132507192058031) (lf 57727112241161))) (node (node (lf 5436219409) (lf 132503030849705) (lf 51132995575837) (lf 8389492828)) (node (lf 120407194820755) (lf 16980123821) (lf 15369789603) (lf 3211591)) (node (lf 123705863938193) (lf 6778560517) (lf 62129722712165) (lf 123705863938193)) (node (lf 1400875) (lf 1745107) (lf 508967238012370992) (lf 1400875))) (node (node (lf 10403111059) (lf 3959873587) (lf 139103053717709) (lf 140204511576254)) (node (lf 2214846487) (lf 69823350956063) (lf 61029942616103) (lf 3277151)) (node (lf 12013854883) (lf 396360752371892232) (lf 110016382146554406048989228) (lf 12013854883)) (node (lf 59926672416781) (lf 14564368581) (lf 1007667) (lf 59926672416781))))) (node (node (node (node (lf 1335443) (lf 1433647) (lf 122060287918278) (lf 2056437)) (node (lf 14295474323) (lf 12282388643) (lf 9298154428528259072156) (lf 3227907)) (node (lf 6375596059) (lf 69823216705567) (lf 4353927054535982596134) (lf 3309933)) (node (lf 15369347241) (lf 876635) (lf 139104127639781) (lf 15369347241))) (node (node (lf 92919001391241) (lf 12819226795) (lf 6376104027) (lf 8523800631)) (node (lf 12282175639) (lf 105015642742935) (lf 53332690051105) (lf 3326223)) (node (lf 35736342749213) (lf 140200551866543) (lf 7584161895) (lf 1409068)) (node (lf 127004935774371) (lf 14027432133) (lf 62129856897071) (lf 127004935774371))) (node (node (lf 1433745) (lf 62126769446957) (lf 53332555816989) (lf 16980598971)) (node (lf 12416393367) (lf 549471593488007194) (lf 1013431976446263456) (lf 3227943)) (node (lf 87046201075363972919820304) (lf 12953575585) (lf 7315742763) (lf 87046201075363972919820304)) (node (lf 468400752277372936) (lf 12396716473473078755344) (lf 1080995317913796782) (lf 468400752277372936))) (node (node (lf 14027071633) (lf 132504104607917) (lf 123709890978005) (lf 2089087)) (node (lf 51129505521691) (lf 138550948757660) (lf 1876069) (lf 3244363)) (node (lf 123708011454609) (lf 15302492357) (lf 68726792478765) (lf 123708011454609)) (node (lf 10994736874783114616866) (lf 14698569875) (lf 1085498367919587504) (lf 10994736874783114616866)))) (node (node (node (lf 4630618117) (lf 7449485359) (lf 122059885166742) (lf 2056419)) (node (lf 14228357272) (lf 837769598262853778) (lf 1576312652513886238) (lf 3326211)) (node (lf 10805829783) (lf 96114251527134608588390430) (lf 131407277777063) (lf 3309935)) (node (lf 1368103) (lf 1925339) (lf 132507057823917) (lf 1368103))) (node (node (lf 24740152582149) (lf 8781505959783715651750) (lf 8255135771) (lf 8523849851)) (node (lf 12282224791) (lf 855785096552431766) (lf 3579091739248066953248) (lf 3326231)) (node (lf 53330676293663) (lf 7084410014100092207262) (lf 62129454227497) (lf 1523770)) (node (lf 127005875298467) (lf 15906480325) (lf 13503521126143666995246) (lf 127005875298467))) (node (node (lf 2214731789) (lf 62125695639569) (lf 53332555767885) (lf 16846250171)) (node (lf 32437673631771) (lf 12953542829) (lf 7181475939) (lf 3309867)) (node (lf 106113677910169) (lf 869299194036617376) (lf 16040960235) (lf 106113677910169)) (node (lf 11342766217) (lf 132506252353681) (lf 62129856913457) (lf 11342766217))) (node (node (lf 1812127763) (lf 132503030800529) (lf 139103053766813) (lf 572024230268092478)) (node (lf 50579481247756) (lf 35738356244527) (lf 57181383442500) (lf 3178833)) (node (lf 2886000675) (lf 5436399685) (lf 68727060930637) (lf 2886000675)) (node (lf 129205167038635) (lf 50583441154130) (lf 1085497268139327664) (lf 129205167038635)))) (node (node (node (lf 22541666164741) (lf 4228243495) (lf 5973385241) (lf 1859763)) (node (lf 30238650343447) (lf 65425170161687) (lf 123710025195679) (lf 3195149)) (node (lf 12819095707) (lf 106115691405471) (lf 1071984270166999238) (lf 3277175)) (node (lf 30239724216359) (lf 7315529805) (lf 139104127590605) (lf 30239724216359))) (node (node (lf 9887797112474236461060) (lf 62125695688749) (lf 16846135515) (lf 8523833451)) (node (lf 17593863946248) (lf 101717107875993) (lf 436899747296051232) (lf 3277083)) (node (lf 35736342732817) (lf 35738356162593) (lf 128108608659625) (lf 139653010145376)) (node (lf 1035927981531652258) (lf 6510223437) (lf 140203907735787) (lf 1035927981531652258))) (node (node (lf 5435957257) (lf 106114751783085) (lf 53332555702301) (lf 8389607532)) (node (lf 10404369013426501148690) (lf 16980074669) (lf 13060772241828668530722) (lf 3277119)) (node (lf 106113677893785) (lf 5167947781) (lf 16040943787) (lf 106113677893785)) (node (lf 15637881001) (lf 6107603027) (lf 508967238281003056) (lf 15637881001))) (node (node (lf 1269907) (lf 483379) (lf 139103322218701) (lf 140204578693311)) (node (lf 1810589) (lf 35738356211743) (lf 15906676933) (lf 3342685)) (node (lf 1400995) (lf 7046995977) (lf 68726792429613) (lf 1400995)) (node (lf 1417261) (lf 14564368595) (lf 974899) (lf 1417261)))) (node (node (node (lf 1677860873) (lf 11879702695) (lf 15101272217) (lf 16980549845)) (node (lf 100615582834835) (lf 531458844581576726) (lf 17114587355) (lf 3211535)) (node (lf 14966841503) (lf 140200686117047) (lf 1908841) (lf 138548666662936)) (node (lf 56628540203047) (lf 7315628109) (lf 1957999) (lf 56628540203047))) (node (node (lf 112161730035853) (lf 35737416605737) (lf 9224371956933029675162) (lf 8255135803)) (node (lf 396334361072549896) (lf 34638576050203) (lf 1013431976714764496) (lf 3211553)) (node (lf 53328528744465) (lf 35738289045536) (lf 128108541542568) (lf 138554572243056)) (node (lf 26391030841352) (lf 7584096337) (lf 140203907735727) (lf 26391030841352))) (node (node (lf 2951695242168969035784) (lf 132504104607919) (lf 68725718556701) (lf 16980599021)) (node (lf 120409073901723) (lf 16980123805) (lf 15772475619) (lf 3227975)) (node (lf 123708011454621) (lf 55531042086981) (lf 68727060930667) (lf 123708011454621)) (node (lf 32438747504683) (lf 14698586323) (lf 508966138500743216) (lf 32438747504683))) (node (node (lf 12013723795) (lf 3691405347) (lf 121510330736797) (lf 140203706269886)) (node (lf 4228128799) (lf 34638576148527) (lf 61029808365607) (lf 3318163)) (node (lf 12013887651) (lf 468418346409820168) (lf 110016824881924623630434348) (lf 12013887651)) (node (lf 26391299309580) (lf 16443449557) (lf 811091) (lf 26391299309580))))) (node (node (node (node (lf 1327250) (lf 3288719403) (lf 122060287918230) (lf 2007267)) (node (lf 14295474329) (lf 12282388627) (lf 1826911) (lf 3252619)) (node (lf 4228112407) (lf 69823216672815) (lf 4058752127208773959718) (lf 3211631)) (node (lf 11544101026) (lf 181426532859980) (lf 139104127639725) (lf 11544101026))) (node (node (lf 10201727113) (lf 12819226791) (lf 6241869907) (lf 7986798647)) (node (lf 100615985488019) (lf 855785096552530086) (lf 53332690018337) (lf 3211543)) (node (lf 53328528793629) (lf 140200551866527) (lf 62129454243881) (lf 102266795671606)) (node (lf 100617059377319) (lf 14832771277) (lf 69826572574767) (lf 100617059377319))) (node (node (lf 11678236816) (lf 62125695672337) (lf 68725718605909) (lf 17114816747)) (node (lf 14564139161) (lf 12819325099) (lf 1013430876934635680) (lf 3260711)) (node (lf 87046201075363972919787536) (lf 12953526449) (lf 7449960491) (lf 87046201075363972919787536)) (node (lf 57177826205704) (lf 132506252353741) (lf 1144045712696983726) (lf 57177826205704))) (node (node (lf 14027202705) (lf 132503030833297) (lf 139103322218715) (lf 572024230805094494)) (node (lf 51129505521677) (lf 138551351410844) (lf 59930430971973) (lf 3260747)) (node (lf 8265006124671624773784) (lf 1630279) (lf 68727060930661) (lf 8265006124671624773784)) (node (lf 10994736881380318601250) (lf 1744981) (lf 8892402629997261095088) (lf 10994736881380318601250)))) (node (node (node (lf 37384200716293) (lf 3154468903) (lf 1777753) (lf 2056403)) (node (lf 1237015) (lf 1499191) (lf 1576329145188302878) (lf 3350935)) (node (lf 12819112095) (lf 96114251522628260181950494) (lf 128108608413863) (lf 3342703)) (node (lf 25841275035683) (lf 15705260236) (lf 139104396091597) (lf 25841275035683))) (node (node (lf 24740957921293) (lf 1450033) (lf 4501428942933745877018) (lf 8389615723)) (node (lf 819742003801809042) (lf 855784546461073558) (lf 436900847076180000) (lf 3162395)) (node (lf 18143888220177) (lf 9371810785588751483038) (lf 7047258153) (lf 1572928)) (node (lf 127005875364007) (lf 15906611405) (lf 13503584177088541573166) (lf 127005875364007))) (node (node (lf 3288473613) (lf 62126769446929) (lf 68725987057749) (lf 16846119099)) (node (lf 32437539397651) (lf 12953542813) (lf 6778806307) (lf 3326251)) (node (lf 123705863954585) (lf 1613893) (lf 16846266603) (lf 123705863954585)) (node (lf 15637749927) (lf 123159329734800) (lf 62129856716849) (lf 15637749927))) (node (node (lf 5570224147) (lf 132504104607889) (lf 123709890928845) (lf 572022031244836926)) (node (lf 50579682598924) (lf 35738356244511) (lf 59380406698052) (lf 3342675)) (node (lf 6644097059) (lf 4765294601) (lf 68727060930605) (lf 6644097059)) (node (lf 129205167055019) (lf 48384216547396) (lf 1007735) (lf 129205167055019)))) (node (node (node (lf 1677795333) (lf 7449468967) (lf 6510288921) (lf 1728691)) (node (lf 30238650327059) (lf 65424633159703) (lf 17114603743) (lf 3244301)) (node (lf 14966579355) (lf 140200686117051) (lf 1071984270166999206) (lf 3187075)) (node (lf 56628003282983) (lf 6241755205) (lf 139104127590573) (lf 56628003282983))) (node (node (lf 9887797121270329483268) (lf 35737416622121) (lf 14967070931) (lf 8523833435)) (node (lf 396334361072549896) (lf 106115288604825) (lf 123710025212113) (lf 3293467)) (node (lf 53328528777233) (lf 35738289045536) (lf 132506789404841) (lf 1867876)) (node (lf 1384489) (lf 7583965261) (lf 132507192090799) (lf 1384489))) (node (node (lf 3288604689) (lf 132503030849709) (lf 68725987057693) (lf 8389607516)) (node (lf 120407194837147) (lf 16980074653) (lf 15504023779) (lf 3309887)) (node (lf 123705863938201) (lf 6778691653) (lf 9224444023324234498218) (lf 123705863938201)) (node (lf 128105521160329) (lf 5704933395) (lf 4169459615997977296944) (lf 128105521160329))) (node (node (lf 1466515) (lf 417827) (lf 123709890863261) (lf 140204511707358)) (node (lf 1302559) (lf 69823350956087) (lf 9003074085041039229124) (lf 3211615)) (node (lf 1466531) (lf 7047159817) (lf 59930162339885) (lf 1466531)) (node (lf 59926672416811) (lf 14832804051) (lf 1007715) (lf 59926672416811)))) (node (node (node (lf 2751602697) (lf 12819243183) (lf 123709622493337) (lf 16443547861)) (node (lf 10268893331) (lf 531454995955236886) (lf 17114587295) (lf 3244303)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 62129454243941) (lf 1277980)) (node (lf 10847144907794660253730) (lf 6241755149) (lf 62129856929895) (lf 10847144907794660253730))) (node (node (lf 253969) (lf 26941055115281) (lf 1810525) (lf 17114833147)) (node (lf 48380659310600) (lf 279255615845777434) (lf 8302034753247350751392) (lf 3277089)) (node (lf 53330676293657) (lf 4362469408) (lf 1925227) (lf 2064508)) (node (lf 57177826205734) (lf 6510223377) (lf 140203773485287) (lf 57177826205734))) (node (node (lf 11879456905) (lf 106114751766697) (lf 68725718491165) (lf 16980599005)) (node (lf 837756402579759250) (lf 16979959965) (lf 15504007331) (lf 3342663)) (node (lf 106113677861009) (lf 55531042021381) (lf 62129722712109) (lf 106113677861009)) (node (lf 32438613270563) (lf 14295916691) (lf 132507192107217) (lf 32438613270563))) (node (node (lf 12013756563) (lf 3691405331) (lf 139103053717661) (lf 1148555359906676926)) (node (lf 6375612447) (lf 34638576148511) (lf 61029808136231) (lf 3342687)) (node (lf 11611218083) (lf 468422744456331272) (lf 132507057873125) (lf 11611218083)) (node (lf 59376849494058) (lf 9003002018649834406084) (lf 811059) (lf 59376849494058))))))
set_option maxRecDepth 524288 in
private def p2486424 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf342634717847615743c747158d1e1bfa389c5bf09ba155a388c64f08791c2e30f84d90c3109de1458289000d075e13b82790d0d074e0e981d7054d1c26139829c8e0709cc14d47018c4e219a37ec5350fdd1b66321886a8d1b1b6434646cf8db21b3a364c6d90d911b0636c86c08d731b6435c46ad8db21ab234cc6d90d311a4636c8690870f1bf41c340418dfa0102001c6fd00051ade37e86b68ddf1c2c38446298e2618a226ac71309a91b1638986c48d531c4c35446dd8e261b7234fc7190d3d1ba638c87d48d071c6434146958e321a5234dc7170d351abe38b86ae8c531c4431446a38e2a18a226ac70309a91a7e38084d487b31bbc1ec43878dd20e1a020c6a300811a6e34d80408d171a7c02040038d16000a346c68d0005219e1a888668f8f0ad43e3484b8a62212a460c5230ead215e237885690d70f7443547db84f61f6a43fc53710fd1ea619187a8917f132c28248bd863a0d3245dc49709811a8635080408f53192c33f46838d06000a031c0630f5122e630685168e0f02ac15446e388ba1ed2365c41d098d1ace1338257008d1a1606980030d0a1aca358c3870b5a1b8c38c870680031c6435886cb01a600040f248b7815a0aa245ac5bd0bd122ce052840a916316d433c48af874e0ebc2f448ad84de0f342f448ab82f61862454c5b90bc922964528040914f135c28d48a58d361c5c35d46d58b7e19e2185c30b0daa0102350c70b0d41228e2c985e891430384242489f8dc2195a3e3c2a9054e02843e3489d834e0a9a44dc4330862101244cc0f50115225e18d8319008d1e9e13487a68aa719f433d86110aa60a9c0d585c486570ca41958046912b0e9c1e848938ade196a448c02500d1223e2ac8658911b0ef42ee488b8352170c28b48898be60fb2443c62d0cad221626b887a9107023c440c487080d21fe30381a90b76145a43ec62d0cd521ee2dc851490f3137c30c48778b1e198a3d5c2b10f5521d6204840b07c21282439c63310e3115c32b46eb8dd60e1a437c413017d21b629681c690d711ac21e486985d20aba433c52506b2219c28485030336167c3aa486789a2134c3aa4865889e0fb2431c09501261d8a430c18d0555098e0478487081909561318255008d209620b882490bf159c32a469d8d3a010242ec4171039216e2f8885987fe0d3c27648578c1e181426383a507fd21561de84b490a70d9c28c48518be213b2427c0ab05551b963728386909b04c419d484b849600840e3484986ae0fba423c45107d921163078843814a1022420c3570a5613c241fc413027e02e241ec56b09d520ee11e833e90730d5c41bc4ed0bfa0fba41ac451082220b2419c63f0e8120c62098824905f121c256482d86ae0fca415c245067d20a605282a8904f04fc40e482582662072411c34f07e52086125833e903f105440ec021017d206e05282b5055120661ab84ec902f0d5c274481584d617b2409c1a3054d1b9e3798689870e1a243734811832a0bf414d480f8c36183426c875b0cc5203604780b890171964404c5f709d51dde0a78776900f14c41de8380900b029415548038ade1d3a400c4eb0fff17dc32a47fd8a461fee0cc81be8ff3066429481c28fef057c13482b706990c3e020830f0dab1a8438586d48feb044403180468fe7125c33b47f18146101a3f7c63f09ae16fc2c285170cf2155c0d281a9062e06140f847ed8b6a1fb23b8c4bd098e04443b847ed8b02178a3f5c49107c210123f4c0a1008d096e12d804689f713ec33447e78b721eb23dec63f0f791f96137825d008d1f8e32986e18bf20fb2340c6810dc20e1a337c3c30bb910ee316865482d3045406f416782ce010c0b44117822e10ec250466d8cde17bc33647e18c720b023efc5f709d91f7622787b28fb71894180829c8fb30f4c20347d78b46174a3eac6e3070d1f4e13d82eb05850c9e1928327008d0c5624b867a86270c4c18a47d185ae1cfa078c0f10595079e0fe82010a8a079a3e7c6410c860e3a3e6c31f0642011a3e5c17303b11f2618882a88f8f069c02347c5810e1c7a3e1c4d709ed1f061d683ab0cc51efe31f86628f7b16e433c47bb85d60cda3dcc62d0f6f15d432a47b58c66195a3d9c3f10bf2195a3d8c56f04011ebe0d1828505551eb618e8678862b0c5402347ab834e0c6415647a9843e043c02347a784b2011a3d2c45701dd1e8e24b84068f43117432c479f8d4e1e7638c86b08f371c64365479984d617923cbc63f0ced1e5627e86688d8f1c2c363479389c218623c8c3010cd51e3e02083870d3a1c64371478d85ee0ce23c5c3db08111e262288139095d1e1e06582c28f0b191430c478389ae14d428b407b822601ec057478182620cfa3bfc3db080d1df61d985d68ef70f6c202477988ba195a3bbc161008d1a96139876e8d1f010434786a48eeb115c257411f8196047a3b9c1510ee30594023476f8c4e066414d476d827e0cea3b5c3cd09851da61f286188ecf03bc07580310ecb033c06687638006010434187190d391a1e00186858d0e1a123b0c46b0ebf11ec1c7475d863a0c8c170475b88ce11d41c74759808601141964757899613aa3aac003070e1a1438986e48ea711c43314751879a09b42f5474f8c6619523a6c04104a21a6c38b86d08e97056c0a580468e9314dc0d581d88e8f0ee422a84b48e8b0bac3a1c2450671) (q (ReplayFast.packedGroup 6 0x8a433c49cd84462732005c00b07dd272631289c8939b05e40f9425b84da096a4e5c415026202e24e4c27305ee0a723e4c2830f911a5609084c0806f03ac0778103006e1a5434e49c78172220c25749c586ca0ffa4e1c46f078e131a4e0c17b036126fe232849309811fa61598897054e0aa40d787e89243158c49049bd814a1e2a4ddc28513730a1c003427d84fa09fc34149b78b7a125c3b984c49147099c1e588a2936b18b442f49b38c5a0bdc312866a936310441f9891f135f0d443c749ad80421fe24d5c57509d526a6161806d05820b0c2a280d30d721baa4d3c4470cad26962b786549347092c3c049a1819a048c075499f889e194a4cec41310c9266e13d83010edd0bf617f82fd0d15266630484f69263034449849978b3a178a4cac45d110d264e227865693230f5c1f7497b92e225ea4c5c2ef13160cea4c7c20904a5263610b820d037d262e07c82c2931303ec05d4987841a1ac24c2c4cd09d1260e2688602902309ec408495d84f602544ae49818b6a191c33b497f831a0a9a4bec6e5099e1a1a4bdc9790f1e04a417d833a92f308dc17c83388f371e6c34e497789be06b428b497586be20da4b9c2490f1d1b4e180866884a7010436982528af715ec382c3870e0925c612489668dcf1b9c230496f863a0aa24b6c101058525ae22c856d0ca525a626784ea92cf04ec19f496587c218624b1c01d017d25860c881be918f0a6c463829c92bf125c26143b1892e1dac195867c807700ec1d8495d85fe0a72478c55b11e215a4374495b834206fa4acc61b0b12198a4abc23f038d25561e384c290c3070c047886092a7006c09780be92a30c24183869c929f006c4a6c13b017d252e09b84b4929304e419d4947927e1bca4a2c2f111a5250e10a81be867b0bb419e494187320fca49fc3ed072e0fba379c6890de6118a49ec6830d8510be1ea80d1089224cc217493b82520bbc19d4939846e0bb419c49378dee123248ec639125e247405c49358252042405c493387aa10941f6493187aa1104244842e923b18e4084891c925f03f407f866a925b22940a249298c72122c48e49278c720c0c2d3866891e3156c278835d0dd1005600a872091c30bc44824015802a1cfa38cc6c50341005600a87310e361cb439488e10e76249c3a0883311e21cbc15c8929047a1c942c882df0cc61c7c3058131109a0ba433d8679055216f4047811b107e02e40238733081e1c62494c33f067204fc174876491e30c7433d848711e21d92493c8e10e361cc4494822f124e1cbc178823d109a2392495c2df0e3d249e31c873b124e1ccc37787370c36162433186410c860e3c1e384c30bd217b4243859d0a66199c31187389253238449488fb0e5d24a638d87310e76249c39986ef0e6e186c2c486630c82190c1c783c70986008424c81c70fca14742f6492785ba20c438f48e18e36249c397824b067e04fc399833905d20bc4470874091e3104c16e88f10e3d249e38d892392460afa492c5a30c46199a491c24110dd156e2ad8921899a13aa48fc3d508820fb248ec3050cd500ae0158068812323bc10081ff006600c4048491b840207fc01a81e10d021a4a48cc241057d024613a81df03ba078437286eb0d0e1a3c1eb80cf012201c2377c4150ddd245e29781c6922b0bc43b6486d804221b2489c13f067d244617c82fb0d15243e098890d85e20cea485c08f017524262098846920f089c0d949058c7223aa481c17303612406265881891ff103c37748fd8882113437548fb85e20ce247cc2f111ef092c19c43b5877e0ed439a48f589ae17742ed85590b3a13dc28a834f06ce0de2475c6230b4619a200ac0150e7d23a626585088fdf06340e146ef8a5e20e200ac72d11d21cbc398871b0dde0ba4180874110660b6c39282dd0e3e00543b2c3150e651bbe38d87310e5e09ec377874110660b6c39287650e760b7438f876f0fde1ce447585b90fe61cca3b2c2db0e4a1c6c12082dd0e3e1fbc3b285590ad6198c464c61b0e6d1bbe38d87310c4a18e446482db0e4a19ac37786689193189438d82db11921c92479c2dd0e3d21be16d87248e6b1224245878e89a7006c09e80be857f008439a42bd83be134c0b8401584f6104c099845110de02e407583ed002a006c14882bf057a17f40b848f182661144257476584f608040ff802f0062077c43187090bde1d9416148ef847e00bc10048eb8266114447548c984821c2446487358a62071a377c6250e0606543ed8095012609ec3b786390cca1f8416181e10b5a1bbc21586fb0d6a12340698413094604cc39a48ed87ae0fb2475c0eb01de0334068802f00661a3c3b386eb03be18ec16048e98e7e1c6c39682eb109a239e46988e58e3e238e16f872491c320cc18a48df8ad6210246ec54711b7010446cc70d0b590ee61dc878e8007000c46bc6cd03c92356069879f0131234e11e83388e6b02fc05c801500361cd422888c711120a6a39ac735118e219a403c021082e201a463c195118d234637d848c919f0ba4243867a919b110424748cb83ba1d8a464c01b002a09ec14d87ef118f064443148c586b20fca461c2410bb90afe43182fd057d10b61f18006857f024c13d868d10c6077415f82c1085a17e431d83ed08b61baa435c02f077e0172433c62505351fbe13d819503ba0a6c2f782c08fab115c09c80ea8e33) (ReplayFast.packedGroup 6 0x187c26b89e706c20214003838f050a06b430c82a70c9a0ba4594c2c30e592a062f9841507de10ec1a78a808f0b1e1439f49c5921a1cb24d1c9c510d71f0442b80f381e602223c2cb29104e0ccc0db86250c46199405887330e720ae4394886b13461cc4555861d07fe2ccc14380ab109e101c3c582a9035e144424c8785065d2cce30e800701120a1426f86190c82190c1c7836105be062a4d1c5f313462cc61a7841507dd268e4d18b2f8dde1cda4d1c6230e72292439d89a311f22cb6588871e90d7189439486230e72209c3998b29016217cc20784190e6200843778737017e048405d83ef011e0d3c524873b049614c40e2886b11ee0634595c28310d12ca6593873f087e11c45928730964f209c3994b258be610541f64b238bde217a590c7310e3e11fc39f49ff85060aaa40dc2831035252e0a089fe87870f0c4a54b1f885228f258ec44314792c6e2298443142d2c662b6865a962f15b422f865a962b172c0e34b13859e1cb2588c2d70e592c3e2968b0d8ace20020d8c139104105e60bc81b096170b443964b0985aa1cb2583c133017d2c16307840c96070bac4a44b0182821a3a57fc22f038d2bf6047840c95f7090c3c7486784e60bdc4334af98dd208cc121869c95ef09fc049829e95d709ec5754af5820e02e2150c2a10bea0a62579c1ad140e03141534af1910619aa38cc71912212bbe39b873b0ace1cfa576c5ef0ca92bae180886695d3113c3da4ae78bd60ea42f24ae586d61032571c44f15b12b8622783f295bf19ac10c86668e1b01043864add8aea1962458c64711612b6e28e85e495b315d456bc6330cb12b5624b84c500c21f32355c6a10d56026a569c57315a3114c32d4acf88861e3a566c2b305512b2e24b841d09812296452814295930ba4175867b0c961cb24ecc2730c4e2762563c2d30e5926660f685830b66155a06cc0d90e21184e3098998958b20cc561c61d08d6198a50bc24f142d2b0615889f2885f18f4217486b836e005209bc13710d52afe31889a6926318f449842bd85020af2524c58914911c4e3238712957b0ce419f82ed02821a2a55dc179036527ee29389fa957311741f64ab785d61c2255ac241037d2ace2328ab188de0e3a557c35b09d92ab62b384f095570f6c3984aa98996148427549bd881e105c208871b137a1cc2553c2a9154b02ac0034aa3810a1c7a550c1ab153f060454ec84f000d2a5654a872493731ce40d582a7102626e254dc31105060a9a54cc86f0e7d2a5e4278a9582fe001a4bfc28312fd2a4e2958838916f225c45b80469523185c2024a8f8ace13aa546c4df034a145a474c52111d112d61f180ab08190efe1df814109692a2e1a9835b0ea92a261558119054d167e31686668a97167c0f0854a950f15ac28f487b90f616e42008676950b11a421e4a0982662822541c1a706520a9a383c2870e0d204e14288129503156427b4a7f8c460be42d586688bb315642ec4a7d8602241253dc5750e9d29e613a860294ef0c7c53ac5bd0cf129ce2b3851e94e318944a8869d091619aa35ac6a10d6a1e3c069863b058529be00b80be83c71b940f1868a94db124c324867a94d713742d9851a94d30c6c2504a6785060aa2532c285035a0aaa531c0290191298620a889e94bf18b4438484f850e213a52ec181000d296e21f83ec938b0f6c20c861d08e2271252cc2750c660b0a52bc5850b2a0e3a52ac58f0b020e3a4b2c64912c9294e31785610ca913a61f785fd09d125f6266897c84b30adc1348259112e011c528c0a10559293e0528a4d88361e2a514c44b145112be2e1831f0cf1016e10584b5095e016c085868a8ea718743a94a4b8676023c4344a498a66291e26b8a458c3613da0a4c159029122162d984dd0a2d05260a480468e2f14cc44244b38b7219dc08e867880ab015402884b2816702cc19d46d18676094617982f50d1e1a6c36887170886114c50b86eb04a2290e31785650ca91c5e34d86d10cae196c31786310e2e1e3c2bc8250948304841a64a3f889e104c44f4a3d849e1c5e2b687169477110c22986e8947304f405e4763832a06443b14a3784ca163427b85ed074a0d8a51ac29f0a12023c1b384089467089c0d84a31888e1e3a13ec27d053d28be01081c4945b195c32a839d08861b92515c443145318c432b4a2786720cfc4e982f302821e3a4fcc24913f1289609880be944711cc2604a218c5a26920ebc1d70c05287e22788868a3f147c3ab4a1d8a5a06fa50dc5590875286617c82fb0f1d28562ae8a14942f08ec38b878f142b18bc32a4a138b4e16843c74a11854e0ba43b64a0f877a14943eb44ab877a12aa506c43f0cad282e227865a9413115c25a4a07850a06b41574827882e209a502c073015d21d6205840910ea185c08e88b694070d8c27b4a018d361a4c01a49ff849e0cfa4fec3bd096527ee12581be93f3050419f46358b4623ac33686350e6927de047840a93eb137430c49f393760aaa4f8c6370ccd0ee61e183b893df0bdc3b649ed8bfa13ba4f5c211061d231e2f685e30442171a300c6010be6231a40cc4cb0a4220624f4c3bd0a62176a436c24110d9279e1ed83fe93cb0d5c1f885fd09d9278e125878c93c309cc17b876e93bf1f041b149dd83060b824edc139067d27660cc829e93af060c00349d5906625624e9c2f513a304b419d49cf844e))) (q (ReplayFast.packedGroup 6 0x16744d1c407055e121c174866c93330cbc01d8721138e263e31287290c461ce40d5884f0e7e297439b87b91529203626b83610c321934327838e865f189439486230e7200ec39081ab0be60cbc20a880d109e263a406c32f00761c8431187390c4a1ca440684150be617bc2fa82b10e5e266439682f1111210fc16183ef1092032c1a787370a6a291c52b849107c2190c21e499980761c843128729065e188c39c84150be60a0c32283ef10920d3c39b853509ae291c30c83e114ad263e52e891590921cda406c6250e52188c39c803b0e422034197873308262a842f0873690d72c24392480d865e1ccc20986250e5200ec3908999101a1cb2197c6250e52188c39c803b0e4206ac05887311556245420c847107fe0cbc4278007050a137c30c86410c8621ac1c7432f8e62245420c84710cca188c3128aab0e521ce401d872101620ac4506873b065e18444ac8770865f11c420c898f0a6e0ffc0d589a30156021420382af05c2126419785910456087c2f249a3883229744d14a0d80761c84312872905621cbc3988aab122a188c39c8a0d0e5a0bc448681310e3e1d0c0428a94941b106423882830c8a186426b87370a56216a48ac7331556271c506872d122a1cbc31287290c4600ec3908a2d026623ca516c4170e7206ac05c808f1581283631287290c461ce401d87210356213c14186450c32137c00349c78c4a1ccc394803b0e42271c4cc872c938f18943948733082e2036141803b0e42189439482b10e5e04fc311873903561db4174880d055d271616e808893330ac448a872e931f0a0c322861909ae13743c2c7610ee30ffc3e083648d2b04fc4e245e18be6212228dc06100ce0762212c41510910ff626b8a80870b105c4e3403b80760e1420c8a2c870b0ff421f89990f0a1cec212873700760f9c55586250e52188c39c83850e5e14bc010851b0e6611bc232838f0b66071c405822f0ab215d42f488ad0e4a070c25b818d080e02b444b804703d208b228dc9990f0a109439b838514190ff601d898f07fa263c2128737070a1cbc31187390c4a1ca43c2873b0a5e0084516860b0c0e17c40e381c309d608bc0c6855916621a5428d85bb0bc21dc234ac50b115a225c157808f08061a5405a4b318c16181c28b85ed0b760f3444b8047151f02b41574a2d884a1cdc1c2878513321ccc506c41709a5263e212873700760e141f38aab0f0a14bc4cc885b081e106439984d38a5e00842f884d3017602fc0e381c3135603ec4c74439887218624ccc4250e6e00ec1f38aab070a1cbc39f8a8f0a5e187442d841905ba1ccc412871e8f0b109439b897b084a1cfc39b83850e5e1e14437497f89ba19344cc48539662279a212c425087e25fc39687b51419109601d86250e52188c39c83850e5e02c40108a2d0e661064429873b084a04840ae8165016a022404782870ee6225c0d782ae90a700ec5068a2d0e66106430f89e7069e008431187390bde1954279853109ae071c0e185d1031a214c1be4a2d8076008450686230e7217bc20b8a2d0a661cec4d2872503062c1c599caa3000d28b6506897f0e5a0e143978b3314592cd609080be945b105c506802112fe1cb4311873909ae00ec30f85ef0e4a1ed45218655145a156436e84f706d20d3c1bd84a9017d2cce4398b2e96630d3c1c14b2f85b21c7a506c03b07ce1cfc5068a8f88e22c844128732941b188c39c83850e5e00ec547873b004214c45478a0d0e752a3e524895914cf0d843e74a0d85b61c9412081c692ff188c39c84d700760f9c55586250e520e14397861f0bde0c4414186190c8a1934327873f071e28341b0861f07fe103c20c873300422c1c38f8085000e242c503497b8be214b4547488188d20f8406c4861889e22223cfc861017500ee01d87308f0b17c43c2403b80761cfc1c2872f10de00ec39f86230e7217cc3cf82410dde1cec39b8b3114911e7e01d873f0c461ce42f986ef0e6e105415f83ef0e760d3c52447858ad614b427546f591121b6e22888f28d8301b4069879f01351af6299857f0b6622142f2818d045e06f2212c5330982131c24c8491078e0e3c2bf85b30fca179201dc03b165d01660d680068077188c39c84d70d82221c223843f08760e742ac85ef0ef21c7c2f9899d0e66189439483850e5e008420a881f01760fbc07d808f069e016427b86130c16101c2128499092224b40a282050d7a011c374853f0aca0e3c39283c900751b061c2872f0be626742f787790e3e221c223843b073a156431287290c461ce420783ef069e0d5c010881f0e6e02ec07d84d7011e016427b860b084a051435e86e90aca118616c8724884b012402b81bd031a225c15740598e721474299873b142a1bac37486c10db605141b4805907010e160db862501620ccc3c282b9070a1cc44bc89710876221c1ce844712f6294c2b285410e6e1c94212840f0042207c05d812903061a2c00386a900d6026a212c7370c4a1ca40c18007050e02ac15482e90cda0f8c44043858f0a17bc5068785110e1e1421d839d0042189439480b1036e0ccc15c8385121a0cec05a872d05d2023c53343858f0a25c44bc88270e6610641f386250e5202c40db83330572188c39c812902621a3c38f86f50e1e11842118385084a10a45998737164616b433682e905e20cd4396897f03792cce1ed85ef0bea) (q (ReplayFast.packedGroup 6 0x2e4047840d090e127452a87bf087e2c8423f84ad01de059c1d9802a8ceb0f9c5558733027e098e1b584170172098c4fe429596721cfc31f807d052a1cec29b85b9096619dc12d85e50953127452a429589f21cbc3998417027e00ec14a80b881cf135c594409187c6186203ec72101ce12a4048807d167219d421f86510bde1cdc42b831d0f9a1ca431387390cb2156457785b91159215e21f8a6d092e0c5433e8647071e11bc1d38731111225ec20789b70e7519d607384a9167201f433a831f0e6e1dcc45d8419167d19d62548b3901ce29b403e8737092e0c5433e8647071e2cfc30784970832215c58485c30ee50a5e20c8a5b13cd01f607384a9167217cc03e8b510c8e19241c782970cea0c7c3e687730792130c262843f081e0fb214bc0e709522ce45a8860f052e125c584840f06d60084286c90b08190a5e07384a9167201f45a886470c920e3c30286110be6125c33e85c30ee60a5c21f83a707da103c2624297892e19f42e187730b721cec45d895f081e14340108531052e1ca25a8c07d0bde17d418a82e9063a0c5c18f87cd0e521cb43b986270e72125c33b82c30b7e032c4cc8ab1892e257c1e4838f07c210f203ec0b10e62187c555841900fa191c324838f14b611bc4f3407d8832125c2038315063a0c8418f80af0ee601f445d89bf0e162ac25a7c9bb055d2d362f98ab8812312a407380911671215e20c885681230244058873f0e6e03cc59f4b4b88e218741ed841910b514361e483a9074a011c3e180ad0a1a0aba5a4c07f01bd242630d847512112d1e1ed8b2993761862048c03b0e821cfc594873105ba1c7c20a803b0e82186c0e288890e7610fc22487bf0ab2165c16887250e5a09040484b3b8fde0aba59ac43f15ad296e1b0838e945f187c23d89098b2a1efa254c0e70be61ccc254899d12121c5e479873e8a0317cc269c6f510ca1cfa254c73301ce0ccc0108417145e1cfc38b84d30e2e1cec07387330e62008420b8a2f0e7e00ec3a0861f14b6183432586470c921cb41c7858b06c213dc29987390a0202fc25487b494b7187c01d874101ce1ccc20b83db160e1c7c4e087390c4e1ca404289bb000e136c30c49c194ee135c2dc85330c32145c3d689c08e2f1ccc0738021082e28bc38b873e945f0b74583871e929f11ec235891b8b6a0e3a269c4d30e6d1c5e2f78b07134a283235ec5b90fe507162f98a5b13a903ce24b83db083211c420384c100e603ca073c0e7082a039c397872116762ce42f881c50e761af439b8b43004214bc2dc81c709d61fcc11785590c8e19244d185e88d7b103c5a184d70b7214cc55585170fe6125c203864b0cfa089c152811906590e060398088838b00ec1258b43004214c427c891b0c5223dc14981c481cf1c8407387370dde2cd2073c72f01ce1cfc3908b3b16722cd4444843f129e1cec35e8021103e28bc05d81210e4a023c2c683810e720dac3138729092e1dac206860f166d0e062dc85330e2e178c1b383b307011af639080210a52207c39c81210b721af424b87f309862d1632489a3878e0e3a4a7c94f1112111c22c824b11ee285419f80fd0a62268a59ac72f0e422cec59c87310042289438f8497083211cc59a84c096871cc41b58b419556125c20c84049237092c0e288f712e20cfc07e82150d15039e3908b3b167218fc073873712362cfe3778730923717c43a985590a5e13aa073cb3b16721cbc3908b290e62105459487310c3618fc2f98889087e25643df894f07de24fc39d855914ae165c125842314da1c941748201066e0034073871f12362c42594c63f0bde17d43a98a5714da124c36c82e901960b245944b3d86ea0fba59dc721164e1cba59cc03b0e812cde195867b0cf2127c598c5bd008d2c261b58404919f04fc4fe88cf06752b0608380bc852b04fc489894b067608ec14a8107154318a43454a9580fe10f2540c5590f7d140629483810a02070a517c23d038d28b62dc8516852f02ec14b81c293471e3c10a8a2e933310fc592498f8ab21d4a368c13f12961b444894915827e20aa438c417027e244c19d829504a2007405e432f8bde21c201dc915065e268c01d8721131e188c39c86250e5206ac427899914ba18824ccc4191331245631287290c461ce401d87210356268c4278915138f297439b49158c4a1ca44d186230e7200ec39081ab0e66271c3978a9b0e5a2454399873f10e628463dc8a0d88c21c7a4e3c6250e52188c39c803b0e4206ac4d1832f0c16284248ac32f082e17cc30e861b122a1cc24d1c03b0e42188c39c86250e520cbc305860703560ac439789c70946263c39f89a307ce105444f862108b2111c29a85170b3a061452e87250156290c157868905d21bec19d866d025212324d1c731065e271c20c803b0e42263c4ccc61f0e6e1cfc304860b0c0e189439486230e7206ac21d87b915de1c9429b817f0a2e167400380ab1345263e19785f30c3a186c39883fd884a1cda197c03b0e420cbc4c7803b0e42188c39c832f0e7e17cc4cc841510921cdc29a83fc93330cbc39f803b0e42189439482b10e5e26642f785f50e622aac20c8a0d0e5a243449d888708760bc409d839d05820b0c19c85450852081c3c74a0d8c4a1ca4141873f0c461ce40d58887087610fc2ac83ff101a1cdc1b28aef0f720e9429b872502fe098400385e70156) (ReplayFast.packedGroup 6 0x1c6c0528531049606fc47c88f7031a2cac39646738c3611c45a3859b94ce279a269c7410e66134c2cd873e8c43113c28087308b37166c50f87308b3700ac38d8507910e140622b87c489a71ccc3a0872f0e42069438f846382720cfc486823d10d50ff647b818d05d22d3a0d2c2d705be1cb44a2872481e70d5c29784ec80ff02941b5887480fb127433d403b93762a9a015c07f005601f401d874101e61ce424b86270e520c74158867b0c222a0c45b877304d222f2079c5f3034a1cc41fe81a50e6200ac01d874100fe01f424b84150be617bc2fa853509ae222c3b98b2507de10fc1a7895f01e616fc23182e9062e1f34339872d0f0e2ac2231c67b14da18141c783a909ed03ce33b867d0c8e19243e683c9071d02461b5877a80ff024439b85f301e601fc015803b08c61d02079c4250e61024603f87390c4e1ca4015803b0e82125c048873f01e6118c39884d30e7616d42de8415164a2d3421f871f0e961dac261832b078e29b41c744d3812225ec39f40f381221cfc03f87390c4e1ca4397802b00761d0424b807d0be61ea439684630e621054592893f088e134c39d853901e5134e2f785f513162bb450a8a3d067e0ce409d82ed0f1d118e1f38b42852b191c1c740f38cfa1d44195409180fe1ce43138729005600ec3a08497016218fc07989090c361e5c18a8731065202442c289990f7d02462e2838f08ce275203fc1a5007602443a0802b00fa1cbc3948731092e0a5439b853509ae118c28b85bf0b722c9439d843f119e1cfc31f89090c360e3c52e83e1087a01fc4b2446380fa06a40c6802b08c616fc2dc85130e76134c467873e89a7125c4848ac9071e0a841f08afc88c701f40158497082a2c9421f87970e7e2d3438f874b119e1cec3f984c30c8e2d121b8c5b906e1069601d8741016200ac03e80f30e7e06942dc873b08c6297400284d2834b00ac01d8741016203cc39f807d034a1e0c1b88506834b00ec3a0802b00fa0694269c3e71556125c20c840700e6001a1b8c5370a01024659c837100fa06ac39f84d30e62024430386210a6a145c2dc88cf0e75024603e81ab0be6109439b853509ae024428b86110ce619d452e44d38e7e00ac26986050c3e1cdc59186bd0e75134e015807d09a614dc29a850788c61cea269c1ab09a61cdc591873b0b72140645c87f289a70f6c07386470c922acc14b446396461cda048c4d714ba26ec048437180562ce431f8651051e13e4251803b016217cc2f785f501e60c54314873105d20c8c19586f10e5a012420a888905820b0c49f842903c60334231426385be1d2c2cd83a9098500ae01587330e62104c13185010e5d098e13187390c4e1ca459c802b0e621ccc20985ef0bea22242288441107e0dc417483230e5a0b0c254c1010d810dc62f9873300561cc4209807d04c61ce43138729147e0fbc1a7883f011e1cfc058836b0842109420487370c2e0f8415482af14ae074430942638e6600ac1318730853311b4240838e84c7098c39b82958be61092131c4130be6098c269872e84c701f420985f3027e28fc39f83ef069e29240c2873b02b320ac392402b852a00ac59c807d0e661ce43138729063a0ac440982990e7e098c39b85210ebe12a403e826b0c4e1ca415888bd0242105c18e85f10f5a2cdc33d859d02b2121c38f8457160e02e4256808f06e20ab40c685068ebf1ce439b873f14e61cea131c07d00560a5439c86270e522ce4158831d1026098c254c611154d098e03e802b052a1ce4313872905622ce418e826304d62cdc45e85390f5a19ec03285ed0b6a12742c5838e84c71ccc59c802b052a01f439c86270e520ac418e84a90e3e04cc13144a990260216042800685331ce43138729063a18fc30e82db0f5a19ec392849d05321cdc543873b14aa16d43af87be853318fc39c86270e520f6c517838f13761c2a14ac02b167201f42f885ef0bea1ccc254873f0fce1ca44db8737052a181c302883d04d614dc2dc88a915ce19e433b85170ab20ba418b849d031a1cb41c7853f0b061c9414c82c109de196404981df08862a2a41ec9b7095220f214ac9b700fa12a43f3883d04d614dc2dc8ae7052a14dc2dc826b15ce0f6c33c8677062e12741c784dd110a18640d28077051920f641e873e936f12a439f807d0a6a187c4db864b0c8e19243968a5b0f8615643a749b780fa14d4254873f12f61cec13585b911522b9c33b857f093a0e3a4bdc07d119f2bb42b788ad830a1c923f3c4a90e7e01f40d5831d0562213c1538a5d0c221f9c41ecaef15d912a603e863f0dfa1cdc41e873b04d614dc2dc88a9095219da41ec5f10a560b6c41e87248dfb18fc30e82dd07b61bf426b8a2f0c320e3c168849d0db219ec08a8b4890e30ac44dd82a684db191c385402b8e5e1ccc015826d0e72189c20b813f007617bc2fa80bf003a02e4489833b0caa195c197810704160e74221830f0f1e1b042a282c490af127c20342958c8e19241c742638e760f6c131426d96721cbc399802b00fa06dc14a85370b72215c09f807d0356145c30a841704d90a5659c872f0e6600ac03e81b7052a215e4388728852b01f439d81ab052919d605582ae852b105c09f826d0c22233a136ca4b017100ae399873f167218fc14a873907ce1cbc30e8aab0cea1cec3138729166e105c1b5807d04da04fc05880bf0022)))) (q (q (ReplayFast.packedGroup 6 0xac38d800d083a1ccc1de841b0e62088431f8847007e1c843928535048a276c38f81430b3a16fc14c85d8828719dc2008514801b054c39486270e7200ac38d8221001a1ccc0e281430e75071624b85b90fe6008c33e860f0c96191c2038759071e028c1e38047097a087c457414382861cdc110802b0e36054c39486270e72003439983691151050e0a987290442003439984970c4e1ce4015871b09ae050c39d85b90a661fcc33e85170c1e192c11381c5080d050e110802b0e36054c39486270e72003439983690e7e125c2f781430b7e170c3bb84c515960e9c1c78469137e1c7c3bc873082870884015871b02a61ca43138739001a1ccc1b4873f0b92125c33b867d0c1e192c20387590146011c113878302861c821b4c4970f2e16fc2e187770eb62b2a006c00d10a107b639285930b060e3a0acc58b0afe0e3a011c649093a19da006c1530e52189c39c82210c7e0034303861b0c3a1cc4011873b0b7212cc33b849d14aa015428b85e30bca273c033804680ab1dcc39b4023801a1874398861b0e6e054c39488890e5d0036110863f0946054c39486270e72003439d85b90f7a19dc24e8a550f7e10fc011873700aa0fac39840558c7e1efc1ed876109ba1c4c02a8619044a05f416381f0804714cc52485e30bca1f0403383ce801b054c39486270e721cbc11080230e6e0e6c392805501b21cc440b800d0f7e044e14c871e81b318fc1ed878480ab18fc2df85870e2607b433c867703d2047419640238e5e054c39486270e72088426b80230e6200fc392824513b61c7c42387210a6a222c02a8a570f7e1f0c240836280ab18fc24e83e108da10f433d80d9080e044c196403f8e5e07d41fe40238e5e00ac38d80870e3e04e44238721030a0562005c02b0be60de41c1836900161b7c36e86910df2008c01f83bf119a0152454cb230e7d22261cd872507fb0034495439b8be215ac4158245025a050409c820109de21ac1fe400d8be604e44ed8451049e08ec07783f106760e6c0068036902f17c42ac852b102d050e39d85310e5e128c0a148758f8a1cc2423c5310e5e054c3948627108e0882435c2f304760ce242bc373038d1d7e2f7875f13a6195458e8656908f199442341ed83da1c4a423c24b038e0cfc00f812d037e27a419c898d05262a823afc5ef067e04b40a083390caa195c50a82f30ada2b3a269c17d0e250716051832c82a70884015871b0e5e071405284d302a6068c015871b081e106c20e87310e6600ac38d85f30de2211c38f4153834e00ac38d80a5056a1d7c01280c902a605860b0873282a700ac38d81a70ebe0ad405280250192054c38f885b06d6293c4de840b0e62121c3c4475f814a1d7c023861710ad078e2f785f505860b0406780d1019a1a1c0f1485b814a1b1a3fac9a50e751e4e46f87308e93096c3a446c78356134e15a89f287fb0e6c0068a00838b1cbc015871b0442134c0e28733014a0ff20e2c85100561c6c0528721038a1ccc1fec497083a0dac20541c58c7e1ce433281c50e6e148c460855901e600ac38d87311556106c30e8ac510b6020c23d89bb000e1e4c1c741c58e7200ac38d86a30e6200ac38d80a50cca0ff439d841103891a8e1b58a4e87fb0ff44fd44d380561c6c05287210e5e0884269873f0fce1ccc24b841d080e183c1f083150cee0ca419585bf0eee0e3c314c3c90989134e015871b014a18fc2698733092e107418a8797080e0ca42df83e10eee0e3c23a8aca89a718fc147866509f21a8c36385ef0bea18a4269873b0b721ef459b867705d20c8c24e872d14aa0b040ed8713071e228c1e587250bc608f40ee81df0a3a256a314c28f0cca13e431487f50c7e16e42998589166e178c434c0670bc921463f3873e8feb1fd439d483d95562ca23fac24b067e276c096871f157a2c423f3c02b0e360cbe2f7832e8f5b1c4c1c74143849600ac2f781c7067e007c0df88f70caa285410a80fd0ada1a843c786bf1452050a197c32f0cae1c7c22787ac89a7092c4ed87370a5a134c38f802b0e361eb604387308a3306b428c47a98bde264a3b9c51d09a51d7e19587c68e3b14c40df45d98bb21efa110c2210e82189439446c1889e0fae2f9835708220faa110c02b04421d0438d86230ceb0ad439c81ab014a27ca269c35710a112fe50f871c844300ac3a0871b0e5e1c843118739014a134c20e82210e7e12fc39b8b23110e1cec21f843b14a61ee42ac85730e4a03cc3988aab149e19d4203860b090e12643af86b30bca143c157808705d21c7c19c866d1452261a33ac3db0a5e216a25fc7410e5e1c8426982210e7e19d4311873900561c6c052841d0a66135c390843b0ab212fc30586090c3e210c2038731090e12643af8517031a06bc02386c1079a08bc2f346c1837e1b040de475f8b3a144c434866c8d8317cc1bb8b3c897f221c21d839d0ab210fc311873900561c6c052841d0a6617242f787c313761b0439883630ef2111c1e3871f02ae12fc243875f067219b42a089868ebf0ba43a8ca070de3020400346c18c461ce4015871b0bde17d41ed880d010e1cb438f82f1121a039416146758e5e1c843a086750e7508863a082210e6e1b0439880f38be203ca360c52f16950886015871b083a188c39c84d70cea19cc39d8589149214cc1b18475078e17b426384bd0bc608843fa46758056) (q (ReplayFast.packedGroup 6 0xabc3c583db0a220da2062c7330e5e031427c807d014a0dac3c540d98996148c4d540c5818a1cb439882f10c721c8413a8945121a050c0968141010219a453f8041000e1f842d486cd02d60792062c0c509f202942f9817313fd031639780c50e62036439682f10c2f021c2f7c9490e3d036606287310e42021c38f813901b2129652f873e86d3191430e8618818b1cbc062807d0bde1cb431c82f1121a19ac1b48487094a1f641f645ef8e42185c38f813908a220ec2f787248c2f287c3e845ef85aa129e443873e86d30bc431c866b094e24320d2c1a50e3d050e0a1872080fb1ccc39785ef014a0da41b5807d081e18a43398617081a121c3c4871e8ce70da403e8629056a02941b5840f0556068c38f8789090e12d40034629814a0ad404085f593760aac0d180068be70a0c4ff8907055117c650f873e8bdf106c39845e184462aea2ecc33906760924452451980a2229228ac63904ea243449c898b114a0bc402b833889a71e6c0f244b3824a04d434544af8492007c0e343fd85f627421f5c3ab06f10e6e250840c86f30d8c524436990b601f2197c5610ae619a44bc86b085332b7c358866684b307d40c342218e3e297c231873e83c704e441d41a58f121cc20a6c575100101f620d87330e5e1d04390873100fa050e38f8139121a1cb44ca873f01b30b54063c83b0e4901f650f81a50e7d017e4b689a8805719044fa402989be1462005c02b00161c6c01487390c46189c3a08729063a0acc05282a9055a1844142867b139e06cc24f87f7008d00a6015871b0016036439f81430e8200a40aa8163007e1c7c39984af0c9621cc396402981b21cfc015871b00521cdc02f841b083a1cc4360873280bf00a403e81430e8200ac38d800b018e1cec2dc802300be0ba418b87cd06861cb40a68721004a14dc06487cb013e001a0a6c1430e8216e439b80d90e7e17c42f785f50a5e0b044d584eb03b61c942ac88a30f59017e02f834c818f00a439b80d9115100a606c873f00561c6c2f9814d02861d04015871b018e1cc4014809f03c61ccc44c88ba83c703643d4873e805300ac38d81430e82002c014807d01b21cfc0648ad50531031e03e800b00561c6c0a1874100520c5c06c80c70192027c043800703060b92063c00b02861d0401480d90e7e2b54110402980fa050c3a0800b069a00a439d85b900bf1f9424f867c8053036439f802b0e3600a4207841b083a1cc443087328053050c3a0800b01b21cfc03e834d00561c6c2f7802901460954392856f0cb210fc31088bb0e6500a61a684d70192017c01485350f4e222c24f82590c1e101a03ec02b0e36031c005834102861d040f180d90e7e0da40a1874100561c6c197829300fa0e3c05181e30cf619f432585c30e5a011c1bc86290e650de606c8ae90e7d01f6324807c865f050c3a081e301b21cfc197860f080e0da624b8298865f0c5414cc7a90e65078e015871b018a078a149c6470da9078e015871b02861d045558407092e1ccc06c832f0e7d0536207841b083a1cc443287328287036439f800b00561c6c31287290566003439680a513760aac0d680070106020439880f38dc61c7a06cc02b0e3603cc0a180d906d21ccc39b84110bc1036631f87311556187420d80d909ba186420d861d0c7e020c3b880070cc2134a0a1c14303c600ac38d80f306d21ccc0a6800a84b30d3433d805f093e011a0f1c729001603cc31f861b0e622aac16e86fd13820b4416d871f0e421cec3968725048214c40e38019003e06fc4b0829303c607062b880330401053620886f48287002c079802b0e360acc14c40f380561c6c00585f30e82189439480a5029a0b6c0a187250e6e03cc207841b10921cc2079c00b00561c6c31287290566003439680a5029a17c42fa80f301920ba444b8011004a26ec39082ab031a14bc27587e103ee07020a6c15f112e03ca0a1c00b00561c6c3a086250e520de41f3814d02861cea0a6c589149214cc4dd83630fd20f2c13785ec8287002c015871b0e82189439482b30286225c0a687210a6a009412c414d80561c6c3a0800b0c4a1ca41cd853105660b6c392824102860c6c20e8733077a103c30d814d11e90e6e30d84d7014a0acc07980c90636225c4dd8061055606b42168619080e190c32f86cb09410de630d84d7014a1cc4555883d0836190c07984070ce629a212cc1ab04b2076214cc31d01e602740e242278c92127433f42218fce1cca0e2c9bb000e06b415341538106001a0a6c9bb0c36135c05282ab0a1e06b42168619081a190c250414380561c6c3a086250e52029400580f3856601564dd82a8807f057c0a68046801b02943e4400b8056088433281530e361cbc39486270e720034207841b083a1cc4399803f0c0e1814079873700161cec02a887a80170d5c31383bd0a56002a079c03f00561c6c006841d0e66106c398840f0c36218439f403f80561c6c0a98729001a1074399841b0e62189c39c8221007e1cec2dc802301e61cdc360873f14aa1efc21f83ea81e700fc39d802b0e36054c394800d083a1ccc31387390442135c29987e710f618fc39f403f80561c6c0a98729001a1074399841b0e62103c3978627044219941de803f0e6e14ac1ab800b81e6002a01fc02b0e36054c394800d083a1ccc397803f0ebe1cfa01fc72f02a61ca4313873909ae) (ReplayFast.packedGroup 6 0x16439087370e361cfc061823b0e51030e0618738847718b4000800b05ee221c2238459044619a43c68a5304121ac2110c5b30b761ddc3ad84c680b31c6c0058665066601f439887370f621cfc251852f06ae1f7c27884ed0bfe17f426684cf00b21ca417b82231392065444c872505aa1cb416182c100da040431b40598e6e1c6c0058665066601f439880010e7614bc3d8873f06ae13b426784cd0bfa17fc27885590fbe1c7439c828f11fe08ec39282d50e5a0bc4161805906ce24ac26685fd06ae14bc27880d1019e0fc41ca822106fa00644be405990861f441f1805884770d5c2978001047a245c0df801f0e320cdc09083f1087e131c26083cd090e12640238671040a16b411d81a08e330be438c47d1908621143f58a6b0c1221223d8c7370e62002c33283330e3601f425189950e3e14543dc86c88e3b1cc437fc8190e6d1bd631c87c88d932b1c39246a38c1e19343278a5b07fd19b627c86a28c6f18a40e384d3847a0924269462980321bd22fdc7c907a621622e7c52309961a9439585cf08e21cb442c863907a61f222e7c72b0c8a11c43a988590b9b163c2c083dd071d0cbe4da862d001610ec514832e885718b417b800b13c6294c444870284771b2438740e388d20e3a000c00b0b9a08ec071872d121a18e42f78275026204a43f082c3124e19a4335842b0fce168400045cd84760bc439644b383560aba11dc4b307fa08ea27fc10100da1aaa259c0e307ce02c4070808c818f031c390423b8b92002c27f40e38016233407187f70946172438e84ff01cb1c7c3a182df067208ec072424f81f624bc2fd829c82df12cc36288e104f618e44418aea81c71c743a18339067623dc092823b049e038c3fb84a30e3a1ca43928273139212cc34e868f0d521b1437f869110ce05bc2e6866d0f6219a20b7c7210b9e067c0c2816f0e6e23c431b86028b9f168c3e888ea81c71c7446680e30fee128c19c823b0b9d039607287228b9f1cb4072c0ff0c51038e2e488bb0e3a0ce419d812500ae233c396863904ea238439c81ab058619a407280d101c616742e585cf14261e0c1d1835d0e6d233e38e88be81ff0cec19c805701fd23362e488ba8f5308cc3d440c580160312073c61f01cd152e2af854a8be7189c2f946d580161b52131c47904c51f260058a788ee318743b840c3856a030a025c04b0f91050e20d81428a9718ec2a545f38a4617ca14bc61f052d1c260058ab6801b0acc006470380161c22111c00b0e0505e61118178917f23dc39048bb89fe22e638e82d5115f1d0c392481b815a011a38ec71b0e3a1c84178872d05ee1ca4174881a9153093c410c135067d1c7638d824b05e21cb417b872905060ba405282af031a1c7227fc4ff0e7d1f4633687b18c6e123227fc73b14421c9427f843b030a2bba3b9c2d30e3d1aee49a89330f1d13fe27f873e8c2f17e43e844ff8e7613fc316888712d6111c19c833b125e285a27fc7210ee6092c17d82f905e21fdc251872d132a1c7c41088a5009a0b4c3d8872489f711642b986528167105417b862d113e1c24059861709f6219c33483e909fe0dfa357c0d30d5e1aea3f3c1290fcd228e122878091330d5c11e89170aee0cdc00f80fb114a1e3c22483f09113219c0ca82f7067219ac33482490212236a07fc0ff1149220e160887b82da067a439c18d0379219622c8b1890c318b419f813b134e28623b9c24b0ee5216e2fe85048bb325e419d80ff0bb11dce17c82fb0ee521462f585ed0b02171a409c813007521261c7874988ea198a061c1ab13760aac54480c30e91211e4ef880f8c3614e42c4880f09ed20fe0528843085b1ebc21645298a521c8241ec41d116501d603a82ca902f0dcc1f847f78cca0f9c199805a8fcf04ec34e47d987c602ac20347158e2a12323e8c9470dc11f260048a008f5b0854282405b80b61cba3d4ca4315f51e6e13c86028f2b18b4334833b12f225c421d888702521a741ce8541088e1ba23c4c08f107d1e161eb86028ee718b419f813b110e25ac50a8a308ed3103c53743eb92b20fac52444bf87aa0f5c069405b8e62016c03e8733097e28fc39f405b80fa1c6c3998731027e2434396805b08a20ff616b871e80b701f438d87330e62104c09f83fd0eda0cfc41f82f700b61aa4476809a84430e5c110475f93a62be451347058aea196a37ec19913f51bd600f876280fb01f43a0461784e60bdc301879510cd13ee17b84fb10cd17be12288fa80fb1ccc03e872e87b31a341ec436586ca279a03ec07d0c2e17bc3984117822e0b2a2f7c5ef0be11b8e16987248bdf1cbc03e82f7016225242f782d70e5a18e413982f713920b0c494866b00da10ac46a46df86be0fca36ec6390dab2bc438443bb89be0a241b443b9877216b4358870f07761a3a365c29d110621f2360c46b14b50e561ca857c8c2f0bdc30b469187ae026233fc41110a919ce14587688c5318e433545f3833222fa2bec7050af914460968b0080fb01f439444638a521ce2110c39d09e105ae51d869c818b18cc53c407d80fa1d0203fc2b5014a1ebc0a9407d818a216c03e4055856a029402a407d80fa031415a807e818b1ccc3978721018a021c11040c58e6217c439080c50e72118c38f80811376001c57982e911a61c94169872d0c7209d4486812d028219a4160897911f223720a1c283014a))) (q (ReplayFast.packedGroup 6 0x1c7c02c86e3047a290c430407d80b201f439980870d2902ce3b68058810f1cfc39b807d0e6618b43db872514be1dca03ec7370e7e0164059872d00fa06dc178862d00161ee4486893b067204ec4da874d041a19a203ec0b30e5a128c39f87210e6e14bc02c82f10c5a09d4377807d121e021c49d8979067220043e48561099e134c16040b38e7e1cdc02c80c30e520bdc312827301661cc455584190d9502ce31280b30475030e39b873f00b20ae439b80e505061cfc17487b90e4a030c39c84b302fe2a92061c0590e7e1cdc07287b90e4a06dc25184f906d613343988aab0832102404787730262030c05a44cd8e6e1ee439289950ee50ae6426871f0f721b8a072c7370e7e1c8415c80e50e510ae602c87210572234c392884d0ee50ae614180590e42008439b852f01620ccc17482b90fde0a9a1e2c69b0dda0f12253c58b09ed10ae3278618884f193c52d437386660b9a197c1830109095e35183db0fd61c2c14b4221830202120ebc3db0da905be00e874c826b164c2f640c38a42132c3dc8a7305f20bec3168017003a1d344888781026a030a0a1c0e1011104d64008573010d03964f0842a8187002c0eb40879002221c2b084270dcd01f629783530ae613c202cc05909fa021a02cc0870e3601640058665066601f4061841f01060394197873a81cb021c0db81350e520bdc061800b0cca0ccc38d807d0946050c396890d124e05bc07241439172030a043c13506661c8439480590016199438d807d018611c404389e30e7625643228142810f1c8409a872905ee0164061861d0ca21c6c0058665066601f420f8737119e1cec10b80870b9e190432186450cba1ce41c782e1078e270c110877704ae17a2197c217010e1914003817f05c104d62a081348287020c1978006826b1c6c02c8333010604d40038143065f021c4ee414382861c6c02c800b0cca0ccc03e80c308e204d4390864512b223dc39d414380161994199871b00fa030c02c8471026a0bc4396841f06e504d6390805900161994199871b00fa030c238861d0ca2107c39b852f026a050c396863904ea23e42fd873b099a085c04382e10c1e190432182c30e3e07d41ff838f01a20d3c1c8857d09e1050e061813500b2002c33283330e3601f420f8645042e22fc39d41358e6e1c8402c800b0cca0ccc38d807d05d20bc43968645028604d210bc4710ee217343a94135826a1ce20e2c1c50e7104d64c788c08187016438d87c500b204d406184a70e3504d6197873f0c5a002c39b85d90e52221c225845f0446272443e86690676294c10b8109026a1e3a2ecc0c30a831c6c03f80588a2b0294363836a865f1c6c02c87c501861c6c02c84a7065d13f638d8059094f06040a9432f85d2030c178872d0e360bdc39482830e7e1cdc443844b08be294c50c80490f8d030e39f871b00b21c84061832f0f8a0e56316800b0876195c5148669073a150447b88d30af50cbe06187210e7e016438d87c500b21c6c19784f913c20dac527872881871c6c0058665066601f402c841f05e20bdc39687290186129c21f83738c3e0a0c1ed8a4f13ce03fe406836a81e314cc014800681871c8439f871b00b21cdc44387c505f20bec225845f14a625cc51488210f1d0166061873f00b21cc4000873b00161994199871b00fa16240788539101e0d8c1c583c70bc60dcc46340f18e36002c332833300fa1cc4000873b01861cfc02c85890e4203c407f87290d4a1ce42998379078e178c1b9c41d044103fe078871b00161994199807d0e62000439d80c30e7e01642c4861b072a17dc1b9843f0cc6183c07f43738bfa17dc398800b01fe183c1f5873906d6118c41e84870ce20fc41f684fd06e6070a1cac0f10e36002c332833300fa1cc4000873b01861cfc02c85890c360e5421f86630c1e18ac07f439581e21c6c0058665066601f439880010e76030c39f8059083a0e5442180ff06d618ac1f543958e62000439d80c30e7e01641e9860f0dea0fac396846305aa1c9411e83f110ae0fb207fc41d014a1624421840706d6121c29983790ce20f1c4cb40f18e62000439d80c30e7e0164178872d05aa191439283eb12b208f439c8463087e071c0df8019003e064c488868707ae205c47640c38e62002c33283330e3601f425180c30c5a002c17b8779044619ac334821701fd030e07883950e62000439d871b0e520ad406184f906d620fa078c00b0e621994199871b00fa128c390899501e21ca417b85d9136503c607887390e621c844ca800b0cca0ccc38d807d09461454396871f0bfe0ba41be45ff814a1d42078c00b0cca0ccc38d807d0e621c844ca871f09461454396839509f227841b58729014a21141be87310e422654005866506661c6c03e84a30a2a1cb4141871f05d20abc2f080f086fb234c37140598e36002c332833300fa1cc4000873b0e3a016439080c30e520bdc1be87390a6e088c0c683950bfe13242fb88850a2e16742dd82210ce21ddc1e38487071e119c26045ff872a1c6c0058665066601f439880010e760df438e80590e42030c39489c9011e0bdc111818d04e61cdc1ab87390a6e13bc2ac88850bfe180c31583f1087e198c30386090a2e101c1108491134517fe1e985f9080e121c24884990ce20e3c12d859d15cd0e56005871b0cca0ccc20e807c86fb1cc4000873b0e3a) (q (ReplayFast.packedGroup 6 0xe7439d842508b611b416b866106660e3c2da89810cf2127c10f445b800220cc19983e985ae1efc2128581071e008c1f0849d087a16f433d80d706590e76419810f88f20b5c3df8315092e0e74087879704560cb21d8c27304ea1c9a1cec315092e1d643cb84c30bbe0e7210dc1dd0435087e3ac832d043e0f3c2f4423b87c2127411d439d87520f4217cc5bd0bbe1d2c2614299821e0cb203ec73f00b6045414a807d0b72035420a889f087e0ec4090833a80fb01f414ac0d5067604a419c839d0e7501f606a833b0252035419d813b02420ce424b85c906d60a3c20a889f087e111c22c876b098601f41d983c7052a081440d840d0c1e0f842694295882a227c22c844700161a2c3a6878f0d52118c010862f01760e0c32a809b07d2150c3cd41158e3e120414c811505f2105401085b9017e125c35e80230242116c14a429981aa1ca43818095053112062408732822b1334094813f0e660a6408a871e85331ca439d886b05310be638f8497022a16e435e80230c1a191c390838f0a6e222c3a5845a822b0dac2e480d50666125c266812108b6136c394870305f2023c582811489b7125c325888109a7246c3f944cd81aa0cea25fc01d002e031a08ac49702290be606a876d0e660be418a44b3871e160c39241158fe616d4115832d0e96045422d838f091f0f845424485875e130a240c0d50ed9116e23b8954873b219455f8a1681ab035417dc0010e8109e62cc87be84171f042ca8a4681ab000417d883305d20c5417482fb000220cc10580d5027e1cca105c4130ec9035622d80d500160bec174800106d202e405f833f0416014c1ce868f0d560c3c39d827907ae23b43de88fd0e7218ec4c1439d817e0da419f80530739035622d82fb05d60bcc17a80b90126247c05f833f0e5a014c34e879d01aa0e541fe445b85d2000417d88330ec90e7609f800107390bee17d873e884b163c24087be87df0f541f643bb83260af21cec6a10df6247c24789fc872b114407542fb80020bec3a0437d86ae27b42124267825204ec4f541358796099c09a42fb80b60ba417d864b0e5a0bb417782990c561de417cc6470c921cec38f82f9071d0da607e8af486c7142c1b5432f871e0e443c742fb85d20c5217cc497078e11dc33e84c30b7a1d2a17bc74b08ee1daa178c67b0cf2126c5984299957e2854432878f142e259a140c28103be1f8210bc97d09d9045e1d7848481ff1ba449b8298818f0a6c14e819d0336218a03ec33b067204a43d4405b947e1cca02cc04f01dd000602c805b0e5a0bc4197805b0e5a01f402c839500fa031c00084710c3a10642cd89590e76016c1be40c780b61cb400582fb0e6d016e03e805905ae1c7c42680c700b601f416a864500020f6c33282e905ee1ca414180e706d21c2c1b584db154a0a0c157840d139a045a063c05b00b201f416b871f02620b543928645000211c44ac882b0e75016e02d805900fa0b5c38f813105aa1c9432280010e6e228c39d80c70e66105c4f7876d0f0202e439482e905f2090c0478283096613fc39c80e903f62aa2063c419042d016e02c807d05ae1c7c09882d5018d000602c800b00fa1994199873100b6000420a873b01fe1c841ce872d05e218e413a82c305820d8c39282df0e3e04c406680bf066e0074103874c86c71cb42518731082a19440fa81e105c203841dd8737101e0d3c1f783f306c60f541c886f2877710541ab842507e617f41ea84ef0aee1bca1cec0ff0e4201f400586650666016c39880010e76016432282d505ae1c9438f839d0e6e186c423439d82621054000800b06ae289400e842507e620dc2fc85fd07aa116c29084ef0ac6286419b8233130e1aec33840ff80b21cc420a800b00fa008437780ff0e5a0bc431c8275017e04c4094813b0e3e0b0416180bb05be01b439281e103ba077c3f386ab135a1e7434f84bf0c050e5639282df121e1c7a1bec5ef0e590bee17d82750c720bc402c807d121e1c7c16f8725121a04a409d82c10cd20ce40f081dd03ee010455488d885f70bc402c807d121e1c7c16f88ae81ff28941fe40b387760da4043c28b000d01f603e80ff115a021c39482f700b21cfc059873115560bec20c832e85f709cc31282f70d9508ee206807b087902ce17b805901661cfa07fc0870e521c8411d8731155609cc07f423b8c4a0bdc02c87950e7d03fe043872905ee1cfc31686250cd2167402c807d0ede0a6c3658739031a106426b88a70a2e1ccc1b38533100e1cea043c07d010e22b439f807d0476021c17d873101fe088438f432f8eda1cca07fc73f00b201f44878a5f0e5a1ccc14180fe85f70164059c00b082a02cc44f844706760ce443e8129027608cc38a423b810e01f439f805905e21cb4141823b0e6203fc3998a5f0e3e1b8c09f82fb0876221c1ce84430f520cfa15cc443018508ee02c88ad082a227c22c8447047600744a6423b85f20bec11d42578e9a0cfa11dca430f1d021e03e80870e5a08ec15c872504ae0cbc38f42b9810e1cb44a2872084af243c02c423b8e7e021c39682f100b21c84398800b0f29021e390807d09ca1cfc043839506fa1c7a061c5790aca1baa043c28300b21c8403e873f010e221c21f80c3164d03fe1ed80c315660396326870a818710641ed861f13ce03fc12b40878e62016420a873f0e42008444f8a2508b2) (ReplayFast.packedGroup 6 0x48c05c42b98026003a14bc6570572195204fc3e3013e102214ac45711250a2e31c82c30fc2033406788ca81330a7c14d8107013109e6166872c818328545148b170f1e285c4104075818201d2133c3010db9098631c86d2844b19e4112855684af007451c422192161022109c64d084d081e12682390f1d074e0028088839703f428c4105860a0b0c082866a82df0b1c11281f082cf014c0e1413586060b04109866882530424381411581fa2b02086c01706aa0e0a071c70d0b5d01f61798233067101d60868a0480d3162c2f64039851601d2011c07d00460b7c38f884d00fa038c011805b0e620ba431f867b0cf218741ed849d0072154459440398c3a1d8413c838e80471c8403e873f00461cec01c8069026204a438f82d30e5a09d431987b505860ce458f865480d301f43908023067600e601c81310e3e0b4c396873f0e7618cc42f816880731cfc39d805b0e6201a438f81150c56192c32486470e5a0bbc3da843f00710456174867b062a121c3998457067e12c42e8865a80d3016c398873f0e7601a4315864b0c92191c396838f05de11f401cc0390e660a5c42f873680d30ba439d83150e660b4c39682ef00731ed458d833e80471cfc058805b00fa1c84071811502620384130833300461ccc0b384570f6a0cec39682e90c960a0c33c867b166e16d424e838f00720f2c09a81d300d1045638f872100b6008c399813f0676016c39080230e6604fc03e85c903ea0b4c39682ed022a0bbc19f816f0169045603e872101c60ba4169872d05da016c0118733027e17240fa808f020e095c0248b370c220aa40e582ae81c701f408a80e282d3061439b41158e520b5439682eb05be213438f40e38e7e1ca40718733022a1b4439d411581c61ccc09f8913067609441758ac900921cb424f864b0229038e02d87310832125c564833b109a0484511871e8123296c253407d80fa024439080e300b61cc438f872502d2228c39d41698c3a18fc332875d0f7a19e44a781688277040c3ea40e38e3e04c4392882b0e7e1c7c098872500b60a3c332873b00461ccc22b80e3081e0cec1b4833f077e08cc3da830e81c71c7c39f805b0e76008c39984570e620f6c09883848047038c011836a81230244390410f85d2043a048c09100fa1c9438f88a30e3e1ca402d873106661cec09d820704e6002c098851d0a7214dc39b87390996105c55780bf043f13b400e836f018e02e414888e8840f187431f832d08d61d8452a85b51302179424f825a82771cec02d87310c3a18fc199821f0e65043e0478702804716e424b80231302043c1c740e396821cc2048c37300fb01f402d87310e4a088430e847f1502016c39880910e6e038c39989150e7618fc23f861d0cc62954103802281c7016c398847f0c7e0384332875305ae156439680e30e76091428f820103fe1ce40f081dd04ce04a409d868f0e1e16c429584f10bae0e4c1ad8a0084cf038419b82e905de19e433d8a6d0526170c24d838f0e96011c1c883a9009228043b484c681c718fc1788a550b02011424980e28123016c398847f05ee1cec1ce863f01210886392873f04421cdc2ba82670c561952133c07d04421cdc19982e30e7e0aec3928575051e199414a81ff067e099c19c429586461c941228679040e1cea110c2210e4102461ed8419092e039c048407d852a1c9403e873300b61cc430e80e10ca22c8431f8333122a0fa439d42f78c7e256203ec72905ae1cb402d807d0e110a5614a813f0e4a1ca439f89130676090c12842958e521ccc39f87250e420a54396827b05d6016c03e88030e760a741508627031a0dc439c42958e521c8439f8725052a1cec17b856f0a56200214ac05b0e66192c03e829505ef088439b429584e6002c2ba829d05d20a52110c05b04421cc214ac679040f16e4554873881ab15d4554407d8e62023c55584190f45016e000874100b601f408c80d50e761054549411991921cfa08ac047064e29d206ac07d00b6045406a873f0e66186c09f8737023216e40118a55066e08bc2f285370dde1c8208cc07d022a1ccc30483e7016210841b587890811045624b86050d7a0bdc18a81190fe616f4023808f1302038c4e5871e80b70a5402d807d0c0a125c35e87f3062a16f417b808f0232035408a813108ba1c0c023872900920c8c396863304ea0b0c16080ef13420cdc32c80d1040e15141d0878e85ef1824572411580fa2604302871f022a0bc4071c74b05ee038c3b541698f7e27542c08a5507c2127421e867b059205a4002828709c62592196c7bf14aa008c1f0849d0b7a10f433d82c902d2036c19642f186560bc217cc0ef07421962131c5810e25087e18a84970f2e08ac4c086bd043e098c196811906d610341f0838e84c7087c24b8981062a0e3c23383e1059210f210fc58f0e9101f603e81310999043e1e385b90a6e2b9c33e85e300c6121203ec4810e3e043c03e847905ae0b7c3df821f05f209d4000883301aa1c941228337024211e42518651062a125c19587970982130c2a6840f07920e3c1318787091d0be606a87430e45087e03e8001043e043a131c63b0c7a185a10fc4790f7e20cc18a849706521e5c2a6821f04c611e417c87be843f11e44ea873a821f01f410f871f021e0b7c392839d922a1cca087c00110660ccc087421f800201f441983330e3e))))) (q (q (q (ReplayFast.packedGroup 6 0xdae03c872e831307d40c4431b879a131a0e6c3cd06d501fe18d8a5080f319d415a836900fe029400687ab039a1ebc396803f0192103c20e87310de226ec00388130e3e25bc35e8079096a0ba418d800b04ea11443a080490736121c31c8423058619c41f980cd0b5216ac4d746fb94421c920e6c2b5039a009444b82ac8de7054c39846ed8e5a1cfc577874e8dcf156426f45fb88320f6c2fd414f82c2053c02346dd87be001a173c1f505cd1b5620e82438eca19dc2e6824309810c9e33b867b04870cac193822b053108ce12182330d151b4e11f892c8da3058c1a640518172014405d46cb8d122342271c2b103562a6a0a8c16502a2011c0d4c46d0352138a363c413089e1b844cf46bd912e227445b46bb8c3a11c4331469f841611c41bc416781c6059c3fe4003860209ec00187e085c307d4170415b82b6011a34dc4f7074a178a34ac0c315a1029e18d80a7055919ae24985828cbf119c32ec475071d19560a88499098918f602480c68c6f13041d384c48c2f11d4331460d819e03443aa45ff85de27422fdc497080917de35985e88bdf05440b280468b37073c4ac4537879a1312299c045079d13be22984db8fb6017c3a744bf84e6002c14f447d84b617aa1f5c7ff09dd0d260e783ea865b0dcc212857f0c9a155c26d800502ea001a18cc16502a214da0eac42506590146028892c83a7000439741cf839e074a084c1090ce1074e00a872e839f0004419403b85660aac56683190a6500560e788330c861904322862b05ba0b6c1c783910e5a1cc4392871f04ea005439483010586033c0ea4015839e0b7438f873105b61c943208643007606dc1c780050cbe197431f860f0c22183430d801503a61c6c48c881f10621cec09083c701e2130c20084c683a70acc253804302be0d24208845107e60d3c0e984f686930f2420e84c6802b190c31f860f0c220054159836908f900560e786450e6200ec0db865f0c22194438d84bf0692005225fc463082a00843cf447d90520c6c1cd432f8932130a0c3c3c7098d00ee01d8720800b00140c3403b8f9e0b6c16e8391039e20cc32186410c8a18ac0c0800700d61cb439887250e3e09d40ea82e906021ca4158803a83ab0b0c1608281019a03440ee81e1065e1d540178359057107160d5884e813b2b3404e81c483a7201423e839a839f073c419800103a61cba0e7c6410c86296c30681cf0cba29120e7c3e30c8206040e781d50bde19043b0861b0b36103c41986450c220004396872f0e36001c13a88f300e60aac3948301097e2c1c20c41d391e6074c38d86410bdf186c3b0841b0b35074e07080b105b6074c0c3443993361c8221bc4370871169624b841d080908d62d282350bb517860a880468bb30c8424d867c8ba30f1c23784bc8b9f0f343e645cd8982019425e45c7892e2602088c4bd098e04440b28537808e1f9423685ea897f189c25f40c78c4e031a09ac6390269041631c8104849f03f412740918712024212bc41704ad128e0af85368577189415d442189461082241c4a309050f3e25183ce8943128c25044c5898a1cca261c4c30e6513062608732897b12f439944c7898e1cca0b2c1650e65052e0a58732829f053c399415182a21cca248c4910e6511a6234873288cf119c399446588ca1cca0b1c1630e65106620c8732883b107439944bb89761cca1e4c3c90e650f361e68732897312e439944b7896e1cca24cc4990e65126e24d8732892b1254399449389261cca24bc4970e650f1e1e3873288df11bc399447788ee1cca23ac4750e6511ce239873282af055c399415b82b61cca23cc4790e65107e20f873288e311c4399415d82ba1cca2e2c27104ea1864327872c8a7b24e429e80c08b87117441645bf84f60a6c160818d03b608b210ec21d120516ee3088acc8b73212c01141ef83de011a2d9ca77008d16c61aa83730a1d16be1b986188b070e1433b457d8c820e0c212855681cf039c1ef8a5c8aa30fa41358581084a1792145c2810515150e05f80bb025e218a2a0caeb0fb6067c049893c8a7b0bbc092833a84c3002c130453b8d4a0c0458542f1816a02fc04782f08a6f09a4448453587b61862299c17303650e6e42180a5083a0e6a28fc4870ce1145e2de831f0cf9144e22e87e289f309043fd42e389f20b8a287ca2d0e71098e13187388417082c39c40b381661ce2285c4f910a103c6078873889ff2a3439c43eb87d61ce2231c4f908c50de61bc873889fb299439c402b80561ce2271c7830e710a4e149873889bf1f0c39c40e781ce1ce2014c0290e71137627c85e089b725fc39c44d794d61ce2269ca470e71133644287388963292439c44a78fd21ce2247c9770e71121643f8738890321e439c41af835e1ce20d4c1a90e7111fe289873888fb143c39c41ad835a1ce2236c5bb0e71116e2e18738884f16fc39c44258b661ce21f7c4df0e7106ae0d5873887d314dc39c43e38a6a1ce21dfc4f90a7906ce27c81b2873b13e42e241b589f206d21c9c5170e710e162dc87388707137439c437389ae1ce21b8c4f90b8d0dae27c853a86d313e41b543558a661ce2196c57f0bc50c5613585390bd90bde22383ee85e3103c3c5410f821e102a171c22b0b8d0b7e31f831d0cf505ae17782ed02d61ed216bc44f0822227a169c1e103fd0b1e13a82c4857718e43c84123812a) (q (ReplayFast.packedGroup 6 0x120c211819909ca18940dd81b90a3a06440ca87db073e1f84161806d04ca19642a2857b00060e641d0800e84cb18b4000872f0e4a163413285e50b3a19c424380cb08da17bc1b985c9084610fc260866f0a921bd41e9843d0c0a106451b466f820201b431681e50cde1b3422f86b701a50e7e3ed830104f6172431684230c4a1f8416181e1020219bc2bc8201073e1962337c6b10d12234433846698b621d041c6848300021cbc52f871f08462c4c277c2730c5a0c0427787b4871b120c1c6838903320dcc272851d0e7e04642f0859b0b121d8450144838a3a06640c6866f0905150e30f8668890716c43a085430e62287c2a184e50b621d04000872f0a3a066439f8119039e14c439d859b0416120a2a1c5b10e8206ec0cc8191032a063433f853100021cbc28e873b02b213341c783c70bda1f9418c87310caa1264207841d09861c6c21f8477118a150c38f467f8a3a06640c6866f8c3e14c439d866982b2137c2668a5a8b6306640c685af0b6217822fac0770111060e0c187248bc314c439d45af8a5e1cda2d6c6f10e3d084652185ac801316bc11e89f90672276c10881fd03fe00241d08565006a1a4c34c86810c620a5a2d7c23d13f2000419c833f025a1444521816b061e16b614b86310d2a289a2d4c62714690b6e16d8ab50e49158e2f58ae70a370f3c28d804500c206d63e581b48a9713442a5455386760cfc17a87a88a2b09ec18087e084fb189418489510ec609f2241c2dd090509e613c87248a170994392432b865619ea271c47b10ed0b36166872485ab0b54392426787b6099a25ac4190ef512262b185770dd1104e24489f0828304b40a0869c87bf08643d6401180221ca2133c41904cd0dae31c82c3050218320adc14b02b50d4e43483ce85c7091c33742d9882e1c6a152c0270e510a2e1e085dc83f31b1434541a380f6101a0c2c27f0f0905a63338669061212320a4c4591281029e0e780a681f3145c2f784c281d3250c18740b78832279a053c61b0b5d019609c867e805300c4017827b0515009e39080b7004e0ac418e8812804f1c841b58027005202dc07c81490e62068c0d382b10e82029c074853902d2061403281f90b36142c23d83ce80cb0ac40c285390e8207e41a680650a1507e639f81ab94be2cca0b4c741029203a439881a30546225c0d5800707be05a439f8a5f154505a60e7859b0e161d82074c741031a0ac439b81690e7e0b7416d82d10e3e1c943968639057a03a2019c031006503a613a84cb0a422aa455784ed0ac60e6430682c5058607e41748a4101d105a63a08731034e0ac41b4816914be28420b4c5ef069a0a940e640a78e42009c05b81690e7e0b6c39d80a70e4a2a1c39b82b10e0e29720b4c73b0e8205a4153c2cd0df505a60b4872c839b10643c54149839a1cfc153873b02921d044ca82ab8e3e0b64155872482930a9c0e6873f0e36069c18e82b10aa60d342438121029217bc38f84130ee90a9e1f381a705620a9c45e814901190a9e0e6873f0e36069c51f82b10bde0d3444b81ab0dfd07361f382dd011906160b285e1069903e63908029016e0dac01380f90e6226ec15388970e360b8c174831d06221cb40e683530e6e0614392804904ea1d0416e871f051610b60188359002e003a1a9c73b150e21ba0e6c8970562073437f42e386221cb418e88970e7e0b8c37f8a3f03550b8e39f81698e8218e439d880310be05a439242a785620a9a019c0330c190aae2b782cf04bf1d3c39641c592021cda07cc721016e00a401380f9038a21c20b2c1650699071639f82b105d2225c18e831100921d0439680a705ba1c7c16d8725038a1cdc0e6c5390b12146c2f641c584ea132c2908aaf0515029e188872d014e1cea07cc721016e0ac4013836b01f21c940e288970622097c1558165039a106426341cd8a3606140e642ab8e4a072422b8b2e84bf10fc18881c98f6a1cb20e2c2b101f21c9415682d9070103e606a80f90e6d06ae29c83cd0bd617b42a682e281f30ac454f40a785d20c74482874080530dac38d80290e42072439080270f4e097c392826b0e760ac40538a87138d02de1b580290e35009e1b5871b004e00a6155872e804f1c8415889b90e4200a400880270e4a138c396831d0e8218e417487370a5615ac13a80b705020b0c2ad84f105ba0d4c1ad860d0e3d02de2e486ec80530ac40e28a5c804f0ac40d58a9680231c840d5836b0e360044155872f05622a5a008c7250e421cec1f481ab06d61c6c00580b705561cbc15884e304d61cb40ec89b904ea004401382e9063a01243a0884f01f2297400384170e6e00a424783670b3a18e43f0867103ba078439a83b506a60dea07cc41901f10aae00080230e8103e61f481ab0562213c4dd89b9068a001c15586bd0052146c20184c4816f002c39d83e903561c6c398805b0e5e0ac4271826b0e5a26ec0ec89b904ea10541558011004e0ba418e808f00921d0431c82c3058202dc07c81dd03c21a3c38785ad0cd10e6e2af878e86d7015439042b58926119c26141a581a203343c74055856a02943d7805506d206ac54e4055885a0e6c20d840f00aa0dac052840d090e12d404081a4896b029415a85f4885b0ad4052842c87370ad405287af0a2a027c003405580aa029415a841d137620140d381ab0736011c08e836911650e6e01281610191) (ReplayFast.packedGroup 6 0x71c181825312a6103c05684990efd07a628e84e50e420efc1c185570c2200840e1818d151d047e1e687290526047a0e8c72d001613940f4822d03a20efc0d78729060216fa0d3c0630a160f3427285ef097207a408f822d0e52069c1df81ae823f018c28580150e7e03e43a0862d060209cc00585bf0e060b0c2f7811f008d0a4e39480630a160f3400a873f01f21d0431682cd0e5a0c04394800b093216fc02340f980c6176407c83c7079a011c3e68517092622c41c740f980c617643f280150e7e17a42f585590a3a0a4c18b872d01f20ad418284b281f3005439f8493166a03e2182c015029a1cfa149c0630bb21f942f5851d0bd2156433e8493060a0e3c3ab8292860b018c2ec87e50bd217ac28e80150e7e0ad60a6859280c7074c3a082b505ba171c20e8497071e0f1c26284bd029e0ebc2de85e900c60e7a16ec72f03a61d0438d805b0e620ad416e85c7083217441c742dd83a60b2624b8740856b074c3a0824303be1cc4132c3690bf5077e1ab80150e7e077c38d8265087e11a421984310e3e0ad4164874103a60b34396866f081e101c04780a50fb61ca2164c26503be1c6c219824306d2169215ac57513da0fc2132c1df0e360ad40e987410c92099215ac1df0e36098e0b1825b883a1512121c6490cd5077e1ab80150e7e0df402d84150e5e19bc506408d88da179200ac24303be0054046424385ba056a00ac41d002a056c0b186c083bf187400a84670b360e2420c836482b7056c0e9874082eb077c0f08754802b056c3a081d302ea147452a801504d617b41e3838f0f9e154435d8521044a1cda00ac1750e42118c2d781750a3a166c30d80150d3d05d616e81750e3d08ee182816e838b16042be817909ad06ee20e860909321fc20bac1750b02190435d873103761c842a881c5044b16041c584d90c36120a0ddc0e10b02190435d81b710de0014045417594aa0e3c23a859b0e6e05d40b18187081e107c41c873082eb11d42cd873705a21cb413a886f05ba1c7c1c8815b0e821c6c49081750e6210544ba842f06d61ba41808303060a1ca434e8953004d05d6168872d05ba1c7c23a886f078e0e440ba840f030e0e041a5878b0bda0d8c2f441758e3605d40d2c12f12c505d630e859b0e6e09d4490815b0e8218e42e4816f06020c0c1828729078a009c010841910a505be16082c303ba06920adc49702de056c07c85cf037505be330815b0c7e05bc1e687cd0376126c2d9416f82b605bc0ba85ef056a197424b80f882eb097445a415b82ea11d424b815a82eb05bc0ba838e82b7056c31f824282eb056c31f849308ce090a0adc4970c7e056c1e6832b083a05d20ddc63f0cf505d631f858302b60da425d83c702de08ec1c7415b8c7e19ec397822502de056c0dd873082b705d4022816f0b1e16441c782b502b60b8439882c90db1089602d841d0e3505d631f816f0cbe0c9c261416f8c7e16d433b863f0b0216d424d82250fda17a412d816f04c6155c26c83be82df126c2da8581044a18fc0fa867902ea05ba112c49b0b0218fc25b83cd0f7e011c30382248deb05d40f846f1809a0802376c1b703151b361c386cc849f002c085824f13f9055e0ab871e81e70b3423080f30e591b964cd86d596261c7a367ca5f1419075e180863903ad1406280865a824b1c7c060c86b0182049417a833a8a3314640e346c588ba2982360c4670a891afe2ce877c8d7b1b8c38f408181021c7a35bc4730e3d08e6120856f04711ace07e830e838309040e0415d82ba1c7a11cc5311119068611c81a08d6305f40b74203840600e2350c2f50f1d1a6e115814e8d3313c41a780b68d2b113c44945338a66179a349c49109851446212879880d30f1c0344485883211942488365098217bc3bd836909090df62ba837c80fb08f441d807d042314441084037806e2522346cae90e5917de2bc875e8a9308f400481c68377199456281bb071d076609f885d004506d60da81d887ff09d400586030a920b1a0f5c4e103d6155a1d6c3ad075e0ffa0fac5f70e4900160fa800482df07d40b74689946e1c92340c9d70e49095612a87248cff1acc39241e983d21c9201ec1f5007907ae0f587248b0f161c39241f383ea07ca0f8c1f503e116662cc8724831707d40c542e583ea0b922c9c5930e4916462c887248b2f165c392420384061c9200dc01b12ad086e4c68231032e0f7c10d43d187a2131208fc08f023d19be22e83f28253131444a84c08217042c094417f82fe1c92334c419092e101a2eec3d50d221ab43754229845206ca2e9c6dd050e18622d8c56b1185163610a830e8a8b124426044d58792131a241c53914050b7e24b82de8743162c34d439f892e19f21c6c58d0e4908362ee820d0ba5099624b86d48377187423d87be828f1a8435f81468373166c25886c10691045e26284c70caa12443f282cf022e17b2001c0030b5d04263168adc800717841c68483033216c43a080010e5e06e40c8819500061cb4166872d0e8218b4000872f021206ec1b9861f001f193c00741e7863217b426184950fc906ee39887a1030b0b3c38f41098e5a17243a0862d08461394312851d0ab2030c2b285790d9e1b9435886e909aa079c0dd861f0e620614346802d12a21e3c08487028377193c1c483731406003e13b8534800716c43a0830104f619a42e4838d0c5a))) (q (ReplayFast.packedGroup 6 0x38607082e685c30384170408b81c2022a01ec0e10079037e07080de8297052c38f431f88f21c7a18ec4770e3d0c66234871e81eb03d438f43178cca0cc2182c66509410c0e332837085f719dc3a042f98cf61d0217ac6790e810bce33e874085cb126c3a042df884e1d0216ec5c10e810b4e1928740859f0c843a042b5863e1d02158c3290e810aa624e87408547127c3a0429d88b61d02143c3170e8109de18e874084e316f43a0426d8b6a1d02133c3850e8109961918740848719243a0423b8c8e1d02117c64b0e8108b6312826682d318940b44227850e0ac210ec63b07fd00ee03c803a828309ec0a0420b8c36082a10dc64f0ce5084630e84e28407105446241f58c3e1a8a03fc2b300fd07962c0857c83b3083c43d41af8a4e13e4394415b90d6008c122874304020cfc17a804d0422229205ac27300160bac31987b50fa61d3c14e84290ada017a004c00903790226401872c80cb11440324023866600043a080230112079405a815b027f246439d408980021d040ec873f035e0224000874100b61cc4058833305ba1cdc09f85c714b504fe13282428263117c17c4119846e0cf2006ca5313a6003205ac00103b21d02044c0010e82008c02d873102321c7c0988089004202d40478aab0cd1022608c871f00021d0401180b103c6115c3da876d0e5a0ba43258203011104660fa873b00021d04011805b0e6202c4199821b0c3e1cdc16e813f023220ec364421b80021d04011882700b61cc423980b683eb00042dc874083d3124c3a040ad815a126420341e580b61cc4058863f02f705ec0008ac50e3616440d7c0010e82008c425873a82f718740bd838f0b3211ec331417b91c61c7c38d85870d7600043a08825004500365698a2b001900c6075803101dd00ce13a800b0c3a005438d8133077600cc2cd87370a46132c49088c10aee006c10d85590ece1efc33184450e8218ac11d878e806710fc3b080eb01de14fc0194031806218320b5c0e105c21d0416f815f81c20b920aac619010b05dc1f386f30109000e2f0861f000614740db846306e6143c1c2809107b605541c7815904da171c4dd821c82ab2594113817b054628ca048c61f071602420a0c2eb053504b62ff894b048a0ce4176868f0882113447e855f025904d614d8209028104b619f812d13f224e4169878e8233294c4fc816b0675045e1a985e281f71d0439d824303d9035e39d80430e820f340fa85ed077e0e12006ca27046e1e3a001c5af01f6139408c86090c16000c3948463026a1cc42f082fb0e5e1474006811703ca1c6c0108415147e01a40aa834702bd003607d84e5023204d439882d701f617840ac857f09ca0464304860508c6000c394837305f61cbc06b871b001a058c11640d78ab2118c09a87310bc2147420a881f0a26048438f81e90d260f342ef8393092206bc21e80d7008d079639881170e36008420a8a3f02aa057c1a385ed0bca0f342368425008e0e3c24a881b055e11fc206415f92160aa20aac89706860f342f641178566129c0af826f069a17b4188868d079903ee2f08463026a147407d873f039e082c1bc400d8ca20e3400682e481f7147409a846305f61cbc2f0873101f61c6c08b871f059e1cb457481e502aa15fc0ac822d83d2096a08bc7410c5a1174447845d09be0d3c3d940fb8a3a04d42318731082a03ec22e8513045a0fca07dc51d026a118c17d872f0bc2000c3a0862d0e6210541b98689103a008405d80fb05ee048451f871f059e1cb413a81e5095215642bf815914b20b1432c81e90d260c0c0f084590bbe1e3c1c9823f10e5000e00182fb0e5e1d0415a813500061cc42f082fb0e5e118c3a0851d15d61cb416882cd0e7e12fc1118a5f0c5a117408383070f4215642b28579022e09c40de822f047e17943c7842508460e3a138c02106ee17741f641178a3a0f1c0348319045e045c0de840f06ea0fca0f2c37303ca280a116c34f0dcd07a62348477071d076e235859a810b05dc04285f483ab1b2438f41358bc21d042d781d50c3e0bec28e81b70e5e118c1b9822d09be0d3c13882770b3a109452d83dd0b8a07a44dd81db0e5a04d40c182b1000d04d60db800501e20d9c00588870c421c6c16c81350b3e290c01083b506f507a62d7851d08c6187c11684df036e0bec3978277084a296c211827106e607543a0872914be07a429a84ef04261cb215acaeb0da909de138861f09be0d841b9839302e6087400382591376142c2f383cf00860ac42508276856310dc13bc3fb0fb109c61b981e70bca142c12c81730725079e30f84df08da10942f78a5b08ca079c1e68047092a0fec260421d843a14cc481417982f2155a116c5af0ab2075421d874083d309c43a089bb04ee1ca4005872d00060c0414d41d58bc21474231873f002a12c42c481b906c210941a981d482df07840b741e58b1601a41e384df0fca0c641d5832e83b70a0c21541d18566029427e8152834f126402341a38922068c21e41258ca2139439780630e762bbc3a7872d024a1d0c1228705134a0fac17a82f3067e18c431783970de21e3a092c72f00c61cec3718124823f0b0416181e501a21b3207cc0630a16179428e838f079a005439f80f90e8218b419985c9059a1cb413a81a7069a118438f81d1008e03dc08f82b30e36009c15886ef004207a439881db0fc2) (q (ReplayFast.packedGroup 6 0xda4577811d0f421cc20b7c05502ba01ac39b82c905f2090c11d838f0c6e0c74207841909861cc41e3835715de0b3c274414d845e0be2035c06b0e6e015416482e9050e07140b7814c830f0b0416181dd03b203340fc416f8e5a06dc152816f0e5a09ec319815f00161c0c0b3873105360b043d084fb02da083c2b0811e82df01240b784190d6e17320b7c00b04f618cc398841506ae1c0c4c8809505360b0417b84fb041e1ad20a6c71b00aa0b240e282870e5a18cc20e81610b9a2bbc21f86588143170c398407f814201fc0d98285159904962b58809058207040b740fb84760b7c17a40f988de061a029c223037e070c17f805280d7053439f825f024a015439b825500d61ca413b80fb0ab22bbc0ef80f881f71c8402a872904ee1cdc46081a10e7603ec07cc50b0562099c12185e9078e03e20d0c7210e6e14b4405844b08be25a42ad86e90d86008415f81a10385059e047833081af106416e846f08ca02be0f8838e80d71c8412a828f0e6e1cfc12f812500aa002c03585590ace158457782cd0e5a257440880d70be60664291816680d71cdc390805511820c9c39087370a5a2ab42ad880b12d2112c22f87370e420a3c05882bf15160cc4103806b015d095602a871b02c60a4c39482770566097412a82e5014216ec06442938e7e002c12f871b083e1c8402a83330e6e0a3c17385590ace2bbc06b84cb03321a9429189d90ffa0f7c0e1810700a7014c12940d780aa142c39b82670bd2035c0e2829305e50b9e390873700aa230417383278e76200407d850b04ce2b6a173c7210e6e015438d81630a5a0b9c40542dd85920cc403a84c084bf049439f873108ba0dac3904125824a053639b87210e7e16bc0a6422b830a097a0e5c29d05e9049650680558e5e085402a812508e2107c16e4125824a0cba02ac22b0e62015400a873b00c7237c39b405580c61cbc398805b0e360154115872f0e62016c38d82d503950a660cd875484571cbc09283770e61049639b806300aa04920b0c1610a6d049639f81250e51072e00a88330592107416e832105f211d411582990eb20f42031c7210e5e085419381cb06f2107c39b80630e7a11c416e43278e5e1cdc29681cb06f20c9a1c0c61d0e7d0c9e125873f10661aec2ac88f7064e17521bcc737161e018c39d41cb8e5e1cc402d81cb0e350dde02d871a83971cc40e583770e5e072c39b85af00c610741bc873d10660b7440c837d86420b7c32f4379883a0b241bc80a506ae101c1e983f10e7e10fc16e4379849628742ad841d05920d5c42084af09da15a42fe83f1087e112416e84c10e5604840ca86a1066d0dde398837188ba0dae39b85af13c90d9611d826d06410b7641982c90642130434d82f883cb0b740f24363961e1cda0e5c1cb065f1cbc10ac0230e35072e390872f0e6e018c39b873b0a5a02c412581c7037e23dc19f821503950c9e174832685cf10fc19742d3845e0b4c173414f853a053a1b0c2c911650d4e12289da84c7119c131434b8c862b0a1a4c1e901910d1e13b82f4868713640c185d30d010ce60e2802b05610c8e17287a686070b2417c40f784da155a057c0f7015d0b3e39d852b0e6d0ae6137834c8563099c17a425d84ee0d320f8c23b064507b608485e4807b1b440af803d06260f3425141e585620bd20efc369023b0b2425a41098212005439f81df02b21cdc1d7838f0a9a153c2ac843f10161484297811d0e41042600a81df02b207b421f810883bf07c40e981e503be1cda0f8c4350862005439f855903e21ca417c8265166a1cb20f8c0150e7e11943988433086a10c42ac843f05f20ba4381808f080e103c3f141e5802a1cfc2ac843f02b210c421a8ad70e5a1964316828705f1077e23281df0e6106d620a871a804b08ac18181b5004a071616782b5008d042639f81090e6d04761f482fb05ea12dc08e847c82fb058c00a8897079a131421880f511420fdc20f89bb108620140418369035a001a064c27705f100ae121823b071d0046008826710660bd416787e5056a011c15c8277050e0bec4378341068a07c41f4825d019218741ed838f03ca05f401540c98572045c1c78581038a17a4200840300c2032439b87310e421bbc38d42b98b1e0f2c2f4425d802220cc13382a905f507c6008883304ce0bd416787e505f61794573858105520e3a03bc0770285022e04f808a811b097404641b987de22aa09bc01f047e04da008c1170672187400a85c900161cdc168886f11e61cb413a81b90a3a16bc39080110aa21d840f886430cc6156421183010c7214541618029050207840ee80cb019e03341008a8b0db2121c3388987077211541d141f18aa20b44396830104d609d431c886f11e6002c00a8a55071e17941c8859d0a2a0b0c01482810ce207840ee80cf01a2183439a8a8b057106e608b873710de17240dc86ed002106e6168872d04ea21bc479801500270c0431c851505860a0449081dd019e03340688a8b09e215dc0fb821703e2004c09b4117802a073c0dc858906aa082c2128116867b0fa440a43398e620d2439b8015106a23ca0f8c69d0f1e12244c2417d82fa07c2198c3db08320b24203432f85921302195c355022d0ca60ce892c8237102408d8304864f167417a4325882a00844c4881e86470b7c190c2c905f5052e26085cd0296011a173c27105e9) (ReplayFast.packedGroup 6 0x18b400580130982121c166872d0602145457588110ce205b42a3811e81ff15cc09a40598026283439b806b0b5e0034019862d0666004c08d871b0042071c0e18209059a1cb402c845f089603fc2658aa903262abc2b0860d070e235c16340ff84ea002c07f40599342094c097805881ff003431687371002294c51481050ae603fa08dc73700d62c3c01940e3849a0a2a062c29f054209fc13e406b801a0004009806b15321cba035c06b018a1c8206cc6d1112e05f418d40c5801a074c06280130249031639d80e3054a03141f48013001a0b3439683010832088c06c818d090a13341c740c58e360f9c39b8521099609cc006862d00262834166872d018a0c04381822305862abc049819b01a20f62071c73b002a1cfa06cc46f078e044203fc89b02361012031ca0d0e5d00ce54c801381b20034000872f00c61cfc03f8471002606dc39b80330ad617240a5871b02c6107c04184c105a2121c396816f01c61ca415989bb000e06b440240e38576003203fc73700660ef42e482cf0b62004e03183810e7e00cc2e482cf0e6e15ac00984710d31004e01982a500c60e0439f85c9059e1cdc2b580e30e3601fc009872d0c8a13ac2648153051214d2009c7370066003415282730b920b3c00940e38e6e00cc1de800d150e18942b5841710120b8c106824f09e213ac538835b099e038c341406380c600ca09ac45f0ca5038e57b8093033e095c0fc4033801a00cc3dc8736806704d439f80e3001a0004397873b0e620044168872d02aa00cc0b3866d0e5105be460873682cf266c00641558e7e0034000872f05a21cb400682a500021cbc39d82750e6e004400a80e30a42004a09ac73f0e6e1cec00a883501c701fc06cc7370f72003203fc00d00021c5c397405584860aa417c403180fe04d41a3400d81c600c4006805501b2050622b82cd039104960bf815281c71cfc018886f001903660188a0d00190286174863d038900c606c80a100621cfc02a84570e6e15d42d7880a8063036439b8031001a004439d852d048215ac41980a100aa23bc071872d04ea049417482f50b3a0ef42eb40e385a20032050c00d0e6e00c406c80a101c61cfc38d8a7b0e5a08bc14382b110da1cea09ac6111051038e00686d501421cfc39b805515c621d206cc0e301b21cdc018800d00aa1cfc09a872d045e0a1c15882950e7504d622b8ad881c7036439b800d0e7e15d411540d9801a2c2c15280a10e6e036438d8055106a1cc430e8aab026600c400680110e7615ac41980e301f60be43b084870552198c1c78391075a103c58380b9059e005c04983bd09d612b4222897c81c71cdc39d856b0062003417481c500920b3c09a40d9814220cc07187310c3a0364018818902ee0fd4240413584ea20240c3822281b31cc430e883301b1038e39b883500a903665558771026a1d8206ac2b70e41032613d82fd018d00c639b80c90062036439f40318192035400680550e6e028441985230016132c38d801b124213ac54385770e76038c39483470b3a14140c98b0b0e3604cc01980310db61cc2071c6a50be6276410c810701c5032639b81410191053636387308283035402a87370142002c265871b054a0b642908aaf026609cc10f8b0681ab1cdc5438737001a015439d852101aa050439f857508ae202a0a0c73700aa003406a88350e6220cc30e8211155215641a5838f026b1cc4555815309c2055206ac8f30193035439f407f84e20acc13b803f057201fc02340a191e6003201bc83304d21e9c0e28036801b0034397403785460be2006c0230e3600dc39b8055001a02840708139105620d4398873b01920fa413384ff02a5032639d81b7054a1874419836915521564331876104da0bd41748703011e2932050c72f00461c6c39b800d01421f14398881907d2099c27f85ac81431f1401b873b00c7018c398404f8c4e04e42288141072a03bc3dd819d019a013c3a64037801a00dc0db82a4806f1cbc02a80a1006e2394050c72f00461cfc397800d00aa1cdc0db82a504e6002c0508731026a15842b98a2b0dd2289c064833b05d60944396804f0f4a1af209ac5010e3502860508a0b09ce1f72064c33502690286227841106ae1b7c4768abf0cb615cc10b406b8e6e14ac5868736801b0034390403785aa2c0c396400d8316003401b87310e5e20cc0bd88e5001a1cc430e883300aa06c4035834b0cc611ec39d838f04da07ac0a9406b8b221cea01bc0550e6e20d4472800d8e421cfc397800d042a1cdc02a87c50b5e20042b98561145627e44a489db046e04ec3c7400d801a009c397873100aa1cdc39f844f0e0a113c3da872d0d7a04e43ee833f06ba0d7c11b8249006d003639b80550e5e1cfc390872913f2003202ac05500d620cc00a873b10de02842f7834503962a1c39b40a1829a0284035883300aa05bc02a806b034220cc050814d01920ba439481670e05068602a806b03421cda064c0c9064609720d0c86f002a1e4c39d416f869a1e9c17282f8829b01ac419830300aa0714024827705d201ac16888f310de005439b872d0e421cec2d783b10249052e09f8720814301ac41980a1060501ae035873e81eb107407a814a81430d0402a406b8e6e0154164806b02de0be4121823b071e05342f78637081e1064050414d859201ac0b7814d0e5a18cc179829d04e2)))) (q (q (ReplayFast.packedGroup 6 0x9040df88ed038e18a40858127095900ce394800f0e4200141fe872d11e61cbc17588e6801f0014000873b00b200cc00783530e5d003e042800500061cc4394803308a2104402c80730316003c0db872d00061cc4228827307da01542fc82e9038a088c0248186810b001400187310066114420880730316041403bc1f504360622019c00500b2000439d872900661cb447987450e5d00ce1fe8004801f003c396872900061cc4208800503a6004439d803308a212ac24582610b4e16841e189b080e707e441181ea8067074c4798004801f074c168800580061cc416b873e8007000c00281cf00ed00160018073000a062c0e780ff03ea00cc29a400580e6000c00281f5001d01ce0018729000a106c03981d70e5901de07f81f5168d003e1ed841b0552003c3e280830db2101c05180de806700cc00181cf01fe07d43318ac508f60e3c16f80fb0d62155a039c3db03ea02ca001c0730006001407087c4800701cc0018077010e1cbc04280d90e7e009c39d853d0e59021607f81f504ce06cc0488125091e00ac10f8085000d021e07f81f5050608bc078861880e701cc0014013856626ec04e4003800600cc002815f0f89000e001803300ee035c009872f0e7e1ca439d856f0182056a009c1f5000a107c007822f02c60a1c07d82f903960b941c7804708de1352001c03300ee1cfc001872d01b601aa001c0330e7e01dc043872100061524009872e81b7001407f81f504ce06cc048839300560f6c29a81b901060a32043c22f01fe07d40be808681af08bc0fa82670366036c00780d681b707d407f84ff010d03663e28004801f03fc0074087810e14d203bc07703a5035e0fa81b30122035a03bc0db00e70744002406b90061cea019c173000b1c6c011872f006601dc43781cf01ce00144e24033806601dc147873f054a1c6c19781b700e60364035811102b2052a088c0d9051e0a940db81770295036613b81110e76200c06c872c822306cc0b78243056101ce0198077065e09dc38d828f054a000c4dd81830042001c0398b3a81e3060c36e403380ee0a3c019871b054a074c008806392461cea019c077051e1cfc15281d30e3600cc03180f11442000c0fa873b021206cc01081c3031a0e4c2ef8419022103c614782a5036e074c0bb813e80c718b450d828f054a105c01087f5051e0a9400181b701fe07d40d98155000a0d3c078836706fd00ce39f81d300ee1c6c0cd80330e760a3c15280030c5a002c0108063081e060c00382cd0fb21cb4243874f162a199a031c71b00ee0a3c152873f03a6066c019873b0016060c166872d00c62cca0cdc1830355021607f81f5010a05520bbc1b303ce123c12c40d7840e0e3a042c227033501de042873f0e360cbc008886f0296021439f832f01ae029c03b88f281af05f436e40858ca2021406d80d6823f047c39d4085865e036c0fa80ff010a05dc0d38b3304b21b7414a81f90c321cec048802a834f05f400941778e3601640c18721104a2cca0b7c1f50122099c0ac821880271c8400982390e75036e0e9873f01b605bc39d8a2102e7060c0a9416f81b6141c0b1803302d206cc0fa80ff04b205dc0b98535041610d412d41698106062206dc0db0e7d045e0d9811109820f340d340db822e03fc38d8a210e7605a452f80db02de042405b40db836608940d9808d03ea03fc0aa817d0f320cf40c486dd084a0f340cd804708ca125406d871102bd089639081e70006008457f85e4834305f459941698e5206cc0fa80ff087615640aa8169045a1b520b4c1f501fe28ac277872d0342021429a41178e7e045c316873b0e521c6c02c8721044a297c443845f0896285421d86e9057e1bdc2e58168844b060c59941178e7e1b3c0194001822e000210fc343000108661958000842f08940004091812200020edc1db0001079e0f380008007000c0004215862a0002073c0e7000106a60d4800080d301a4000415982b20002109c681000108362cb80008417150c00040a7814e00020e7c1cf000108261d0800082a305440004207865a00020fcc3e3000107d61b9800083d7134c00041d9841600020d9c355000106b6522800081e303c400041a184260002072c0e50001067e5018000833b07d4000419b94b600020c1c1830001064e30980008317295c000418994ba00020c0c59b00010036006857a82ff1614000417d830200020bdc595000105be27a800082cf13cc000415589ee000209ac4d9000104961c68000823f14e4000411b8b120002082c61b000103fe30f800081b30a540c2406b84860d22031c9270f6a1d3c514845f0aba01aa02cc8ad000100ce0008355071a142c0f385e4802700041b983550122099c19c8393008a240a006c4e500030034000803303a50006009800d14be0002009c0d900b21cc2000c013001a000403140d980260034000872f059a004c00680010e5e2834009872d01b20034000872f10de0dc439f40d980260034000872f054a21bc39f8a0d0e6e117456b85610ae609d4006863900260c045758515041e046a02cc00d00b2074a035c953123a1e3a02cc013141a01640b1841f00d6004c54c83630e76142c07c80ff0566036207fc73700d6004c02c8a99083e058c3948273001a18b400585af01fe041421f880b0ac20b3439683010a2a2bac408811b82da047a082c273001a) (q (ReplayFast.packedGroup 6 0x1a3a02dc28301c90046001828f0e360a944128a0c800f000c0db802680070004008800300b6001c394405b82d21cc2026c0010e76047c08d818104d617b41d3851a80070044001871b0e4200ce41288f280070044019871b0e621ca4001886f000214941de85a30266105c31180b9017e025400e84130e8e1f5c11a839a800700040e783690e76047c08d818104d6076c10882d1000617b439683f9079e0c040218703060a27da019c8f30023129443a801100021c6c014c729002726b439040118e6212940d0400f8ff60002003c53b0e41000e0e7811b042206b41a58002800b29f40004003826a0e3a000c007004e00140e7800f0002005439d8531000600440e9816b010a099407d82f903d20e3a008c007004e003c0028001002a06dc0a5871b056600a2001c0150e7609040e7810511e60c7c0e9832f02ae198c2ac818b03d20bec35f84c28003003c003802700221cbc0f1800f000e009c008872f047a0014001873100021cec29880130e5a234c17682ef111a252c096855f1361004e1fe80048023001c013800f000a000c39880110e760904168872d04ea004c2288411085e1b8447683ed07e607042fe835902ea07fc0fe82c50abe00bc066860d1362063c0b8401391e60012007c005039e0414106800f10de074c1be8662801f00140018731001e1cbc009813908a2000420888550e75004e4728004801f21bc002c007004e0a3c39f805b000a003c0e9872f00ca1cec2b78531100620ec4698ab501c603f42c6400f8e7e016c0028033000e004c188872d00d6001c44b8163036609bc1e685ed0212003a009c0050e7e016c00980338666001c01380030e620a3c38d84150042207c19280bb05ee2464047873b036600cc316806700ba01840de82e906220134396857904ea017a033c45d0a2623b406186ad01350186003802700ba06f40c68b4e809b07fc100820f009a24b202ec2310da5016e39f8007004e000c398828f000a01740e9872f00ca1cec298824b067e23dc07e805b08ba22a43da80e880b7001c01380650e76092c19f853100061cc402d86bd0e5a24e428c405d8e7e000c0798730806b1abc0a240138026001a014c675014a13f412c400f856601e4052841d013a01145314007801e00d40148085015e001c0078029006a10740434007801e00d401480650e360cbc4378007029500d601480350e5e1cfc00780650e761ca4060800f006a1cbc014873f00ca1cec394804b816a1cb435e856f02b500d6014800f00061cfc02e8163006a012c164841d098218dc450404b8e7e00d4001873108ba00a4007824303d20be414381c8806b00a40078061006a0c74057403580c2017439482730052003c001873100ca1cec03387210a6228342b78241156a25840e38201032a006400f81f1071e0e4402580350d2e1a1c1eb809700e2040c3814067801e058c01481f9059201ca030c00f00ba058c01480650e76090c0f4831905f6130c2ce83b300c21c842988a0d0ade09042eb4061801e058c01481e90632130c12182f9038a018403381f9056e1f2c2d6407783d20c64260405d80061cc438d86c50e360174014800f00ca1cec0ae81850e5a0b24506856f12322b5c390843f03f201ce26180770c0a00ac1d4807280ef00a4007832106060b7c0e283c9071d01ce00181f5033e0e940aa405d8e5209cc014800f00061cc412181e905f20ba414381c50e5a0124319870307c2088c16082c3041e05b40658863087a10fc10140298e52003c00181f503a601cc082801510de23cc39d808504e600a40c5838f05a2067c29f872d0a3a07e418086390e42090416d81910586071c0e080190c1900a600781d300e6098c38d800f00e6074c00a873b11e621bc394827312320b4439683010c722bac0148187025e00741e0824700b901ce39f862d00061cc4394827300e601dc39683010ef21ed4223809080ef074c153807680a3023c0284077811a074c007873b0366056403b80a3071e0f1c03487e5083a1952051c1b303ea1094266864d02f102762f7841d022d01de0e980030e6201dc0c283d5036a2ae2046c72904e618b400187310846023439683010ef21ed4048c45909b502360e982a708460e2431680030e62074c00781f50e7606cc03b81850f42156420e8491011a067c0b081bb008d01de0e987290e4218b400187310e360b340c2845d0f4215942bc81b50dd2080c55c895312a21802039c73f00e601dc396880300b101de31681d3134a0b32039c1d300e607e4007873b04d601a41c781590a2101ce00781d30e761ca4039872d060201dc084843308620cf438184bb011e101a03bc1d300e61cb4007873b00b207e40a881b700ee00f4040c081031101de394830100061cc4007871b036a1a4c38183b3011e12441f0840d0a2a0a041b381dd0a820d6400b837a80e7003c39d81a900e604242198431067a0f3425d8047080e02a40c440738e7606a4007805902a201dc3498609079a193c0238185092a01ca043c1cf08ce07a4260814f05f502160e7810502f6185a003c1cf020a000c0fa81f903b205f40cf817f071e119c0f4800707ca2a540534073887a03740af403d856e09ac034803c80cb06cc019c0330c0a07d41338209005500ce1338320801f001439480030e620004208873b077a003c390853100661144032872f10de) (ReplayFast.packedGroup 6 0x46001873b0e5209cc38d8005001605740c2872d000e1cc40da82c912ba007c181802b078e0c7426140078002001400181de800b001400d80010006001439480070a4a004427c8001000600140b18729000e0044510873f0b461724005872101aa0b4439686390602107400b851f0251005e1348165008a010c18b40118002168c0168729001621bc39f862d002e1a9418480110ccd001e0008003000a00b439482730162002c199873b002a1cfc3168033000e1c8429481990ff61fe411f82310032031435283090d16051c34786a902620264036806f01d6180c22584d10dd500ce39480590e4209e44cd8000805b00b40408720805b00043728728800b000c38d8005004e00b439f801500c500b638d8003005a288401987310d8a2832019c0010b4618b400583690cce121c25a402d80021c6c002802708c6004c0148731036a000401081a501760c9422e88ed051e002c35583ed0b56065c42d402980021c6c013802106d200a409082f08053004c39d86510002000c1b4841907b61dec0e680f9092202ac1c7821300b6057a009c0010e36009c010846300060ccc0098731036a283405f832500ba071a009c0010d6e03fc0ae873b06d210641ed80b70ef6131c07c80ad09220f3402387e5071e05642db81670bc90016000871b00060da439480050e7e005443788f30e760b443968001060218e429285a304e6002c381808f012a024c2a582c3050219c40688487091a1b2c20586f9076e103c0868686800b000438d802900021ca4139871b0016000c1b4800502420574019873b002600b439881b50cde2ae405f8a6f017206942fe837506de031c1488508805b106403a840a8027124425c8159042900163948013000a288413c4013800218b4328872904e61c6c009802d0e6206d433787a105ee048c0d2835906a201640638565060e1e3a016c73b023e01640af8003083200b418983cd042a0424263402d8002000c20c826b00d20da4016810908ca07b410a838f096e19342aa8a91081601ec165402d87b61064263819d0982050c1e681a3093200e40f7838e802706dc316872904e61c6c0058003066628340d08731036a0bdc0c2872d06021f6c009895d05860a0404980d3006a1a1435c802d00ae030c1004033800218b4492810b002100c6164841d080a183c181402580020da408e841d0115007e000833305d20714050829b00920ca4537401d85920c0c307850c8037000405289bb007500465148a15162e1b2a003c015023e00f2001c001003a06dc00d800310de073c0088007035e09dc1598347014a20a415682850451007600880d50e42006c00188f310de001c168872d039e0ef400e803708a2104400f82e90822114413a88ed0dc2247c1f9835906a205d4160401f869a0be4090882e803b1cc4000872106d2106c00f401b800e1cfc00d82950039007e04f8188803b1cfc0a0801b85561cfa00bc0590e410046003871b05b2004443788f302662464168872d0027000415282730e3602e405f8093003a005c06480c70d0e0a4415e40118e36001c39f8011004e24641de871b05b2282450640118002001c39f82d90e360ef43948a090026001c39f8059030a0222003c003000e1cec0088027004a00cc38d40118002001c39d82d10e5a060421f88f310de0da4394801b0e36004439080010e3609d400587f90032007c1dd803f13b22044067806f012e023c10e89b1149a1cc200dc0070e760604001811b00661c8408f826b009a08542f28341074e09b402a838e800f000400183330e7e1cec00d80250e52001c13987210a520664018845700821fe43fd8019003e08c44ec876f020e0c2c3458633057a1a1c32c80cf03f603b2020c00100061cec00d8025000e1c8429487290332002c19982cd0e5a2044029403f8d061a9c0008199013100c600080250e5206641398a0d030a1fe43fd872d0032007c31982bd13b21dbc17e86870c4201b432c81f70589006e38d8031004e2094000871b0062009c0108463051e0b6439f8003066628340c2872d04ea18cc00d81c7046200fc34780410dae0c3416081e103ee196422984430dd500fe095811512da02f2018c0010e761c6c16c80030e7e0da439482730062115c09980b9017e023c01080170e42028408f826b00aa05642f2821504da0ecc1c784ad074a121c0c9840c80630004394871b0026000439f8a0d0e5209cc38d82d903421cc4210814d0062113c476899d04060bdc0a4856507a617f414c85a88063000416c871b06d21cc4210899d15c20f4c1ba8220804b000413b82b300f200c2003c001056e047c13580070ac609c401f400780020adc08f826b069a158c13680248007000c0038061082221bc000852500bd0196082819f075606b2030c0010006104400386230e76060443788f30db60b4439682750c7201840328079004e14a449883bb11da0fcc1f6835106b217f40ba8687058e04dc16080cd07be1a2a032c00105a21cb4394801108710186000841107ce0da421083ed07a601fa02fc0010c46168c20983bd141e176c11a85710abe091c31a878f0e6a03f44fe4011856e0132003c5f100071cc4000800306d2293c0038003051e1c6c01982a4800f1cc4000800306d2293c0088001000e000c147873f0e360a943168417004214a400080bf027a04ac0e18297032e))) (q (ReplayFast.packedGroup 5 0x1674018400d91ca0012004c003000e00140e78001004e06dc1328283001204e402380cb059600b402282ae80130ff4002c00700060004013828f0e7e017439680050d7a002401988d3107627e435940058006001c000802700ba0a3c4a489db13f208dc09d830e8003000c0028001039e1ca401180510592043c1814001800e0004006824513b60014596800700021ca43a2800d800e00043948059005500060038729000200340078720801b000c0038001000a073c39d811b030210fc00a8729023e003409c8055008e0b4c02d817d0036032c01481f30c2a00fc16582e90e060cdc08080170d5208ca006c73b0302016c0894001800e001439d80150e52239416a872d05d6010c0004005800e1ca439f80050182012a002c00d0e5200140088720801f08f4024800e8023000c0118010800b00343948059000e000c011873f0026008401d80390c6200dc2a981210009004e00180570e760144164836500ee18dc1c7400d8e52004c006402b809a1c82009c0070e7e013c060805d03a9003639f872900261c84006873e8013001c11e8008801b001c0158a2b0cae196c317807d005600341cc803880271ca4003802b1456195c32d80590c5e17da002c0050025004600880128037006c032401d825a007202ecae90039013e34a801c8003007402780008007000c0e9405b8036085a02bc1570025015600182e080a70eec0004051883a004a026c6fd000101262318000808f0e5400e4017802e1a4400e404589ba0002021c6a5000101062a58000807f0fb400e403d9362007201dc779003900e63d9801c806f0d4400e403588a20072019c197000100c62818000805b0294009402b889e0072014c411003900961f9801c80470da4000402188ba007200fc013083a0d8200ec7310037000c000801b03a6077a00dc00300261f14041872f02a6006c0f1818280370624390401980020da44de40178046001a009c003065d001e001872e800b047400b4003800e000c00280250025005e164841d098218dc44d88a080230044000401380020da41648031056a03d2008c6a505d200c2003c001000600141b4871b000e009c13b8021023a1cc420a801c800f000438d8003000a1ca41398013000e1cc4008873f039e21bc181842d01410046000871b000e1cc420a80130e5209cc0088003000a0da4337845d15720d6447683d501421c041b7801c8027000439482730022172438d8003000a002c1b48333030a1cb40038731082a0b244ae801f06060bcc307823b073a1034102805080231c6c001873b002a1cfc00880130052005a008c0030e76005439f871b0022001c00bc6c50e61) (q (ReplayFast.packedGroup 2 0x4e401a80ef023200bc3b34005800e00243968001004e002c002894b008200742ff893900790016001800b001200140e780010e76060408d8113026a079437a80f68017001c00180050002009c005820d001a04e401a802d03621cec0118049003200fc01283d30bfa103424382a3095a19fc1d9836d0bd2) (ReplayFast.packedGroup 0 0x3000a0004011801e800b001c000802700121cb40058053000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486424 : (runProg 6 (evenMask 217) (s2486424,get4 s2486424 0) p2486424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h36 h58 h60 h64 h74 h82 h94 h100 h107 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u136 := (R Z3393 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486424 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1102 u18 18) u30 30) u150 150),(R u107 Z2201 107),(R u57 Z2928 57)⟩,⟨(R u74 Z467 74),(R u57 Z1253 57),Z2375,Z3318⟩,⟨(R u7 Z716 7),Z1566,Z2614,Z3767⟩,⟨(R u82 Z894 82),(R (R u36 Z1843 36) u164 164),Z2781,(R u82 Z894 82)⟩⟩,⟨⟨(R u36 Z161 36),(R u71 Z1165 71),(R (R Z2275 u100 100) u124 124),(R (R Z2998 u90 90) u124 124)⟩,⟨Z525,(R (R Z1366 u28 28) u155 155),(R Z2432 u103 103),Z3386⟩,⟨Z758,Z1589,(R u36 Z2650 36),(R (R Z3996 u60 60) u124 124)⟩,⟨(R Z943 u3 3),(R u37 Z1915 37),Z2808,(R Z943 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1195,Z2330,(R u121 Z3136 121)⟩,⟨(R u74 Z573 74),(R (R Z1469 u30 30) u157 157),(R Z2484 u128 128),Z3475⟩,⟨Z778,(R u94 Z1633 94),(R u37 Z2703 37),(R (R Z4166 u60 60) u124 124)⟩,⟨(R (R Z993 u18 18) u148 148),(R u36 Z2030 36),Z2847,(R (R Z993 u18 18) u148 148)⟩⟩,⟨⟨(R u71 Z367 71),Z1221,Z2351,(R u94 Z3204 94)⟩,⟨Z652,(R u94 (R Z1547 u90 90) 94),(R u121 Z2532 121),Z3661⟩,⟨Z802,Z1755,Z2758,Z802⟩,⟨Z1032,(R u121 (R u107 Z2102 107) 121),Z2891,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1135 7),(R (R u107 Z2220 107) u123 123),(R u121 Z2933 121)⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u121 Z1279 121),Z2385,Z3324⟩,⟨(R u7 Z723 7),Z1572,(R Z2618 u179 179),Z3822⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u101 Z1891 101),Z2790,(R (R u82 (R Z915 u66 66) 82) u90 90)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u71 Z1174 71),(R u37 Z2285 37),(R (R Z3024 u43 43) u60 60)⟩,⟨(R u107 Z532 107),(R Z1390 u123 123),Z2450,Z3425⟩,⟨Z764,Z1597,(R u36 Z2657 36),(R (R Z4047 u60 60) u124 124)⟩,⟨Z950,(R u101 Z1934 101),Z2817,Z950⟩⟩,⟨⟨Z334,Z1199,Z2336,(R u121 Z3143 121)⟩,⟨Z597,(R u94 Z1476 94),Z2488,Z3506⟩,⟨Z787,(R u94 Z1644 94),(R u37 Z2719 37),Z787⟩,⟨(R u82 Z997 82),Z2052,Z2859,(R u82 Z997 82)⟩⟩,⟨⟨Z386,Z1225,Z2359,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1553,(R (R Z2562 u58 58) u178 178),Z3668⟩,⟨Z810,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z2765,Z810⟩,⟨Z1053,Z2122,(R Z2909 u128 128),Z1053⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1143 7),(R u36 Z2234 36),(R u121 Z2941 121)⟩,⟨Z494,Z1358,(R u107 Z2409 107),Z3359⟩,⟨(R u71 Z740 71),Z1580,Z2636,Z3853⟩,⟨Z919,Z1905,Z2794,Z919⟩⟩,⟨⟨Z264,Z1183,(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨Z546,Z1425,(R (R Z2459 u64 64) u176 176),Z3443⟩,⟨Z770,Z1605,(R u36 Z2666 36),(R (R Z4137 u60 60) u124 124)⟩,⟨(R Z964 u67 67),Z1957,(R Z2832 u39 39),(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z339 7),Z1205,Z2342,Z3158⟩,⟨Z609,(R u94 Z1530 94),(R u57 Z2499 57),Z3545⟩,⟨Z794,(R u36 Z1723 36),(R u101 Z2738 101),Z794⟩,⟨Z1005,(R (R Z2060 u100 100) u103 103),Z2875,Z1005⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z1235,Z2367,(R Z3237 u191 191)⟩,⟨(R u94 (R u74 Z684 74) 94),Z1557,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3745⟩,⟨(R (R Z833 u18 18) u145 145),(R u36 Z1825 36),Z2769,(R (R Z833 u18 18) u145 145)⟩,⟨(R Z1070 u69 69),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z2920 57),(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R u7 Z1149 7),(R u107 Z2250 107),(R (R u121 Z2945 121) u123 123)⟩,⟨(R (R Z515 u3 3) u43 43),(R (R Z1362 u28 28) u155 155),(R u107 Z2415 107),Z3380⟩,⟨(R u71 Z748 71),Z1584,(R Z2644 u123 123),Z3868⟩,⟨Z926,(R u37 Z1911 37),Z2799,Z926⟩⟩,⟨⟨Z289,Z1189,(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R (R Z1446 u90 90) u124 124),Z2470,Z3449⟩,⟨Z774,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2686,(R (R Z4159 u60 60) u124 124)⟩,⟨Z977,Z2025,Z2837,Z977⟩⟩,⟨⟨(R u7 Z343 7),Z1213,Z2346,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z635,(R u94 Z1540 94),(R u121 Z2519 121),Z3613⟩,⟨Z798,(R u36 Z1727 36),Z2753,Z798⟩,⟨Z1021,(R (R Z2086 u33 33) u43 43),(R (R Z2883 u64 64) u184 184),Z1021⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u57 (R u26 Z1245 26) 57),Z2371,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u7 Z707 7),Z1562,Z2594,Z3753⟩,⟨(R u65 Z849 65),(R (R u36 Z1839 36) u164 164),Z2773,(R u65 Z849 65)⟩,⟨Z1086,Z2154,(R u57 Z2924 57),Z1086⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u94 (R u82 Z1107 82) 94),(R u107 Z2214 107),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u74 Z470 74),(R u121 Z1274 121),Z2377,Z3319⟩,⟨(R u7 Z719 7),Z1568,(R Z2615 u179 179),Z3769⟩,⟨(R u82 Z897 82),(R (R u36 Z1844 36) u164 164),Z2783,(R u82 Z897 82)⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1167 71),Z2276,(R u57 Z3010 57)⟩,⟨(R u107 Z526 107),Z1378,Z2435,Z3388⟩,⟨Z759,Z1592,Z2651,Z4001⟩,⟨Z945,(R Z1931 u166 166),Z2811,Z945⟩⟩,⟨⟨(R u71 Z320 71),Z1196,Z2332,(R u121 Z3137 121)⟩,⟨(R u74 Z574 74),(R (R Z1470 u30 30) u157 157),(R Z2485 u128 128),Z3500⟩,⟨Z780,(R u94 Z1634 94),(R u37 Z2706 37),Z780⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2031,Z2850,(R (R (R Z994 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z368 71),Z1222,Z2353,(R Z3205 u128 128)⟩,⟨Z654,(R u94 (R Z1548 u90 90) 94),(R Z2537 u97 97),Z3663⟩,⟨Z803,(R (R (R Z1760 u66 66) u97 97) u100 100),Z2760,Z803⟩,⟨Z1038,(R u121 (R u107 Z2106 107) 121),(R Z2906 u128 128),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1137 7),(R (R u107 Z2221 107) u123 123),(R u121 Z2934 121)⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u121 Z1280 121),Z2392,Z3325⟩,⟨(R u7 Z725 7),Z1577,Z2626,Z3823⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z1892 101),Z2791,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩⟩,⟨⟨Z247,(R u71 Z1175 71),(R u37 Z2291 37),Z3105⟩,⟨(R u107 Z535 107),(R Z1391 u123 123),(R (R Z2456 u64 64) u176 176),Z3427⟩,⟨Z765,Z1598,(R u36 Z2659 36),Z4048⟩,⟨Z952,(R u101 Z1936 101),Z2824,Z952⟩⟩,⟨⟨(R u7 Z335 7),Z1200,Z2339,(R u121 Z3144 121)⟩,⟨Z599,Z1499,(R u57 Z2490 57),Z3519⟩,⟨Z788,(R u94 Z1646 94),(R Z2722 u181 181),Z788⟩,⟨(R u82 Z998 82),Z2053,Z2863,(R u82 Z998 82)⟩⟩,⟨⟨Z387,Z1226,Z2361,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1554,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3670⟩,⟨Z811,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2766,Z811⟩,⟨Z1056,(R (R Z2138 u58 58) u170 170),(R Z2910 u128 128),Z1056⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R u7 Z1145 7),Z2236,(R u121 Z2942 121)⟩,⟨Z496,Z1359,Z2411,Z3372⟩,⟨(R u71 Z742 71),Z1581,Z2639,Z3854⟩,⟨Z921,(R u37 Z1906 37),Z2795,Z921⟩⟩,⟨⟨Z267,Z1184,(R u101 Z2307 101),(R u57 Z3112 57)⟩,⟨Z551,Z1426,(R (R Z2460 u64 64) u176 176),Z3445⟩,⟨Z771,Z1606,Z2674,(R (R Z4150 u60 60) u124 124)⟩,⟨(R Z966 u67 67),Z2011,Z2833,(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z340 7),Z1206,Z2343,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z621 u5 5),(R u94 Z1534 94),(R u57 Z2503 57),Z3550⟩,⟨Z795,(R u36 Z1724 36),(R u101 Z2740 101),Z795⟩,⟨Z1006,Z2064,(R (R Z2880 u64 64) u184 184),Z1006⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u57 (R u26 Z1239 26) 57),Z2368,Z3252⟩,⟨(R u94 (R u74 Z690 74) 94),Z1558,(R u82 Z2583 82),Z3746⟩,⟨(R u82 (R u65 Z840 65) 82),(R u36 Z1833 36),Z2770,(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1072 u69 69),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u57 Z2921 57),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨Z158,(R Z1151 u151 151),(R u107 Z2253 107),(R u121 Z2977 121)⟩,⟨(R (R Z519 u3 3) u43 43),(R (R Z1363 u28 28) u155 155),Z2418,Z3382⟩,⟨(R u71 Z749 71),Z1585,(R Z2646 u123 123),(R (R Z3957 u60 60) u124 124)⟩,⟨Z932,(R u37 Z1912 37),Z2802,Z932⟩⟩,⟨⟨Z293,Z1191,(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1447,Z2472,Z3469⟩,⟨Z775,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2694 u100 100) u124 124),(R (R Z4162 u60 60) u124 124)⟩,⟨Z980,Z2026,Z2839,Z980⟩⟩,⟨⟨(R u7 Z344 7),Z1215,Z2347,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z638,(R u94 Z1541 94),(R u121 Z2523 121),Z3644⟩,⟨Z799,(R u36 Z1728 36),Z2754,Z799⟩,⟨Z1023,(R u121 (R u107 Z2093 107) 121),(R (R Z2884 u64 64) u184 184),Z1023⟩⟩,⟨⟨(R u65 Z424 65),(R u57 Z1248 57),Z2372,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u7 Z710 7),Z1563,Z2601,Z3754⟩,⟨(R u65 Z851 65),(R (R u36 Z1840 36) u164 164),Z2776,(R u65 Z851 65)⟩,⟨Z1092,(R u74 Z2158 74),(R u57 Z2925 57),Z1092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1129,(R (R u107 Z2217 107) u123 123),(R u121 Z2931 121)⟩,⟨(R u74 Z473 74),(R u121 Z1276 121),Z2380,Z3321⟩,⟨(R u7 Z720 7),Z1569,(R Z2616 u179 179),Z3816⟩,⟨(R u82 Z903 82),(R u37 Z1885 37),Z2784,(R u82 Z903 82)⟩⟩,⟨⟨Z184,(R u71 Z1169 71),(R u37 Z2278 37),(R u57 Z3012 57)⟩,⟨(R u107 Z529 107),Z1384,Z2439,Z3390⟩,⟨Z761,Z1594,(R u36 Z2653 36),(R (R Z4014 u60 60) u124 124)⟩,⟨Z947,(R u101 Z1932 101),Z2813,Z947⟩⟩,⟨⟨(R u71 Z321 71),Z1197,Z2333,(R u121 Z3138 121)⟩,⟨(R u74 Z575 74),(R (R Z1472 u30 30) u157 157),(R Z2486 u128 128),Z3501⟩,⟨Z782,(R u94 Z1635 94),(R u37 Z2710 37),Z782⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2035 u39 39),(R Z2855 u103 103),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z369 71),Z1223,Z2356,Z3211⟩,⟨Z656,(R u94 (R Z1551 u90 90) 94),Z2541,Z3665⟩,⟨Z804,(R (R (R Z1761 u66 66) u97 97) u100 100),Z2762,Z804⟩,⟨(R Z1046 u5 5),(R u121 Z2109 121),(R Z2907 u128 128),(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1139 7),(R (R u107 Z2222 107) u123 123),(R u121 Z2939 121)⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R Z1282 u90 90),(R (R Z2404 u39 39) u43 43),Z3327⟩,⟨(R u71 Z736 71),Z1578,Z2627,Z3824⟩,⟨Z917,(R u101 Z1901 101),Z2792,Z917⟩⟩,⟨⟨Z259,Z1177,(R u37 Z2296 37),(R u57 Z3106 57)⟩,⟨(R u107 Z538 107),(R Z1392 u123 123),(R Z2457 u176 176),Z3430⟩,⟨Z768,Z1600,Z2660,(R (R Z4062 u60 60) u124 124)⟩,⟨Z958,(R u101 Z1937 101),(R Z2829 u39 39),Z958⟩⟩,⟨⟨(R u7 Z336 7),Z1201,Z2340,(R u121 Z3149 121)⟩,⟨Z602,(R u94 Z1528 94),(R u57 Z2493 57),Z3524⟩,⟨Z790,(R Z1657 u128 128),(R u101 Z2729 101),Z790⟩,⟨(R u82 Z999 82),Z2057,Z2866,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z398 1),Z1227,Z2365,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),Z1555,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3689⟩,⟨(R u1 Z823 1),(R u36 Z1819 36),Z2767,(R u1 Z823 1)⟩,⟨Z1058,(R (R (R Z2140 u10 10) u58 58) u170 170),(R Z2911 u128 128),Z1058⟩⟩⟩,⟨⟨⟨Z155,(R u7 Z1146 7),(R u36 Z2238 36),(R u121 Z2943 121)⟩,⟨Z499,Z1360,Z2412,Z3373⟩,⟨(R u71 Z745 71),Z1582,(R Z2641 u123 123),Z3855⟩,⟨Z922,(R u37 Z1908 37),Z2796,Z922⟩⟩,⟨⟨(R Z269 u5 5),Z1186,(R u101 Z2310 101),(R u57 Z3116 57)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1428,(R (R Z2461 u64 64) u176 176),Z3446⟩,⟨Z772,Z1614,Z2677,Z4152⟩,⟨(R Z969 u67 67),(R u36 Z2022 36),Z2834,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z341 7),Z1210,Z2344,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z625 u5 5),(R u94 Z1535 94),(R Z2511 u33 33),Z3610⟩,⟨Z796,(R u36 Z1725 36),(R u101 Z2742 101),Z796⟩,⟨(R u82 Z1011 82),(R u57 Z2070 57),(R (R Z2881 u64 64) u184 184),(R u82 Z1011 82)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u57 (R u26 Z1242 26) 57),Z2369,Z3253⟩,⟨(R u94 (R u74 Z697 74) 94),Z1559,(R u82 Z2586 82),Z3749⟩,⟨(R u82 (R u65 Z843 65) 82),(R u36 Z1834 36),Z2771,(R u82 (R u65 Z843 65) 82)⟩,⟨Z1076,(R u74 Z2147 74),(R u57 Z2922 57),Z1076⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R u71 Z1161 71),(R u107 Z2256 107),(R u121 Z2978 121)⟩,⟨Z522,(R (R Z1364 u28 28) u155 155),(R u107 Z2420 107),Z3384⟩,⟨(R u71 Z751 71),Z1586,Z2647,Z3958⟩,⟨Z935,(R u37 Z1913 37),Z2806,Z935⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1193,Z2325,(R u57 Z3124 57)⟩,⟨(R (R Z571 u28 28) u140 140),Z1461,(R Z2482 u128 128),Z3470⟩,⟨Z776,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2697 u100 100) u124 124),Z4163⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u36 Z2028 36),Z2841,(R (R (R Z991 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R Z360 u136 136),Z1217,Z2348,(R u94 Z3193 94)⟩,⟨Z641,(R u94 Z1542 94),(R u121 Z2525 121),Z3645⟩,⟨Z800,Z1729,Z2755,Z800⟩,⟨Z1025,(R u121 Z2096 121),(R (R Z2885 u64 64) u184 184),Z1025⟩⟩,⟨⟨(R u65 Z427 65),(R u57 Z1250 57),Z2373,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u7 Z713 7),Z1564,Z2607,Z3756⟩,⟨(R u65 Z854 65),(R (R u36 Z1841 36) u164 164),Z2777,(R u65 Z854 65)⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R u74 Z2159 74),(R u57 Z2926 57),(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R u7 Z1132 7),(R (R u107 Z2219 107) u123 123),(R u121 Z2932 121)⟩,⟨(R u74 Z479 74),(R u121 Z1277 121),Z2382,Z3322⟩,⟨(R u7 Z722 7),Z1571,(R Z2617 u179 179),Z3820⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2788,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u71 Z1172 71),(R u37 Z2281 37),(R u57 Z3014 57)⟩,⟨Z531,(R Z1389 u123 123),Z2442,Z3424⟩,⟨Z762,Z1595,Z2654,Z4034⟩,⟨Z948,(R u101 Z1933 101),Z2815,Z948⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1198,Z2335,(R u121 Z3142 121)⟩,⟨(R u74 Z588 74),(R u94 Z1475 94),(R Z2487 u128 128),Z3503⟩,⟨Z783,(R u94 Z1643 94),(R u37 Z2716 37),Z783⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2051,(R Z2858 u103 103),(R (R (R Z996 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z370 71),Z1224,Z2358,(R (R Z3232 u64 64) u191 191)⟩,⟨Z667,(R u94 (R Z1552 u90 90) 94),Z2553,Z3666⟩,⟨Z807,Z1765,Z2764,Z807⟩,⟨(R Z1049 u5 5),Z2117,Z2908,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),(R u7 Z1141 7),Z2223,(R u121 Z2940 121)⟩,⟨Z493,Z1341,(R (R Z2408 u39 39) u43 43),Z3328⟩,⟨(R u71 Z739 71),Z1579,Z2630,Z3825⟩,⟨Z918,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2793,Z918⟩⟩,⟨⟨Z261,Z1182,(R Z2299 u173 173),(R u57 Z3110 57)⟩,⟨(R Z540 u67 67),(R Z1393 u123 123),(R (R Z2458 u64 64) u176 176),Z3441⟩,⟨Z769,Z1603,(R u36 Z2663 36),(R (R Z4076 u60 60) u124 124)⟩,⟨Z961,(R u101 Z1939 101),(R Z2830 u39 39),Z961⟩⟩,⟨⟨(R u7 Z337 7),Z1202,Z2341,(R u121 Z3150 121)⟩,⟨Z605,(R u94 Z1529 94),(R u57 Z2497 57),Z3525⟩,⟨Z791,Z1712,(R u101 Z2734 101),Z791⟩,⟨(R u82 Z1000 82),(R (R Z2059 u100 100) u103 103),Z2869,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z402 1),Z1228,Z2366,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1556,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3706⟩,⟨(R u1 Z827 1),(R u36 Z1822 36),Z2768,(R u1 Z827 1)⟩,⟨Z1064,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z2919 57),Z1064⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R u7 Z1148 7),(R u36 Z2241 36),(R u121 Z2944 121)⟩,⟨Z505,Z1361,(R u107 Z2414 107),Z3375⟩,⟨(R u71 Z746 71),Z1583,(R Z2642 u123 123),Z3866⟩,⟨Z924,(R u37 Z1910 37),Z2797,Z924⟩⟩,⟨⟨(R Z270 u5 5),Z1187,(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨(R (R Z568 u10 10) u140 140),Z1437,Z2463,Z3447⟩,⟨Z773,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2680,(R (R Z4155 u60 60) u124 124)⟩,⟨Z970,(R u36 Z2023 36),Z2836,Z970⟩⟩,⟨⟨(R u7 Z342 7),Z1212,Z2345,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z629,(R u94 Z1536 94),(R u121 Z2516 121),Z3611⟩,⟨Z797,(R u36 Z1726 36),Z2748,Z797⟩,⟨Z1016,(R u57 Z2074 57),(R Z2882 u184 184),Z1016⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R u57 (R u26 Z1244 26) 57),Z2370,(R (R Z3258 u123 123) u128 128)⟩,⟨Z705,Z1560,Z2588,Z3752⟩,⟨(R u82 (R u65 Z845 65) 82),(R u36 Z1838 36),Z2772,(R u82 (R u65 Z845 65) 82)⟩,⟨Z1080,(R u74 Z2150 74),(R u57 Z2923 57),Z1080⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R u71 Z1163 71),Z2262,(R u121 Z2980 121)⟩,⟨(R u107 Z523 107),(R (R Z1365 u28 28) u155 155),(R u107 Z2427 107),Z3385⟩,⟨Z754,Z1588,Z2648,(R (R Z3977 u60 60) u124 124)⟩,⟨(R Z940 u3 3),(R u37 Z1914 37),Z2807,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),Z1194,Z2329,(R u121 Z3132 121)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R Z1468 u30 30) u157 157),Z2483,Z3472⟩,⟨Z777,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2700,(R (R Z4165 u60 60) u124 124)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u36 Z2029 36),Z2843,(R (R (R Z992 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z366 71),Z1219,Z2349,(R u94 Z3194 94)⟩,⟨(R Z646 u69 69),(R u94 Z1546 94),(R u121 Z2529 121),Z3651⟩,⟨Z801,Z1732,Z2757,Z801⟩,⟨Z1028,(R u121 Z2100 121),Z2888,Z1028⟩⟩,⟨⟨(R u65 Z430 65),(R u57 Z1251 57),Z2374,(R Z3263 u123 123)⟩,⟨(R u7 Z714 7),Z1565,Z2613,Z3757⟩,⟨(R u82 Z891 82),(R (R u36 Z1842 36) u164 164),Z2780,(R u82 Z891 82)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2164,(R u57 Z2927 57),(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486424 ok2486424)
