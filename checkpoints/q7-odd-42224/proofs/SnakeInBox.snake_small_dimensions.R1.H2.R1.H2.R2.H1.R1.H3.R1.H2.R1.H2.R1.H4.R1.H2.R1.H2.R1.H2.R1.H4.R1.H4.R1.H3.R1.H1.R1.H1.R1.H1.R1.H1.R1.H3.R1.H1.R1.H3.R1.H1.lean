import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 53330676293649) (lf 1695939) (lf 53330676293649) (lf 53330676293649)) (lf 106115691405495) (lf 123160269373646)) (node (node (lf 42334217805837) (lf 3359079) (lf 42334217805837) (lf 42334217805837)) (lf 8412526040113757855906) (lf 99135754527523827993837576) (lf 1108016365720846534)) (node (node (lf 46732801187861) (lf 15435874311) (lf 46732801187861) (lf 46732801187861)) (lf 792728653582860428) (lf 132506252353741) (lf 132507191877809)) (node (node (lf 50029725442067) (lf 13087637548) (lf 50029725442067) (lf 50029725442067)) (lf 12282388627) (lf 1117015867454455960) (lf 210014908956734))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454609) (lf 13893173320) (lf 123708011454609) (lf 123708011454609)) (lf 12953567408) (lf 123709622460577)) (node (node (lf 1433745) (lf 3424627) (lf 1433745) (lf 1433745)) (lf 127005875314855) (lf 647245) (lf 7181459499)) (node (node (lf 117110136348821) (lf 13087473688) (lf 117110136348821) (lf 117110136348821)) (lf 12819226795) (lf 14698569875) (lf 2023651)) (node (node (lf 1286173) (lf 12080242740) (lf 1286173) (lf 1286173)) (lf 4228309015) (lf 9224371956933029675162) (lf 3383707))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 1966159) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 15772475619)) (node (node (lf 10805715081) (lf 3383707) (lf 10805715081) (lf 10805715081)) (lf 97318121824421) (lf 6241787981) (lf 132507057873125)) (node (node (lf 100615985504407) (lf 105563585773596) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849709) (lf 972894631594852500) (lf 16712122584)) (node (node (lf 990879889489084556) (lf 116560447045686) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362526773) (lf 68725718491165) (lf 3227927))) (node (node (node (lf 92919001325701) (lf 3359067) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517145063587) (lf 138553498501216) (lf 99517145063587) (lf 99517145063587)) (lf 7822338331541218279556) (lf 125909249589412)) (node (node (lf 10403111059) (lf 12214919222) (lf 10403111059) (lf 10403111059)) (lf 129205167038635) (lf 663631) (lf 8855504637150434525356)) (node (node (lf 119307817394327) (lf 11274838056) (lf 119307817394327) (lf 119307817394327)) (lf 8855301943827497320592) (lf 48933972287513) (lf 1135045110511911098)) (node (node (lf 10671579287) (lf 16644522042) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 139103053717661) (lf 3227943)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 15033983072) (lf 106113677910173) (lf 106113677910173)) (lf 106115691372703) (lf 53332690051153)) (node (node (lf 112711552966797) (lf 3506535) (lf 112711552966797) (lf 112711552966797)) (lf 8412526040113757855876) (lf 119311039013063) (lf 1108016365720617126)) (node (node (lf 117108257235091) (lf 2031623) (lf 117108257235091) (lf 117108257235091)) (lf 1062946280693858444) (lf 132506252353681) (lf 1085498367919390896)) (node (node (lf 102815008792731) (lf 123156845821996) (lf 102815008792731) (lf 102815008792731)) (lf 3557187621) (lf 6241869851) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 1335331) (lf 126457259802696) (lf 1335331) (lf 1335331)) (lf 12953452704) (lf 1013431976446263456)) (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 127005875364007) (lf 1695949) (lf 16846282987)) (node (node (lf 7822230218758660702340) (lf 116558433779736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040583343) (lf 12544200349672429731908) (lf 2056403)) (node (node (lf 10478164982626875818004) (lf 125356405981236) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105015642841255) (lf 53332555816989) (lf 3326217))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (node (lf 55528357404707) (lf 16912449615) (lf 55528357404707) (lf 55528357404707)) (lf 55531042086981) (lf 1876069)) (node (node (lf 14027071633) (lf 3506559) (lf 14027071633) (lf 14027071633)) (lf 96768366002340) (lf 7315628109) (lf 130307900350637)) (node (node (lf 1253401) (lf 116558702215196) (lf 1253401) (lf 1253401)) (lf 106114751766697) (lf 1540282755513466902) (lf 1024123)) (node (node (lf 2214846487) (lf 16107618358) (lf 2214846487) (lf 2214846487)) (lf 4362526745) (lf 123709890977949) (lf 3522841))) (node (node (node (lf 110511187435657) (lf 3408225) (lf 110511187435657) (lf 110511187435657)) (node (lf 125906229436579) (lf 138553766936676) (lf 125906229436579) (lf 125906229436579)) (lf 6912811079) (lf 61029942616163)) (node (node (lf 15944596496403) (lf 1597447) (lf 15944596496403) (lf 15944596496403)) (lf 1053937981860438178) (lf 1712335) (lf 7449927727)) (node (node (lf 119307280490633) (lf 13892911144) (lf 119307280490633) (lf 119307280490633)) (lf 3959857203) (lf 123709622493337) (lf 208915598884956)) (node (node (lf 14966579351) (lf 109964048269376) (lf 14966579351) (lf 14966579351)) (lf 1126002723126591642) (lf 9298167940976811344028) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 15436636262) (lf 88521223381137) (lf 88521223381137)) (lf 864796144030826654) (lf 12986944728738600517664)) (node (node (lf 918828892453707908) (lf 3309933) (lf 918828892453707908) (lf 918828892453707908)) (lf 56628540137507) (lf 119310502109321) (lf 57731273269289)) (node (node (lf 86321931657349) (lf 85772107743256) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 1728595) (lf 1007715)) (node (node (lf 120409073885339) (lf 16644407340) (lf 120409073885339) (lf 120409073885339)) (lf 99517816152213) (lf 14832853203) (lf 3285391))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 14227767375) (lf 11208532131) (lf 11208532131)) (lf 680003) (lf 7181475939)) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (lf 1384489) (lf 1794255) (lf 68726792478821)) (node (node (lf 1677910035) (lf 16107372568) (lf 1677910035) (lf 1677910035)) (lf 35737416622125) (lf 12544200349672429617172) (lf 1728691)) (node (node (lf 121506840682651) (lf 138550545711156) (lf 121506840682651) (lf 121506840682651)) (lf 135802505322647) (lf 53332555767885) (lf 3260687))) (node (node (node (lf 40133852209157) (lf 3490133) (lf 40133852209157) (lf 40133852209157)) (node (lf 55528894308389) (lf 126458065109076) (lf 55528894308389) (lf 55528894308389)) (lf 117111747322053) (lf 13134568226422340206628)) (node (node (lf 1543675923) (lf 10470088732) (lf 1543675923) (lf 1543675923)) (lf 1400875) (lf 15906513101) (lf 132507057823917)) (node (node (lf 2214797335) (lf 16107405340) (lf 2214797335) (lf 2214797335)) (lf 132504104607917) (lf 6510288981) (lf 1007707)) (node (node (lf 6375596059) (lf 13087752250) (lf 6375596059) (lf 6375596059)) (lf 3557105689) (lf 123709890928845) (lf 3522845))) (node (node (node (lf 7379382255801213173892) (lf 3514795) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517145063557) (lf 2031856) (lf 99517145063557) (lf 99517145063557)) (lf 1035941177349128326) (lf 13208337187768711561254)) (node (node (lf 46732801122323) (lf 13422878792) (lf 46732801122323) (lf 46732801122323)) (lf 59926672416811) (lf 1712209) (lf 132507192058031)) (node (node (lf 972865490711134356) (lf 126455112319016) (lf 972865490711134356) (lf 972865490711134356)) (lf 3959840803) (lf 136904298930377) (lf 139105000063196)) (node (node (lf 35736342749213) (lf 123158187999296) (lf 35736342749213) (lf 35736342749213)) (lf 4362592311) (lf 1826911) (lf 3522861)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 123708011454621) (lf 2031811) (lf 123708011454621) (lf 123708011454621)) (lf 4362592289) (lf 123710025179345)) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (lf 100616656707747) (lf 936859236700815496) (lf 7315742763)) (node (node (lf 117108257235077) (lf 100065759117336) (lf 117108257235077) (lf 117108257235077)) (lf 11879702695) (lf 745555) (lf 811059)) (node (node (lf 837756402579759250) (lf 105565196386356) (lf 837756402579759250) (lf 837756402579759250)) (lf 99517749035156) (lf 16846151899) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 15301640271) (lf 11476983971) (lf 11476983971)) (lf 1728707) (lf 106993846205060452603936802)) (node (node (lf 9731940489) (lf 3473789) (lf 9731940489) (lf 9731940489)) (lf 2751782921) (lf 1925339) (lf 68726792429613)) (node (node (lf 3691241495) (lf 94568469331996) (lf 3691241495) (lf 3691241495)) (lf 35737416572945) (lf 119311307415701) (lf 16577781943)) (node (node (lf 121506840682645) (lf 13087719478) (lf 121506840682645) (lf 121506840682645)) (lf 1107989974220161174) (lf 53332555702301) (lf 3490065))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 55528357404677) (lf 125359358771296) (lf 55528357404677) (lf 55528357404677)) (lf 117111478853765) (lf 13134568226422339960868)) (node (node (lf 82814444134824463330082835) (lf 11543830572) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 58827831877675) (lf 13758931085) (lf 139104127590605)) (node (node (lf 88520954929301) (lf 98967321215016) (lf 88520954929301) (lf 88520954929301)) (lf 132503030800529) (lf 6510288921) (lf 16980599003)) (node (node (lf 10805829787) (lf 123157785346106) (lf 10805829787) (lf 10805829787)) (lf 11585104751532957909034) (lf 123709890863261) (lf 3359011))) (node (node (node (lf 24740152582149) (lf 3424613) (lf 24740152582149) (lf 24740152582149)) (lf 125906229502117) (lf 44535120453641) (lf 131407143526567)) (node (node (lf 46730922074117) (lf 15033171975) (lf 46730922074117) (lf 46730922074117)) (lf 130303739125925) (lf 12396576851988690042896) (lf 1080995317645164718)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (lf 12148170915) (lf 1117015867454554312) (lf 8255299679)) (node (node (lf 35736342732817) (lf 16644571200) (lf 35736342732817) (lf 35736342732817)) (lf 4228341807) (lf 6510338079) (lf 3424565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87045020344130017658339344) (lf 14227767363) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405487) (lf 123160269275294)) (node (node (lf 86321394720901) (lf 3408231) (lf 86321394720901) (lf 86321394720901)) (lf 8412490009117514285188) (lf 99135754527527676485877768) (lf 1108016365720846502)) (node (node (lf 46732801122309) (lf 15436144742) (lf 46732801122309) (lf 46732801122309)) (lf 1062946280693907620) (lf 132506252353737) (lf 132507057660081)) (node (node (lf 50031738724379) (lf 109962706092076) (lf 50031738724379) (lf 50031738724379)) (lf 12550824099) (lf 1794139) (lf 210014103650366))) (node (node (node (lf 78582687194285503361908741) (lf 3178821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7084274890716363292816) (lf 116561655005256) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953567392) (lf 1013431976714764496)) (node (node (lf 1695889) (lf 3473779) (lf 1695889) (lf 1695889)) (lf 100617059360931) (lf 745551) (lf 109412288176133265261609002)) (node (node (lf 117110136283269) (lf 109961363914776) (lf 117110136283269) (lf 117110136283269)) (lf 16040452267) (lf 981901281160872082) (lf 2023635)) (node (node (lf 18143888236565) (lf 13893009460) (lf 18143888236565) (lf 18143888236565)) (lf 3691307031) (lf 1810525) (lf 3178761))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 24741763391523) (lf 1966287) (lf 24741763391523) (lf 24741763391523)) (lf 55531042054213) (lf 15504007331)) (node (node (lf 11879456905) (lf 3408255) (lf 11879456905) (lf 11879456905)) (lf 92919941079177) (lf 5436448781) (lf 139104396091627)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783081) (lf 990909030104334484) (lf 16712122584)) (node (node (lf 990878240020267148) (lf 123157516910646) (lf 990878240020267148) (lf 990878240020267148)) (lf 3691421737) (lf 105181121531399715726917660) (lf 3277079))) (node (node (node (lf 110511187370117) (lf 3277149) (lf 110511187370117) (lf 110511187370117)) (node (lf 125905424130211) (lf 126459138850916) (lf 125905424130211) (lf 125905424130211)) (lf 8412634141899923931268) (lf 1062975421309026468)) (node (node (lf 14161207443) (lf 12483354682) (lf 14161207443) (lf 14161207443)) (lf 102816082649251) (lf 647239) (lf 9298226494919463764140)) (node (node (lf 119307280507017) (lf 13087604776) (lf 119307280507017) (lf 119307280507017)) (lf 8855301943827497287824) (lf 53332287234073) (lf 2072701)) (node (node (lf 12819095707) (lf 138550948364346) (lf 12819095707) (lf 12819095707)) (lf 1126004372998078634) (lf 139103053652125) (lf 3260711)))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1597573) (lf 1597573)) (node (lf 106113677910169) (lf 15301640259) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309487) (lf 53332689952801)) (node (node (lf 918820095555379332) (lf 3539303) (lf 918820095555379332) (lf 918820095555379332)) (lf 1368103) (lf 114912455614601) (lf 9076870067985174806694)) (node (node (lf 99516339626131) (lf 2031751) (lf 99516339626131) (lf 99516339626131)) (lf 3288719399) (lf 8265082710607389065360) (lf 1085498367919390896)) (node (node (lf 120407194837147) (lf 125355869110316) (lf 120407194837147) (lf 120407194837147)) (lf 3557187605) (lf 6107586587) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 16107765832) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 1013430876934635680)) (node (node (lf 1695903) (lf 3449251) (lf 1695903) (lf 1695903)) (lf 6715398561535624495238) (lf 1679555) (lf 16040943787)) (node (node (lf 7822230220957683957892) (lf 123155503644696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 12544200349672429731860) (lf 2056371)) (node (node (lf 10478164982626875768844) (lf 126455917625396) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 100617327796375) (lf 68725718605909) (lf 3162383))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (node (lf 55528894275619) (lf 16913129596) (lf 55528894275619) (lf 55528894275619)) (lf 55530505150469) (lf 57731139264581)) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (lf 92919873962120) (lf 100344827939109294114897932) (lf 139104127639725)) (node (node (lf 18143619768341) (lf 123155772080156) (lf 18143619768341) (lf 18143619768341)) (lf 97318390276241) (lf 1540279456575832086) (lf 8389615707)) (node (node (lf 4228128799) (lf 16644489270) (lf 4228128799) (lf 4228128799)) (lf 3691323417) (lf 139103053766869) (lf 3195163))) (node (node (node (lf 110512261177481) (lf 3440993) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517413531813) (lf 16108011622) (lf 99517413531813) (lf 99517413531813)) (lf 98531217785703672605851654) (lf 61029942616135)) (node (node (lf 46730922074131) (lf 1105987) (lf 46730922074131) (lf 46730922074131)) (lf 1053944579064430763) (lf 1695943) (lf 13503516619794991923246)) (node (node (lf 119307817394313) (lf 116559507521576) (lf 119307817394313) (lf 119307817394313)) (lf 3557187619) (lf 136903762026697) (lf 1711436586065690716)) (node (node (lf 14966841503) (lf 12885549120) (lf 14966841503) (lf 14966841503)) (lf 9224227823600260169882) (lf 9298167940976811278492) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 1966147) (lf 106113677893785) (lf 106113677893785)) (lf 860289795624386718) (lf 12986944728738600452128)) (node (node (lf 647185) (lf 3162479) (lf 647185) (lf 647185)) (lf 56628540203047) (lf 119311039013001) (lf 57731139051561)) (node (node (lf 99516339658901) (lf 92369177608216) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 696403) (lf 1007699)) (node (node (lf 102815008776339) (lf 138550008840236) (lf 102815008776339) (lf 102815008776339)) (lf 12148162724) (lf 16846135515) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 14228774996) (lf 11476967587) (lf 11476967587)) (lf 811075) (lf 6778806307)) (node (node (lf 5435957257) (lf 3391869) (lf 5435957257) (lf 5435957257)) (lf 2751782949) (lf 1925327) (lf 59930565189677)) (node (node (lf 2080579607) (lf 16644243480) (lf 2080579607) (lf 2080579607)) (lf 35737416605737) (lf 119311307530437) (lf 1126035161941164210)) (node (node (lf 86322065875085) (lf 102266795671606) (lf 86322065875085) (lf 86322065875085)) (lf 135801968320663) (lf 68725987057749) (lf 3293455))) (node (node (node (lf 40134925950981) (lf 3539285) (lf 40134925950981) (lf 40134925950981)) (node (lf 55528088969221) (lf 16107864148) (lf 55528088969221) (lf 55528088969221)) (lf 125907840344261) (lf 107598382910851810972958756)) (node (node (lf 1812127763) (lf 11274616839) (lf 1812127763) (lf 1812127763)) (lf 32438747504683) (lf 14027432077) (lf 139104396091597)) (node (node (lf 1677910025) (lf 16644276252) (lf 1677910025) (lf 1677910025)) (lf 132503030833297) (lf 5973385289) (lf 1007675)) (node (node (lf 4228112407) (lf 109963645616186) (lf 4228112407) (lf 4228112407)) (lf 4362412057) (lf 139103322218709) (lf 3522847))) (node (node (node (lf 7379454313395251101828) (lf 3342691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229469349) (lf 16913399932) (lf 125906229469349) (lf 125906229469349)) (lf 1646665) (lf 13208364209916567142438)) (node (node (lf 15944596496389) (lf 1695879) (lf 15944596496389) (lf 15944596496389)) (lf 11068532859376786292772) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 972861642219094152) (lf 16107503656) (lf 972861642219094152) (lf 972861642219094152)) (lf 3959840787) (lf 123709622395033) (lf 16980590828)) (node (node (lf 53328528793629) (lf 125357211287616) (lf 53328528793629) (lf 53328528793629)) (lf 4362592303) (lf 6510338139) (lf 3309873)))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 16912449603) (lf 106113677861009) (lf 106113677861009)) (lf 4362477601) (lf 123709890961617)) (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127004935774371) (lf 972888033719779464) (lf 7449960547)) (node (node (lf 117110136316053) (lf 102264782405656) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 679955) (lf 679987)) (node (node (lf 981871590655615122) (lf 12080144436) (lf 981871590655615122) (lf 981871590655615122)) (lf 12148048020) (lf 14967070875) (lf 3514795))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 12013854883) (lf 15302516836) (lf 12013854883) (lf 12013854883)) (lf 1859779) (lf 15504023779)) (node (node (lf 10805715085) (lf 3506557) (lf 10805715085) (lf 10805715085)) (lf 7046766631) (lf 1053962173398220994) (lf 59930162339885)) (node (node (lf 84022336846697872777953286) (lf 98966515908636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11215841098488869093392) (lf 121510330671253) (lf 136356019617974)) (node (node (lf 720662262378037388) (lf 109963377180726) (lf 720662262378037388) (lf 720662262378037388)) (lf 1107986125593821334) (lf 68725987057693) (lf 3490067))) (node (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 125907571875973) (lf 130307497435301)) (node (node (lf 10134659219) (lf 12080021511) (lf 10134659219) (lf 10134659219)) (lf 102816082665643) (lf 15906611405) (lf 139104127590573)) (node (node (lf 84122774184073) (lf 100066832859176) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607889) (lf 5973286937) (lf 16980598971)) (node (node (lf 10805829783) (lf 125356808634426) (lf 10805829783) (lf 10805829783)) (lf 11585104751532957909018) (lf 139103322218653) (lf 3391779))) (node (node (node (lf 24740957921293) (lf 3457381) (lf 24740957921293) (lf 24740957921293)) (lf 125905692565637) (lf 57729796874309) (lf 135805726941383)) (node (node (lf 46732801155093) (lf 15033491552) (lf 46732801155093) (lf 46732801155093)) (lf 97318390243469) (lf 12396644407632502292496) (lf 1076488969238724782)) (node (node (lf 17044376608787) (lf 102266124582956) (lf 17044376608787) (lf 17044376608787)) (lf 12148170899) (lf 1008925627771322520) (lf 7449862207)) (node (node (lf 53328528777233) (lf 138551351017536) (lf 53328528777233) (lf 53328528777233)) (lf 4228341791) (lf 778331) (lf 3473717))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 87046201075363972919787536) (lf 14228676692) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115691405471) (lf 122610177917086)) (node (node (lf 95118293082253) (lf 3424615) (lf 95118293082253) (lf 95118293082253)) (lf 8412526037914533249156) (lf 114912455614661) (lf 1071983720075411622)) (node (node (lf 86321931657363) (lf 1966087) (lf 86321931657363) (lf 86321931657363)) (lf 1062946280693907596) (lf 123709085524113) (lf 132507124990160)) (node (node (lf 10404368998033204142098) (lf 13892943916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824083) (lf 6376104027) (lf 1720442135247568958))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 8264866511433774596240) (lf 123158724870216) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115624206496) (lf 1013431976714764448)) (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (lf 127005338427555) (lf 876623) (lf 16040960235)) (node (node (lf 7822122132367603810436) (lf 10201194520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226791) (lf 1744981) (lf 2023603)) (node (node (lf 51129237069845) (lf 116560312827956) (lf 51129237069845) (lf 51129237069845)) (lf 30239992635415) (lf 53332555817045) (lf 3227913))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 55528088969251) (lf 2031695) (lf 55528088969251) (lf 55528088969251)) (lf 46734143692805) (lf 15772442787)) (node (node (lf 14026940553) (lf 3441023) (lf 14026940553) (lf 14026940553)) (lf 97318121808009) (lf 6241755205) (lf 132507057873069)) (node (node (lf 711652314142883974) (lf 109961632350236) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030849705) (lf 990910679573102740) (lf 2040024)) (node (node (lf 990879889489035404) (lf 125356540198966) (lf 990879889489035404) (lf 990879889489035404)) (lf 3691421721) (lf 123709890978005) (lf 3326231))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517413499043) (lf 16107995236) (lf 99517413499043) (lf 99517413499043)) (lf 8412670172895966150788) (lf 129757741613220)) (node (node (lf 7748434236364146507923) (lf 12885426183) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129205167055019) (lf 778319) (lf 1957999)) (node (node (lf 88520954912905) (lf 109962437656616) (lf 88520954912905) (lf 88520954912905)) (lf 1466419) (lf 123709622493385) (lf 1711436586065690716)) (node (node (lf 14966579355) (lf 12885450816) (lf 14966579355) (lf 14966579355)) (lf 1126004372998078618) (lf 9298167940976811344076) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 15302418532) (lf 123705863954585) (lf 123705863954585)) (lf 105015911309471) (lf 12986944728738600517712)) (node (node (lf 918828891648401540) (lf 3178857) (lf 918828891648401540) (lf 918828891648401540)) (lf 56627600613411) (lf 119310502125705) (lf 57731273498697)) (node (node (lf 117108525670547) (lf 16912449543) (lf 117108525670547) (lf 117108525670547)) (lf 7449485359) (lf 8855378520966094717072) (lf 132507124760752)) (node (node (lf 102814874558611) (lf 126455380754476) (lf 102814874558611) (lf 102814874558611)) (lf 3557072917) (lf 104576584825608357357961242) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 3422904355) (lf 16644636744) (lf 3422904355) (lf 3422904355)) (lf 565315) (lf 1859683)) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 8486285992611741450374) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 7822230220957885309060) (lf 125354526933016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1450033) (lf 12544182333624451366932) (lf 1859795)) (node (node (lf 88521223397525) (lf 16107601972) (lf 88521223397525) (lf 88521223397525)) (lf 105015642742935) (lf 51133398294557) (lf 3211535))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 29140078370853) (lf 123159530176596) (lf 29140078370853) (lf 29140078370853)) (lf 55531042021381) (lf 59930162520101)) (node (node (lf 7674638256168252833928) (lf 10200743943) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96768366002312) (lf 14027432133) (lf 139104396091621)) (node (node (lf 13745439023113) (lf 125354795368476) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833321) (lf 1540282755513368598) (lf 8389615675)) (node (node (lf 6375612447) (lf 138550679928886) (lf 6375612447) (lf 6375612447)) (lf 4362510377) (lf 121510733455517) (lf 3244315))) (node (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (node (lf 95119098552453) (lf 16644882534) (lf 95119098552453) (lf 95119098552453)) (lf 927851487757353094) (lf 13208364209916567371846)) (node (node (lf 29139004465171) (lf 1597575) (lf 29139004465171) (lf 29139004465171)) (lf 1053944579064422562) (lf 1827023) (lf 132507192090855)) (node (node (lf 720660063086346376) (lf 123156577386536) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557187603) (lf 119311307448473) (lf 208915598770268)) (node (node (lf 8191210140627843104918) (lf 13893107776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 9298154428528259072156) (lf 3440941)))) (node (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 1966275) (lf 123705863938201) (lf 123705863938201)) (lf 1581121) (lf 12986944728738332016672)) (node (node (lf 385055) (lf 3211631) (lf 385055) (lf 385055)) (lf 88858040197222780681601030) (lf 972891882211819716) (lf 1621353597059760200)) (node (node (lf 117108525703317) (lf 94568200896536) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 6107603027) (lf 1007667)) (node (node (lf 120407194820755) (lf 100067638165556) (lf 120407194820755) (lf 120407194820755)) (lf 12148162708) (lf 14832853147) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 15033172047) (lf 12013838499) (lf 12013838499)) (lf 1614019) (lf 7181492323)) (node (node (lf 5436088337) (lf 3416479) (lf 5436088337) (lf 5436088337)) (lf 22542605918217) (lf 1794243) (lf 68726792478765)) (node (node (lf 3691192343) (lf 138548666662936) (lf 3691192343) (lf 3691192343)) (lf 26941055115281) (lf 121510599237829) (lf 16712130791)) (node (node (lf 121506572230805) (lf 105565330604086) (lf 121506572230805) (lf 121506572230805)) (lf 855784546461073558) (lf 53332555767837) (lf 3326223))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140078338053) (lf 16644735060) (lf 29140078338053) (lf 29140078338053)) (lf 112713432342661) (lf 13134550210374361710628)) (node (node (lf 3422740499) (lf 11275395112) (lf 3422740499) (lf 3422740499)) (lf 32438613270563) (lf 14832738501) (lf 139104396091565)) (node (node (lf 2214797333) (lf 138548935098396) (lf 2214797333) (lf 2214797333)) (lf 106114751733905) (lf 5973385241) (lf 8255135803)) (node (node (lf 6375596055) (lf 13893058618) (lf 6375596055) (lf 6375596055)) (lf 1405152774043533336) (lf 123709890928797) (lf 3178785))) (node (node (node (lf 7379454317793297612932) (lf 3375461) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125905424130181) (lf 16913465468) (lf 125905424130181) (lf 125905424130181)) (lf 44535120453701) (lf 13208364209366475784230)) (node (node (lf 29139004497941) (lf 14227767303) (lf 29139004497941) (lf 29139004497941)) (lf 11068532859376786243596) (lf 44535388905489) (lf 1080995317913796814)) (node (node (lf 972865490711134344) (lf 16644374568) (lf 972865490711134344) (lf 972865490711134344)) (lf 12282405043) (lf 136904298930329) (lf 16980590812)) (node (node (lf 35736342732825) (lf 126456722931776) (lf 35736342732825) (lf 35736342732825)) (lf 4362592287) (lf 6510338139) (lf 3375413)))) (node (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 123705863905425) (lf 16913031292) (lf 123705863905425) (lf 123705863905425)) (lf 1441187619047604256) (lf 123709890961569)) (node (node (lf 1187975) (lf 3359091) (lf 1187975) (lf 1187975)) (lf 100617059377319) (lf 972891882211819656) (lf 8255299691)) (node (node (lf 99516339626117) (lf 105563317338136) (lf 99516339626117) (lf 99516339626117)) (lf 16040468655) (lf 14698586323) (lf 1666398938913718322)) (node (node (lf 981886983952629915) (lf 13087703092) (lf 981886983952629915) (lf 981886983952629915)) (lf 1499191) (lf 14698569883) (lf 3522821))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 15435874383) (lf 12013887651) (lf 12013887651)) (lf 1613893) (lf 15772459235)) (node (node (lf 11879456909) (lf 3539325) (lf 11879456909) (lf 11879456909)) (lf 3288670245) (lf 1679437) (lf 68726792233005)) (node (node (lf 87421443301523) (lf 100066027552796) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 990910679573217476) (lf 16712122584)) (node (node (lf 8117288054694580748428) (lf 12214460470) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1107989974220062870) (lf 68725718556749) (lf 3522835))) (node (node (node (lf 84122371432581) (lf 3490135) (lf 84122371432581) (lf 84122371432581)) (node (lf 88255274378863047984037892) (lf 16107962464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125908377247941) (lf 129757741859012)) (node (node (lf 10403094675) (lf 12080701492) (lf 10403094675) (lf 10403094675)) (lf 102815948431523) (lf 14832738445) (lf 130307497500845)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 7084346957107568115856) (lf 53332287332425) (lf 16846250171)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (lf 11585104749883086422042) (lf 139103053717709) (lf 3178789))) (node (node (node (lf 42333143965709) (lf 3506533) (lf 42333143965709) (lf 42333143965709)) (lf 125906229436549) (lf 57730333745221) (lf 135805726941351)) (node (node (lf 29139004465157) (lf 15301640199) (lf 29139004465157) (lf 29139004465157)) (lf 130304007577765) (lf 12396644407632502259728) (lf 132507192107217)) (node (node (lf 32437673631771) (lf 105564659515436) (lf 32437673631771) (lf 32437673631771)) (lf 12550856883) (lf 1117015867454554264) (lf 210014909087838)) (node (node (lf 53330676293661) (lf 13422362691) (lf 53330676293661) (lf 53330676293661)) (lf 4228309023) (lf 778271) (lf 3506485))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 15033172035) (lf 88521357631641) (lf 88521357631641)) (lf 106115691372719) (lf 1843297)) (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (lf 8412526040113556504708) (lf 110514274869385) (lf 1108012517094375590)) (node (node (lf 99516071190675) (lf 1966215) (lf 99516071190675) (lf 99516071190675)) (lf 1062944631225090188) (lf 132505178546321) (lf 132507124990128)) (node (node (lf 87421711769747) (lf 116559775957036) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 6241869907) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 125357748158536) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115624206496) (lf 1013431976714698912)) (node (node (lf 1433735) (lf 3539315) (lf 1433735) (lf 1433735)) (lf 127005875298467) (lf 12175328519692063703106) (lf 15906726059)) (node (node (lf 7822230220957885309074) (lf 13892780056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 16040452263) (lf 46734814781461) (lf 2056419)) (node (node (lf 51129505521685) (lf 123157382692916) (lf 51129505521685) (lf 51129505521685)) (lf 11437260579116744491030) (lf 68725987057755) (lf 3293449))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 29140078338083) (lf 2031823) (lf 29140078338083) (lf 29140078338083)) (lf 55530236715013) (lf 8634112179769926238370)) (node (node (lf 11879587985) (lf 3473791) (lf 11879587985) (lf 11879587985)) (lf 792726454291169416) (lf 5167947789) (lf 139104127639781)) (node (node (lf 819742003734659206) (lf 13892812828) (lf 819742003734659206) (lf 819742003734659206)) (lf 132504104607919) (lf 1540282755513466950) (lf 2056315)) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (lf 4362526761) (lf 139103322218715) (lf 3490073))) (node (node (node (lf 92919001391241) (lf 3375457) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692565667) (lf 16644866148) (lf 125905692565667) (lf 125905692565667)) (lf 1630279) (lf 1892455)) (node (node (lf 1220629) (lf 12886007872) (lf 1220629) (lf 1220629)) (lf 129205167022243) (lf 909391) (lf 7449960551)) (node (node (lf 119307817394325) (lf 11274936360) (lf 119307817394325) (lf 119307817394325)) (lf 3691421747) (lf 136904298930389) (lf 208915598884972)) (node (node (lf 12819095703) (lf 13087801408) (lf 12819095703) (lf 12819095703)) (lf 1126004372998013082) (lf 8265136760400524181660) (lf 3375401)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 123708011454623) (lf 15435874371) (lf 123708011454623) (lf 123708011454623)) (lf 864796144299262110) (lf 106389051217826615441096736)) (node (node (lf 918828892453732493) (lf 3359083) (lf 918828892453732493) (lf 918828892453732493)) (lf 56628540153895) (lf 114912455598217) (lf 57731273498665)) (node (node (lf 117110136283283) (lf 16912539772) (lf 117110136283283) (lf 117110136283283)) (lf 7449468971) (lf 8855446076609906966672) (lf 132506990543024)) (node (node (lf 120407060603027) (lf 16107536428) (lf 120407060603027) (lf 120407060603027)) (lf 1387137825643986964) (lf 14967087323) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3490121) (lf 11074117765) (lf 11074117765)) (node (lf 87650737709102135901454371) (lf 138551887888456) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 581699) (lf 6913040483)) (node (node (lf 927837191354318982) (lf 3219847) (lf 927837191354318982) (lf 927837191354318982)) (lf 8486322024707295297670) (lf 1925325) (lf 1941613)) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (lf 26941189365801) (lf 12544200348022960848916) (lf 1859763)) (node (node (lf 88521223397517) (lf 16644472884) (lf 88521223397517) (lf 88521223397517)) (lf 135802505322663) (lf 68725718605853) (lf 3244303))) (node (node (node (lf 13745036271621) (lf 3473749) (lf 13745036271621) (lf 13745036271621)) (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (lf 97926681115943859833552900) (lf 13134568226422340206660)) (node (node (lf 1204243) (lf 10201653272) (lf 1204243) (lf 1204243)) (lf 96768365985928) (lf 14832771277) (lf 132507057823949)) (node (node (lf 1677910037) (lf 126454307012636) (lf 1677910037) (lf 1677910037)) (lf 106114751766673) (lf 1777753) (lf 1007723)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (lf 4362510361) (lf 139103053766813) (lf 3326235))) (node (node (node (lf 6198790635083801870468) (lf 3490145) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 138553901154406) (lf 125905692598437) (lf 125905692598437)) (lf 8486430125394151096454) (lf 13208364209916567371814)) (node (node (lf 46731190509587) (lf 13422362631) (lf 46731190509587) (lf 46731190509587)) (lf 1417261) (lf 1958095) (lf 132507192090799)) (node (node (lf 7969714099905612644488) (lf 125355600674856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 136903762026649) (lf 139105067180253)) (node (node (lf 1318945) (lf 116561118134336) (lf 1318945) (lf 1318945)) (lf 4362592315) (lf 9298167940976408625308) (lf 3457325)))) (node (node (node (node (lf 873787397950718084) (lf 3211583) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893777) (lf 2031683) (lf 106113677893777) (lf 106113677893777)) (lf 4362592305) (lf 123710025212121)) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (lf 96218610196643) (lf 7969930299079227113608) (lf 7449976939)) (node (node (lf 99516071190661) (lf 98966247473176) (lf 99516071190661) (lf 99516071190661)) (lf 11879702699) (lf 5704933395) (lf 811091)) (node (node (lf 120409073868947) (lf 102266661453876) (lf 120409073868947) (lf 120409073868947)) (lf 99517749035156) (lf 14967070931) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 15034081376) (lf 15235063971) (lf 15235063971)) (lf 1630403) (lf 6913024035)) (node (node (lf 82209907429036952849055752) (lf 3441021) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 57727649128487) (lf 1925315) (lf 68726792429645)) (node (node (lf 3691175955) (lf 92369446043676) (lf 3691175955) (lf 3691175955)) (lf 35737416605713) (lf 121510599237781) (lf 16712130743)) (node (node (lf 121506572230797) (lf 12214362166) (lf 121506572230797) (lf 121506572230797)) (lf 1107989974220161190) (lf 68725987057741) (lf 3440913))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528894341157) (lf 138552693194836) (lf 55528894341157) (lf 55528894341157)) (lf 125908377215173) (lf 13134568224772871192612)) (node (node (lf 3422773267) (lf 11543085063) (lf 3422773267) (lf 3422773267)) (lf 58826892337187) (lf 15906480325) (lf 132507057627309)) (node (node (lf 84628054144109948558278664) (lf 94569274638376) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132504104607913) (lf 6510288969) (lf 16980599019)) (node (node (lf 86441664369572614550798358) (lf 116560715481146) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1531963) (lf 139103322218701) (lf 3277089))) (node (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (lf 99517413499013) (lf 57729796874311) (lf 131407143526599)) (node (node (lf 46731190542357) (lf 14228185172) (lf 46731190542357) (lf 46731190542357)) (lf 130304007577771) (lf 53331750363153) (lf 1080995317913600174)) (node (node (lf 972865490711117960) (lf 138549740404776) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550840499) (lf 136903761928345) (lf 16980476124)) (node (node (lf 53328528777241) (lf 16107700288) (lf 53328528777241) (lf 53328528777241)) (lf 4228341815) (lf 794719) (lf 3391797)))) (node (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 123708011454617) (lf 13422420040) (lf 123708011454617) (lf 123708011454617)) (lf 106115624206496) (lf 123709890896033)) (node (node (lf 1302673) (lf 3391859) (lf 1302673) (lf 1302673)) (lf 127005338443943) (lf 972891882211803272) (lf 7449960491)) (node (node (lf 117108525670533) (lf 10201096216) (lf 117108525670533) (lf 117108525670533)) (lf 11745452199) (lf 14295916691) (lf 2056439)) (node (node (lf 981886983952621714) (lf 109963242962996) (lf 981886983952621714) (lf 981886983952621714)) (lf 3691405335) (lf 16846119067) (lf 3547567))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 15436734566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734412161093) (lf 15369789603)) (node (node (lf 14026940557) (lf 3359103) (lf 14026940557) (lf 14026940557)) (lf 89464347790445215167578120) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 100615582834835) (lf 102265050841116) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783085) (lf 990910679573217428) (lf 2040054)) (node (node (lf 990879889489084564) (lf 13893025846) (lf 990879889489084564) (lf 990879889489084564)) (lf 9076653868811560468630) (lf 68725718556701) (lf 3211543))) (node (node (node (lf 92918464454789) (lf 3539287) (lf 92918464454789) (lf 92918464454789)) (node (lf 95119098552483) (lf 16644833376) (lf 95119098552483) (lf 95119098552483)) (lf 125908377182341) (lf 129757741858980)) (node (node (lf 14161191059) (lf 12214255623) (lf 14161191059) (lf 14161191059)) (lf 129204227498147) (lf 15906480269) (lf 139104127393965)) (node (node (lf 88520954929289) (lf 105564391079976) (lf 88520954929289) (lf 88520954929289)) (lf 8855234388183685070992) (lf 53332287332377) (lf 16846119099)) (node (node (lf 14966595743) (lf 16107651130) (lf 14966595743) (lf 14966595743)) (lf 138001528610971) (lf 121510330736797) (lf 3211559))) (node (node (node (lf 24740957888517) (lf 3539301) (lf 24740957888517) (lf 24740957888517)) (lf 6641602578041397330052) (lf 99135754527527676485877828) (lf 131407143297191)) (node (node (lf 46731190509573) (lf 15301927012) (lf 46731190509573) (lf 46731190509573)) (lf 130303739076749) (lf 132505178579145) (lf 132507192107185)) (node (node (lf 32437539397651) (lf 11543273516) (lf 32437539397651) (lf 32437539397651)) (lf 12282388643) (lf 1117012018828214424) (lf 210014909087806)) (node (node (lf 53330676293657) (lf 13423370312) (lf 53330676293657) (lf 53330676293657)) (lf 96111964126363120197550110) (lf 123710025195679) (lf 3522869))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d443e3479f8f3e1f223d6c7ad013530e608d8394986f04841ca4c358a8610f42404c3381120c1a27cc4f90136210445687aa9863207c20e4c2f85420eda54ec72b0e3e004406d8a9d07760c941dc4c2d89a2133c3bb4c2b8e560e4a614c273072520d641a84a6984f0b441ec4b1d8c5e193a44ec62f0a2614b458e889d1091309638f873e913b230444e4c238aee1d0a606c0e1181930860808c1f8b6a306260ec6550e2e14b260cc55d1831306e2218b349833110c2984c1784de197a60ac5750e81304e109877709be0712608c3570e1d303e0af82c6906f0a641db4791894e1e4441b4c0d83c2067a546c7270c7a2a343b84c0b88b61982604c76b0e221942603c37507752b0e1068ac2980b02841a78413084d300e3a485f70b661e04600cb9f0ed12e9e1f183e10ebe07840cd4ba5974a1dcc26a8ba690ab230442a428986fa10041f24281850200241444bff81ba16540cd4bfd84ea0b2a5fdc0c7015d2fe622e853c97ef18ec5b24bf584ea117c3304bf38d861c125f8c6ed0c821a025f7c141015d2b2e565880e97db0d140574beb8d8218f432e4be9823215025f3c06308b2126a5f2c35b068e02ba418c0c7063a02ba3c4c7891062129a5f1c7490ecd2f861b4838f10a21d9a5efc6a50dee0ca419183e2974b1ddc3ba86c30da62e925eec5130a9102ce24080b308fd2f6e317866e97b31d4c1ec4bd78e2a1e025eac9af04a2299a5e9c213042a27c25e8c327063a0b325e7c8b7109b22ac4264bcd86922ed25e5c11b07312f2638a876897732ee40578bc7831210341f24bb985b62ee25e2c357059d2f0e19282cc9783115c32e4bbf84e624b25dec63f0cbd2eee41984a69773102c1f14bb78ad61d0a425c37507291e5e3cb884b0a592ed612f82c68f431e8440783da97670b741f447c586fa06242068b6c8f2b1f14253879510752d662018b58976317dc3c04b9583b20f941f481dd17292ebe19e80ae95b3242c50c8ad9072922fe3a985f70f4222fc3c04bad853a102c1da416f8ada04540b74bab88ae15125d4c72d0a7d2e9e3ab8ba58eb212ea5d1c409083d2e8628185730c552e7e57088b0973b0b3411882ce97370a740574b99868a0b325cbcac9071d2e5619080ae9727098c1654b918c7619725c7c26507312e3636d865e971709941c94b898d9a197a5c3c5a30ee12e161a682ce9707135c26a877097030a841654b7f8aea1d125bec7490d721d9a5bdc51f0a812de654f867096ef1d343b44b758a9e2cd25b9ca9f0ca92dc639a847096df1c8432f4b6d87722dae38f83e48fdf0bd43f7876696d3226c45c4b67885207742104b6588ae19825b1c29906fe0eea14bc297058d2d8610f857502e92d7e00b8b5d886a10dc24d4a93952619525adc3010606137c0454b59880a02ba5abc87b1136213a5a5c29d1696101c5aac72507792d4e14c837f07692d4643888ba969f0c6c5a6c1dd015d2d2e20383b496930d0c14e82cc968f13a4275849c8fa31e7c3e847ef9172226c3f74b45868602ba43bc8b510ed2d0e16782cd04620a1a5a0c26107252cfe1ab8a70967b0de41c94b3b8daa1dca59cc51d0a7d2cde24e849b099a11923ccc79910d52c46396863f1622150259ac5130a592cce2df876a96631efc3e5c8af0f952cbe0878b0e95cf2b9c4254b2d86f62cae083839496531b6c3b94b278fee2072592c56d021205ca591c37707252c862bb8744963f15ac3a24a05940a005a58ec5130e392c6e281849c963315c43a24b178aee15cc52f4b1591ee28cc0574b138aee15b452a4b118212005a587c51f01c921e6455887893a327444718016961b09cc1cd4b0b86ae0b32584c3570e191f8e44c87e2960f1cdc3a04b058e6a1cf2581cae110cd2c0638f874095ff0dec1ca4afd8c7e198257dc11b0e4a0e5257cc3f70f012bde04d84a70f5a22bc4194af5876e0eec0f3814495e71c941cb45338e5a14cc3304af18baa14fa577c75b15db17843ba4aeb8e6a1cfa437c87110dd2ba630888b391662b9e45a886895cb0dec0878394910b22ac44248098f3e2022571c5b503fa1842570c8c1117d2b7e091839a95bb0dd41dc4adb8eb61cca56cc37b06f2005a56bc5f70c21200e455880295ab1524569c8c515a322ac42c4acf83c616823ffc79f0ffd2b3638e8769113a2b2e46088b095931e6c3fe4ac78212147c29f4ac58b7e1da2561c21d015d2b0644e871c80b7026c02d87ab115a1e8a55fc12107312af604283088f6b026c3ca87b4957702140574ab98b76184255bc08501992ad611c82ae9567083c11080ae95631abc3b54aaf8da209e432f4aad8da2197a555c35900ce0b32428c7f9116d1e6e3cd88509553144c2954aa786120c1411982ec954b22d44594aa38ade1d02550c62f049e0a3c328866f153f21d4440c8c1110120064608800953b005c15680db07752a6e1ac82cf018a1c3a54cc00700220a0a323c2370c8d2a5e0d581a900fe05fc0be8a958006026c3c588af0f591e3e001878d8f1e1e32549c7fb1523226c43d481f8f3e207a547c8b510952a362e385d709752a2e00184a70f1a22a441a4a89897217b23fcc7990ff12a1e3a68766950b14241ac870c8fef22d43fb4a8385420b32540c9d313b6275c2218528896f12dc00b4a7f826a15642a54a7d8b5217cc3084a7b88ae14f253cc3c1135d29de1e083c9122d) (ReplayFast.packedGroup 6 0xe141f446858d0a1c8434448d1832e12d2460c01311551f762fb8c7c8f0f10d42a1425d8f0e1e3c3ee88350d6e0972142c30506021b14368801500160a1245ac00d153922be3a68be0915b02945ae4017920e005a452c8fb1149228e48788a29143233c450489f9216227a44dc8e11135224e4738892911f237444748ab91ee2812443c903110d21c6468887090cb23fc432486191aa218242ec8d910b920fe478883e90331d6462f44bb91e612ea01dc03b103110de0258436885723ac21548a989d62dc2453c049156911c6275847088db13ac236446f89d611ba41ec8f3107911ae271842f08d512ee47684ba802b005425d400b801612ea009c0130975005e50a8016914b282400b48a3943a005a450c921002d227e50c8016913726e400b489393ce005a447c99d002d221e508801690e3250c00b4865941a005a430c963002d21764c08016907f27fc00b483d9402005a40cc8e9002d12d625a8016886f10dc00b442b8856005a21cc439002d12ae2558016886b10d400b443b8876005a001c81900051f3e40c87ce8f5320643d444a790ca129a04dc86501351e9e43287a68fc322a43f047c191521f0241cc8af17751e2e457878a8f3b22b43ce4825915a224a410c8ad1049075e41081d681b3208406c40239042008a3f5c8210fd51fc641087f08f7722ac3dd482b915620aa3dcc8b50f711ece45a87b2902322d440847b790e21eda3d7c8710f5d1eae43887aa905f21c442e482d90e220ba265c89b09951f6e44d88868fb3226c41646a391821a8a2c6c8c10b1908be460822e8e3b228c38e47d3914a1c723dec8a70e391eee450871c8f73227c38e46a3911e1a8a2c6c8610b19132e41e84ca8f6f20fc26544a79072129a117c7d9045d1ece3ed822e83af1f4c0eb40d98f7a03623d7c7bb01b102de3db80b68f571ee405b409b8f66026a3cec7ab01351e4e3d7809a80471e7401140038f26000a23ac55708e932560238c9a9897323c64a4a9d80262a72602c09f18092ee61be8bb89067139c4194bdf8866312a5d2c43517492e562778bde96bb02ac5ca4b1188762c4259bcb5d166d2dd65ba8b1295431a3c550405b807a016a66cc55519b12a3621d8a8c9827178c6094b6d86fa2db262fc51d18bd2f9e2b68be6975b0df45d6429580820a5209dc03f02751bae27386ea889f10b42274059807a0162235c04308d513ee27084fa89fb138427e4c8d89de323266fc73715b920c6277883099bb0de45c54b71886e2dc2230c43508c101ce022807280df01140374071808a01c2286c4e90a19142e274850a8a1f13a42874145808e05120a3c047028d2ad618f8ab4855b012415642ab80920aaa157c049055d148e21c852288c710d423146f589de1bd237bc4ef0ded1be627786f88c8f10ec323460589da1812301c4ed0c051806276860088e310dc238446d886e11b237dc4ef0df511be21b846e80eb011403a4c69808a31a2636c04518d92ffe0da8bfe99b7311c3b44cd98a2604d42a443e787ce026a66bc49914411e2e3c5800299ab017c1634cd3888612025e6c067179933460ea8c7c85bf0b7c1814ccf917a2d3e1ed881590422052407c8c1101d2b060638b4e90e72304560434186a60d040574639800618e43c9881910e5333616e83e299971d741f14ab7827a148407247cd80d22ada3c6c18500061e343e64833894e1bac41988af1129332626d84dd06093106620876891c7238c057837d008e01241da48e393aa238a663c4cf09b61c2a662c6d10cc9330e1ad85090e15330611d8732997f066c1f24cbd8bfa17ec57b45278a4e14a23eac28b059911d630684750a8d080e04d82030f5622b43ea4cbb8dca1c1a65cc0a1013e104a44cc4ed09d218a23d8c7490ed10f9e44c87b087c30f9c39583e0996f0d4410b8ab6996b164c2ca83e4994f17dc4ec4ab78a0e2ada64acc95194d119621a846499673254232849e996306842f645278e2e149c32a4caf8dca1c32656c02b0cc132ae073817097370ee41db8141173532a609f816c994f1c3438784db0d4a12ea652c213043e17a2651c033025532861f68c9f8dca1dfa64ec4d5099e125264dc4230852079c5a24c998812101c0574c9784ae09344b74c95886a10dc24a4c9386aa2d12648c06701992a262578a88991f13bc274870c8bdf144c2a545e98bde12b42f448e391c602ba646c63b0c7a1bea645c71b071614b2644c2750cbd321e12f82dd0601321616e823e99070d6403582cc99030eb41664c7f86d20e3a2f9c5190be6151a63ec7490f0131ee042821103891e1e4568787000531e603682cc98ef04bc2a547a591521e9263ac47f18e7151c42a882698e304d40fb854910b318443ccc79910b131be369877098db0304013816500dd31ae1a4842098d30304013816500e1319e014839a98cb22044584ac9959214aa41dc83b094d318e391853c98c3178429f4c5f8b96168262ec4f709052d361dd83b9064a2d3262dc3b505860e5a5e7cc49179e1da262cc75d0511315e1cb8c558e621502629c7150e321dac628c87b0ca1313e2898553088614b45ab864e989b1c941c94c4b8c6a18dc5454c498b6614aa623c7130a55311614583ba963b110c58e4c438ed631065e7852a987f0a6457a4c3d88d219c261dc41f16d30d3c19f80ae96a31d9443dcb6910f51f262b387408f8f)) (q (ReplayFast.packedGroup 6 0x14944e98553150135fe39f87450e6e1cd42a785750ae226cc4ee891b13a62a0409a84691afe212270acb011c2a275a580c5670ba62c043b84e1593aa2a34292865f0cba00dc39f8b190e3e2e0c230473d8ae21cf2709c63f04d22d92708c379187d2e963668773174a1c9c32e4e0f905e2222706c273072e339e392873e93a309c413089d090db1f6443646d993aa1b1c36c8ce69c0b0e5c62b837b06f23812705c63b0d0d3826398853e9c0f15b42a04e0588be10d2701c9b30e9a2732700c7bb116d37fe221869318322d5c32c4dfd863e37f2666c383199937f611c82e897db0d645f64dfb84d62c8a6fcc26b1a4137de01981249beb0dd41db4df38b6a37be0fb855f15ae16d407b8dee9be30dd46da8cdf077608c420382ac9bdf21a46f6ca8f1b5d37ae281849e9bd315a43988de78baa045429f4de5806a118a6f1c7250e5e1a026f0c23b0555377e47484d511c52fbe64c83b707720aa45f74d9b8d66366a6eec5190a362a2a6edc37f070210d26ecc4570cc2375e39685409bab157c42c8cd89ba7373435c8a9111721d9a6e8c85116ed373e1a884289b9b1ae4699414b917621bc45b884d116221542af814a9b971cd434386811b930c9c1554dc78c9e1c5c2944dc58c7e2aba6e1c3db01a60f641ed8699030a1f3c41d4dc18a2a16ac6dfcd9f0ed136f62b88b069b7715542d98765116222dc45d8855109a21bc0a54db9872a0e6c1bd837904f209f442e4db7927a047444d4b358aaa2cd26dac375072d36ce1e583d3136936c61bd8379113d36be2aa8aa88d371a6c4394dad89721bda0a5c5b30a2617dc6248549029618426d5c5b30eca22dc426887906ea34841ca824101ce194438b8c489b5332642114da7909a21e432c864f04821c5c1cd8da581ce14b22c6c3751a420e5413b82650b19368e2af8c489b4314841bd8732839b060c0e64d9f916e21342944d9d8a2e14b26cdc6311a6507260e481d50c21225644a86ea9b33047408588aa9b2f1d345624d958e2e19c26c9c8350c661e3a6c8c7390c860a9c3414d8f84f20e4a448c3f70efd1afe35f84a71121363628a85289b17073c1ed4d899296042c08e88a49b0f0dec44d4d6d8c6635b26c2ca39141623f457b4d838eea1ddc36986c31b031d646ae4d7f90aa152a6acc4291ab2108a6bec63f0cc535ee52580150016004c45148c194662302674c7590eae249c0058ce89af31b343b84d079aea341a6bbc6d50dbe35ca6bac6cd0db235ce52180150016004c00b4d0794ca28ec36980150016341a431c6d510c535c64c786cd131535be3ab87591a0135b6122865099d3249c3ab875919d135ae085811d1141218e36d8a648f2310e421d87328beb13842728614898b14ac262852c8b871e4443185c28b1b042c00b45858a2a161429541cd8a2a16942fa858c8397072c0e687809ad3139c272877c9acf10c421988729aa31d4c2fc8d509abb25a46ae4d65918e1f6c3364d638f7623126b0c2770735357e303857a9abb002c00a801310c1356e3a988729ab310245f24d578ae22c126aac5f70ef9354e28a85a50a5535461fd878088a7114c32e43638152027c1b14133907604cc3da48c1801623026a7c429084610245b44d4d9a8e296a6a5c9791a931cdc39f4d478a2634a2672c00b19c935161f983f50f25350e23484809a8318bc34786509a7f21dc4144d3d909e2a4432a4d3b90fe195269cc7750d861b4c3ac8d2c9a6f1d4c1f78bb09a6b1abc6994d0193463402699c24f0ca134c61db83bb03ce34be06d81449a5b26fc00a800b0026226a695c10b112534a62af80f70b6a14aa693c3ed19d5349631d865e9a47116c32e4d2186ea0e4a68fc6810d0e0c9c37b4d1d8572120268dc77d15a6151a68cc4430ca9345e2d285b1107534563178670983b1a4c2218c1c9a2700bc0e24d118be23362673c00b19cd343e52387770d861b4c6718d0d8eb21dd2685c1e303d61682671c00b19c5342616a8637045d33b619a807b05e926164c2898f0da6002c6764d0780262192682c5170a55340e4d187770eea1b0c36987591a030054009800b111d33fe40188c5176133f65388cfb8daa1dda67cc02f113d33de08e810b113d33d6575892e99e70dec678c10b0729334e3498cd299df1dd43bb87570eb21b7c0054ced8026005442e4ceb8ea62ec2674c01500262282673c01500262742672c015002621c2460c015118131c64a085b50a2617dc6384ce3802a004c44f4ce185a62a5264dc5511255317e1e383c912252f8634f8af6977718ec5b8c6610cbe2dae26b846096bb0b545ec4ab5984a1dd254ec09f06bd1eae03d84f70f5528760f080e1028d2866042830091c71ca429f433d86960cf44714a1586fa0b7412f8299047e1c841dd83b70282102c057806706960b1a506c109027e23c40b68bad00ce02ba19fc4011422107c19f8b6902822832508c349083d28361be83b507721c7c39c83e305ba0ab2504c2dd19960052502c75f0b4128061c28383096927fe03485070199279e1b5836d0f1d26e64ce8cc9060a13642a1499d89b6135c2a149818ebe23441f24963831210341f0494380be0332490c33f069e23b2487c72516d523c61c2851f027a064c07248ed96b202bc0c483e08d1316543af868911d70e0c1f448e98e52150246cc14702d9235649b825112991a263af84b511a2) (ReplayFast.packedGroup 6 0x3bae19683ed082e108448e4ee98bee3ba2772c5f7065a16cc3a489311dca3ba642a8ae117ba0e845d84ee590ce22c4306876509e21abc3874ed99db23b944984ee794ee2462772c32d059e0b243a284930e7e1cd476a4ee393ee0f3c4d64ed99db21cfa770c0e7179d37b63a485f70b662ec473f88c302aa37b276fc7531cfd3b762da8e7e99ff04d41fb8cff1d993b1e1c08ec69db7268c1e289be9d8f32647634ec39d863b2c4da4ec3879e3b0a763cec7015d1f1e3e381569db30cb416782c90e6a1cdc392874509260e4c76a8ed793920f144d64ed58e1e1c341938ed38d4a1bea768c5bb03ee2ba2767caa516f9397e4e189cd1cbe27020a5c14b0ec93b361b783f7074d326e64d85550ab2293264dcc9b12513b2e4cc83c512393b2625484e909d63ab424a4ec782860ee2762c54f0e893b0e53b89949d8301ac167414583c2051275fc37f1d7b0a9c1dd4ebb80e605d275cc2e3047d3ade0b8802702e93ad675a895f079e244a75ac3cd07a22472759ceb112be0f044ad4eb1879a3abe1e189b49d5b00ac2324cdb8ffa1fe43cd88b719b53aae2df8dae9d530dfc21b4ea78592030c1654ea58bee3a8e0fe8ea18e9233962dd8ae896ab18ec13a8263086e1a1a246c48d08d9251e4a38ce4876b2d541da4e9f910a2314444882f0a8e1c4c3be4b8788d2155c2fb8b870e221c5c68d4bfb83b22fea74eca470da61b0c6714e9b86420c9411f4e9984d22cf274bc979049a256a623cc470ec93a5629687170c9d364e3188d92877b0d541a18c99015e05041de4e93827e2c92628cc5116f939ce2d78e7297df1ce45f74e91828205d2747c17703b605ca746c2a1059a05dc0b981db17d93a2e12886589d13178c6374e8586120c0436282ec982f085c60b4e4f86ae0b22320c6ed0c821a0a4f0c14d13c1329e09e816c982f082405749d3837e06ec26e808c93a318ec3688c16932f084c214495d9b2a151a49fc7130ed505366a489b313a60f244e78e85029a0fb46a489b313a60f2421089ce829b05346a489b313a60f2474289ce829b05344f1893f132e25745f149979a9226cc4e983c5132e05240a689e3127e2f8c357874513a2277c39f870f0e4a03142498bc5872e009c038493f9a9226cc0a689e313a60f144cb83c9139e22c445b8ae1109a31f43a28bc5127e27625e2c607194d24fe2b3893f13ad25766a489b313a60f144cb83c9139e393c4ae89d1178a277a4e8ce4f12ba05344f1827304d62742742ce4f1d0a2572743c1ef084d3a161ab89de9b4700a403849d192f61ae44ed493f93a2144c4e9814d13c636bc6d185bf13b224fc741c21908512746727895d01ce0e6c1ca837b13a13a0670a8dae9cff1e045818610848b1ac41228a8a9cfb04d423485ee9cf716ac57b4e4f93a635241e589b293a7246c4e98e4f123534fe3278d3f08fd39a63a585f31cd21da2727ce4f0e8939e61458241059139de31d863f055d39d639185409ce71d2c3b44e7191062a3c2944e4f8aea15bc4eb854f029a393c4f14e6f888a10fc5ef4e6d83d2051a735c0e7009a05da734caa510ad3926724860c9ccf1f6c4274e65916e21346d74e21842e082464c8e209cc721e445b8be29cc30fcc1fa8af6979f144c2d98bce95d32ba43b44e5f8e9236ea459c8b30ed1397601380330595396e02682cc957307dc55c4e598652103a72bc6b117c530ae61588689cab22cc3b64e53973e2f8a728c0d10275393e28989d90b66329c3a48769116222dc45d8855109a393643784750a51392e3b288b30c1939263cc85469c8f1f0409d4e458b461da2721c5bb0f61390639b87c89c7f0d341644e0f9c1e1532710cb690841327e5708c9e9007201c401882f118a388271ec26b07252b9e6948ae70c212b561db83bb07da04bc56a87829c77349470ece1d0cb938e65738528988b0d946224e318e9e38c271bc5130a8d38d63a88d549c6711fc3368881104d38c63a88af69c5f044c1ca4e2d8a8e1c5c3364e2b8232150401581729c53172c29f4e2788b22fa2712c7170cad133632e84cd063b1c3c382831d0df5388e3878705063a32326a0c2511a8138862a487131761274e59089d29c3f15bc3a24e1d806e118215ac68d0c5e0ad270dc4690cd9385e3ac85cb0ee936a639a8bb698572a3c29542b590ae216c43b87d90fb6195424082b50ce12e1e3368889110a20bc46285470e263552096cc2b0ee5049e093800702592d165808da9193208245a284209603085c1aa84288db31d5c3b9414d960235244d98e17132e05345908b86829b274c6a489b31c2e265c0a68c250e8a329c23486d8950316d470c46d98a9e1dd43b985a31c3638744eb81010a2624fc2a385cf10ae1b645478a809c3b15bc2f0891b01ea24fa70dc5a30a9e38644eb856f170d3866289852b1c2a151a70bcd49136605343a28c250e7e153c3ba87250e6a168c1ca89dd194e039c29b89d70a2614ac424885519b2151c48d84690aee274a70aca8f10ad2e1e1e2891a829b05344eb85670e8905360a68b0195d627720a6cb010d5e1d142b889d3170e1a3431785130aa6053422185a31aff193c5abcb570a512e1e4ed86cd13bd05362a984690a2618bc2218c4f0c9e21d443e8855105a152c2a3847f090217c4278814d0c4615d448d4b01970e2c044eb4b879c2a1494289873f1afe1c7c5c34a818a26))) (q (q (ReplayFast.packedGroup 6 0x52e53b814b180635247618eeb078a2c7c77c8145139a1cfc39a8c251dae0d5c76f4eeb94ee052c6a48ec318063bac58f89a49dd705144d88c25132a17dc66c885510ce3bac1ab8ed69d97019422d849899b70a841dd41558abe0da466d41458abe0552070c0e10289336e07d85b319b5300e6a48c0298b32bac52d4c0394ee052c58c8ef683c30df420083b9076e0a7414c8efb06920d5405788ed03c231641744a77980624c40a58d49123229dc7658357184a1d142b5892915d63bcc776477b8ef6184a351c62f11021d2457b87930d621b9c35187e10cea3c1611582949e070fcc374877e9ddb17dc2a88ee910ce22c47818eed12693bce49388cf0ea63bcc0a64f038e9216cc3b44f0180ca3b9613a82ce9dc313442874db789ae1c3a6c4c513185707f42da8c2a96830de45a048fb823a23ea638c3f719d530c625c85e68f3303dc3cc4bcf81ee16fc6204bbf8eb60ddc1f2441b927a33cc20d8379113636dc47dc2710735106e49e8cf307260e541308db682971d146a4856b0ae223ec0a5841b0792270c4e088f78bee23da20dc14b11f61d142b58c0312522f3c20d8bbe82971cfc47d871f0e4a1d142b8856b0a9e35240a58c71180624d448c892907e2144c3ba8393072a168c13080e71ad614ac488885303fa30c2678c7531a6e0dbc6b14c718792270c4e089cd0bee07fc7708f0091f71cfc38f87250e8a15c42b58d4919e223ec63889f113f627bc6c489b49dc3168c3ba4c718e7e1c7c39287450ae215ac6a48c7114e629744e48a531b1317dc3ba839519b2168c0738e8099e324c4638891c91f71d142b8856b19e231c44f888fb13dd31c63a28aeb1a9231c2678c7450ae215ac52e88fb14a531c61ab8c4904c231c416684930e1a1c3c35286fb06521082638c2af064a1082624cc4d0e7d23ee3a2854f02ab17dc28988fb02aa05447728c4897c30c3c5f04c03963224aa20dc7490bee106c2d985511806106457448f783fe23ea20dc5f70e92106c1e481ff0ab231c447b89c1176e1c941cb812115d216ec49e4c718ab207fc2fb874904c209c46c489c1115631c41ba8cf09b1309c4130856b176e2c1c39188e111ba168c574441b8e9224a42b58bb7160e1c9448c83f11762230c5528d8904d6106a6c4c39702421da4672c5bb12212f3e3a48bcf12320fc46014bcf8aa23b846da48fb8ab216cc78048f78e921cdc5838db5176e153c2b880e711ee23ec5268513188216fc4a58d890216384247bc0e70e6e1d240ff85f7179e23dc672894891ef23dc0858e111b313c06308886710d221545478bdd029e36ba77fc4d708c93bf637286849d9f3b3c4614e659cca1da277dcc17083d336e66d838e9dcb38545ee4ed9883e0cac60b4ded918634ae552876491bb14fc29e810f08691e662df88dc873f0c84174414b865a3b6c1cf8ed904821d142a7856b0ae21e640a581a11a9234ac0a68ded08420fb4772873f04c21c941ca8d9918063622772c54f1dee3b9477cc9c1078a269277bc9a71deb0f144e14ee58b663b944ca80fb19b631fa6f6c32d1db61d142a78d2b029a37b44da89f113de3b961fb8c029bdb105c1e489c11806270a695cded1d8634ac130827106ee0e541e48ef49bdb37b4580842114662d62695cec304c209c41bb8d2a9bdb2c0421083ed16b237b451b4edb808a0124166414b9a92052a573c4010841052e3cc87450ae215ac2a7839f1db2052c4e089c3127a16cc28980f71db609cc13589c515ce25e276dc7450ae2270c3cc856b13820e7c2898d29109a22dc42987ff01ee16cc76c8241132a2f241c7414b8f321d142b8856b073e3b641e2814b134a269c49d85131a52212442a85f719b1052e3a285710ad6153c139826b029629344a58a5913121d24768c51301ee16fc72dc6b91885052e3a2854f18e2144c0a54c71929224e63a485f71da1052e2d98c71129a24e43a486b9029531c669488490e923ba2573c6b911bb1d2462147998e8a15c42b5854f073e1e6457383c911ba27c463889ee91bb2b9c3cc8ed9073e1d142b58571065a1cfc39287371dca1cd438f88dd04c209c41358421072a3bdc092877301ba100c1f486a705d123761e287450ae215ac2a788dd134a3b6c4d3893b0a2604d42fb8ef301ee07dc2a4814d10be0fdc1b7879f10120e9c0ab828b1cb52b9e3cc839f0e8a15ac2b8873f0e6e153c4e089c3127a144c2fb8ae69def108465c842903ba0892573c5b503ee2b9a3ccced9073e1d142b58571065a1cfc39287371dca1cd438f87991dbe3b0c1308271072a3bd6085889a9dbf1d142b889c30bee26fc470854f1de61dd42108429029a168c1f681ef1dbd1e6676c839f0e8a15ac2b8832d0e7e1c9439b8ee50e3e0f241e28ef5026a1d142b58775085206e41ca89a50a2615c44d3854f0bee15243cc8eea9deb3b0c13082711a5734ac1ca4eeb8e8a153c7764ee594ae29844e685130bee0f1466c89b110ae09841388a8f114634a4678895488372df448a439f9a9224643a2854f0ad624a42b8892b1dca24d47758aeb125e1cfc38f87250bee144c49388cf1db20cb41cf8753029a3bcc48e841b14ee1dd41ca85a301ce30ae61586109de710845ac840300d63bc61668eef973a0aba1cfc5f70a263ba44338bb1118623244178bdd073e1ee4317892d04e629dc48e8eed8eea10a42d181ef0c21) (ReplayFast.packedGroup 6 0x38ee033816c9c231cd471d44cd8d9e13326f8c7371be128360068a0c942b003c70844f9801e28520cbc00d032d12fe27584ef0d09074e2d987490ed222c45708d550aa2215428985f7116e213429488bb10de11d45d8831517ba074c273803f0c22183405a84bf09f110b62168ee69c1f156c7074ecb8aa23ba265ec4e519793b1e13a8eca99ff1d4c67f4e7d801a3b1a708c0111c2137762188ddc8f5707ec3d54a09870628225a6ceeb1699194e007865296d735245b54dc18aa639f23aac74b1b8107363aa81cc9a130dc468448b5800e22d216fc6c905bd065e3af819699ab0d2c66a4b1d8d1a2c72764cec9168d2dce0a48b7288a71b3c22949859aea2612456c09f1159379e2b48de69d4f3a9c4ba4d998d9a2e426bbc1211b3135ae0898d6a9aeb1b2c6bb4d718d8e35d2431c8631ae1338e5238ce291e30424478448d80961232454c04b115111c6025847088df012c23742df84ce0b7a6f5c5731bd53cd62c786049e67110c38f87730eea1abc2d18b571639399e317851308d2154c22186711cce14b2798c55308d2144c317868d0886195443a887d10aa20b43cd854b090214b4097804d01ce05ca797c72116e12b26564838e97fb01845fe82cf06320aba796c87310e93cae08b8271072d3ca61c686549e4f22044674f25818a01ba791c71f0e4a0f8a790c4570a813c7e28587049e3b1b2c3b94a9580a62a5278dc14702e93b86223825b0ca9379e3918de6930318bc3468650873f100c1f4823305d1065e0cb83850022001c25c8981073e0fa2765c45b1d963b843324f158702227a785c2a10e72382a1aac3551d813c2608f889e9de310041be83b699ab09b466a4edf95a6355276acd950592097c44f4ea787a226ba724c7570d8e1dca57aceeb15e938ee31d86811a3e12bc3528e3a88db012c2364e0d9d4e01c41654da386fa0a7420583b69a7f190c21d4d198bee392a68ac5e30eed017e1aa805f059d32ee4d783c5139531ce21084230686305a61fcc3d132a0f2c4ac4c3d878a0f444ad4b7381362dca5b5c7450e7e09cc7068721178a198432f853916d52f1600480271cba00d41678661063218ec1574b9f81ee307a5b9c9c9079227da473cb9f1761233e3468d148ca7004461f44c38d1a18bc68c43a389ee1852149c68d0c5e30f2148c62f0d1a0fc42ab85f7176211a446488c7105e1f6c2a6814f874619c204dcef102961d142a78cbb065a0d641a68d491d861cfc57587250e46368c4678bed038e053c020828b178a0904130827104e6026c491892f123a2464450892d08d20fc414983a305221a3431784c30ca6159c49488e70bdd194e572857a8987033c48f89250a9e10f4221844712521e2c2b3810f0f5a24ac2a184f70bee08042d18e490e2639fa04dcaeb0e8a3b7c78a8d3f1daa25e444d809b08863c2a04dcaeb1e2a34fc317868d08d21d142a78b730cda1b9c04d86bb0ca621fc43e87f1105a0bd4261847e81371cfc4db89bd15d63c5469f868d08d2010438f87450a9e0ac4374809b052a31cc11587ed05e61abc35c8773139931ce4158ad10166120465e8f0881371f7c3f28839013617ec28c8c7301653b562a783c911263b54785cae51e153b9e220844715153b56317868d088639f4473cefb0ca9233e47388e10792233a6d1c9ed124e0f244df414f9de23524761873f0e4a2bac65d834d06b21d142a7814b038e368c5e2824104e6053c4968923125e247448c868d0c5e11a41f88671110622244428877105e23140a9892b0ace346449441538bee2ec43898546829f153c76f8f1508d234fc346862f029e19c47858883111222142b38877105a20bc4628f0d0be617dc2a3854d0e2610c401f8153026a19543288483137a26d44bc84410d6613dc7818af6829f11a4221868d0c5e053a5e2cbc50595368e7788d491d862bac65d834516820aba0a7c14f0ce12cd61dd81e7076d053e4418889151e20bc59a814f0bdd32ee57587451de2052c6d185671daa13c42808cbb1a921cfc3908f1b1d873b0c773891c9e3709cc7068661006a118276ac70f1daa1c3265dc7451b46159c2a78ef10296352478d8edf1e163c5465d8d3f93e60f244e24cbb888611a4346862f1a7e38cc3578cba9e37248c494892d125e3c6c22184690d1a18bc3728d3f0d5e1c1a78dc923125224b4497844308d21a343178e329b47052c6a48da29de3052c1ab874515d635245428da39b461c1c38684d10a1602847784da39daa1c3c78d80a1064e368a78dc6fb095e142c778c0c51de13b5635286fd0df63b540508da397a2368c1644f198e921df278bc7070e1a1344064850a950b0d5c78b82c9059a00a403880a1150a142437d86a50e1d3c5e1ab8ed50c4214242138325055e00240388b9c9da71c3c769870c9e2b27d41e489c68f670dbc317829105aa092433887b311053c4e2a58f11905e1f4a787c5130b7e03dc6214f0d93860f244f84f0b93820f244f74c31895e30c2784c1530a993c1e29187329df720bc43e4e0f88d204d4707866c9b8f1dac45b884d10f2371a77cc257071d3bde28f8ef30e620e5a779c26104e210e2601cbf508be300c31e85df0b9a002a776c5410a7e13542314eeb808e01241dd4edf93d20f244dd4d95859200a41664c3f86fe30fa41bc37f106d300e5fa811f0e5a150a58fc51f01b6150a53bcd950a95)) (q (ReplayFast.packedGroup 6 0x272a201c403001e0b744908e828807100c00781ad0012004416e823712420c0413288e7036a1d8c47681c502520cfc0d98285190b27244d683c312e50c36189830d057d2ebe461877e91db33242f24403801e002447382dd124206cc11b830104ca0a140d683050d5e23b41c181b50432084c60b8403199a0f8438f874701c20efc4d68baf126236ec5294baf9bbe25b236ec2dd046e0c14007800911ce3a5c50442df9d6226641e38994836b08dc16e800f0012239c0da82df060e0c14132825f06821b744b1875b139a26c41e18976836b003c00488e7175e06d45394c3b8e6e3bc25dcc4db03812ebe5398af18eb61dca55fc0fb12650b7e0da8f3a846f003c00488e701120b7c50441b3853632120d6c1b305ba003c00488e7046e28241f08089031206b4364897493730d044b946c9801e321c1a58bae835b0b7411b83e103123334007800911ce282439481b3035a26e41a08a70835b06cc666800f0012239c504838305ba0f840c480890e3e06b436483b7046229c41a083008d93272c1e38c3b13f108de1c18abf05be08dc36483df0dba06cc5384237801e002447382dd05be06cc1c18abf158208dc1428a70943327dc1e389c88823099c20883068dbb0e0c16e83e307d2078c16f800f0012239c1a0823705091b2616e800f0012239c0e088eb0bbe0052208c6c90db90bfe4b689c3078e27c216fc2dd001e002447383830112021400a8b590c8a23ac3ae81e31772104474d832905fe1ab211bc2dd001e0024473838304be321c50c8089002a19144758e9b03c602ba0dac6df0d9600520d9c73f07062afc16e800f0012239c391871f0e6e06d41f183e90ade15ac0f18e9705be08dc72f8af1050a06dc0d98542850b0c1436b828495e32bc44b94e5f80122e7464380b900e12afe1328abe85bf099c16f8b6f0dbb1b7400a4ddf8786270a578c73712622aee1e589c8836b0b74007800911ce0e0c55d8e5f002a282432288eb0eba0fb40f187330e6e18146ef8e971eb23d24182824104ca1b2c3628c871eb206d421e87350e6e3d342ea8af1035a18927a6cf55060a1abc4b98f4d0e92299432c887515c23d6c1e18bb1134d3d6e5d889c29eb306dc0d9853e9d2f0c6c74b4f5592e629943478a6a9e9b26c41e189cc9e930b741c1800f1d360c0474bc921082106d629e81b50a81377e22b8f4895770b74007800911ce0e0c6ef8e9704ce18fc74d8f4908ba005436488eb060e078c55d4f498c7e099c29e86630bbe1b2400a4e979bbe0b74007800911ce3bb411b853d0bbe06d4619c8eb002908de16e8383001e002423184d709aa13646198305046e2b0418d892103820f7c0f187330e6e10426efc2dd001e00244738ccd14120f846ef85df0112062408a853d09ae30cc182825f06822da44fb8e9712e53c7e532869314553a5e1e989309cbf11442ef853c91db08c411c82a5143223b272dc57708d9371e3b984db0ee9317602a8c5c9a7306fc0e180bb01192ece1bb83949403172c2ee8d2c91cf06443af8a01176503ae0758d0485cf0b9c4e444d38bee39fa173c9bf09a6085c4708dc716b226cc3a98c1706520fb410c89c304122f9417387070d5e34e44e688e70ecd134638684d10e0d371e26988e1137e08245f2842089a7373c2698d8786b610a2269c8e1137e134c4d98b590845134e21489bf11c21d4c6c3897905ce0cb41ab8be512b6108c0f181c100ee00b404684d909be134c68a89cd1ba2371c4e24dd18d72093c3f74dc79c4619726c3c2e7037e361c0f184229b0f23844df8be50851349e1bc8d868bb31e0418a877c85cf17644ca82e713961aae67383948bb31aac2ec8e971382272c7a98dc71a4d1e860bc87a09b8f2dfc0e989c299871ae42218dc68d573a5c2d185d50bbe3d6c4e189cb19861d243d886ab11620d5c1a88ae11ba21c8439a89c71aaa3d2437289c50d822f0478f4dd19546349e61e891899870d6c355c4290bb33a5c47089bf182e08245f28219138606c410b85a30bb21aac4d98b7711622b8469384208d572d6417283e08bb3176474b42e79e9a27342ec84b9095e273472d89951cbe3d544bc80e70b461aac2f2811f021a14ec44d823305ce2bf44d98f5913891aae72f86ab0d4e330c72d8f55037223844df842908460d5c5ac8dd1136517667ad89c103a6270c2e485d91a593d4e1ab84289cb73d544bc81b901ce168c72d4e5f9eaa25e40dc80e70b463d4c72dc11d0242044c085891911363d344e589cd138223844df8e990852108c4e28be5080a1ae47018e5b1cbd3d861ab895a9cb72c6474c89bb138a144c2ad8e5a9ea73d5447089bf1ea60d5c1a3835b11da26cc6e88e979e9a27326e8c9951d2e039c2d18dd118fd3d6635c82571eb123ae3ae88ea9ebf1ae43a4876a9ebb1b0432f4f4d8b9e178c7a686d91a593d6e2ef85cd1a593d3626d8f4c9eb31d3463f88510ed53d5e1f683d89eab0d447a9c1b908513d463af819107c9332e3538cca9e9f173c3ba4f4d8b9e1b0c6964f4b8d861dca7a4c62f12b625e43478dd29e8f16ec0fe85f70aae39fa7a2c5bf0a26154c6204f438e6e30527a0cb35076e08fc190840e8ec31e4425b84b50ec13cfe36786c11af53cf61328277114532161c1864304be321279dc6d70d8a35ea79cc1e503753cde3ae86a707d53ba66eb865c9dcf2f0422b856d1bad) (ReplayFast.packedGroup 6 0x28c73e4a3f8146300a51dc0a31c4128de0518e8c9467028c60b4a2181462e9250cc0a317dd28360518bec9413028c6ac49ed8146353a005c0a30015004e051801293ab028c67749bf814628324dcc0a316d10cf6051833c89f3028c27c40158146005219fc0a3067d268e0518c9892d3028c560496381463252493c0a3173524860518b4c91e7028c5f248eb81462a32473c0a3158522d60518ab29133028c5ac40af814602ba41ec63b0da22f02401c1bb038a16540cf473d887a151237cc53d006a14fa37ac5cb0bba338a36ec53d0a7e2e0c6f246c99522193a323c0c501960b32322c5990e6516363ab875919c5148e01a849689df116c21a44ed94aa254c2f08a7489d71844260861489d30df41dd44bf86ea30a2259c5f7100512c621f8528895330a471e86e0892309c4183441188d2151a1cfc39f07c9038607083b48807084c20f43df8226212a1b1c26904fa0d7628f84388683144c2fb8c2a86730ddc61b4307822e0e6a17bc23115e90b1611c82aa8523110c28985f708d20ad42a3423f825e1532051ca4309de13a40518704846f04fc1dd422386ee38ba056c121109502ae6908df71095028e5238237148612c425980a31476341c79f8d49137e1d140568a3303a628dc5bf80aa815b15bc055c3cb124d028e11b80ab0c9212cc25486e305621abc27580a309d235244df80ad147e1a3c1478c250e8a1cfc39283c313461dd41ca83930a6e00cc1768a331dfe0a1466b40ad89d602b427787350d0212fc32182aa815708dc52184b11aea3cec0558aeb147d02ae357868f0c5e02ac3928737137e0a3c11f822314420f2c23489270ce2220c43b8d411302268c1208bca84470ac411183c31872268a11fc737137e19243578a33050a2884764823f0aee268c1e28926850b18bc2348b79163908fe39284e909de1c3417e839281571a3c3a482b1047e268c17b89ed01562884611873d124e28dc0ff82231466157c6d585b3137e17dc6ea422389d6028c274856b092a2d1c22c806e81570bdc4f6823f1346199c3a4864905620b1451980ab146e088c14889be844723cc2598d2106ea0a14323827704ca2b9421c8732815702ac05184e909da30542b386231132175411142c58d1e2c7422182c510fa28dc4168c15124e015c2b08d4285ef13a427783510e190b162d98b5116390a163958d2104ee09941ca88b5107908f619c841c846f290c4b48237069a323a11bc969148e08f452184e909de2c2464789ed05821cfc3928285046d08f6521823d096612a437182c506b90bae1398e4e858b291c18389ed0e4235244df83c1134609cc2018660847b290c25f8a3f047a12c42598d0705ee275418389ed068226fc1b7835d0e4a1c7c3ba8a470ea6323c17586cd09d613a43a2854f07260e54162827101ce14dc5198eff113a12642218a2086bb1cfc5234341860e27b41ae82eb06ea0e545a08393077600cc1a0435d8e6e291a1a0c0db10790bde055875b05ee268c1bb83e90eea2ffc1ca42f789d213bc1428b0913d90bae4d1828586c63524523423d948612c405684b3050a35d417582e91bfa08f411982f712d20d045238c3b137e0f0c11b4341815a028c27484ef06b90bde27484ef161227b45238d49137e2d041e089a2850b290c25984a9050a0bdc3718a47096602b41748dfd04660d0405184e909de2bf41ef89a308060d761ae870c88070b2c5b584910e890f7e4f68d4906c70f044df4341860e25a45238c3b137e3a641e189a2860f0d5c64742f794860bdc64742ed82d2009c037428585a202b425989d505da0bac11e823304720bdc14284bf147d0a16368823714960da451d874d0d5e0b244b483c31a8226fc52388750e6e203c7ab83b6846f0e4c4d141c39d0233620dacb0116b231ca0d9cbb708d906c659a8da3015d04a60d88aeb025106c61c18b8b025206c44d74129801e0b7411b8129036a258c0d983410dae0c120d9c23705ba06d44b186c9025212bc37a81c3036625ca0e1c401038506d6094800f05ba08dc0da8921190e0c1418086d704ca32120e1c2dd046e003c490830104623b620dac129001e0b7411b81b5050a070c560836304be1b24183818917710d8e11b82dd025206d44b986d7060e0994759895883870b7464381c2850b06d4094800f05ba08dc1f081890d9226e40e1c3050dae25ca0dac2dd001e070c0da83e103120d0450c41c385ba08dc0e18300836706cc4fb41b5801e04a416e8237036a0c1c0e1c26505bd06d615886d706c63a5a094c00f0012239c16e8237002a282432288eb0eba06240da83050d5a0d0418d86f9036a0b74007800911ce0054475818902521b720dac00f0012239c00a86c5046e0b7447581890d9225cc0da841114ca1abc0e189ad036229ac11fce631a81070e11b82dd001e0024473801511d60624504864504ca16347a441b3879a0f1c4d6858d139106c620181b31d6604a616e8963001e04a41a087390e7e29c20d6c7390e7d04a614281b107060b7432182a7047e099439c8963035a08dc007800911ce004429187331cbe102c1ef80af0386084409441b185ba003c00488e7199206c4619428585ba08dc182800f0012239c1428cc9002a1a946c84285801e002447382dd0706190c153823f04ca06cc11b8285060a070472f83df172a364272fc7391bbf0a9c1db48ed8786)))) (q (q (q (ReplayFast.packedGroup 6 0x1b94374885f10b6215440f87ff0fb21f6c433841d1f22184430a84eb065a168c2788001894e1e243f987e50f460cec0eb867100020a540738247071d075e34687090d9a299a000c39d0ce20a2c14a83bb00021c8c02c8c3482f707f42fb84690a9a217c42a886714fa3e4430884eb02f60fd41d1417b8ffe207c3c08bd70f0610743a786e9094e2bdc41a87f303ae05ec19d81a5071e091c12a878e87470fcc57b8e310dce35520e7c5f70a9e0e740a481a115de27843a983ef1a6e0da446588c9102a20bc1ed854d0be6034c0e78185166204ea100c6e715ee08041d147c587da1e1e17287c518750ebe21c878685cb019c108816c85c73dfc2928f990a9e3e0403683af025e011c09f814102ba05842fb8f6b17ba254c56888c51a6e27841be875b13fe02bc14e840b07c60b8c18b82e5113e0b1c6438d1293ff29c4262c06d141a27fc5ce8cf9059d0ebe7cc8f8100da14940d6854f1c4226bc522890914da17dc2898f6b12a60ebc0b680e7020a044444f8b5307da3eac4f0875306d234dc7be88cb11861ffc40a8a8f0f720e3c1ed8b751aa61314069802117bd3eae5a9829912162eb420680af1ecf320c53843af921601b4108820718760ebc4b482cc9c433e647c0806d0a4a06b42a78a45121229b42fb85131ed6254c710836507020dfc1be8b4d13c20064088875307de34dc7be8fab1196230c2d885a5102a1ee41ed80d317bd38861dd8f670532388261dcb4518760ed27d5c89f13c201843a983ef02da07bc73f4f999f5635247cc4fa78c5e110c5ab86549f33297c7d381ad1f5e1cdc7d885770a9e3e642fb83df03a629bc51789551f4311a40fe85b510b23e327ccc5770e6e153c1ef8f9913c21d4c1f785f71a6e23244178f8d1f4207f476e4faf9f4e3ebc7d9ca550236212a7d8c375072a0e4c0838117023605744558231180d3ebe7d383750a9e0f7c4a985f70a260e547d6c0e718553e661ba83950726057460382311f313e9e7d38fab9a9227e25d7c6350dce1ee45d74fa79f4e35244d74fa983a626c215ac44305693e9e1e68d4912e925264a9856f12913e9657785789f471764308860d039602d41014e479c8e35127d0c94f08d225127cfc71f0ee93e7620583b5063e0f8a6a1c0451a85200e40181e303753e6e19486829f330dd4775875b1096041c08b8790955316d40808aa89f2f04444474f958bee0a8439c8bb10efa0fb43728f93876e1cbc3414f9183f60e8a0f8c1f103f21e4a7c6c5f71c6d00fe01f80430bdd3e0e1b6813a9d7b135475e4ebf9a6e278a60cc7391d7d149e2218877151e149c60c4ebd9b321b3423080371a4906b675e83750e72153c0d68a5f13f23e0c4a981fd1f1a2c4c2fb85b50c22219c42a8bdd025e301c1538f8f9f0a0e527c6cebd035a3e2e1ba8f81187229527c4c09f03ba05b47c3c02900e53e160838117113d3e0e1ef8ebc9f0314942bc4f7f83a629d271cc5f70a26074c4aa8a2f14d207f42da84431c7218427a3c7491e8d3df62fb8ceb15a62f727b7c87b0cb13af67b78aeb121627e475e856d1ef711b45388f7985421ce4343872f07762cd40b18a829d7b2bac52f854f1d7a3dde4a985f71ed53af6575890b0af201b47bb8a830282081c75e816c9eef2bac5384f6f835a3dba7bac7491e893d264b589370bee3d227b9c5d910661df27b8c1d313f5393628988c311922a3c4178e4c9ecf05847b34f6f935e27e47b6c3cd12e93dae4d78a551e93144c7a44f69831a06ea75ec739020a04445a68ebd113d3d9e10889209b870984138889e9b17362c6e14f6585420dd432182611e813c265a083951e120e4a6acc6431ab13d8e014803709312de60088b789eb7043c09187909eb301340b64f57890202cc02c4f4d80c20b1a7a4c10118553cfe2ee8e809e7700d43304e81801600547404f1588fe02cc27d4be988be2fa21dec2a107793c26019889e9dfb0d6c3874ed985420ef41664ddf969a377c44f4ec988be09ec3314025804a05b2758c21b041602ba754c5411d3700ac77646d793221b5c3628ce29d2f1b3c3608ce29d1b321c4a94e8384ea098c44f4b8d84de2e32740c013114139f603380ae9cc708440574e2182da37de0888cef820a227a541ca0d1505335648583bb076a33bc5a64bb599aa0d2c5da889e8f9b20dc1db889f0e62397422c854086a70d4c10887cc9bcb032c3834dd5842a254a6d5c5d119c53566153868697270a645c9408384ea020c01c4d4f8aa2155c511405d80ba05da6a1c069015d33be0308eb702e625a401982c699af168c2dd853f022a254a64ccaa50f6132562338efc9927367c3d84c8f821a3c22643c5cf0bc6338a0f0c1e100923bc2642c72f05421a1c6ca8c1698e717746014c3b853a02ba619cbef0cc1305e1c08ea89807004c005801511492fee005827e97df117c22e8bed89762f96009801508692ee62d18b76974b004c00a800b110d2e6e31f8732972b17342ef8ce297171dd46e385cb19c52de61538af496d311642a24b59802a20fa5a6c37f1e292d1e36984ff0e092d16023804907692bf651d89ec958704bc560c28b07da0ed235fc23105551a6634c86be836b06d44b2868d12e106d6349868f1451028e05181b48363028c0d84129814604a2559c0a319252a360518bfa877b028c1de4a4b814631ca523c0a31689078605181e09487) (ReplayFast.packedGroup 6 0x2d34516892708d20fb42a68ad30fb9054e53a8095028204fc09781d314aa17dc4858211015e368c4f08d37119220bc2a68a7108d205ec516409583a62954485808302a6073c39188c313c2335c5528b76810704540b9817105ca018449087311bb61502000c9f9010603543f980010e7213a415089af19aa254c09f85f703fa131404a8557145a01b43e68b81059a0fb4120832d12d210740bb881b103a039c57087f717ae0e3a04ac5f70e720a8466a813f025e025443386110b460e8c1db8ddf0e621be21d1c6110b461ce41508cd502820e8c033815b015e2ea47cd43a3950629c204ac5f710aa2b842a487131f29020e06a87f300021ce427482a10ec6068466a812f027e05040418a5509da04543ea8aef17521cc43418e59076d020e2fb82a10e72144c2a8854915a2231469b89e106fa06c456a806704221b940bb8683022234fa000c7f301aa020c39184710746242c4d78a6d12a617dc2628001145a025409f8141044f29c40bdc06d175902560368b251c5605d444f8b5303ba33e411340019212285c52282b1073a05242ab809502f600044f04bad941a2f9c5d644ef80da0eae22b849a8747020c39187f301aa1f541d184ef135e29b452a862f0a26344c485806d0e3e1c941d583b1178f1dd43b98ccb190d2e4e50682cc89df353c5368a2d14aa17dc34684690886144c0eb88490a52168c7cf43a388e21fcc06a83a300da36244858a6709362e4c27743a381aa020c39187d51a9e29b45338d5307452af6230865c8fab045463043ab8e3e1c945e381751f3a398a041c0d50fe62af403680830faa11c4274895303fa388409f81411c8e27841f78d371196207c20e832d075629c2723c4e91b4602bc67cccf914e138860368b6302e62c946b1c119113d0eae1d58bad973a2d7a3eac5f7098b29542a887d481071fcc55e808309d203545d689af00da36245368a550c5e144c2628d1393c21d4c1b48d631a6d13161be8da30eb62f1c53880af0422131255ec7f3073a05244d78abd1c42344a55ec7f3010603542748abd01aa2eb255ec9af1a9e29b45168a5507463cc41be8da30eb629c41208257178e28344c880af0daa2af2041c7f309d203540418e4708e2299c0368b93093a126c22d8b5f1bb604fc0ba80c91241391e3f989af1a260e740a48e219c42291450b890914da28b44f089530aae0252710c2b1148a285c4848a6d145a254c2ab817b000304bc0004d139a9e3dda041c7f309d203546898a6700da36245c98b5f022211c4747808289d3011c02480a5014e2d14274840e9b1304fc08281729a27299c06a87f314e2344c6c481150bc228fc29f88e317521cc428f8b891dd6098c3c84d8994da353c1d1ca2d14aa0e8c4f04d538eb61dd43b985cf1ae1344e1be8da30eb63bac5e380af141a019c1088b9d059e05d413a813f0f212b8e2a88ae2847f22c40ebc855047e075a67cc50709391fce06a8b070fe530d609f8b0e975b04542f088e30ee91fce52f89f90fe625d45d6811b11e12eb642588f096eb09f41348171166304fc44f4ac18c5e1a3c6e64a8188ae12523f9c7f301ce29542fb85510a2627fc1ef8c2b12a527fe4ba88f1879a26ba3f9cf6d0fbf212c4d747d59ed6254a3e2c7bb10251e8e28d80d10a950eae0a0806d141a0b3416783ad07563d8c28389268e3b1f6c38e478782022a022d4c99f134a24ec2fb8fa081ab352406a43a39a6e11a4464882f1f190cee172837d175a1e1c2068eeb015d035606a8a5e8107116c0418ec7141a3c02185c78b0fbe0a520ebcae103ad035606a89f885c7074c52a420184c209c445540d581aa08047cc42559f0a0e5a100c54f1f1615b42fb83df0401091e4aa8a69185609cc07383968403212c5a080e7020e045c4388d891155035606a89f883af215444085470e261c5c3c08ac10ce106b6030811105ca05b410380ae81ab3e6415881ad0a9e0b8c4d78a45142e24245368b13145a11a42fb80d5025e153442b885515a22a9443388c51a6e27840bd89531f4a29d43a48be30f6231f478c8f030992169c1fa820082f711a42fb854d15a223140bd40d594aa17dc0d68a6d162628b4234890b142e29147cc854f01aa29d43a48ea312a6054c46588c311922054552882f17c61ec42a685f30a8e132438d81cf13c20fbc6c541cf822a0b945d68787081a02ba0a9c1150bee34dc63e87c513c1035652a81ad14da2c4c51684691212285c5228f990a9e0e740a481cf1292025400089e0812b07f42fb84690ea60fbc69b83691cfe232c46488c70b7216a440f8815105e21bc3ed841d07b615342a38f9102fa034c38b8152800307f42fb8469121229141ce814906fa2eb406a88cb1192231c40f87ff105a20bc43787db0a9a17cc2a38f910c221854275871b0e2e146c2d184f1000210741fa8e46800329c4234890b1212285c52282b1073a05241968153012a071c057806703ae1b94373800083af11a43ea867482a704ec3df87c310720f9c373830b0ce903565d6837d14e217dc234890b1212285c52282b1073a05240bd815307da0fd41f98b53076a0ee4145872101aa1f0c1f380b11f2202bc43388f11102227c4678a6704ea2e2206ac4691ca204ec06a851b0a8e217c42d87ff0fb60e3c46782411712299a0a9c1fd14e217dc2348a17148a0e743c08bd70f06054c388874f0ea2)) (q (ReplayFast.packedGroup 6 0x3662678c3cf19e2080475a8d01813624c267cce890eea1dcc2e786c31d0133c610083cf126533ae089839a99af09f41cd436388ae2fdc1b1854097fb0464588481d80122ff2100c2010392207463989a6829f11a4346862f0f723c4c441814e99970dec083839698e72d042488c61965a22924f9cc8908c11c76317871c903b000410089c3078227c2123cf4b14b908061008e1f048d1f3e28e8e28848f091c4fc46a184e638122d2c9af060f0f044e542478402387c123841b0391091e1008e1f07822072100c24703920c1c10089a4860f091c4f7800107822702123c3071ee227cc59089f3060e31cc6a781d318c207244d885130bee28bc5248a1b07e2091c0a68ebf0ea60dbc7be8cf11196393409b8139102a16d42d28bd907b61a840c287cf1a2d091e28985f704460ddc71c8649048d29e653c88b698e70c1c1e08c618002332a53cc879109a389429449f3860e3dfa4f4c0e7073513b64d7826b0736044c4a9441b977626ba183c41b060e07244f7820107822692183c3070a9e13b2183c745060d13b627683070aee27a428989f715d6288439f89f513e616a63468f3289db154420d83f1060e07242768b41165a12442d483c710e116a66738e2e89db106c18384ed07821d140d085770b52335a276c41b060e0f0449d8c2509d90c1e4fc81c9177629e420d420196822cb44558201060d2eee5a08f8507360e541bd8dc281e303c46ce45b1819e227a20dc1c9000226d44e0881d0b622654639841b044e1d142a783c78bee0f1a2d8c81d000216c44bc87451382153c2bb89bb18c2271412b8bba98c328844e44bbb88862bac4e3862f08d21a3432a8efb1f1916c600081c9103a16c43a24b8d9d1e051c0b945b1938226d44de89b711be153c2bb89bb0bee144c5c689c5177605343a983691a6e230c7268a8f0f7216c42d28c1b020603c46c94b8d98c21c9c5c64c7386ee2d041ca8f2b020e226a615c26104e2226a463c8c9118e2f6e41787db12bb155c348846912b92eb6398851f06ba0e5a592ca1b0e92359a0cdc3e303360fa226bc4d70dc12b8e22d8664878f16d40fe83c693cb20ac05949cf81e23412472caa51c8507260e48bac8337078c0cd41c983921d123f9c75b06ee0e541f18393020e045c119889a8fab2c144e34783822e3582364cb251a0513b64d684799d121dd43b985cf0d86340223bc28f17b50e8e59b80370935094e12984ec861b09a413e888685ff172c63942df851e0a4a0e4c7f300020bfc364854f00020b7c4da895f13de25044fc857713d21f544cc8ae30bee16d447289e513d639341d18ceb17621e0c4248853109a273c42a87eb10d60ddc7c68bdd0c1a3e441c981c909e611dc23c8241061a38c2571c3ed07ee273c7b883770eb60e541c983e3020e045c11988928fab3abc4af43a38a2617dc2da8e4d19d6273c554852b0746266216fc6c90a9e000416f895b12d624dc1f885b503fa25d47a489590bee0f1e2898e7f0ea630ac0a683a381ce2eca16fc6c9000233e472d85770a9e0f1c16f89c1127a26ec2fb8ae310ce21a442a8ae1151e3e3469b8469029a271c1bb87d5072a0e8c4e24cf980022caa40ec00113951b2636487f38ade2eb219cc33913c100c601884628d93000417f81a10a9e00040a48bad0aee3acc3f989eb11ca26d44f789e9133217dc08986c913f61d242d98ecb1c9a219c7d146c993d227bc364895e8fe700045d685770a9e1fcc16f83c70226270466585f7137627044de89b703420e541b2872b06ee31840a68227138a1d4c69b8f7d0d26110c46588c51c9a20546d385b10b4a362a3f9c95b12d60fc457589650fe620744bb46c999e60e541cd872b06ee0de44e7889307ee09f436489f28fab1cd43ea4cd795d626aa364c6930d91332e0e989cc98c32724366877297771d6c59d89c8975b00045abc975165727e41e389ca964b178c6b74aef8d2228b256dc7730eea1abc2d18b571d152b563438681046237224d9c27d114920c61bb8ada903b25944b9897108d23e3456888c517621d1c3fbc7751b8e1dcc2e786c31ab91fce2fb85b31c9a1f72364c4430a2617dc3ba87730b461abc72685291762213c38886c88fab18ec6e58687001208c45dd47cd8db62bc2389ce9d14e113b62268654898b262c221898286bb09f41348860844f0fc41f789b2842309f4134889e81ab3bb401b8540800303545838000839f0dd41ae8095044d00064fc800106ea1fcc06a8211039e0d760368061008a046c1cb826104e60d7477641cf8fe600041ba8b2b039e297a108c00106ea1fcc06a8095044e08421d1c0e71835089e08d8173072e3cac02382611de610d42a0421181aa1fcc0008a5f012a073e0bd85f706ea370c52a83df12a60e5c2898fac82f7154452a415384e60e5c08b8b70812b041c09f81728003352452f89f900021fcc06a890b14ea1d2404a8739054233540a081d31f2a29544618aa50f62390c2d18953022a15145d486830d0e11b424382cd106205da04aca7514da11c42fb809512a607f472185bb1d4622ec2ab886f145a184c03684f10939025653a81d314aa242c04a813f0282054c2ab82271459054e53a8095025e074c52a81150bee1d240a9872319ae1ec457488b103de21540bb854d00da11a4516415394ea025409781d314aa04542fb890b02a605dc030806700da) (ReplayFast.packedGroup 6 0x2e4c538433d876a04fc4ff89e109f20cf4136889e8767144c2a984690bde215c5478a71178e254c080852b1836168c6bc8a6686c338c44d7419387da0fbc4f0837d1c6227fc5a28cc705160a64150829d08e2239c1b08a7514da28b40c980e707e60ecc1618033166205d21d9c52314ce2d1440888f1124d064e1508a6d08d2154c5a2829d11ce0a64145837d0326227c030816d025e0ecc2f7892710b61f6c4678a6704ea23c653886cd15350fce3ad8cc7168a27fc14c829d054211c41b08a2d14da0a2c292837d01ce05741dc87210a46299c408803307e609bc06e83eb1bfa12bc3538abc9023148c533872110172e2453845238d1a399a1b0c8e713fe15cc0368e9102ee05d405780db0a0a148c44f422d81ae0fc46638415045a0d2e7618b7f13950b5e7978742845b0fbc06b89e107da331c29282d706fa105c1b0834b076e0ed438f8739027e11c41d1822d113d0e8e12089ff005209b413a87d50ae60e8a3eaca6d145a26445338b7d0d7221ec4c043f38066227c1198f2286970d8406b82d7082e0fbc4f083ed13fe0df45a28419198e08c414e82c30582239c1a5816d03260ecc44f8927005e250c2848a7086c3035c16b841707de27841f689ff0a2623c41be8b450e9210641fa83f307e2331c1b087f305320a8414e88e70326227c00c806102da05dc09783b30a9e15cc49387d50162285c4848a4514da28b46a2846913ce17bc78988570c6a2a945f18769099239ea3f9c9ff13c20df45a283b7076a1c8409f81410fde0184033889f1d7202ba3f7c9ff058e2834538433d876a050409f89ff13c213e419e8f4d113d1f561f6880a83270df45a2813f077205b4391806701ca064c057436193fe27841be8b45082a0d2c1db83b50e3e243c0a0815d02b2056c1f18bff058e0c5c19e8a0d06c2032c315434b81ce27fc14c8df7168a27fc14e88e70a260df43a489530b7e3dd43b48c41145a22f42a7806d0fa205d474881ab027e2e9c05787d500ee37f41a5850519211f5625c875d197d105e5bf8cc685af035c113c415122e3ad40c0cd011265035e1f883ed01ae060411389190fe627320c0c0d707de0fb466383751a4206047a189e106ea0e5453a8f850eb608b611983e28303246c49a8bb30eb62efc01983e301ba08cc45040d79022105c1f88cc70e92358471c822711be26f44db818112b6035c120827318562714067810716fa1ae445e87ef0fe201dc179822d127a08547b4422d8e920fd41f985bf00fe020403d8d450f1e18cc16b822d15ee145456640d787e210644e5822706ee035c1cb4181998e10545bf8b2a81af1d241f88227044624f42df8769117a1f446638575136e26f446f83f507e6039c08b8107035206ac44d807f010201ec1148d450f1e145c0c080d715ee2b3431a87d49c7335844088419198e3994690884b198e3d0c59681131c72398c5a089369d13370c4ba4e6587da2cb41ba841707de278469082411e8608445338b7d0d7222f445b87f110f20bcc56082d114da1ce41dc83df174d398e49b827110e10d76139835c901729144054d338c5e1a3c6994e5f9bd629c2723cb45124e019c10e817690172d14484897507aa249c40580b107cd38e63a485bf0ed222f43e88a451212285c1ba83f507e60fb40738f85035606a41148e5f00fe020403d8a6d1a8a1ed43c785170302035c41d8635159938c67a18cc6985f1ce46174d618a4a0fbc48d83f112320fb4591893306ee1cdc66f884b076e036c0198d61024920461f883ef07da331c20a88111c6238e4595822712f237ec4ad4e399c72348242ece4704d60984138885c9c8f255c13b826510c138e64c882651f0a212a718ccc707da0fbc1f88933102305341bb8395072600cc4088b2d0aea2c1c44d826512f120460198919122a337c13280db11410bc63a48811154a2f6417887669c5703dc7324cc78682331c4b684150402389652f8ded81362972663c341082a08041e9892a977b09a45de4a7994f226ba2fac86f0be929e6663891691ef33dc4a94341882a14941a088f7040229e449a83d312ee344e04d8a7291ef105429288f71a2536663a4870d0e1e1b943578ded0efd344e1a082011a2535864258d21046235aa663c3d31ac12a9e04d895894f30d047bf43c7888629e43b24341878e0d047128d491e1913760a683750eb62efc6cc83e28647332426e8cc706462a9a714c3d312d938961a08a5e9c4309c413080169b9701ec0d54341878e0d046e4c3c907a635246ce4d679ace00526cecb7312b5366642580dd1b311fde4b987f7126d366639b8d2109d200cc11987909b17042c08e80169adf04744304cf1926e255c4b98b3b0daa1ddc3ac87570bc63572364cb4107360e54138826b06f621721a0c3c70abe1b241a089528d9333c41e386c9079233cc4e583751e111b26364897499e319bc10086c919e235864ac809b13591b261e983c6868303dc1a04479935a1b2423c4cf18cde26ba64dcd0112250f1e100866f122e24ac4988cf11ac235bc4888c9b078d35be67c8ce90bc6359e36987769ac30fb41f889190e6e0dd466f83b7072a0e4c06d82310066228269fc75b001a1dcc3ba8dc705f21b2c344801299e30804499466f840233c469f4311862219ba6a9c6e50e111ea63d488469a7f24741c38eb51dc6026c4fc4d1383a624d2682cd791d7a))) (q (q (ReplayFast.packedGroup 6 0x14b427d801b0f520162253c1a706c20e7406b885515c2075c2f7877f0bfa04bc3738b6302da20e4030840f8f7e227c067813a87ab0e8c1318b4d113e04fc0b682c307750e3603e836108d2144c2a787491212285c0d380d7116222dc407885515c2075c415884d0bde3c0c3bf85fb0bfa1b9c19d80b30a5216f465e433b825e26bc5228909142e0e74222843f107220d43df89e71ca204ec7a280d312a60f6c0ae833b13c10e2603e8cc708d2153c4d78749148a285c3038a670c5e1a34221891b0eaa1ac435b88390f7e210c19988271e290cce289839d10aa075c43985ef0bfa3e0a15ec8b1116e21cc4268c8a82bb0574088810516c6227a0c9cf31071a064a11ec1051f2d069e03e83611c6227fa0c9c389113901f61b08cc7082a01f411e80d706c201f40c98cc7082a069c15e873909d20c5c5168333062e1ce41ba8337072e0aa411b821086670c5c08382111a410c5e2ba8b04857b29b46de8a28834f035c1b0807d057a064c1ba8cc7082a0c5c39c84e9182a28b453a81a7072e0cdc15483b707760ca409f83331b22227a199ccc700c600dc72f41a786ea1ce420a8113022e041c7c28ddf18320a9c3218141034e08cc199840f06523642199c75b1062066c2ce83e8834f0dd40d343179e8629b215ec0d706c201f40c982bd198e1ce4199831710950ece13b8265113d0cde2b988e702e205dc0a08d42866730544ba43178226331c3a48d2104820c5c6ab8a17121229145338f8512a609945628991116222f435c83331ba22b843f8808100f631f43bf82f30bf617f45f043179a9228b215eccc714da2c645144193998e064c20a823d86ea3d0c536873905420eec09f8dc310962c8c7b28f84832711cc1ba8cc7082a064c7a18a6d0e7208f45d98397042204fc60382bd077108f631d873906ea041c7c28211054e069e5918f408327331c7a18a6d12ea299c1ba81931322093c19983df12a61a4c2218a451212285c239846d0a26154c0d386551b36196431687190e221aec18b8bb313c20cdc4248853101e2b8440f8bd90efe1e0411e830f19790cde34984430caa307429480ff01de16b46c943178aa61ce40738f8518360a9c4248c9f0d150af67c482a9081d069e43f887d103e1e6c20e852d034e14a2159cd9914e1054e7a28952812b16fc6cf8ac480fb0d8406b8cc71022054c03e809483f3098445140b783f202da04ac66714ea0acc5168095057906765968210812b0dd41ef8a2d0ae60cdc1cb8bb3042204fc04a817100d20834490872301ca06742cd8a710a060c5a19bc1071f0a084431f880a857b0dd40c9899112ea0ccc2b9866714ce18bc347824f14e2140c18b833708e20af219bc7471a1e1dcc2e38e9c862f242c31186290bae171c4738ce31d3a1bbc3ab870b06320c6c18b83b70e421ab215ec5030ae617c43c088cb1186207c3f58877083a07bc5d086550b8e10f43028497028207ac02683b505160afa0f8c7790cd902de19b841c80fb01f44088bbb06c101f60a9881106c2035c53a82bd198e29c436688eb07660f7c4a98375032626444ba8333148a242450b825508e62ecc1cb89e10482084413e80cf027e02dc3a9807c816f10543f3881b083a07bc0b6804d00e60afc050809f0516103c1da407d88d2154c289839d10aa2b840eb854b0efe3c0c2fd85fd02761b9c3df87c30f8220e41f381f100fa13d421f8055016620ac05b43b3820e084432f42bd86ea064c4c8897504aa299c3178443049e195443a887d110220b4798854f08d23474149419399ba3e3a0a9c8110cce0d84663819302a60ace5168a710ae601b428184710939054e0c9836110220dd42928473056609cc1cb8f850c7e054a159c19305621d24408838706c20e7406b8a6707aa20341598ac516fa13b44c842b3948a285c3a488b1116e2b8443c8c7d0efe2c7437386b70bf6129a12ac69112e9064e06b836110220acc0c9874906ea331c4ba8a2d0ae609545628953042a0eca12ac37514e228b412a89910666331c2b987490cce22c445e88bb15c2207c3bf8f030dce0af420e895303de0ece0898b75072d095613c8dc504a90af611e85bf18fa331c5388a2d0a0615cc52289090e92181c199841d03961ed442384fd1212285c2388cbd092a1af4040843d0f6d064e1b088110e92064c56288f08327035c1b088110e9222c445e88b715c2207c4268c7d0efe3c0c3738a17121225d447885bf047a064a159ca6705661a3c4ba42b394ce1d2466382b3057a2b145be8a2d1322254c2b983b2857b1d2466388b1117a22dc570881f10f231f43bf8f030dce25d45608a2d132215cc15e8953076708540898ceb02e209dc1328b30857b242450b82bd047a1adc65e423d83f208f215ec909142e18bc327865108920af41d9841c8567299c3a48cc708e60acc5628b7d1c8a254c4c88215022633ac13b826518f6227c0398ca8856722c445b888110f225d4533862f08861954159829292371d9c45b8879163a299a487c26b19d523c61ef8952902338c41b044b184d209f400b43f38a26154c20843b383f232f21b0cd4912650d2e05783290e1908b6458885515c217bc64a877e844f09044f441938a2632f42a984b081af331c20a83f101ae0d2c11683ef01ae27841f68b4506fa089c71889ff03260edc1da871f0e7204bc0a0836114ea29b41d98a2d00da) (ReplayFast.packedGroup 6 0x6c0d38a750e922df44588ae11e0622dc43c884d117a1f443cf80e714e20f4c4ba83c913960f3c4d78375148a242450b890b00b61dfc3c086e70b0a055c33581f112a633dc14c8261166a283416441f18e922df44588ae11e0622f43e8881f03ea16fc05b81ab035202040e886a282af1ae43178749139625d45228909142e0524328864f04920964224883b0006145c5e789530ca633da02dc0e70792272c1e789af06ea0f4c4ba8a4507da0fd420c83b9106e04bc06d8cf702ae227c4a980190b7e372c02d415d834e29b453a801b034e0f244e583cf135e0dd453383d312ea057471e8990834f10546e4801a832711b47bc418185421ce44858e5d169a0eec59a815b150503c668785d70b8e338c74e86d881af239c0bb817100ce04f4057407d830201f200dc01b01ae03c40c98bbb0b49064e20b80f0820709cc3a18103178a2bca0aecb7d0d7222dc43c8b1c820709cc16b40f18302035e00d841500fa105c5ab407d98be2462026c06702ed006e0d38361198e149420a801b0e720a842748317009a28b42b9806d19aa2e04166813f02822d54506807d17a21bdc19b80af095e39742828cb280fb01b415082cd0e721a0c6c8872f08760edc72e831b066d013620a8cc7062e1ce427482a108e6013466a813f028211b453887391506356402cc061113d01362398415198e0c5c39c84e91ef5006e0d38361198e006c7a18a2d00da331c2b98471163629c200dc1a700fa0d84663852508e620444d78a6d003629d408180590aa611a4026875303e22784413884910ea0574533819308d2154c289890b198e368c1b688e7071901362a9852500fa26bc23981a706c2035c663833314ce064c23485530a26331c078882710920cec240852d009a039c0808dd502ed016653a852500fa26bc23981a7198e153c2348059071207c4424887502ba0daa1c4c07d198e153c29289af08e6069c199836b94ce064e538871f0e421b340c98b8313e50cce0d382b10666212443a815c866718bc2348513073a220457088730666233c781836b0f861f8c14a405980fa331c23485130a9e29d45228a17135e181c02c874f0ea207c4413884910ea05741b6847f0a5a14a408084c10b850db65338a750676331a0f8c711110207c40eb410394da11cc3468a6714e21b340c988eb1912118425785010639016603e8cc708d2144c2a789af034e0ac406b860701e2209c424887502ba299c19d847f0166120429685290206130402c87a5108a13ea19dc43d14e2064e36688eb0cb9057631784431e52306a078c4690a2611cc292885515c217bc3bf8a71025e1b9404a8a670d9a1c144758c890cba14042304095910218bc4678c4510e5006e292807d102229b45228a17135e11cc23781a706c2331c3a4801b0aa6064c53380950e4203c40ae88b1158a2f8c4a986af042a2dbc1d18263113e04fc082817081e302543908811142e24245228a6d0a4a01f44d78cc706c2069c239846f0036154c3a4819314ce11a419d882711622b145f189530d5e2dbc32e83a304c610f444f8481009a362204ac81112122914536852500fa26bc6638361034e11cc237801b0aa61d240c98a6708d2144c06b8095071221244588ac517c61da44a986af0b7a16ac10a836d0cca10f4645852d01e2039c0818bdf02e204bc789436d842a0db21c4c4690aa6144c3a4890b135e331c42a8ae10bde1dfc097866919aa2d8c439829d0716239c7a28eb702e20af66778952812b20445368cc706c2006c23485530a261d241c4809512a6085415e882710920e362408e6b0a590af6289874906c2215415e85ef0b7a04bc6558c4087132044536852500fa26bc6638361034e11cc237801b0aa61d240c98a6708d210f421f82bd11622b145f189530d5e0854332836d8746098c67783d4857b291450b890b034e0d841ce80d7198e215457081d70bde1dfc2fd85fd025e1b9c66a8b6310720a743df88e702763adc2d841938aa6110c0c9401b80fa20444d787490a4a29b45228a1708e611bc0d38361198e153c1c4801b0e420db40ae88b1158a2f8c3b489530d5e168c10a8b6f0cba0e8c131889f08c2041426c81c482bb11a4289874900fa20440d38361073a035c663885515c20fcc2f7877f0bf617f4373866902ba0af21b6c01b0e4220445368389034e285c4848a450a4a01f42a78cc706c211a43a4847308de0cec41388b1158a2f8c4a986af042a2dbc32e83a304c610f444f8481027e04147ac433b88d2144c3a4807d1022069c1b0839d01ae331c42a8ae103ae17bc781877f0bf617f4373815d067616f46df433b8bfa17ec2898839197a1efc0598e510f2e20a20aec52508e611bc21e843f0cc220e41d18263081d006e4088a6d0712069c50b8909148a149403e89af0a9e331c1b084690a261d24239846f073a035c00d833b109222c45628be30ed2254c35785bd0b5608540ae83d50cca10f42968c8b01e2040c5d78bdf10721eec78987bf118a3344728433b80fa0d8423485130a9e26bc3a48a45142e069c1ce80d7101e215457083f30bde1dfc2fd85fd0dce19a419d82bd90e60af41b68bc9027616f43ca401b902229b41c481a7142e2914292807d0a9e331c1b084690a261d24239846f0562181c1c68ac517c61da44a986af0b7a16ac10a815d07aa199421e84a7104e212423f80b30902)) (q (ReplayFast.packedGroup 6 0x26bc20a8201003615a448588b1117a203c40f87ff14e20cac4f0836907b631fc0bc80e70346107419680d71b2a0b245a68263186a227a06bc29d05320eb447380d71d6e227a195c40d0816283447380af00ce32040ba4317839208ac3c38933003600044d78415040215a42368f0b14da19241f88a75121629144848a17067a27841958b770b4602dc3fa8c7f01ce38243cb40b796ee170473983690e92203c57083db07b231f43bf8f03034a1a7c18b8cbd18fe2c9c05b432b800207244d7836912661d2420a8201003615a448588b1117a203c570881f0ffe1dfc37283db07b231fc0d182d101ce1074196832b053a0a6402cc8e701ae01640bb432b876a0cac16681411cf90cf62b483d70d4108ae0e480010b4a0724499801b000226bc20a82010ad21e1c1ce8a6707e20ac45168a75121629144848a17067a08ac5be8a711322064c1a6868d04ba2784206840b09f2239c05789bf00ce1424648889f005a05da115c1c9126600044d7841504021e1c1ce8a6707e20ac45168a750e92242450b88b115c21dfc37283b113c208ac0c98a7087630724499801b082a08042b4878714ea242c206840b11ce02bc4df806702ea05dc1d883ad02322ed444f87d50c861a0a19ec39d0392299c1f88787056228b453a8749000226bc49984150402006c2b4890b148a242450b879f16fa1da453889910b46064c317868d04ba278419e879509f20a7443a88e70caa26fc21e889f0f4b04642a2479f83921e1c1ce8a6707e20ac45168a750e9200044d78909142e22c4570877f0dca1e544f0822b14da103c1508f9284571a341154795800207244998a7511021e1c5338a2d07ae0df46178a6d0faa0a4c145833c87e31e1c1f887948f2f15a472387230a7d0fc60e4893307e2272c1f789e107da000420a8201003615a448586a18f2e1a843cb87f3076a09d459847978532098c3f9479587da1e1c1f789e103920fc44e5837d126630bc0008a75082a080400d856912161f5427c833d0d430a7447389bf0d42227a3c3c1c9000227fa3bcc63b1a4a197418f873d806e10d200dc1c90036295236ec06308b637aa1e6c36913c1064e536890b081e06040c982a1146e3354030813f08da0c7c44f430b8ba62c641e6874084bb1d2411587b10b462f8c35b8e5716fa0da43178e73106a1f8418588751dc21b74125825d1bba05fc5a787bc8dbb21d43fa8c7f0caa039c39e430b901e220457083d905263c0c782422b86d218bc45888b7101e2204570887310f20f641498f030a363b84115830a8d43018408c817680bb046402e43cd8e461c7c36e41c98f0e0722159c05b134907260008c9b079a245a03ec6d319d1000602d841500fa072452a811b040215a4000877914e9000603e805b0392295420a8001139608042b483f10236242c3ca89750d42105410085690236242c4ba8ef70a7e168c3a481cf02ee1da40f7861f117a207c20e832d05651e560e4841500022caa0e7c06d00c23bb20e4c78700fb01f4000c05b082a07241b0879514aa25d40e7856900011e561b08787882a075e5bf82008393016c0eb83610392295453a811b082a08042b487798ba61f3c4718a710ee33a743b841c986c20ac420a81c88eab048c08788a083af0ac402d841503ae3ecc0e4cf430391103e39b840e83af075c67a893283af016c20a81d704023d0c7d941fd8d1e18bc32a887b0ed1075e1ba805b125224cc0eb8c371221075e39b8bb712461a443e4892b03fa16ec583854f08d217dc30881d710cd1d4608b827d072d07e613881f88e9f010c02086708e87039439189208e73144c3e2471187a60f3c4ac46a38e72336a34cce890735137620a83ed07de1372345c00b002a1e42334cf3b16e1065e0cb8210883725d420d893280a303cc02845278aba149a332c68d1f4d17f639c8ed88be309d440e41b186fa06c22e1c551155116c62a88f8c899b1ce4266422d854208b2028c44700a116b62ab8e4c8b0b0dfc7a045738b4e39a20c9c5730325035e00680d689fb10cc6c944f58aa21e1a276c1e71f1106c677581b0850b1a3414244d984ea2f120d6c005035911de3478476877b1ce41de44cd86fe2de2260c725190907d61c081f4894f36cc6ce446f8ada389a20cc21b1c7508f6089823c85ff174c17f431f8e7235620d9c8a9036500c626c8030858b0c7c162441786ea349a207c73914d90fd658c8b6a87ab1b5457843a39b8227221c6c5131836212404ac46910aa31dc04a438b8aa6306a1c4c9511682362c364436d8a2621ca1b5c01300162d6219dc4af09990cde1e589c4866733cc42e839307360de46b743178e920f6434c8be285af0ddc6c742c182023dd2116c29d058205720d3cb8308c90576386870f0d861bea02dc1a700b6331c0abc0f114e1014603f825900a2008c69d405b80360f240d389cb079e26bc1e98975097e016a0a9ccf702a5016e0d3801b14e229d43a483c913960f3c4d7837507a625d44858a6700b61ce415083b707762cd41f6812f141a0b24135899116fa1554116405b834e299c0ae81a714da016c0ab4249941a07c414e82c883eb050c0c380e483e3283476080ae82af006c0d383c913960f3c3ef405b834e006c1e989750792272c1e789af06ea38f400d85550036069c53a899107a625d43a483cf135e016c2898bcf12a6042c6e18c4c80b7) (q (ReplayFast.packedGroup 6 0xdc45ae42458eb2004a078c75d01e101f603e84fd0caa091432743f59c3a197a1f8c5a31931040e6a9877c80fb16ac6c6403180fa1dda000c0010062006c08143cf846234c21e4c55915ad0d065de821115c6227a198c5550a261e62185c73706ea33cc57a425d8ad6073a0ffc6f90a7a11445f641cf88ae126c24a80c500de00a40138dd881071cdc1ba8d3101520c946978cde8037006c00081490296020c00d8001094e055e39b8bb682070004081815682671d4c0be85f917ae0f6a081c3d3039e25d200dc01b00020fc4099801b0206297c1a08a550002073e1e4840b06ea272a0abc05b14a904ce00d825c8207040c0ab801b80360004018c149079e29e200dc03116d600040188149013600040818031003604cc0e784dd029210545158a6514ba17dc0ff82b313c21d4c69b8e7f094e230c2d18737142a13a443b82a31dee36d42a18241087a2bac535862f0d1a1952159cb4105462eca099c3f50615006e00d803081e31a9c1f440318206000401883d3144225ca018c4dd0206000407889e100620f4c4b240318ea600c40e782b307a625bc4b388d312c225b40ff85f71a6e39fc46588c90b46207c417886f19f61854275895709ee10741988aeb12e206d42348b870be615343738132806300c472084a68b4b0f2c49e45858eae1d643bb86d3118103c638880f10eb6052420a8377094e1cdc690884b09d234c41188f5a81e303c402d83cf134903c60a4841501e20ddc3ad87371a42212c2748d31006608c43c88d3f0505137608184dd000113ee3a285350e421972185c567061513760a483cf094e137453c44f98246043c44f432b8d7a1ad441d410382060004195805b14aa0f244e583cf135e13261ba840b95ca3c221f8c3cf135d0fbe12b81928657040c12ec25d12e90bc63ce884109f5040e00081030656040c12e8976847f0f2c4bb41038002040c20a8d4916e507d6367865c820700040818b07094d073e2ad85591449040e2058103039e00042a7823f13c2129c1f78749082a1cdc1e9896512da0f3c7a381ff0bee34dc4ac89371cfe232c46188c906ea0ccc09085a3103e20bc4378db5175a107430a835d0a860cb44b984f103ea196c3848e59077204bc2a4871b05e10ec63af8732847f08fc25343898796270a183c75f17dd08fe1e7873708da08fc31d86810dca0df42a783070b0a13e2183ce290e9217dc6aa8b03157108fe1be8585047e13e41e989651e8e25b211fc54f076213240d083f103fe169446d899b133e25644d580570d2217dc2348b87060e08fc37384f3071116961be8c368b0b30dc38844c98a9e132427cc3d3126d13267528e288817000420584a7882a0f24253440b9c82040a159c3d312e5040e20a82b30cde0acc0e780010106016c4d28149081615ec081440b829215ec58343f1934e252c6798d211d3226ca159c1cf00020f3c1598d4901e10ace1fa82b281e303c402d896a81e3016c07841cf80020f3c0e7422b845614fa1d8c7491ad228d446481ff0be90e2627b8e60867b3cf44c941cf839e09744bb80010657052468941cf839e000412e896f0292026c53243178df22372183c5f30b4e216211fc61510da120a115c53d0df2043421a41cf839e0974000841516e60f244ad41cf84ba073c4b280010292026c51541cf84ba073c000822b1c82156c11f8aeb135602b44a7423f95d63a9452d422b80020524720830714f2156c18b822b0d1a052404d893708d217dc11f8332862f1a344b98a5d071211a42fb823f847e2df2183c0010ab60c1c75280010292026c4b643079d4a2972151c123021e005a12ec3d3000108ae4d380ad1295006e00d8000842b0e6c1c983791aed073e00080830037006c0e4c1490135064e35c8c5081e30f2c4e04083800200c602d83d312d5006e02d8a52800310540e48933040229c407881c914e2020c1208933082a080400d8569121600c400084570dba2c4433040018062072400089af14e2020c120893314ce2f5412b8975132201b45c24031839229c4041824112661054100801b0ad2242c3c3803100b2073c05b863f0cbe064c1648703141a08343154193800207244d78299060d016631e8f5c8063072400085a500b227841f781c914ce1e1c1588a2d14ea29c44998001135e1054100801b0ad229144848a17073a00c40c989530d1a09720e7c5c51b5501660e48001126626bc20a82010036020c120878714ce095c4c88a71069a16942b484f90362016414e8da3058e1c8c0e74059921601620d8c1091ac5069622b81a396ca2ff46ec40b7816e2b1c44f408381060724499841514e203c4100418185460ed206bc11916d102de22f87a4810700040e485a501061e1c0e4893300da1054100801b0ad2242c05b8b1b08e2060451b40b7839229c2041c0010392006c20a89330f0e02dc4a985a5006308042ea8569022a15145d48de9042a379c48580831c8e05dc09f83ad00c2019c44f81b10b0a098c01881c4816f072400085a5039208ac3c38933003600044d78415040215a42368f0b14da19241f88a750e9229144848a17062e035c5f187691ce613242d18ac7034627841b480b70fea0e3c07380ed01fa069429f8bdf07b614443e241a3839224cc00084150402006c2b4890b081a102c47380af00ce05d40bb83ad0232227c13187ee81af072449987490002) (ReplayFast.packedGroup 6 0x22644604493884610a41ad889886970d5c210842906962e7432782cc86970774060849306950fee1ab87451ea610841fd81dd113202bc192832917261c34249881c87f7028404f80c11dde2e4a0b4c16912e2131c1fd469f8802100a0b4c16913560f0c1fdc3fb138d131e0b489ab078a29b44978b21098d19a60308ee48c1f0a6434f43dd86d20f720d1c4570ada068a263c73f10861d120b4c169108d12461bd810f02f22c3a202c37b165d0e7e3a98af882d30fec4e38169029229ac1e58971013629b2186c39b07261cbc334429787da20da078c37717662c8c2028bff01e20e7a0b4ca6b12060a5c4978b2d10d612445368b7f14b60c344c68971049e0fb470f8b21094e28a40da855d02d225a410987b3129e27742da87530a4e330c42b886914de131c3a087250e3e0e543b980e70d5e37fa263c903052e25a43d989dd0ea60fec4e3836f165a29b45bf8a5b0426253c2da81ef061a110c2ae8a3d1202059c1ca872b06f217dc28987751b8e221c5ee860f0a52179c00c813709e621242c184fd10e505a61868b2d092229b459081b51452240c1fd829710d62dfc52d898d12e2093c1f689c7141e10a419688f306b610140f389dd06de1d4c40d85f70a2605a40b680e702260e2c4a7884910a6213c0e6880f15c221cc3f88a9107b2131c3c2863105a620ca0b4c07302d2319a445c09f01863c6a248cb410922221a186ca63165a0c32436c37718510a5e4458a510846240c4678297125e10845598a4b041e22444a74297919e108c4818eb106860a5c1388261165a221a14bc39b022e041c0b28297110d21ae5968cdd10d621b2467c97107f6271c46783cb125d233e21189031d6229ac460c3470841222e1fd89c712062b94469897111160e6c1ca873106f21cf42a083cb125e15bc536488b91a625c45728423119e28f450789031202039c09181210236221c4a7892f04520de474c8cdd0726298c4c6823307c6277421088c114de1e5c4458a5a9183031c46087750ee6371c11285cb01522e94361835e91a72b945a0888704e22b7a186c30d1d3221b2467c71f119d222e4458a6a919f1cfc53648c18ba61dd245ac42908461024559489194b635340fb85b50fc321343f0488b8842108c1a388b48f2f093c3cb4885820e32a21fdcd4914d904ce1fd813290db0e6c08b888690d709dc132888690b30f6c5658766908f00044fa48458e5638ba421c9030e6e006c3f783571086296c422809b0ade019c0b58a51084e22640e9881d14de0ca40ae86fb095e142a422c357173a0b341578bd1064a3c5c213484396fe2a12420c877154a302241dc7ef13f1207e1b48d5a80bf09d402f46f5898230ba337cd0f0cde1d5c37a47b38852108410d88988b0b1d4c1ed8bd902fa05fc67044a7902220d470f896b1642288c2538a4f15d61cfc6a48a5116fe1c844e08a4d06760a3c2fb83f5118e1b343ee8a56894f2c84511896b094e26945758a510f6621043a08c15149a17dc2c28a570fba231c14784291382059c0b08df08b0b2c845118aeb14a2108421485850416086c0b3883b162a212c1cd832913820904385828f0d5e207a420caeb14a22c84511871f0e6e270416f8883110a21dc4628429043e29343ee8a5716761dcc4c386af1a651ece1ad8347162a082c0e380a506a2261c196896b1642288c5048423138222640f389d70f66206e75b8eba8f671d4c147862f049e1a4c47a8a031462153c2ba8a4d100a17dc23482df1d9a206c3d9888b111204dc37487eb105a0afc62e8a94894f25ac25383c31381129e39b8aeb094d16162c28774894f129c10d8d86894f129c1a384070841129e58a81410812129c1dc483b899e142a41bcecf0fb91ea67768541000e1ea241ace1f14a520c656086b916a120ae3ee880791ca230a402c5f7100a2f6c4034829823605c240fc293153e2602408cb211c3e294c1ab8b7f1db6204240ec4d11e2e1c342138cb90a15206e6b28784902310842148eb106523c5a277cc650ed5114622c845117c906960d284ef17ea098c21b44bb897600540058013086a10e429e44c78d760bd42638658901b1ca43ac87570a862674005846290171d4c44847f38e9a21ca3f7c1d7123a35243e047e781861f8e05085071da51f8643583c88fbf34f41c547d590aa1e023e7ca93071d1f260eb87c112391f161bc8b8e8f870774401430b84620c2a3e0c9b507962dcc4af47bd8c7e2dc2183c75d060d1ede700876a8f5300ac5c647a58e6a308a3cfc5070e191e062fb854c83a30fec1ed81d10f011dfe2e58f3e878f1ae41e342c7864a0b1a041c3750e6e020c69843f98022190c783430f87f20f64187877e8f3b12b425c86e08f331d6c3ba479783ee16ec35c874d0ed622f43e887f119da2a5c197c2d3065e0bca36cc6c30db11e5625684b90dc51e463498dcc833f1d6c3ac819e8f0f09f413484388efb2fdc134827d086d1d7e13982ce8e23087475882008dbb1b3c38746b58b963572353c85f111638b2350cf27104d07d65f781f48d3f098c164466f9e962e2a32ac6b904ae2602327c325055d18f66ba89850d86263a2ccc5990c0918562cb86048beb03dc75545ab8a0e1c3a2d3cd711a0e1b0c53244eb80d61262041c083055913a642e83928487090c1468d0889bb0e2c70a83f2894f0ed41bf82ac883b35a43a48a488817)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1adc3d18a8f10ee094c03e46db8a261c7416f43fb9a92270a1c4c3890e7625b400089f114ba35241fd46638b7e330a2bdc51f0f0e14ca254c539072d0bfe1bc837b1149091e3be810f06c5016e02d800113e1016e52f8c5914be1cfc12389bf14b218bc02d89a714be2984639896d0d1e1c9438f8afb072a1dcc52680e70d5e313c331424794be1d14530805b134e297c36d87cd1256091c61882ff095225b452f83899a920e22254c73b1a92309439f834b0ee6371c39284a885ff15ec123c6db14c2091c17f46db8db6298217bc393072a00cc54c82f705051f3653086db14c2178c2e78c03048f1d5c123420b8f9a056610581ca81573484425803314422a6414180ab02b2246a4dfc05b134e2cb474c88a5137e335a3a8c3750ea126fe02d89a7022e318202dc05b14bd23fe3ad8ae708020a24211834311fd1bbe37780a69373102c2c241a58ada06924cdc46d0d0d1f364358421080e249a316c5f9084d17ee0a080a680b726e4526805b1372298452685fb13e2271c31686db8eee1dd43ac875718061b4c52e462d8cc629642d1862d1312266c0a685130886154c2948849103e18bc39d462d8a26095c5908a250aa6199462c45fb93e229344df85a30bf627843ad8af10f9a371c36389891806173c2ca894b051204044e183671dea24ac316866396422892316ca4d0a2611cc2a989dd159117ee4df89f1138e29344e785130e761d4c1b485a311f228d44e88a250aa617ec295838f109209044ee8873131218b436d8b290cc61d643ab84d51805273e07381011296304c2e78e49180517ee2a985130ea60da43fa87fd10aa21cc3cd83f30a52273c2fd8e6e93bb1cec120824d1a9225b439f85f11e5d26fe61289be93a32c844e3cd491dea24aa4dfcd7914b926e639f87371dea387c49549b5854e238465083b6936735244e449ab90aa220453b49a3800227da4cec4230632076c06380a69337210c3d9820b0e35066e08b8b2d002d04a600882dd0252066a4c6ca71094e24c245ac5dd0b9635ca002c005116905860028160908700144214985800a2bf2263c005098d124e0028492869700141a543fb800a0fea0d1c00503451c4600287108f0f00143c34451800a114239ec0050e79069600281a48f6700143d9468b800a1a2a115c005045507c600281f08ef300143bc4317800a0c5a124c00504910d8e002836292e3001477b4969800a2e4a1d7c005075d0ef600283bc924f001475845fd800a17f2051c0050145242e0028ab28ec300143b048ff800a2a32479c005149523960028a4691a7001451d48d1800a28ca467c0051bb5226600288e491230014506488f800a3812435c005141121a600289ec8ff30014468471b800a26e221ac005086910ee002843a896b001425a4715800a2d7a25bc005096d10e600284388d13001434444ab800a12aa19fc005067d17e600289a289d700144b4423d800a249a0e5c00511e505a60028898815f001458840a7800a02ba052c319055502764da804785ce24f2022c5f903961842007c50709d500362df8101001a0e3c3fe87f90f3622dc623400d8e2a1c6c621400590d6003c0068005008a242c4308869008e22845518725187208f2024c3cb11410116448800f000a003404e80a7014a2c5402388a102d220fc4308869119e0124022823d8786223a022c00f000a003402288a5070e08f443885b508d2242c0078005001a0114452855d0e7e1c941ca85f701ce3862467c00f000a003404e80a7014a2c540b4883f11a6223c485800f001a00142898443008a22942ae8869070e08f443885b50a522124440884785be1cea0b4cb211215011e007800d000a05a2022c86b001e001400688911216011c0228b61114205a64678860809323fc02481688ccf199c423434b8cce0d2a1fdc66707f51f8e33387e28fcf199c3f347a58f4a05a2041c66701051bd637a816887f30fe40b4477d8efa05a24b0cbf102d10576333815c8ef31de40b446a38d4605a24afcf0b02d10d8e1b18168929f34140b445f18cce17c2497cad502d124867088168923730640b443bd877a05a2266c4cd02d106d633381b4898313040b4431f863e05a22fec5fd02d120f641e8168920f199c7aa431d8cce0c72481c9d102d1240668f816891eb2e440b446418c8205a2478cd2502d123ae6d481688677199c19d48e79bc605a2472ca1902d123866c8816891bb2c140b448db97ee05a2152c2a502d10aa61548168853f0a7c0b4467f8cfe05a214dc29b02d10a9e15381688de31bc40b446ed8dda05a233bc67702d11bce37981688c87190c0b442a1854205a239ac73502d1229e33388a6855b199c15642af8cce0aba342c68502d11a0e34181688d0f1a1c0b446818d0205a233ec67d02d119ee33d81688cf319e40b4463b8c7605a2238c66708e11bee33386fa8e772bac0b4404b8cce1cea024c90b0096012446d48cf879621a2435c907001e001400688cf10d5236e39a8e0a91a70f0c43448cf8092011458548878d821c1211ec213008a003c023823d02d921a64708869110d230638f8b3a9123003c006800510d5221e39f890a90d7000444948698e6e242a423c3290df5113e29a853b02ed00862d98b76803f113c00f8021071d058675881611695210e2148423069e22620b4c16914d5193e0808b971841131e24982171466) (ReplayFast.packedGroup 6 0x274610c886a90b308841078858939f016461949c78a3a171453d49c382fe03a40d449bf8b2216543308269096a0dec07249bd86ea103c39948878dda221a4dcc5d10b8a34b24d3c5130aa614aa490c46d12412276080889c93433094272401b80361fba4c4c00113f1024e04989b88f2f024c3cb45858126161203ec09300f90cae049832a9303024c54542f181260bc227ec09309f9080e0498202885b024c216496d8126345a4b3c0931bb9252e0498af68f13024c3c44839812620e23dac0930f690f9e04983e68f5b024c3d6479381261e4a49fc09317bd24960498a9692372afc52a489d871e1ff43cd85c2911311b43bc480387a224ca156c23105591f06280862a8c8b001c008827e8b3f11b44af459d844217e2273c3cb139513965108a7089c702a454e44a58eae1d645f787270c92341c32e44a395c231c2250c9cb09070f0c4ba420b802a2fea0abc20b10d50476085811d02ae000466e88928783165c32243638b3a167c3994157800225f204cc20f014d025e1398cca8127024c51885130782292427284e709c60d8c2a787491a35024e522880313421f0425284a30942026404b809309ca139c2718157143e222439a85571d3e2e1c24186911295222639f8a44883b046c2b787a901aa36d20abca45176e0f045248a45100626840ab8925023615ac27284e70e4614fc3a48f190b4630020abc7c10ab20f0427284e302ae26f409a841d0a99055e0ab8a448f8329142b383638e8a2912123c565048e115c46d836309361254139827d02363c92270c63b1781101e2eb8776878329045108a451a923b144de891b080e138451c862f0782222441787c11462291427284e30a9a04d470f89248f83139427185511c6d1386522891b1482352444e8a390d1a1a3c50f89670e8a00041a589ea880f2914203869f1249101e48d87c11342129425184a10132025c049893f0a9e15c42b38a1f1462101c270894b92ce2dac6c2493f92361f044d084e509c61d04392871f072a1dd407385a30ba628c42aa8e189257140c387491b8e762912487c5d30ee9077e311862b03be088442cc0a703961bc43864811962e087c31547118e9a2162187c753061d07463a981d083eb12b40fa462983ba2042303c0a10e21035e2b680d68af3181c2bc457d8c0e15f2112c607044917ae30385ea8bcf181c2f345e58c0e17922c0c6070b01142e303850a8a1f181c28746038c0e180a300c6070c0117a630385e8801b18a400646278c4e0032312c6250019188e311800c8c5718ac006421d843a0032110c22100190836106800c841f083c00645c98b9200322e3c5c7001917162e2800c8c3b1874006421f843e003230cc6190019187e30f800c8c37186c00646218c420032284c50900191416282800c8a07140c00645ff8bfe0032280c501001917462e8800c8baf175c00645d58baa00322edc5db0019185e30b800c8ad315a400645d38ba600322bac5750019159e2b3800c8433086400645658aca003247cc6ed17e523261ab87b2914b0d5c21248038f821cea2b8c57100191076568841c8f83291445288030f8228e2452c8a51489200e5228803114b24941e8896701362902401ca451006292444eca211481200e27284e71e3223245908e1f105e287c1f98a308f832dfc0068b211c3e287c6a784e114611a7e5bf800c883b231420e44e189ce138c270862f0d1a110c71944838c5e1a341e0440789ca138c27080570d22120c41388551102151c38b83c087f70d5c63c43c189c6139c33642ff91d611b2172c0011075067e39b87c0818f067c05380c70381080622b856d015d0036006896d14be0bfc4d383c307f5016e4908e5b0e89003652f8ded00b6252c006890f134e227410089c3078227c45e984288403080402d894b001a23e4172889d04261a7c20f88030bf2229414c8bcc85cb04fc08282e5014e30ec203820091f3227402d894b040e2e8c100489d801a0d24100481d924e0a746078b4a80b7297c7128b21144a016c3a482ff134e387c52681011e8920460ed81d916d905e61b4874d038a06ec2d18179199e2dda401c0070222021c4014237870208da006c00d134e0bfc52f47f3881e3bc2130c2610536393a3e6c36f0fe5013610d804c86330c6435f47bd843622623d2c3751696106449385f918b605b238ec62f1e5a2602006c00d1386352452f46ab85420d5c64185f90de9028e31f843a801b262452e8a5f078625b41e2892b078227c41ce805b06ae20445908e1f0e8a153c355871d14b21cfc39d872106760fd435786c1001a252c10980a3084e199c40e471d878227c41e2892b14be2c841e1896d1c3e1aac28987450a9e28941b3805b0d7200344a580a313b21d340a7873a8d57095c4ee8a588a67115c6ec85330a850e26221889c85ff0e2449586ab07260e6c08b82fe8d570e24495877d149a31cc4b68b2d00b6090435582ff114a38bc1ca8e9919ba252c0738a59131216fc35c852f144a1c743d2452f88861a4c32c887d10f21e6c45b893f0a5d1aae1c4892b022e1aaa3becb2d023615bc1ca839b0e620de439e85408e3b0e244958b210efa293438e83fa8efb0de40048aa3023615bc391839704d23bb238ec38912562c84512800900b623e45038a350a4a1c7452c82690f791c762a9828f08d21a4431782df056a0a1429184431106)) (q (ReplayFast.packedGroup 6 0xed4164824102a90ede34683ee8513095c3e740c181820a2214bc221084d0a2653a866f14e103d636686470e1d014607a83690c5e095c346838f00a228343fa40c184be25d44c4827501c608f4060842107da10045078991052e16ec144429793c22ddc45f88b0851326144a940e18ab224e2060c0c108023bc4070871f0511030614b8a6713c203041f685f914e2320c1da82c90c1e16043ee882b1d06230c4a9851f154a2ee411543b58a120d36386870f0d4a199a060c3b513c20a5c53389af126629c41648d95059a09047418b4d076e1c841a680710182109a1a6cbc108a6115c35786c1163e22bc00980f50b9a254a14bc9af12660d340d88297076a04bc35c862f0bee0fbc5f188b110aa2b842a6866b1e310d36238864905de1d8c2a785590ab628b4538850312561c3424a87950d4a114212fc97504be132452a425f92ea26241a68e89047a24cc2aa825f0e3e33cc4a9884b01b603741da828907da27843a98a370bee07dc76e43bb8aaa3b4212fc23d126625d44c4834d0aaa09cc533824101c60dd46fa83bb0bf204bc12f8f6714590d3613a82c912e90c260fb87c71c850a862b0866284eb25d459f898884db1ff43fd879b15223a52071c40f12ea0a8411e8a7104da0c241a689af000227e451486ab1daa130416486f513c228b42cf83bb07da34c42368a6701c61a143a986e5146a17dc2c0878501aa230c52a891b151e0e2a136c97514e2103c150826d06ea1a8c59a889105923a2406d884a84db25d453882a1047a00044fc86ab06ae0b246ca840f0ca611b44af8286847b25d40028988843b0ed41dc82ad081d076604f81d90e8507c6007803703e106660c1817d1295058e0848b0e82c31424315415b805e250a082c5d70b8e004a002cd49020a00140ad8a2d02c2058c6fb4161820a056c516806d04da050448584030bf20eb47b34105856200140828e89135e3a0c533821d0c5e09044a9819913c2058452a8513020231fc40f87f482c300140ad8a2d0a4a05840b185fc82c3056c516856d0bf60a740b04199820a056c516800503321cf444f823d006615b42fd8e751b4508f600281050802254c1588e8902b628b40368ca3047a09b65a5892702d908f60ad8a2d14aa144c1588005020a3a244d7812f047a05ec2fb85c31c2a152211ec06d043e2c5c52c4199800a056c5168163846205861fd8a70820b056c516806d000a09043d28e93027e26bc52a8b4b124e20740b680e7020a03744a985c310a61ffc63f89e108022db20adc199027e0504485815b02c608f42bc823d000a09b44c8801902b608741208199025e153c09f8e8314ce097c52a856905623a244d784691212285c0b0814112161e04538885f102a23944648427129227841f685f906d202c4049423d8332056c0b18161028204fc002823d0c0609d413180168c0706640a0815b02c2058c11e821d0ade153c097800504822994529825f88d217bc77d84c2847b242c4b483ad084d056e0ad825f1692249a0adc199027e11cc0028241043a00a4033815b0bf22c1c5a6889f047a098c3918a671dda3cc452a44bb896e12d425585eb097515e65ce889e84bf06640a0890b190229620cccb4b124e297c0ba8d49033206c651a8a70833335240028b4b124e297c0b684730af214dc0d88115021229c412f826316c62d4c4c88a670e3e0fb42048401106e180c0cc8a7510321dc252fc0050586019c2fc83b494bb148c5164a459456294c2918a64903b01b458b8174800b0014522881c94b329642134a5b83a617f252cce91121517ee493804d0bf605c22fec1b114a90ef65a68898843b0ef42fe806709822262106c21d041a029a21cc51f0871294610e8505001915fe31386250a0615fa527c1e3039529362b285030c55292e2818a4990b2189a523c5030e09184628d81370a91080e1a3829f059102d605a82030c2129161a18926948315b453d4a3d8f322bc465a85a6947706fc01681c0816b02d430846eb8d2e1baa35ac6c30d691dfe361877e83f31d243a98935165a07e24f1c06d0ada05da0fcc97703f22c8c4f140b5816a183251cc21f084d28c666e8a30946f0014507820f1216108251ac357141e1082519c3511d0a0c04190842094632b94438827715bd28a615087f2944b11b43424a23924e05da2f6c5e9041e088438d8169014e0b6c66483e10b2a17b250fc0070022043c18b85430aca118a1a2c27300b10bc614f8b9883ab075418982f0859709cc00480610cd21d441658345055d1e96083813f0f49275e4eb8a528c5321ac573862903950f8e0b483e293df197c38383271919275e4f789d6943301cc65347e386b21f8a50ac5710e89283e2fc8221000928364078092941305fc0c18980940f1084211820f121527fe37084b90bcd27d6236868093e713542f6430984d60a8471f40bb86120c0c05d89e983ba27a2269c3f709a527be4b58a5493db083c11080a693af00044f7462d8142142a310c5090c4218b24b5c73f1a9227044f689f112d622b44eb83f7094e27ca456c71f0e4a124c21088ad039527ce1e5892893e30d5c21049ed9a9227041f684a712520f2c04d896a93d708642e4862693d30c8405349e7908610841108168912f225c375494f9342253a105c63b08ae271c46d8247107a114c5f5820a93bb046c06a81771d36315a4ecc50310b1) (ReplayFast.packedGroup 6 0x14943be8ae50976234c173821510ba09dc02444bb85f6198c2108ae50efa3374177866b02461d5429b84bb096e2c1c11089b913d22d6c1e5885c8cd72b9466e839b072a09dc39284ab096a17ac09346638efa1c6c10782090cd50bee66e82ef1b9e21a421488430846301438d81eb03c6198c3be8ae505f619ac2e88567024e003439287230a1a0e4c1ca831310ba1d541e5889a8cd72b9466e82ef09760e6c1ca885d04ee22841e584168977048c29b84ba85f7048417d45e5895612d42f2466390d2198c4eb84290692210c6e785a30d3619aa17dc39b05f606ea34dc3cb12e519ae4e680471c0638aa331c4230852210c33585e90cc519ae38d8cdd19e635ac3e182fb0735198e34f8dcf126118fe583861d10d10836106800c8c1f05e44d7460386de0fdc5ec417982f21cea23cc6a119a505e60bc89a90c5e11e434689ad0002266430189170d3e1d1470f854f134a17dc23484430a2616c463a885b056a13c43ed89590cda0d5c6574603935a35244ca81490c0505e64d6863f0136183c4d685f70e761cfc390833b08f211cc70f89a502f20fd41f989b10d5e215c3a485b31a5518fe30789ad08f211cc31f89171c3e1cec07a8fa91349194e66280c08c7f352461f460f8e8a26b46a489950aea245c301c3cb154d17f643480c08bf716cc3b245d5829630fa23cc5fb13621d144cf856b134a144c2b885f70baa245c6a4899519b2215c5478d2908f224ea2fdc745133e15ac4d285d5122e05142b845f3916618322eacb21133d16b61a880c08b3f1774637458b968209cc6148b0d0e5e0dec26c84350cc1162621184291972079c18d80a683b71f643ed81da8a2b145c28a898086230c5418841db83b63d5c3d387e481c7038c4e545878ea60f6c2058a088af3379428541c984c607220ffc56b03fd15664b58a528a930e1c29ecea7126513a61c384d7997624ca264c5e11a0604842f082710eee203457644c58eb626844ed44c180a2272a228c723062d0fc614f8c7887df2c5c10f8176876f147c0a343b5823601a4511431388b2048c2a042f78ba60a764ec8a4c853315944e342978d3a1a6a14ac63b0cc10a1e48787770e521d5c26b853c84eb0864214427193421dd2116c423045a108212fc21f162e108c21484090bf2032c52882499e6a18aa11ec99d084108b610781ca845708642ea8a4c83b719b433883130529072631f8b6482b7140c2b2824708e22a020aacb2d09d1054617f892e825b2e7c4278a9109862c7412086af0259053e1ba82f6824f159c3a040c1931e049c4ab899103920302093c99101820f2c6a540c182aa03044c8812702a224540a7815b131e05e639d8b2101e9056e4c3815b0aa225e44ab873b164205e20ecc79915e2136c4ff415b8b462ad20aacd49132103064c889150aea056c48a89910aea049c4c788dd02a2261c0a78957051e2c8406089830d5e0a1443141279322352c4c8891502aa15dc4c1899302a2261c2ba85b30a9e053c4ab897f11ae049c14784690d2205e40d8843d088a10fc0ec88b10e7e1c843a48ab10cb9076642a8881135617cc3388137127d06c63488469051e144c2948849109e215444089ab0fb217cc338813708fe120431b863509e6014c4c041798a26260c4c584c51ce20b7a0adcb0712f105563a2899082a3054448a40c195e203044bd41519c3e26420a7c1271322053c0a8800116421d146a5897d130615bc4c788c908d2261c28980f512f616c44c5836f0ea620bc31787d282a326444c9814f1c3e074c4c3414f8d3e2642093c73b13210306590898306de00043a983f712fa129c70f85130aa603044c980f5029e262a07ac6cd0e7e1c8419d83f481832c844c183f7000225f425387450aea16cc63885f70b5901ee03f807b01270dbc04940b192ea2b945a08e8909f20e6a02fc05f07b616242c587b680bf204c40787bb1162161c3b54051931225d40d8805112ea0304071823d08e20a2c25f8d2114ce0b0c13884c9109629542be80e7166e2972028c975047a038c13a89890182014452a8299053a24cc53880b101ea28b402f809909ca29d423480e1024e254c28f8a3f113d049e53a8749145a24cc2ad85810bee03844a9822b0b461ec457488b102a21f5202fc93300a202c407a8a55053217e41da805f113e147c27285810bee0fb453a80e118fa254c46183f1045503d60288a5508ae03d42fc8471001d03d614c8f01113e014452a8457053a11c40078a430e422d945e082c30d9a0eac53a8565084e24cc4688126816326bc5338a5505320a7451a866f14ea02c407a812781c2254a07ac8d1083e10242fc824900d6141c0ad8cb7050d02c63178a55145a0edc4c880e112a62344647841f07da17e4200808502f22782028ca7100a229d414e81d313da109c1da85f880a314944d7829d126629c4472812701ea26440588051013102c647f89e101ea26444728953053a01440ae84270192029c0ed80b114ce1b344f78e8307020762058c36904ae2272028c8ff13c223944a98909142e0fb42fc80b10fc628b402884e514cd03d663586d510d217e405d80c90459026614b8099084d03064ba80e304ea262412f89af0182295411e891b084224cc0aa8a71080227841b485f901ea320c5338a2d0c5e1a34221828913221f3c43486d5048202ea0aac9af080227842fc8a7514e2))) (q (q (ReplayFast.packedGroup 6 0x20e3dd83750e6e17f4041817f1a610c2e132873c83b321a4665419b94e229cc026801b0336254405981d9052e24c41098223084610a465c831b06bd0a5e538819b12a2076434d89c883b3212c1ef8d210616362a0cdca711366149453881a1033607644ef8a65009a25cc509869b1262030414b8a2b18461c7c3b9879d05f10a5e2fb85510a26093c1fb836f0ea616d436d86930886149c29488c31092213c3c2880f039a2a4414b83d90cb20b4c331469b809a1a6a0cdca71096224c402689731a922aea060c19b01810d4641780c085df0d44060419785de065a0dcc1b901810a1e17782868f3b0bbc3ce432386460302468c9e70181230651880c0917f3b2406043d587aa0302459ca33018102ee05d80c089c70bbc27147838f060302094c1290181053e177814e8c8b0bbc32240ab85de02aa078c2ef01e1224678e80c0911f2304060483d907a03023cac2ef0f2921a61778a9890c70bbc4e9485f85de34e23e2c7c50181210e6fc80c087670ecc06042d785ae0302419caad01811c6e59d80c086a70d4c06046e392060302370cccd01811b7e63580c08dab0bbc6fe46cb9b1e0302362c9d50181193638d80c08c7b33ec060458b99fa030219fc33f018115561778b42810b0214060409185de0242170c2e101810bf617e80c08a971b2c06043a385de1b8a1b9c2ef0dc1021e04380c085bb0b74060434986920302141c2ef050509fe177827e811f0bbc047408d85de02321afc2ef06bd0ba617782e8860b0c140604089811203021a7c6df01810a06177828086070c0c06042b38d8a030213dc6d50181099613280c084ef09dc060426b84f6030212dc26b0181092e1a780c083ab294c53981d3035b06b44e48d4914e106b6026897304b60f2c498419b965a1e0c66e801682ff0aa44f6414b84e6223a026c04d14e102ce0f0863d1039013600d817f016624c402689510a2a26b45a08b2d033606b2059c833135a02cc5328d490b1502ce41989ad02fe19344a8873b01ee149448286490c5e052c53985bf0496285451585550a2636bc52284dd08d2110c3468849109e313c42a88810fb21adc2a5866d0166075423f424b829629cc0a2817e829720cc4d6817f029219344a8873b0496212442a82b3025a052c51542b382fe1cec50a8a37074628aa125c833135a05fc326895101ee351c50a838b1455078e3a685bf0a62214c42687ff116e092c63f41e18eb23d3a0bfc55902fe387c498417f82fe27842ac82b31dae05fc4f085590e6e001447f81e1126229cc4a880e1024d05fe0f189b281b30dcc0bf80e90a36036442f854a83c715641fb81e3131914362b3874483c70e7476b8b4115ca0a8c0d6ce21073501863a281d30ae901364988213009a2c04479899712c601841a181ac80c3084c580899716420d244858a2b03c607ac4e980e700c215740e98a730e7611a42fb8e1909ba168c1388a6480c315d40068625099e1432026c931000a084c2ac898d022a15bc1f6804d02e205dc5088a1d00c2274a326ccf3168223ec00b45c39bf6030228ac25b14e2170c42488550bee2c8439d83f31455092e125864d1665096e34f8a708497213445b88490496096c3a68369166621cc35886b70a2920de5388833870e352476b482f93422ca240ecd150ee61d5c3ac8d7290330f4449842db85b60302180c3010181036e0ba80db02ed204610f8dcf0a061a8c0ad800d093a12542c78c4b193a018c03489f3039602340898f38901b087c3f2cdcf01811f5e396846f04011e9e3d389da8eff046c62b87870a81069e22a81a68d13249c21345e78e3e1f5a17cc7751b8e179a0eccb2303b22bc43cc82770dbe0be434485e6806300c43bf87728fc7039c0808395122d0d4636f8351064633ea2a3cf110a8d0f3e1e780828faf1cfc49947d5814202a411247d38bf210823e3c9310f8e00c601887748f8f1f1c36185d719d21dca3e3c5c70f8d0a261b482888f8f175c740427984f203023e1c27d18151eee66e80c08da31b4406043e78a0e01a424f420d8a060832102c3e70fae08123dbc8490a551e9e53489a906ee28f2258cb2d1d3212c40cd839a8f4b140c58b88590ee31a8c2c7800c8e870d6c38447299766278238ec5130e9217dc2a88d1a8deb051449946ab87ee20da351c50310211a8639786431f1d1a766878a748d171bb4671466b95a61e12331c6bb1065191e2e385d719c50bd642c870f0c4e17fc0e5407b80f60bd231fc63b1d2e2f0447a8bef0dda289230ec51d14f5099e13380c08be33c845d587310a3e147426d868a886f00540058013086d17b674c8b2d1f0a17a6108839a8bcb2abc060446186ae14bc49a8525064228bc2fb8d4908d20fcc42b885b10ee1f6c2f28a690e7e2dac2f8872102f20cec27a8461018a25545f5870d0cce100a2f2c2931cf2130a297c525064212ee0a484659abe1d12190cb21029509be13780c085f71b94157c70d09a20316285864701420314110cb9d055d075e0eb891c8373168c17d84bb13ae32940dc85e90bda18fc107822113da187c30e814d0e361d0421087250e6a0c841c98d8f072a1d4c664824104d609dc0738c6d08ca022c24f83050d5e14bc48c892d1246144c1b7871c8a5f17941e589cd138a14bc4dd45e592ca25bc28985550cc906e666e821919e606e41cd82770bc912ee17d8cdd05de) (ReplayFast.packedGroup 6 0x249c0b58bd0803b00741ce802100021fbc590874506ae00f439d85750d12249c1ab810f020e019c28584af0cce134201ec0210e8a15d41ab8b21003a0e7401e842702d60bc45e882ae807b00843a2857506ae2c8400e839d06520abc39d40219642007434f801b007a04dc4f081b5004228bc4bb83f7094e010439d4021837205e40ac85ad0852084c01041b98d56005a0daca6907ee074c253402187ee129c01088b7109a0f0c4b28c21126d056612b874d07ee129c1e185b312ca15741e34137803604760ac81b90f6500f670f801d00361cec34f85591a9e00f451388fd141625bc348828f0bee11a440283f310b61f643ed8c5d0ce219cc31b86350dd20f0c08e8ecd027204dc3d687b50f1625b422281b0823b05e400b8763029a13143d381178f3203c4578403d8036156439d869f003a00f40bc83c3036a25942fb8469022e13d464b8cf0807b1cec0da8559007a25942fb84dd044e045a01ec0170ab21cec3178d4f007a0a3c127811d13fa17dc28981f90eea1dcc6e385a30d5e1b0c1b58651154235fc2c1887510fa1b9c226844910aa1e6c308852b1302039c6848bb3029907e639587470eb621141ca89e1128a039c1b785b510e61eda08ec017023a1cea0f8c00700e6036a00ec01d0d3d076e28481d784920032021c09f03ce206a00ec73b0292010c0eb89e100362c840ab89c513761d4c317868d0e8a153c2b785590886144c2fb8469022e0fcc26e8547003a216c1b881da83af006c02181571ec21eca0acc42302b21eca021c0010fde010c0a6873f0f6622b40dcc4eb0925010e1588b210e7e1c8c39b8753138a26ec46f862f036a11a42ab85f7008227042b7841d0f5205e4073811902120da412887cf071e226c2a38441088e1ffc11489670dce1a9a020c557052100f6021803d008211e447741678d22386a0aac62f0d1e1d3c23482930cda0a3434b8966823b093c08bc4c310fa20b443a8855088611a479885530a260fcc2ba847f0c121992087c2210599003e04f85ab001e07c477f4107869a109a060c09b00a1020e02689728093145c077852a8077227c00bc0490f76075c08b8107002e2c8441f4017802e275c041804903ae041c3dd811d1ad6045c43885b50aa200ec21581b9088603040b38741160e1c9439a889b03620552060c1d7021e1f9406041d7823a043c3dd81d711420dec1c9825b1226090400b89d7010601246b589110b6a06e407385510a2614ac424884f11022a4439f87370e6a2464317868f08ee194437289310d5e16b438341d784ee31220dccce7023a1eec02483930d9609dc496810710c904760418017023a075c4eb411d821e04740a480830e7616b43f28745037210846a4834b05660774333870d0a0e089417383cb0665075e14b81d483730474087873b0b5a1f94210870f0e0e077428386ef0ccd047600b84bb0105043e00b89d70002020c0eb8049023a25040fb85b501ce043a0cfc5b503ee043e3f08dae80930e6c13b839506f61f143648861082e012408787c5073609dc6dc839506f6219425a84170d92218439583651766278400b8083033e0be43b9821305fa10a20cfc8ab11461d3439d8b210db620fa087c0010f8a0e6c13b8aff1125005e08783df0f762b940cf8017116a1b120cfc88f0e3618f43a0872b0a6e0e52087c083021e09dc13282c7003606e43be8ae503f20ebc18b833d096a12ac25b88a1186e153c3a4894703ee16ec2fb8e7f07da0a8c2d68420821f2c8c292808313c22cf408781b907260854572877d0736230439881230eaa07dc18b88a3082e153c3a985bb09a5043e59e8001021e0dd43e4410f83ae067c1cb8123021e1d82163c27704ca10e2142cce5126909e64e683cb126909162d2891083f30dec13b8391075d049e2348513088618bc294884910aa220404a88730bde0a4c1d2891880a71a4c221828f05be11a41428523110611e415a86b70f462a3c43b805300f9020e0418744820b248c1e589648107159c2ba8571010609e40fc80830ae215d413c81270f7628bc1ef8105107e1b142e385d7001504161ef85750ace33cc082824484f31eec1cd839504ee0dec024885c824f06b4041801b0b5a23444f0836f04ea09e439d862f0e92159c4eb85750ae2144c0fc88731246251442485f48107006c3dd82c70ec606e409389d704f2075439d87e5043e020c48c804701ee0e2450a89ba858f0b1c3a08b070e3e27343ba8dc707be171c69642c78ace15c42ba8083137607e41ca839b04ee105a093c1270ace1142041c01b1096210c041427980021fbc3dd8279072a36e41cd837b04ee219213cca15058e09e44b7869f01060b5e19b892c84f30d4413c86cb0e5e1c94419812703a907e600087ef0a9e275c07382d703f20b1c0418333126e149c4ad873b12ee370470a85f4858f096c5038349085227b463482c68a4f0f7c19982450b8e175c6ae43df8eae2242122c6c50eee1dd4092834f0a9609121c4c9d70716213c5488b1d0986075435782410b5a1f9405d822c83f31f1c48981f904b61cec5b58393125a0d941c442d78f76275c07382b101060f7c3e38935123235ac48885bf134e21244268881116e211c49682d71b2e27821efc2b101061eec1ef837707220f2c20b802d116627221efc9d701ce1b2c1c982410e7e1cd434883cb138a18bc0bfc4430fbd)) (q (ReplayFast.packedGroup 6 0xd24214417f9e6a00320b5c01b1069057600d8a5282b313cc4a5414f822a03ea0a6c457034a042428f8e068273086407d40af87aa02ba07dc0fb12a504de6be82dd07060c1c1f1824b060504d61bc8b9a825b115c2b6811b16f61dfa093c0a10769041e1f6809881bf18ec4d08d21109626f406f8786820b0dd444c40fb8036254207ac471039d034619f837d0f7902be13d877300021d5c00d89f905de163204dc01b0cdd0256316870880fb093c35c884080a703342fc40478a021b72020c1850f961eb201ec41506ce0272018c35b042e007665c84248037006c018873b003a352448c401d803600c400e803d008204b44898691170e1b9c37484690aae17dc48f88cd0e921d8c00087ef051e231c3ee8c7107fa053426382850be613cc27b8573129500f6018801b007a1434494403d8062006c0968913119a00743a4804108e6149439d84690d2200f4496873f1a921c84392891906760a3c1fa86af0d823a042c18047087a10fc2228661078605e413e82691142033c679893f122219c42df84ee808f0a3c34885130aa6247c466805310923694023405388d2144c2a98881135619c43398c9317c604e431a86e90b7a22dc4f2894a808f0f0c1ca8178807b1a4423485130aa6247c46684430c5e014c15a89190bde1cdc1c68095024e034442488750b7a094c03e40318e76352400e803100821d2423980010fde006c01e87451abe1cfc39280af186e03842b18473127a24dc234813506ae0abc3c086e51dbd00f6018804108e6006c3a28d5f0e7e1c9400e803d02f230dc0708244807f12a4330403d856230f2018c0010fde00c4286896a806300743a4804100021fbc018803d0d72352439d868d163a0a8443a8105008d00f602080310886192400087ef0ac200743b1801b002e16b401e80f502f2234407d89e1071621244298855164a1ffc01f8c7f03c6026c46a403180620e1c6a480ae820b21546e040af8036026c61f4031806200043f781790e7e1c946a480470796010423980010fde04144a680af12dd04165b5893719e60d741c940318e7e1c8439d80410ac2149400e874908e6041c0828030820f007439f87211a921cec02085610a4a1d24239801b05ae041619d83f50d5e3c3a020c0010fde01043a2856b0ab228540e9801c81eb00043f785ad04e900f600087ef002e16b446883cd02f1007601e801d142a01066a489bb0036026c082403d8e8a010400e80010fde006c2b38559007a03d46a481070f8e1cec07b812d12b60e2c70a8dc0825b006c04d4107926a273407b838b109221546e0873a81eb35240208693007a00043f7801d0ace156400d80f50f8e1cec1e880f70c5e05e400b824f02fd03d600d8278807b00043f7801d0082006c07a810704f200043f7801d0082041c00d803d0f8d041e158864900361cdc08387c707a205e40a78016820f27444aa40f58e7600043f7801d01ea007400087ef0ace15642a780410e7e144c2d440f592aa25dc057c2191ea5010600e8a1500361cec0208d490e8a159c07a893504f227344bb8b6b0259010602080318036041a00ec01b003a00c451080af020f026c4b740af803a00c45108041803624b41e58d49138900c600087ef0062156439d801b126a35244e68461047d00c600d80311a9209e404d897680631d1400e80310eee34342d34031803a02bc018801b0b9614d42d3873f0e421cdc32e82d6806325bc39f84a51af21b3427d401d803a010401880010fde25ac05781070bba360a096c3c502f1041e08387571b01041e3ba86b50ee502be00087ef0e76006c3a28357184a35242b58aed0b3e031408387d502b900c600087ef0e7618bc018801d12ee0d5c6a483210bee2734517868d05f6383a020c031003a010429789768083149400087ef00361cec02087451a920d2c6af4041803a00c402081790a4a192400d8d830b4602bc3fb80f71a92256c2fb81c2815f005c39587570eb21dbc1ca83931aba21a40198d1502490106020852500361192020c387003635242ea4031803a006c04d8912803b006c00e89350e7602bc49180411252179c01840af8e761a3c317801b0bce33e4488871b0e8a1cfc2a7856b0e4a24a428987e30b6a04b4295401d803a0f440bc401d803a02bc39f87450e4a1c7c2b58a2f072a14dc3ba40af815e00043f7896b01ee16d46a483cb0e761a3c3178017139a36bc612812d909e1dcc5488d34815f00043f783cb1a92011a01ec3cb008d00761588649003611cc1e88179002e0074057812d099200f4122412d80021fbc239801b1abe0f2c5838046815f09e44aa8b07015a357a00ec3d102f2005c15886490036007401ec737029d007600087ef07a21cec0bc80170562192400d8279025a25ac00e872b0e3e1d5c3ac839507261d0409185371ace0a0a00ec7730eea1b0c1e58a008037007400d40218da2194c32e8ee9006602ba00ec01d1642387c2ac873b1a921d1439f80f50a9e15d4390833b07ea1b04010803d0396071c09b8977139a28bc4868a1b1af61a4414785f708d2160c1f9885b0fb21f6c62e86730dd21b9c3da894b12da10fc0d841378e8a15d470f81d30ab100f600e873f0e422c8439d833b0e8a15d46a4803d0a16028404f821b0d12124c209403d803a2c8439d873f0e420cec70f83f50d821c34333842080430d5c06281070e1a) (ReplayFast.packedGroup 6 0xc4c03183e70b9a0a0404780388543299c35c87490562227c0ec860f0ece22c45708d5507861b944e58279046b305c44c40118ada004411a860f024e046c7038487171908d635c87490ece22c45708d5507861b9447089ca83cb14742b6863b11b620f4096861d17d205be13f8593046a1cca08ac2b117ce0454533863b11b620f40968687046209fa08aca7502de01a43a4864903ca1b943788d55124e029c4618aa51c8603ec2e68115031606fa0f2ca7502de01a428e82b10d021a14393872f0c86226452d80a503ca381c3ca848f0e1105be5f3851d0ada0ac424d849d08ae141c533816f0d021a14393872f0c8610ec44c8ac713960b1415581e50b2a0c9435583eb13c105be283851d0ada1d2437286f11aaa249c05388c3154a05bc72180fb0b9a04540c588e30b4105be0f4816f1c8603ea119c151056224cc11982a11d4d08ce0a8822714ea0ac404a822b0466299c07080fb1d4e0ce435589cb01c202b605680fa85430544499823b87962b944e583b31a4108ce22b88db09c220f43578e9705423a9a115c15114e1089e0a88a7102a219ba07ac15101ea103c4e58725079624cc1e18c390c1d079653387490bee272c50b8583044e03ec0f286b10d6e201c7b94227986e0a5a0f2c7490b761d944588ae118e21f744f083ed0dc20f943fc846f032f0384499407b9212285c2b289d90a0608ac17b8a4d03ae003407d8a750b4617142e881e503d61d246258ce3065a16b437686b9049e1c143b58f37116222f44f0880f0fe20fdc03d4163879624ca07ac71f0e461c94390800102a227e404a82b10d1e299c538845717822d9435786d10d9a3a5c1208a7501ea04b45208e0708de183c13f859501ce22bc11989e111da10041f540f58e422f0435782b1126603d414c854f009617dc75380ad01f616ec72a8ab882a30254158801b00b60544454873504ba241a0a8cbb7012b0254149873b14e1025614880010562006c41d8aef0c7608ec47888f508be054430780950dda2fbc0cb8227119e0d8c15a8267086a152409f8162856b0ac43228888844f065c148801b15de08ec15888f10c760b1a0cbc01b15de0544307840f11d902560cb88f508ba23c4113840f08da025434242278c7627d20cbc8f10c76050c2368196828723d422f88f10c761bc437689ed17de14742e282f50a121c0405385ff0c4a14e42368227081e233c3bc814306c60392113c92f0e3e089c04c41518522006c577823b11ea117c478863b000220ec1588269042210e427c8151055e171429f82f50c3211b428481970de2029c0ca85a1080a0a3638f8143125d065e38386850d02103c18c41518522006c577823b11ea11740a8828d17dd054600d829115de08ec478826909f223d422f84391b62084431d82b50522006c577863b0bca054411d88f1032e2784108874913960aec1fb836f18e2232c40488151d9a0f6c0978490858f11b449742b5881e26f41b18593080a14fc09f8580855f006c47a863b17de18fc37682af08da258204ac319012a1afa157c71f081e0b14356424b8c7611b4340840f04950a8628e863b04d2065c27c89e10a86168c2c9876d137a22c425189ca84770a4400d8e970a3a1b44577863b04761c9420789cb0576092c32d829704fa09a40cb84f913c2150c2a083f70b8a26fc2a7812f09663b3214bc8ed0c1d092e00d829684770a4400d8aef000220ec0a8846d00363a5c28e86af0c760ac434086870dfe08ec120865b125e08c412589e105420ea421042a18a3a006c39985930a86039c27c88af0c1d08ee31d86810dfa1bc4372868700363a5c28e86af0e92198422f823b119e092c39983c113c2164c5248d5511862a94543423b80360ac4155823b052f272c47683cb0c1e2f2c49942919e3e006c516869314cd0546148829302a229ca149c69114550546148863b02a223c43638a710e6a0bfc48041518c760a441588a710e6a35240a842918036139453a428d8dda15e444342858b5a100c1a985f884f3141c3a142778a06221c31d8453162e1e9421b8810824f15b409342758b9e03ea136c30b058e1502125c37d076109262e680fa848b366c4c0405d823201740bb88990056315211fc5d117f102d613687fd0ff61e6c54880b50cad089e2ff8ace83c7078c110c7590b8e1dd210cc2d505b2260210ac21f085107e61ab892a83c71b6400d8e9d080e338a060c01b07a215240608cba83c318c4359865083330f641ed82d30331070e3978029195906e637881b88383006c4c441b98e4a1cbc14f86828243048407d41a782d20f82093c375024e22620b5c495093a069c75640dd82e212340b640cb834a25d2063c0e70226307c07d40bd86ba0e5a055c0af015621aa05ac7170c9614b2059c5d9112d0186538805b82d6016c000801b13ee02d40bc851501f602cc0308a728167084c00d804d0106192440e80b3084610a418d84e30a260d7c05e80cb037215440e1857714563c7c2218adb0ede07040e280dd018d070e0618b0701b6222a0dcc5750bb618aa05ac01b02d614940ea876303361a7a02dc01b00b612c4532405b8e8a15d42bb854f02d61494000801b029205e44828a2b14ca145402d84690bee03ec2d8885515a2219c46281b914e61d242d985d9008a02d20dcc01b103a07842d341b5803629920d8c01b14e5069600d8082830b)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0ce87730e561c7c497839281df0d1c0778420833b249c21486ff0d0a239c18c839281df1bc41928684800717dc28985b50b6238642a3885701de03fc547800282a701ec09a893314e2000404789f880630f0c307402582a601ec09a8933000227e41098a7102ae00c44e587e5004a10a45278422804b084c1e1860f022616240dd802510c5054e03d8135126600044fc8a710446023c307413580f60004008802114ce1a3c5388153026a139c30789f914aa03d43f981a3054e06746f780fa833b0f5c67b8728826b054c158802100f6299c538868f0022295400089f9033a0f2c4e581d30157183c53a81350155068e2da85b301f604d609a8a7480071c5c31986310c96000c4b68528833b27843a9802100f6299c538868f0022295400089f9052227640f18a7509ce27443f283bb01f5054e0a482b100f6152209ac6d9190e343a03dc05b003601ec40c860e80f7006c4d180210522004403d40218022008409a801b0526248209ac00113f2008453881350022054a05cc0b902d9054e5108a751396295451682b102a6061e307818382ae15220a9c74913963a6442580e702a504d60108011073a23b41e5860f12662cb4108830c825b1d241ed8183081603fc077858500060cac6764021826a0084538404b833a2c8a010c135004200044fc804b0022061c52a812d03c609dc14b4187826a00840b7c16313950546282849e804304d45388151009604d4207800113f218ec239864900221a544468821104a11ac0108681063e1de437e889f1ec6302a010c63b08a629540b780210b22165c0c386cd14ea074c525418791e223d439e848511c20bd427286e50e3a29d20b7ce97086e23c447a86ed11c21cf2010c40f14aa00843d2816f0e56068a0b7c9330c760ac44de8ea68043103c31d81cf0e6600843668f7e82a304d4025840f0022295400089f90c7611cc324838102a2119c0c38695111a20940b785210e66073c0d1416f8c76114c2078e9700261bb40b782791485073e2d88ad1118a215c552874709ca29d438e85b30fba0c543758764834718ec2298503110e338c1e085931491061e09a8a7082df103c15486f30d0505461c081350096103c0088a55000227e4538863b0d021b94239864908a6258434a8ce3111a14841e088210e6611ac272859314ea1c74525404b809604d600d80011076004402d893100f60f4430740d7803620da03dc559003607543b18745033615c2025c07b14e2000441d80110096035c52a812d89ca3dfa06bc0d7025a140c07d81510d9e1b4474b85c913d617fc2cd86150b3228ec42f813511ed05461a0892b012a001c08581cb0b5a061c431412d94aa035c28184e514ea0ac40d0812d068224ac711865f063a0dec0e58347055a2a243518627126607a40f583bf09cd04b62df85030e921abc3b588b7109a17d40968933162e075a06bc503043e083c4f68933039624ac38686c10cce0c9c6fa84e6809729c4000883b01ae03d4025412d8b7e140c3578e970ed617fc45b800d109a2c5c2fa893281eb21ac2ce822c81af139407a8a74812b141c77e407b94e201ec06b872514e2000441d82b1012a03d4281821f162e1a8c006858f1d2e312c5b781cb068e07ac0f4821d009503d600882e281af183c0088a7114aa000441d807b012a074c281821f162e1a8c006858f1896072c0f581e908e2127424a806311da233c1dc40959006183a03dca2114e900863978d231699004604a815101ea00443478a6714e2035c22b815b025a115c15887e702de01bc2b6807b004105be22b802900f6194a0adc471093101ee30782b100f63a5c5e087d70a9104b622b8beb056204b42728e13126629d427c847102b6073c2bd854301c204565ca80fa81af0544008868f14ce025422b8a7117d603d4278850309fe338c28e80d709ca29d43a48e1309f23c842a1854f0b4617dc2f940d788ae2fac27f8ce3056201ec3688653178209ac100853c80f714741588ea712661f5c0d1846f02de2902008c00102a227e404a801101ae01ec2818a7081af171414e8a7080f7054406b8933012a00442b280f5000227e4158807b045627640eb800d081207a456e8ea680f7054404a801101ea00044fc8a711396159415889d9041629346258a670ba20d1c03d811519c5035e04a80110aca03d4000815113f20ac410f80d7139608ac281820b0d461e9453381d70ba2338c03d80a9022b378432040d7802200040a889f9043e02542b2805d169a226404f850503ad00e674b84e08023004404a8151000227e41138a75046600e4307822b011f0f0c01dc157139500e609681270236299c4e586ab0e51004611980110c1e1e0c3dd803a802305441138a750456025400886d7000227e42d682330ada1d2401c80fb1c8622c45708d5507861b944e582790e12226427f8731169a17ac37c4039800205444fc8095050a23b2008c2b1012a00040a889f901ea08ac11981e5044e045400880390f76183c0048a75011e16b41a9860701f6107c1f6882a807302540a8800113f2089c115823301ea045415881e5002214742b68039062600ee572803a8073054404a822b0466089c53a8a5b000227e407a81150ada183c01c80d70c0e01a40bb40d7800227e4047c23511d900e628e846e8023299c28e84ad0ada29d415887950022296c150845901ae) (ReplayFast.packedGroup 6 0x1dd42c8827504f6026c510801b06ae0d1c0e586ff014a0254207816e812b037404a86830e5e2cd40714095812a032415540dd818e1cbc392837506f20aac34140c787260e544348033024902960e5834700de1d643ba85a3001e119c00d809b03c6249c21181e701ba039c4eb807b8bee05ec70c400f80de1d6404d807f1442078c00d800f081e1dcc077803702d615f4493842906ae067407140378a0e1c0c052400f80de1d6404d807f0eea164403d800f012a031c0f1815706c2288400d857d02d6141c2fc80371d4d031e07782aa812b190c660400f80f6026c03f8a21053e025400780a6812b0d5c04a89f080f701bc3ac807f1442026c3b986850dfa05ac00d81e300f6055c2be407b80de1d643b986850eea1654343872f04f612e432186f105d20fa437f807b014b2d9c053409583ba10a203dc09f08261082037c07f00f6029400380c70db2004c27f86d3168e02543bb8c110de2135424c806f02ae0aac3b987270e3e1a1a063c07b014a01fc36c801309fe1b4c04a8c110e0a19ec6e387470eb6031a03dc07b0db2371c00a407b8c8601fc00d871f0e8e1d6c3ab801509fe1b4c04a828518221c14063831f092a126449782ed00f6038e14b8974818f1b9404d81e30036038a052c09b00fe078c00d80c7014a1b6400584ff0da6025460887050dca371c393871f0e8e1d6c34380e388ce06e42fc803701c506e652a89e1139617dc2d883f70cd505be00d816f12e9038e00d818681933a9c1b040a5814a13fc36c800a814b078c00d88f900161b4c22a8c110e1e1c14052867f02ae15f424a40c78036227a02ac055066a1eaa040c6bb0b72020422084ca80ff026c03f40ab87ee203c570830f0c06102c40582d90f16225203fc07f044e02ac06384ad0036253c0f18a6712ea038c1ab80b51822142c0648428816b0d9c1ab81e3003629542ae844304f606e405a8153123502d613d82570d5e02d41b3838e8373095c32740c7815601fc3ac801b0c1e25d402880af0eea1dcc1ab80c7085231a421081dd05e203c420940ab844e01fc3ac894f03c61d8c00d82b1052206e44eb855d049608a407f80f70c1e285c4848a67015624cc057844313960474102824f1b4e278440987ed07ee33b4049424b8ec609d4125422983c6275c2da81e30036299c057824f040a37fa0dcc01b07a2023c4994153842610a2063c35710962ecc2148395084206e40ee841280ff01fc36181e3095e1bb40a9407f80360adc67189d7070e006c4a78763097a1b4c6168dc7056a0a1c578872b0e8e089c4f08c11015625d44e5807f0796048a03fc01b14ce078c1ca80c71092214c427880f0fa22a4407380af0036299c4848a17070e078c0a481571f0a106c4e582290522366c1b783f700fe07ec0cc42b7844e183c00d8a550036253c533801b19c61b4c15b85ad185a1c3a15bc1e30da60a1c61088530ffe040412b8c7f0183278408e80c102450a1e1438776856b168c3bb42af93ee078c4fd42ad88d2156c24042a78b8a2ce2035c49b092a01ac28742a18d521bda112c063022205da0f6c84b1a420dd439b83ce831310340c481ec8343068411241bb834217aa092c1a1024904ae0d0812a81230684048408b8342022a07dc1bb01f506f60de80fa837f06fc07d42998bb603ea103c20701f5082610480fa810b021407d4087810e03ea088c11101f5047e08f80fa842f085c07d4213842603ea149c5e101f5043608680fa8217042c07d4113822603ea044c08901f50a362ef80fa850f178c07d4191832203ea0dbc1b701f5062e0c580fa8313062407d41af835e03ea0c7c18f01f506360c680fa850b1dcc3bb85930eae1354009800b002a10d2140c37f1369003e1ac800e80bf1d2c02f40ab803602aa138c271050d09e6257832284d7006c2bf4267886618e206cc13101b1068e00d81a2826f099c09b404383ba010a125c01b0d39083658b820c847f147c50f423d8036343a0e7c25b039d04a61c18128846b18ec3e140bb89d602ea060c387018108ce00d8e96845f005c1d9422b80363a72012c017004905363eb814c844f28b400d8a2a8447242400d8904824724cc00d893081cb285c00d8a1280ff06a40d5807f141100de1ba8df5047a0ee2004c975087a08540728009024600dc22f82910446299c0f18a750b46171467186ed0e0e1abc36b824f0cb221ec7af42239b6a272c4ba83170ad2058a072c21512ea36c423180e509f214e429d8bbd04d2077c37e824a81cb08542318db1072e084431d865b0e0e1c3c15786f10a12171459c80a70c32065423680e5051a168210ac5011b6d082e1678397005636c2102c6af0d721dcc53a4201962e140c10f877083eb12bc0fa41e58532159422b850315022fac21b81f50e5a08fa0ebc35704290106187804107b5073e1a48300838f093c31982d506e235b411782b705e507160e5835b1431054e2bc8704826b3d4407d407b8e560e62012c7bb1f0a1e0c56c4021838a03ea008ce991f1d000e000807b13f204d44998153004a03ec158802114ce29c4347801114aa242450b8291000616fc08e89e103a6276428187e5162e1a8c3d2800d049e1ae47af81d7189622f40e381e9065a1f443f8817105e633b407382d305aa081449240038c1e03ec52a8909142e29d405581e31396047435089e10ea60dbc0bd800308ce)) (q (ReplayFast.packedGroup 6 0x13e0bf8b7d117a1fc435c824f19da22dc43c87d111622b8440785bb03ee071c09989c30f2e03cc3c5832f0f59008e047802300c2038409140238036018409180810046013c52a81211096017e1e581f0809f023c3a4817f0d7201846dd8122808b088c07289e106de02aa011c081000220ec047874902fe1ae400d80610246088c07280cb016229540d1855f0bf622c445e88b71176203c570884d10f221bc02280eb00460984020c8f715fe1a62011c01b01622954260817f0d7218bc58e8a2d00460104744810b176501061bb801b045a0e6c727835511ee08e41f140238e9205fc35c89e106de0fdc388805f081601043c68259089a03e402780790045023e0308123010206c404d808f01320ac4054c3cb018e07c204cc1b1000220ec047801b019601441ab84290842045c0ee841301420682047c23d003608343ab8e8c80c30184000883b010205fc00d808f013206c435c87490b761da445888b71176215443c886f015213040f8824f0006374c41886590e2e074c52a8127044e17dc23a40a9811e02640d8817f0b761d243b488b710f222f43f888b1101e1ae400d808104460394054824f000633b432c8c5303c2074c52a811b0e52024e049817e8153006c04080a901622952060cc7113c102a604c81d303610266047801b04460394000883b0102003c142811d02ae27840f883f706de1d4c0bf862f01320db443a40998ea605fc0a4838708361a3c317824f1a66094c0f086bb0e72161a047c01b0102000441d8bbb046d0206307822b0c1e02041588549000220ec538860f011e020602884d70152183c0a980c109820d9c000883b14e2032c0eb8001107605fc3a4824514aa1ae412b822301ca390c2dd88b1117a22dc45c87ff10f23be407380fd01da026411380810166064c32b847b08fa3462059cae102fe18c431984fd0bee1e3c0598e348153054c06084c100a2032c5388001107608a40eb817f0c5e183c3a48367048a29541ab86b90ec6095c72185bb116222f445b88bb028e200444087ff10f221bc589806d07f6043c77c86570aaa0a2c05480e7087a2f9c08c817302b6119c0f7812f09e219d43bd83a6848b1ae40808b3310a23be2060c60f018208ae14381a4818303040c1c285036103060d881530c1e149406081a5045609ea060c60f02a6088c0728001107629c40f1800f030603040bf868f0c5e040412b8c7f05121fd43fd8449089a090c40f81cd1522145c122418382fe29c40f1860f02a6095c26083671139054e3078153050e060a149c06907790a1e1e8805b02450a16538809b14a909ee1e88122830709ec0f880011076054c158860f030629c213dc03102a70694000883b0106032c1ab805102a6135a138c2490b3606fa117c39b15ca08ba0d7c1af07c1047e08f889e84970d240a942378426044c1ca8bb307360de41418029005e05b401080fb0b2a30320d8c1b114e902664f1892706860262116c72b168223dc1ca422b803614540ae4119800e046446c422980a2135a106c773047a09d4115420785261dd2100c12f040108165e1810e84030a2c1d3418b840e062c0df411182220af20f8c9cb003627220c3c1e30532061c3138c2d06e5076614d84f8837317443e041b58a2a048a0cec16f1231066600b80251265065614880828313140c523802b03bd061e14c8776822f1d6c08b40c381863e1a0bfc1b514cd05ee1468089004105be2fe8209042e19343e940c786ea031a092c01b0ba6159c1384103846e22141548d4281e30c14181802f011503760a08188801b087c00640c989e2182c081408189e6020204cc3f1124d024e1fb809308960662029c50303c6087c58b8095001a032479a403b80a60262015c1250076136c35280dd0036338c2c9801b0d4a338c37f81e302de0b2419382cf0dfa1bec4c4885904c219f433c87e507460a546d0802b0869037606e803b003603c20b7c2730746096a0b5c1390851051e53a8a2d14ce183c7af887b0ca904b62818b08824b00ec00d81250e06187c2148988824b006c3868357131103c626b81d7131101c638682cf0a1201c2077c2b100a1037601d82b100360142064c21f001a163c0f488291961010e10f85f9081214240bf403b8036262400d897503c6032426d821f00760e741e1860f004a0254021858f0c2e08cc658882903b239b204ac21f045a10a41a380950395010e1ce821f09b6078c06e8233196215a408d800d105205dc38185031d52109c02183b681bb078c00d8a75023a27843a68025073a087c4ba86af0b461714100879514aa28b43b588b1117a22dc3f8884d01ba00343818509084e206c0f88043028d037640781e3003629d42c1836f1212285c2a780490a26269c3e6852901fe10f421f893f052a0fdc120812c8077006c01d40c9803624cc052c01b12ea006c1e983cb13f203d44e5409583d6083408984ed073501fe00d807b94ea0cc4091406f93c233fc09140378026065455b400f80de1d643b9827b001e01bc3ac807f0eea164404a84290842077401b80a501e201ec3788677137a104a03dc09b00fe003c04a8037014a275c214842103ba01bc3ac877504ea168c233801b03c61c343cf8489091606842fc8b2d171a039c03d4037885210840ee80c90e1a122c178803681931bc433f8c83014d029600d81870036038a04ac06f0eb2) (ReplayFast.packedGroup 6 0x944043893301a227841b4801d1c8622f43ff838f01da03f445b887911622b843a9890914e2015c5168291010202cc328881f0d6217dc28c8f7280af05fc00182e500c2183c0278251005a03444f08369003a390c45e87ff071e039c4588ae10ea6103c0008b1300323a4c0bb8281113e249c22c8dd700ad021e014800300c2183c03bc3d1009d00a600080770006295400b8179138200741e1802880ef07c403b860f010e0f0c0d2408980060d3c2ee8776810f01dc30783c300020a1403b860f005a29d400e8e43078a24cc4588ae112ea0304172800306921eca03bc003002e272c0cc83cb016101ce28d813a805b00b41724041802610aa017c003002e05e44db8367123e00742198431085e286c3a487b910ae29fa016c02f008200b4027c1a500a100b620a809d000600b40178073009e0f1430740538b5a014c03b82b305c20c1404281b7034d01de029817b0492338a039c02f0083000c020860f024208ba020c3d1005900c610482170c9a05a405382db035e0c12016c02d000605ba016c12300b6000c0cc802d0062092c4ba402f8002275a016c9cb00b62462000c0030002006c00b817900b620dc0914001800200b407b819f003900b60008003005a00bc15880411d4e3484425826511ed0106016802f09ce000649980011076000c0cc860f005a00bc476803b82ae29c2016c1d3003b007401d89d6803b00740d2802d0006007400b8179000220ec00d83c307a206d40ce402d80b60076000883b0006021c00e80730a9228dc274401d810e000441d80030e920224260897500a20d2426b80410d92096c0738093011e16fc4f0876b116222f440787d10c060b440e7830300ee137c01681ab011607bc00e40938112021c028802309ad022604389330796024c4e54087800220ec001821f004a183c2fe81850941014e01081bf0112021c0c6819119c6014c44f4093800220ec07a8a70811f000c4ba807d0b86183a03ec3c5126501ce307801714ea0f7c323858a8083000441d80030d5e010202bc40f05521bc4341404184b60d2436f80bb085100ee172805700b6087c2b4800314e216b4020803b0006015c2b4807d00e6183a040c6b7012901f608d8b2d04da0e6a039c3c303e101b621c81fe80bf017c09140578076000c02b860f002e08ec0cc4061802e212c3dd84f880af09ec01d40538eba04a2027c0170161010e086811e808328e42fc804302c100ee0d28989010600ec001880c807706940288933016232ea014c1a5005e00a437a8a54805f069453a8083000602ba014c05b05c6032c0d28029098229d40418003000220ec1a480250c1e05fc05a863d119209e412586df030a086c4f480f08053000c000883b034a020c06581b1044e01442d6800f00da0814210402392ea2d04020401980b6018c14940038006008c0d64003809e1d240bf86b90006168c3b5887b00f9000e01181c1011e000c03082270102006c0398a550126032c14883cb03e20dd42078149099a13e46da886915ea0aa44f6828b050600bc014873d00ae05fc12785450a86144400c887f0fd60afc196862100750066027800301ca088c030822700a6020401181c1003601cc52a808f0126032c14883cb03e2052426684f91b6a0a0c00c862913c205fc35c8749049e02543c88d9b1ada1c64504807d0b5e13f407481310f5e22ec5be407d82fe018411380810046070400d807314aa023c04980cb009e1e4438c82911b36000c072822300a60f2c0f88375081e052426684f91b6a21a457a82a905160a0c00c862913c21ae43a4824f012a015c3b5807d11621fa440782bf0b0e0cb408340958b8211047b7876a8127006c1ab826109f2024c04a802b0c36304204ac01b09f225c42a18215041608fc39e409392e2150406a820a811f013c0298061044e088c0e080030e9205fc317868d011e032c1e58057158220c40f8887510fa16bc3148881105a2784121855b08d20ab40b380d90dce10b2047c081003601cc52a82b10161018601181c1003601cc52a856500c2276414e8189037217143454061809e008c0e0801b00e62954040806101961594281800302921d240bf86b90ec620c42d18a4d0c46083c4f681cb0c0a1e54153870b09f234bc3728329154206040f840738006052400d804f02fe1ae43b1807b00a7008c0e08003014a0d5c0b540038046070400d80811266087c047800314aa15a408d882902ee06e402989dd0e620e5c0618029147201cc0f381da80a7014c35140038046020404780950036013c065800302fe093c08e89e1044603943a486b90b7e3d7c4188c53116222f445b880f0fe221e46768d9b0cb210f42218093145a07c458b83e70209023e01181d680f31a8c01581f880c3008c0f1850303f200ac2b28795149a188c1078604809f008c00082af010206c40f18a710106013402d8125024602a401181e3009a088409c829902d61dd427187570c0a061a011c08102fe039411180610246008c5388083049e01e40fb808f0ec61ae43a485bb009e0754721883113c222f445b88bb11d62ecc3e8887910de089c0ca80e700ae158c0f08d6d0cb206a41848a7d01a610b2047c0610246008c0408a71009a066c4eb869b03e2212c0f684cd054501e6040802302fe01e43b181d50242212c39486ab03e101e60d8819b13ae081c090872b0729))) (q (q (ReplayFast.packedGroup 6 0x3546da80a5006a020200cc9890006003c00a8a75006e003c0878003002a00e40048a55081e03545388503011e03cc2668ce300fe227c6d085930d5e0bd200acd211096042c059400f9312003c4c48a750c1e0054516800914aa0b0430780150072011400c8a71000617e410f840f01aa0d6c284870f00560494524846d0b360c7c3438111075a02e40de40198072183c00a8045000611b45388025147100564c4805714ea00540018019162e087c0ba814101b600cc395889901420174030843511c201dc1504033962e000c00c821f01b60fbc00480d500d204ac0308033010101a6001801907de087c58b840f001208940888b4d077a23841fc80a100ee36b202ecb171a86054405340578c1e011602b8002806f1d241ba88990436027c073840f00d2040c01b85bf0ed222c457082810e2a074c58b40378012275a012c40f01aa1a1c340832706b61bfc52180c680270df42008134800700dc001810504421c4c3b9400393120114009805d00fa000c01b821f00120354538812501a2030405880630166011c7c281c4800712b40048a5514ea011402e801d0b7e01f451689cb009627841fb80250e92242406a80c10d5e1dac45888b7101e213428985530816180c02489a70f9a0b6407f8002803b044c00e407d9312011402e8037027229c202ec9cb0026058c4ba4013808a035401680130101011630784a11312183c01b8a711396075c03e4037806e00e653a801580120b8a009c089012602641bd809508690026022805b1312003c4c48015008a29d40048387002600e42b4821f00ba0ef45388077813e076a01cca710e920114002840f01aa00e4236868100ee1b943578e531aa900e602280290ada00e41f3851d08de0ef2009c015008a004c538407781a2191406340458e7600dc022800900af24cc027c39d07a21302022c015006f2624007c00f14e100561728a7514e21d240a58009070e03540a389cb06ce005401b88ed048225d4069813106ae043403b80cf0212147c0278e43116222f445d8ae10ffe21bc1c780fd008a0e1402b81bb0b26165425c846d105635541f686e507d61b5434240578b761d2405a85430a9e015c2fb8ea101921832027c0d50426021c1248125022e04f402740878bee084c086851f02120d5c09880d301aa021c4e581470a86015c04e811719c60b0c376816d0e12287428580bf037902761098109029a063c4f081bd07ee0e7c04688cb08322aac4048200802b03542b4821f0286054c00a81d708da24bc391809d04fe08c408b86850b8a04ec37e862a802b034c00a4153828615a406a80d101ee00ac05a862b0c4a142437e85ff08da029c1528684806f0f0c01b8974827b0b0c227403786ae03540438147002e03dc04082c9059e080c28e829b00ce249c21a80a7021204f401b81710e5614d468588a4829b14740c882711409052e27480098e760b940048a748017103c06a899a8013002c30783751872002453840019cee0002051c0a3000100460088000828f07d4000414383ca000209fc1c30001012e02580008277050c00040398072000209cc277000104de09b8000826721b400040bd817a0002098c14d0001037e06f80008007000c1334047808e000201fc03f000104be0a58000825309bc00041278fae0002092c233000104861a88000823f17b4000411d8be2000208cc6cb0001045e31f8000821f08d4000410d9d060002083c1c9000104164d0800081f30b2c00040f7939e0002079c887000103c61a2800081db14cc0004097812e0002075c669000103a65f5800081cf1d4400040e59782000206cca210001035631d8000803f000c00f40d38dc60002068c8f10001031e3bc800081871d7c00040c187ea000205dc25d000102de1a08000816b02dc00040b384220002058cbbd000102be1d5800081572a0400040a99dce0002052cb71000102765f4800081370bac00040999d32000204ac4d90001024e5868000811f114c000408b9ae20002044cc290001021e5fa800081031984000407784c60002031c27d0001018622d800080b3117400040578cb60002027c65d000101063688000805f1b34000402d84e60002014c45700010026000863b03ea02b41ba84bf081e24cc0708247001211b46da89610d02084467186f10b8a0f0452185091491004e000840f0c7607d441e86d10cba11b445f8779119e2584084813f161e0d8c009400b8c1e002c499811b003b000459685e8802f0164000400b89ce002a004c00109f209a4123863b14e2273c47886610b8a147429c80090e06077a00ac00103ca1b442d681430e0d002e00081490c76183c4ba8bf504e636c446d839703b23832001c6490003000c000801d1406005c0448e1707be00540058040802f007450b805b123e000c00b817900ee00ba00ec00113ae0204000818300ae05fc001802900c2183c0278251005a00743a485bb1c8607f445888b711762154440887910de350435b8063145a111c2fb815508e9018e014805700060b94030860f009e0f44499801d005a390c45d886f117a1ffc0bf82510b761d240fe843d116218bc23885f710560fb4031833f13c231fc40f80e70a22381a031c001162600740f7861309e2125c031816502be2d3473a83b880af015c040c05b010e048a02bc0010306000c172802900c2183c016817f009e) (ReplayFast.packedGroup 5 0x105401281490c1e002c4848a1714ea28b42608a710e9209542ab84690bee2e1c2b986e90dce00a441c8817003e2784009882b1d4207cc1ff401f80061d242fb802908d215cc00f40298d7a16dc2798e4a803f000c1b48b870dce1ba42fb846910721e243df882300521fd4413801f18ba12044a582b9118e3542014c0030bee11a4407885515c2074420880730f01002e00180090c1e242450b8a75145a29c43a482550aae11a42fb8b870dd21b9c00585bb1d4217cc2b981fb03e60562005c0410b5a1d24109800b083e27841f685f906d21f7404288cb060a205461340258a7a008607780018002183c00ec4a100060024026802f047a0d5c38784cf0189000600080e28017010401881370086014a000ca550002272c0048a2d14ea000c72188b110aa155c234882b07421e02000c4d70c1e013401e8a750e92000c1ab80eb0426053c45283ed040a019c0b489e100160004086851f003a168c1468b77011a22c43d080fa803b00842a1805901190006001820500ce053c16483250002029c07b82490315002e001804102520c0c45382c8801300243b1800b003600743a2856b0ae2066c4eb401d801605e40058b210033006c06b8930802304143ba877304ea022a006c0d914e1002e53880d90013002c50a8a750016004400c800314e211c40058b1700121a8c2818c9d001a163c6584011800600740078a551266002c00481d50a06009403d85f50d5e212449580b70e0a21541a381cb06f627b437d84af0972005c658826b002207a40f5821d1395009600180f1013604b4011c3270df500760058019828629c2005c00b00b6002400e8935003237cc52b40198032002a00ec0090016006407081d3125100660d980bb0ad600a400d806b176e3274631400b94ea000c238800b00120b8c2b681270b761ec42fb882b11760fb44378a7101ca02ac27887031d0e184a005ca75032e0026004805b001228540d88003001211c4005801b005215ac05d80af00d6041c03284ad095e0a34036400b82ba0514091400980160074004800b0c1e006412f88ec803325d403c8a708017003c4998015001500462818d110c4d00260048a7503a629540088a708027084c20080130c02107c06e81ca802300a42b6814f015203a44748e750239002600486f514e9003e499860f009e135a004ca55001202b4499800b89ce008a004c53d005200240748a708013041c0218115005203b42a1851f0219000e39d8003001e037c4c480090006003c1ba8010801329c4007800306ea046400a801900720144158840f0012018c059807500160aa44f68a430a120d6c06680470121002600780030012)) (q (ReplayFast.packedGroup 3 0x402589e100060a3c2fb88c718e1004e02f800b8016004600180010196025c0168009010603e40518081014a10d408d812f06f200fa005c083019607c4000813301360a2c03740018016016c000400f8012089a005c001003205e2002c00308d217dc42a888115c225742a68ac317610006007803b0002183c00789cb14e2075c2414001800600040048a2d0aba183c50b8909001629c4017812100220ad4578810113c20da43a9800f003a00140288255049a31fc3fa87fd101e22040e682430f360124298852b087e111438b82190f1e0f7402a83d902fa0c443c9400b9efe00061428a5500060084000839d0012) (q (ReplayFast.packedGroup 2 0xa000c00500b6001408f8000800b00146a48002800b00140068a74800b00040018015126607dc0048a2d0ac60e7426087490b760f24002886680070004001805b023d000e02f8011001600040048083019600b400b809b06ae030c0018071000e009c09f80bc8007008c001400b801e002c00981f100b6) (ReplayFast.packedGroup 0 0x5ca0004001801b0359000e538800101ea)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h28 h30 h43 h56 h58 h60 h63 h64 h92 h94 h116 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,Z4084,Z778,Z778⟩,Z1580,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z267,Z3784,Z267,Z267⟩,Z912,Z1842,(R Z2641 u116 116)⟩,⟨⟨Z459,Z3929,Z459,Z459⟩,(R Z1123 u94 94),Z2051,Z2895⟩,⟨⟨Z606,Z4004,Z606,Z606⟩,(R u121 Z1277 121),(R Z2274 u107 107),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z804,Z4104,Z804,Z804⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2479⟩,⟨⟨(R u71 Z321 71),Z3837,(R u71 Z321 71),(R u71 Z321 71)⟩,Z952,(R u37 Z1873 37),(R u37 Z2719 37)⟩,⟨⟨Z485,Z3947,Z485,Z485⟩,(R u71 Z1169 71),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨Z652,Z4023,Z652,Z652⟩,(R u28 Z1347 28),Z2325,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R Z4124 u56 56),Z864,Z864⟩,Z1724,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z365 71),Z3881,(R u71 Z365 71),(R u71 Z365 71)⟩,Z997,(R u37 Z1907 37),Z2780⟩,⟨⟨Z525,Z3965,Z525,Z525⟩,Z1212,(R Z2167 u122 122),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z702 u94 94),Z4041,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u28 Z1395 28),Z2349,Z3425⟩⟩,⟨⟨⟨Z181,Z3733,Z181,Z181⟩,⟨Z892,Z4151,Z892,Z892⟩,Z1760,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z424 65),Z3906,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1058,(R u37 (R u7 Z1962 7) 37),Z2802⟩,⟨⟨Z579,Z3985,Z579,Z579⟩,Z1232,Z2238,(R Z3155 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z4062 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1494 u94 94),Z2374,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z4090,Z787,Z787⟩,Z1585,Z2437⟩,⟨⟨Z293,Z3791,Z293,Z293⟩,Z916,Z1849,(R Z2645 u116 116)⟩,⟨⟨Z470,(R Z3933 u60 60),Z470,Z470⟩,(R Z1128 u94 94),Z2057,(R Z2908 u116 116)⟩,⟨⟨Z628,Z4010,Z628,Z628⟩,(R u28 Z1290 28),(R u37 Z2285 37),Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z811,Z4109,Z811,Z811⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,Z961,(R u101 Z1889 101),(R u101 Z2740 101)⟩,⟨⟨Z490,Z3951,Z490,Z490⟩,(R u71 Z1175 71),(R Z2138 u58 58),(R u121 Z2940 121)⟩,⟨⟨(R Z675 u30 30),Z4028,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1378,Z2333,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z871,Z4128,Z871,Z871⟩,Z1729,Z2541⟩,⟨⟨(R u71 Z369 71),Z3885,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1018 u92 92) u116 116),(R u37 Z1913 37),Z2786⟩,⟨⟨Z546,Z3971,Z546,Z546⟩,Z1219,(R (R u43 Z2193 43) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u7 Z710 7),(R Z4046 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u28 Z1400 28),Z2359,Z3439⟩⟩,⟨⟨⟨Z185,Z3759,Z185,Z185⟩,⟨Z899,Z4156,Z899,Z899⟩,(R u43 Z1773 43),Z2595⟩,⟨⟨Z441,Z3912,Z441,Z441⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),(R u63 Z2824 63)⟩,⟨⟨Z587,Z3989,Z587,Z587⟩,(R u57 Z1242 57),Z2262,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4067,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1498 u94 94),Z2378,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,Z4094,Z795,Z795⟩,(R Z1604 u127 127),(R Z2458 u64 64)⟩,⟨⟨(R Z298 u69 69),Z3816,(R Z298 u69 69),(R Z298 u69 69)⟩,Z932,Z1859,Z2657⟩,⟨⟨Z477,Z3939,Z477,Z477⟩,(R u7 Z1146 7),Z2064,(R u57 Z2923 57)⟩,⟨⟨Z635,(R Z4014 u60 60),Z635,Z635⟩,Z1322,(R u101 Z2307 101),Z3324⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),Z4114,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57)⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,Z970,(R u101 Z1895 101),Z2758⟩,⟨⟨(R u43 Z497 43),(R Z3956 u56 56),(R u43 Z497 43),(R u43 Z497 43)⟩,Z1184,(R Z2143 u58 58),(R u121 Z2944 121)⟩,⟨⟨Z682,Z4032,Z682,Z682⟩,Z1386,Z2340,Z3386⟩⟩,⟨⟨⟨Z156,Z3713,Z156,Z156⟩,⟨Z879,Z4135,Z879,Z879⟩,Z1749,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z389 1),Z3898,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1023,(R u101 Z1934 101),Z2792⟩,⟨⟨(R u28 Z552 28),(R Z3976 u56 56),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1223,(R u43 Z2224 43),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u7 Z720 7),Z4052,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u28 Z1408 28),Z2366,Z3458⟩⟩,⟨⟨⟨Z189,Z3763,Z189,Z189⟩,⟨Z904,(R (R Z4162 u56 56) u60 60),Z904,Z904⟩,(R Z1817 u107 107),(R Z2618 u59 59)⟩,⟨⟨Z450,Z3916,Z450,Z450⟩,Z1080,Z2011,Z2839⟩,⟨⟨(R Z595 u92 92),Z3994,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u57 Z1253 57),Z2266,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z761,Z4072,Z761,Z761⟩,(R u63 Z1560 63),Z2382,Z3534⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z800,(R Z4098 u60 60),Z800,Z800⟩,(R u28 Z1612 28),Z2466⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,Z945,(R Z1867 u116 116),(R u37 Z2710 37)⟩,⟨⟨Z481,Z3943,Z481,Z481⟩,(R u71 Z1161 71),(R u57 (R u43 Z2076 43) 57),(R u57 Z2927 57)⟩,⟨⟨(R Z646 u69 69),Z4019,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1339 u94 94) u122 122),(R u101 Z2316 101),Z3333⟩⟩,⟨⟨⟨Z87,Z3668,Z87,Z87⟩,⟨(R u65 Z849 65),Z4120,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 (R u65 Z1703 65) 101),Z2511⟩,⟨⟨(R u71 Z361 71),Z3877,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z978 28),(R u101 Z1901 101),Z2771⟩,⟨⟨(R u43 Z512 43),Z3961,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1199,Z2158,(R u121 Z3040 121)⟩,⟨⟨Z691,Z4037,Z691,Z691⟩,(R Z1390 u92 92),Z2344,Z3397⟩⟩,⟨⟨⟨Z162,Z3719,Z162,Z162⟩,⟨Z883,Z4147,Z883,Z883⟩,Z1753,(R Z2567 u58 58)⟩,⟨⟨Z410,Z3902,Z410,Z410⟩,Z1032,(R u101 Z1938 101),Z2796⟩,⟨⟨Z573,Z3981,Z573,Z573⟩,Z1227,(R u43 Z2230 43),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z733 71),Z4058,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1469 u30 30),Z2370,Z3477⟩⟩,⟨⟨⟨Z259,Z3778,Z259,Z259⟩,Z908,Z1825,Z2633⟩,⟨⟨Z455,Z3925,Z455,Z455⟩,Z1109,(R Z2034 u56 56),(R Z2857 u127 127)⟩,⟨⟨Z599,Z4000,Z599,Z599⟩,(R u121 Z1270 121),(R Z2270 u107 107),(R u63 Z3225 63)⟩,⟨⟨Z772,(R Z4076 u60 60),Z772,Z772⟩,(R u63 Z1568 63),(R u63 Z2392 63),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z779,Z4085,Z779,Z779⟩,Z1581,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z284,Z3786,Z284,Z284⟩,Z913,Z1843,(R Z2642 u116 116)⟩,⟨⟨Z460,Z3930,Z460,Z460⟩,(R Z1124 u94 94),Z2054,Z2901⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,(R u121 Z1279 121),Z2276,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z61,Z3632,Z61,Z61⟩,⟨Z805,Z4105,Z805,Z805⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2482 u128 128)⟩,⟨⟨(R u71 Z322 71),Z3839,(R u71 Z322 71),(R u71 Z322 71)⟩,Z954,(R u37 Z1879 37),Z2722⟩,⟨⟨Z486,Z3948,Z486,Z486⟩,(R u71 Z1171 71),(R Z2112 u107 107),(R u121 Z2937 121)⟩,⟨⟨Z653,Z4024,Z653,Z653⟩,(R u28 Z1349 28),Z2329,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z865,(R Z4125 u56 56),Z865,Z865⟩,Z1726,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z366 71),Z3882,(R u71 Z366 71),(R u71 Z366 71)⟩,Z999,(R u37 Z1909 37),Z2781⟩,⟨⟨Z531,Z3967,Z531,Z531⟩,Z1213,(R Z2168 u122 122),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z703 u94 94),Z4043,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u28 Z1396 28),Z2353,Z3427⟩⟩,⟨⟨⟨Z182,Z3746,Z182,Z182⟩,⟨Z894,Z4153,Z894,Z894⟩,Z1761,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z428 65),Z3908,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1060,(R u37 (R u7 Z1971 7) 37),Z2804⟩,⟨⟨Z581,Z3986,Z581,Z581⟩,Z1233,Z2241,Z3158⟩,⟨⟨(R u71 Z745 71),Z4063,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1495 u94 94),Z2375,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z790,Z4091,Z790,Z790⟩,Z1590,Z2444⟩,⟨⟨(R Z295 u69 69),Z3792,(R Z295 u69 69),(R Z295 u69 69)⟩,Z917,Z1851,Z2646⟩,⟨⟨Z472,(R Z3934 u60 60),Z472,Z472⟩,(R u7 Z1135 7),Z2059,(R Z2909 u128 128)⟩,⟨⟨Z629,Z4011,Z629,Z629⟩,(R u28 Z1291 28),(R u37 Z2294 37),Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4110 u56 56),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1659,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z331 71),Z3861,(R u71 Z331 71),(R u71 Z331 71)⟩,Z964,(R u101 Z1890 101),(R u101 Z2742 101)⟩,⟨⟨Z491,Z3953,Z491,Z491⟩,Z1177,(R Z2140 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R Z678 u30 30),Z4029,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1381,Z2335,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,Z4129,Z873,Z873⟩,Z1731,Z2544⟩,⟨⟨(R u71 Z370 71),Z3886,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1020 u92 92) u116 116),Z1931,Z2788⟩,⟨⟨Z547,Z3973,Z547,Z547⟩,Z1220,(R (R u43 Z2194 43) u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z713 7),(R Z4047 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u28 Z1402 28),Z2361,Z3443⟩⟩,⟨⟨⟨Z186,Z3760,Z186,Z186⟩,⟨Z901,(R Z4158 u56 56),Z901,Z901⟩,Z1788,Z2600⟩,⟨⟨Z444,Z3913,Z444,Z444⟩,(R Z1073 u69 69),(R u101 (R u71 Z1997 71) 101),(R Z2829 u56 56)⟩,⟨⟨Z590,Z3990,Z590,Z590⟩,(R u57 Z1244 57),Z2263,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z751 71),Z4068,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1499,Z2379,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,(R Z4095 u56 56),Z796,Z796⟩,(R Z1605 u127 127),(R Z2459 u64 64)⟩,⟨⟨(R u7 Z306 7),Z3818,(R u7 Z306 7),(R u7 Z306 7)⟩,Z935,Z1862,Z2663⟩,⟨⟨Z478,Z3940,Z478,Z478⟩,(R u7 Z1148 7),(R u57 (R u43 Z2067 43) 57),(R u57 Z2924 57)⟩,⟨⟨Z637,Z4015,Z637,Z637⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u101 Z2310 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),Z4115,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z341 7),Z3874,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z972 28),(R u101 Z1896 101),Z2760⟩,⟨⟨(R u43 Z500 43),(R Z3957 u60 60),(R u43 Z500 43),(R u43 Z500 43)⟩,Z1193,Z2145,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z683,Z4034,Z683,Z683⟩,Z1387,Z2341,Z3388⟩⟩,⟨⟨⟨Z157,Z3715,Z157,Z157⟩,⟨Z880,(R Z4136 u56 56),Z880,Z880⟩,Z1750,Z2564⟩,⟨⟨(R u1 Z398 1),Z3899,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1025,(R u101 Z1935 101),Z2793⟩,⟨⟨(R u28 Z554 28),(R Z3977 u60 60),(R u28 Z554 28),(R u28 Z554 28)⟩,Z1224,(R u43 Z2225 43),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u7 Z722 7),Z4053,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u28 Z1411 28),Z2367,Z3467⟩⟩,⟨⟨⟨Z190,Z3774,Z190,Z190⟩,⟨Z905,(R Z4163 u56 56),Z905,Z905⟩,Z1818,(R Z2619 u59 59)⟩,⟨⟨Z451,Z3920,Z451,Z451⟩,(R Z1098 u30 30),Z2022,Z2845⟩,⟨⟨(R Z596 u92 92),(R Z3995 u56 56),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u57 Z1254 57),Z2267,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z762,Z4073,Z762,Z762⟩,(R u63 Z1562 63),(R u43 Z2383 43),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z801,Z4099,Z801,Z801⟩,(R u28 Z1623 28),Z2472⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3830,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z947,(R Z1868 u116 116),(R u37 Z2712 37)⟩,⟨⟨Z482,Z3944,Z482,Z482⟩,(R u71 Z1163 71),(R u57 (R u43 Z2080 43) 57),(R u57 Z2928 57)⟩,⟨⟨(R Z647 u69 69),Z4020,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2317 101),Z3337⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨(R u65 Z851 65),Z4121,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z362 71),Z3878,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u28 Z979 28),(R u101 (R Z1904 u69 69) 101),Z2772⟩,⟨⟨Z514,Z3962,Z514,Z514⟩,(R Z1205 u56 56),Z2161,(R (R Z3050 u107 107) u127 127)⟩,⟨⟨(R Z699 u94 94),Z4038,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1391 u92 92),Z2345,Z3408⟩⟩,⟨⟨⟨Z164,Z3721,Z164,Z164⟩,⟨Z884,Z4148,Z884,Z884⟩,Z1754,Z2586⟩,⟨⟨(R u65 Z415 65),Z3903,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1051,(R u101 Z1939 101),Z2797⟩,⟨⟨Z574,Z3982,Z574,Z574⟩,Z1228,(R u43 Z2232 43),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z736 71),Z4059,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1470 u30 30),Z2371,Z3479⟩⟩,⟨⟨⟨Z261,Z3780,Z261,Z261⟩,Z909,Z1830,Z2637⟩,⟨⟨Z456,Z3926,Z456,Z456⟩,Z1114,(R Z2035 u56 56),(R Z2858 u127 127)⟩,⟨⟨Z600,Z4001,Z600,Z600⟩,(R u121 Z1271 121),(R Z2271 u107 107),(R u63 Z3231 63)⟩,⟨⟨Z773,Z4077,Z773,Z773⟩,(R u63 Z1569 63),(R u63 (R u43 Z2394 43) 63),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z4086,Z783,Z783⟩,Z1582,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z287,Z3787,Z287,Z287⟩,Z914,Z1845,(R Z2643 u116 116)⟩,⟨⟨Z467,(R Z3931 u56 56),Z467,Z467⟩,(R Z1126 u94 94),Z2055,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4007,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1280 121),(R u37 Z2278 37),(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z806,Z4107,Z806,Z806⟩,(R (R Z1656 u94 94) u128 128),(R Z2484 u128 128)⟩,⟨⟨(R u71 Z327 71),Z3840,(R u71 Z327 71),(R u71 Z327 71)⟩,Z956,(R u37 Z1880 37),(R u101 Z2729 101)⟩,⟨⟨Z488,Z3949,Z488,Z488⟩,(R u71 Z1172 71),Z2117,(R u121 Z2938 121)⟩,⟨⟨Z659,Z4025,Z659,Z659⟩,Z1355,Z2330,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z868,(R Z4126 u60 60),Z868,Z868⟩,Z1727,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z367 71),Z3883,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1008,(R u37 Z1910 37),Z2783⟩,⟨⟨(R Z541 u107 107),Z3968,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1215,(R Z2169 u122 122),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z704 u94 94),Z4044,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u28 Z1397 28),Z2356,Z3430⟩⟩,⟨⟨⟨Z183,Z3756,Z183,Z183⟩,⟨Z895,(R Z4154 u56 56),Z895,Z895⟩,Z1763,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z436,Z3909,Z436,Z436⟩,Z1064,(R u37 (R u7 Z1973 7) 37),Z2806⟩,⟨⟨Z583,Z3987,Z583,Z583⟩,Z1235,Z2260,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4065,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1496 u94 94),Z2376,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,Z4092,Z791,Z791⟩,Z1591,(R Z2456 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3793,(R Z296 u69 69),(R Z296 u69 69)⟩,Z921,Z1853,Z2650⟩,⟨⟨Z473,Z3935,Z473,Z473⟩,(R u7 Z1139 7),Z2060,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z631,Z4012,Z631,Z631⟩,(R u28 Z1302 28),Z2299,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z828 1),(R Z4111 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u37 (R u1 Z1666 1) 37),Z2488⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,Z966,(R u101 Z1891 101),Z2748⟩,⟨⟨Z492,Z3954,Z492,Z492⟩,Z1182,(R Z2141 u58 58),(R u121 Z2942 121)⟩,⟨⟨Z679,(R Z4030 u56 56),Z679,Z679⟩,Z1384,Z2336,Z3384⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z875,Z4133,Z875,Z875⟩,Z1732,Z2548⟩,⟨⟨Z386,Z3895,Z386,Z386⟩,(R (R Z1021 u92 92) u116 116),(R u101 Z1932 101),Z2790⟩,⟨⟨Z548,Z3974,Z548,Z548⟩,Z1221,(R (R u43 Z2195 43) u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z714 7),Z4048,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u28 Z1405 28),Z2362,Z3445⟩⟩,⟨⟨⟨Z187,Z3761,Z187,Z187⟩,⟨Z902,(R Z4159 u60 60),Z902,Z902⟩,(R Z1813 u107 107),(R Z2615 u59 59)⟩,⟨⟨Z446,Z3914,Z446,Z446⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨(R Z593 u92 92),Z3992,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u57 Z1245 57),Z2264,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z754,Z4069,Z754,Z754⟩,Z1553,Z2380,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,(R Z4096 u56 56),Z797,Z797⟩,Z1606,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z314 7),Z3820,(R u7 Z314 7),(R u7 Z314 7)⟩,Z938,(R Z1865 u116 116),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z479,Z3941,Z479,Z479⟩,(R u7 Z1149 7),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z638,Z4017,Z638,Z638⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u101 Z2311 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),Z4118,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z343 7),Z3875,(R u7 Z343 7),(R u7 Z343 7)⟩,Z973,(R u101 Z1898 101),Z2762⟩,⟨⟨(R u43 Z503 43),Z3958,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1194,Z2154,(R u121 Z3027 121)⟩,⟨⟨Z685,Z4035,Z685,Z685⟩,(R Z1388 u92 92),Z2342,Z3390⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,⟨Z881,(R Z4137 u60 60),Z881,Z881⟩,Z1751,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z401 1),Z3900,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1028,(R u101 Z1936 101),Z2794⟩,⟨⟨(R u28 Z558 28),Z3978,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1225,(R u43 Z2227 43),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z723 7),Z4055,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R u28 Z1418 28) u60 60),Z2368,Z3469⟩⟩,⟨⟨⟨Z191,Z3775,Z191,Z191⟩,⟨Z906,(R Z4165 u60 60),Z906,Z906⟩,Z1819,(R Z2620 u59 59)⟩,⟨⟨Z452,Z3921,Z452,Z452⟩,(R Z1102 u30 30),Z2024,(R Z2853 u127 127)⟩,⟨⟨(R Z597 u92 92),(R Z3996 u60 60),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1265 121),Z2268,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z770,Z4074,Z770,Z770⟩,(R u63 Z1563 63),(R u63 Z2385 63),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z802,Z4100,Z802,Z802⟩,(R (R Z1630 u30 30) u64 64),Z2474⟩,⟨⟨(R u71 Z319 71),Z3833,(R u71 Z319 71),(R u71 Z319 71)⟩,Z948,(R Z1869 u116 116),(R u37 Z2714 37)⟩,⟨⟨Z483,Z3945,Z483,Z483⟩,(R u71 Z1165 71),(R u121 Z2096 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z649 u69 69),Z4021,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1341,(R u101 Z2320 101),Z3338⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z4122,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1712,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z363 71),Z3879,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z981 28),Z1905,Z2773⟩,⟨⟨Z520,Z3963,Z520,Z520⟩,Z1209,(R Z2164 u122 122),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z700,Z4039,Z700,Z700⟩,(R Z1392 u92 92),Z2346,Z3410⟩⟩,⟨⟨⟨Z178,Z3722,Z178,Z178⟩,⟨Z887,(R Z4149 u56 56),Z887,Z887⟩,Z1755,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z418 65),Z3904,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1054,(R u101 Z1940 101),Z2798⟩,⟨⟨Z576,Z3983,Z576,Z576⟩,Z1229,Z2234,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z739 71),Z4060,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1472 u30 30),Z2372,Z3488⟩⟩,⟨⟨⟨Z262,Z3782,Z262,Z262⟩,Z910,Z1832,Z2638⟩,⟨⟨Z457,Z3927,Z457,Z457⟩,Z1115,(R Z2036 u56 56),Z2888⟩,⟨⟨Z602,Z4002,Z602,Z602⟩,(R u121 Z1274 121),(R Z2272 u107 107),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z774,Z4079,Z774,Z774⟩,(R u63 Z1572 63),(R u63 (R u43 Z2401 43) 63),Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z4089,Z785,Z785⟩,Z1584,Z2435⟩,⟨⟨Z290,Z3789,Z290,Z290⟩,Z915,Z1848,(R Z2644 u116 116)⟩,⟨⟨Z469,(R Z3932 u56 56),Z469,Z469⟩,(R Z1127 u94 94),Z2056,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z626,Z4008,Z626,Z626⟩,Z1288,(R u37 Z2281 37),Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,Z4108,Z808,Z808⟩,(R (R Z1657 u92 92) u128 128),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z328 71),Z3841,(R u71 Z328 71),(R u71 Z328 71)⟩,Z958,(R u37 (R Z1888 u5 5) 37),(R u101 Z2736 101)⟩,⟨⟨Z489,Z3950,Z489,Z489⟩,(R u71 Z1174 71),Z2126,(R u121 Z2939 121)⟩,⟨⟨Z665,Z4027,Z665,Z665⟩,(R Z1367 u59 59),Z2332,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z869,(R Z4127 u60 60),Z869,Z869⟩,Z1728,Z2537⟩,⟨⟨(R u71 Z368 71),Z3884,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1017 u92 92),(R u37 Z1912 37),Z2784⟩,⟨⟨(R Z545 u107 107),Z3970,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1217,(R (R u43 Z2191 43) u59 59),Z3105⟩,⟨⟨Z705,Z4045,Z705,Z705⟩,(R u28 Z1399 28),Z2358,Z3437⟩⟩,⟨⟨⟨Z184,Z3758,Z184,Z184⟩,⟨Z897,(R Z4155 u60 60),Z897,Z897⟩,Z1765,Z2594⟩,⟨⟨Z440,Z3910,Z440,Z440⟩,Z1067,(R u37 (R u7 Z1974 7) 37),(R u63 Z2817 63)⟩,⟨⟨Z585,Z3988,Z585,Z585⟩,(R u57 Z1239 57),Z2261,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4066,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1497 u94 94),Z2377,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z794,Z4093,Z794,Z794⟩,(R Z1603 u127 127),Z2457⟩,⟨⟨(R Z297 u69 69),Z3801,(R Z297 u69 69),(R Z297 u69 69)⟩,Z926,Z1857,Z2651⟩,⟨⟨Z476,Z3936,Z476,Z476⟩,(R u7 Z1145 7),Z2061,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z632,(R Z4013 u56 56),Z632,Z632⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2304 101),Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z833,Z4112,Z833,Z833⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3868,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z969,(R u101 Z1892 101),Z2753⟩,⟨⟨Z493,Z3955,Z493,Z493⟩,Z1183,(R Z2142 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z680,(R Z4031 u60 60),Z680,Z680⟩,Z1385,Z2339,Z3385⟩⟩,⟨⟨⟨Z152,Z3712,Z152,Z152⟩,⟨Z877,Z4134,Z877,Z877⟩,Z1737,(R Z2562 u58 58)⟩,⟨⟨Z387,Z3896,Z387,Z387⟩,(R (R Z1022 u92 92) u116 116),(R u101 Z1933 101),Z2791⟩,⟨⟨(R u28 Z549 28),Z3975,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1222,Z2223,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u7 Z716 7),Z4050,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u28 Z1406 28),Z2365,Z3449⟩⟩,⟨⟨⟨Z188,Z3762,Z188,Z188⟩,⟨Z903,Z4160,Z903,Z903⟩,Z1814,(R Z2616 u59 59)⟩,⟨⟨Z447,Z3915,Z447,Z447⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z2836⟩,⟨⟨Z594,Z3993,Z594,Z594⟩,(R u57 Z1248 57),Z2265,Z3192⟩,⟨⟨Z758,Z4070,Z758,Z758⟩,(R u63 Z1557 63),Z2381,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3608,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z798,(R Z4097 u60 60),Z798,Z798⟩,(R u28 Z1611 28),Z2462⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,Z944,Z1866,(R u37 Z2703 37)⟩,⟨⟨Z480,Z3942,Z480,Z480⟩,(R u71 Z1158 71),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z644,Z4018,Z644,Z644⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2313 101),Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),Z4119,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57)⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,Z977,(R u101 Z1899 101),Z2770⟩,⟨⟨(R u43 Z509 43),Z3960,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1196,Z2156,(R u121 Z3029 121)⟩,⟨⟨Z687,Z4036,Z687,Z687⟩,(R Z1389 u92 92),Z2343,Z3394⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨Z882,Z4138,Z882,Z882⟩,Z1752,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z404 1),Z3901,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1030,(R u101 Z1937 101),Z2795⟩,⟨⟨Z568,Z3980,Z568,Z568⟩,Z1226,(R u43 Z2228 43),(R u121 Z3136 121)⟩,⟨⟨Z728,Z4056,Z728,Z728⟩,Z1447,Z2369,Z3472⟩⟩,⟨⟨⟨Z247,Z3776,Z247,Z247⟩,Z907,Z1824,Z2632⟩,⟨⟨Z453,Z3922,Z453,Z453⟩,Z1106,Z2029,(R Z2856 u127 127)⟩,⟨⟨(R Z598 u92 92),Z3997,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1268 121),Z2269,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z771,(R Z4075 u56 56),Z771,Z771⟩,(R u63 Z1566 63),(R u63 (R u43 Z2388 43) 63),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z803,Z4103,Z803,Z803⟩,(R (R Z1653 u92 92) u94 94),Z2476⟩,⟨⟨(R u71 Z320 71),Z3835,(R u71 Z320 71),(R u71 Z320 71)⟩,Z950,(R Z1870 u116 116),(R u37 Z2716 37)⟩,⟨⟨Z484,Z3946,Z484,Z484⟩,(R u71 Z1167 71),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨⟨(R Z651 u69 69),Z4022,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1344 28),(R u101 Z2322 101),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,Z4123,Z859,Z859⟩,Z1723,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z364 71),Z3880,(R u71 Z364 71),(R u71 Z364 71)⟩,Z993,(R u37 Z1906 37),(R Z2776 u56 56)⟩,⟨⟨Z522,Z3964,Z522,Z522⟩,Z1210,(R Z2166 u122 122),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z701 u94 94),Z4040,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1393,Z2348,Z3424⟩⟩,⟨⟨⟨Z179,Z3724,Z179,Z179⟩,⟨Z891,(R Z4150 u60 60),Z891,Z891⟩,Z1758,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z422 65),Z3905,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1056,(R u101 Z1941 101),Z2799⟩,⟨⟨Z577,Z3984,Z577,Z577⟩,Z1231,Z2236,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z740 71),(R Z4061 u56 56),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1489,Z2373,Z3500⟩⟩,⟨⟨⟨Z264,Z3783,Z264,Z264⟩,Z911,Z1839,Z2639⟩,⟨⟨Z458,Z3928,Z458,Z458⟩,Z1121,Z2049,Z2889⟩,⟨⟨Z605,Z4003,Z605,Z605⟩,(R u121 Z1276 121),(R Z2273 u107 107),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z777,Z4080,Z777,Z777⟩,Z1574,Z2412,Z3570⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
