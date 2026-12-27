import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1450159) (lf 59930430971941) (lf 1204357)) (node (lf 99516339626131) (lf 35738356244511) (lf 17248886993) (lf 99516339626131)) (node (lf 6375596055) (lf 1925339) (lf 3244303) (lf 6375596055)) (node (lf 11745419427) (lf 977398781112287384) (lf 116560447045686) (lf 11745419427))) (node (node (lf 145137145610249) (lf 12550840499) (lf 9076870068535266394310) (lf 145137145610249)) (node (lf 47832447049751) (lf 105015911309487) (lf 1859795) (lf 47832447049751)) (node (lf 53330676293661) (lf 15101206733) (lf 3342687) (lf 53330676293661)) (node (lf 1044931881714614408) (lf 123709890978005) (lf 125357211287616) (lf 1044931881714614408))) (node (node (lf 918828892453707908) (lf 12148162708) (lf 15638257865) (lf 918828892453707908)) (node (lf 17593863946248) (lf 140750441922736) (lf 17114816699) (lf 17593863946248)) (node (lf 123708011454621) (lf 696340) (lf 98966515908636) (lf 123708011454621)) (node (lf 59926672416805) (lf 123710025195679) (lf 125358553464916) (lf 59926672416805))) (node (node (lf 14027071633) (lf 1107989974220161174) (lf 15906676941) (lf 14027071633)) (node (lf 120409073885339) (lf 127008023060679) (lf 9445881521099734106334) (lf 120409073885339)) (node (lf 12148056227) (lf 8191327264458147414166) (lf 123156845821996) (lf 12148056227)) (node (lf 12819243183) (lf 123710025212065) (lf 12819243183) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 106114751766673) (lf 125909316706469) (lf 10000343173)) (node (lf 99516339658901) (lf 69823350956087) (lf 1153052362329948336) (lf 99516339658901)) (node (lf 14966595743) (lf 15906513101) (lf 3178785) (lf 14966595743)) (node (lf 15503581351) (lf 14832853147) (lf 139650191573046) (lf 15503581351))) (node (node (lf 13490004101) (lf 12282388643) (lf 9076870068535266164902) (lf 13490004101)) (node (lf 118208171548823) (lf 140200551866527) (lf 17114783975) (lf 118208171548823)) (node (lf 87046200935750735069642768) (lf 14027399313) (lf 3252619) (lf 87046200935750735069642768)) (node (lf 102816082665643) (lf 123709890928797) (lf 1753174) (lf 102816082665643))) (node (node (lf 1433759) (lf 1499191) (lf 1908937) (lf 1433759)) (node (lf 88520954929289) (lf 140750441808032) (lf 8188166236) (lf 88520954929289)) (node (lf 123708011454609) (lf 990910679573217476) (lf 1277980) (lf 123708011454609)) (node (lf 8707655931444491223180) (lf 140202699612375) (lf 139652339056726) (lf 8707655931444491223180))) (node (node (lf 10403094675) (lf 1531963) (lf 1067481769849749676) (lf 10403094675)) (node (lf 981886983952621714) (lf 6979977289) (lf 9445881518900173848766) (lf 981886983952621714)) (node (lf 125906229436579) (lf 9076798001593970114710) (lf 105565196386356) (lf 125906229436579)) (node (lf 16040452267) (lf 9445746397716005191888) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 11074117765) (lf 1581233) (lf 1044961022799544484) (lf 11074117765)) (node (lf 117110136316053) (lf 106115691405487) (lf 999474) (lf 117110136316053)) (node (lf 12819095703) (lf 15906611405) (lf 3178801) (lf 12819095703)) (node (lf 11879637157) (lf 14698569883) (lf 116560715481146) (lf 11879637157))) (node (node (lf 900803498022609028) (lf 6863008549520194945170) (lf 57731273498697) (lf 900803498022609028)) (node (lf 118209782210711) (lf 9371810785588751483038) (lf 16577781943) (lf 118209782210711)) (node (lf 106113677910169) (lf 14698586323) (lf 98966247473176) (lf 106113677910169)) (node (lf 102816082649251) (lf 1008927827197264028) (lf 2080894) (lf 102816082649251))) (node (node (lf 5435957257) (lf 34088551759894) (lf 16040943787) (lf 5435957257)) (node (lf 720660063086346376) (lf 125908377215173) (lf 2089087) (lf 720660063086346376)) (node (lf 12013838499) (lf 990910679573102740) (lf 125354795368476) (lf 12013838499)) (node (lf 3288719403) (lf 1843297) (lf 3288719403) (lf 3288719403))) (node (node (lf 1220629) (lf 855786745484361882) (lf 17114718443) (lf 1220629)) (node (lf 990879889489084564) (lf 114912455614601) (lf 141304358772929) (lf 990879889489084564)) (node (lf 12148056197) (lf 123709622509769) (lf 117659824472116) (lf 12148056197)) (node (lf 8781505959783715651750) (lf 9445746396616225063072) (lf 8781505959783715651750) (lf 8781505959783715651750)))) (node (node (node (lf 13221798021) (lf 3691421747) (lf 7382827111) (lf 13221798021)) (node (lf 117110136283269) (lf 106115691372703) (lf 2023603) (lf 117110136283269)) (node (lf 35736342749209) (lf 53331750363153) (lf 3178833) (lf 35736342749209)) (node (lf 11879620745) (lf 6510321749) (lf 1572928) (lf 11879620745))) (node (node (lf 112710479126669) (lf 3557179412) (lf 128108608659657) (lf 112710479126669)) (node (lf 1253401) (lf 4362584096) (lf 1007675) (lf 1253401)) (node (lf 106113677893785) (lf 981902380739747986) (lf 109961363914776) (lf 106113677893785)) (node (lf 1053944579064430763) (lf 1576329145255452702) (lf 126457259802696) (lf 1053944579064430763))) (node (node (lf 10805715081) (lf 135802505322663) (lf 7315693613) (lf 10805715081)) (node (lf 972865490711117960) (lf 125908377182341) (lf 69827176415294) (lf 972865490711117960)) (node (lf 8338730055520019054755) (lf 712726) (lf 1409068) (lf 8338730055520019054755)) (node (lf 7449468967) (lf 53332622835744) (lf 7449468967) (lf 7449468967))) (node (node (lf 46732801187861) (lf 1126002723126591642) (lf 140203773485231) (lf 46732801187861)) (node (lf 2214846491) (lf 8560262142083443769480) (lf 3227913) (lf 2214846491)) (node (lf 125906229502117) (lf 123709622493337) (lf 102266795671606) (lf 125906229502117)) (node (lf 1369121227842879504) (lf 15772475619) (lf 1369121227842879504) (lf 1369121227842879504))))) (node (node (node (node (lf 1335429) (lf 12953460911) (lf 7248609381) (lf 1335429)) (node (lf 117108525670547) (lf 69823350956091) (lf 1153052362330144976) (lf 117108525670547)) (node (lf 6375858207) (lf 15705260236) (lf 3260687) (lf 6375858207)) (node (lf 12282290339) (lf 1008925627905540248) (lf 117659958689846) (lf 12282290339))) (node (node (lf 9731907717) (lf 12148170915) (lf 9076870068535266394278) (lf 9731907717)) (node (lf 100615582834835) (lf 105015911309471) (lf 1859763) (lf 100615582834835)) (node (lf 35736342700049) (lf 14027432081) (lf 3285391) (lf 35736342700049)) (node (lf 127554490237064) (lf 123709890977949) (lf 139650862661696) (lf 127554490237064))) (node (node (lf 148437157003280) (lf 99517749035156) (lf 15638241481) (lf 148437157003280)) (node (lf 17593863929864) (lf 140750441922720) (lf 16846250171) (lf 17593863929864)) (node (lf 106113677861009) (lf 6174711828) (lf 100066027552796) (lf 106113677861009)) (node (lf 130303739076749) (lf 140202833862871) (lf 126458065109076) (lf 130303739076749))) (node (node (lf 14027202705) (lf 1107986125593821334) (lf 15906676909) (lf 14027202705)) (node (lf 120409073868947) (lf 14362935495) (lf 9445881521099734106302) (lf 120409073868947)) (node (lf 15369281699) (lf 9076798002144061571222) (lf 139649520484396) (lf 15369281699)) (node (lf 16040468655) (lf 141302345474209) (lf 16040468655) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 12953460909) (lf 130307497435301) (lf 11074084997)) (node (lf 117108525703317) (lf 69823216705591) (lf 1153052362061512880) (lf 117108525703317)) (node (lf 10671579287) (lf 14832738501) (lf 3277089) (lf 10671579287)) (node (lf 15503646887) (lf 14967070931) (lf 105565599039546) (lf 15503646887))) (node (node (lf 10268844169) (lf 12282388627) (lf 9076870067985174806694) (lf 10268844169)) (node (lf 118209782161559) (lf 140200551833775) (lf 17114783959) (lf 118209782161559)) (node (lf 88521357631641) (lf 15101206673) (lf 3187075) (lf 88521357631641)) (node (lf 102815948431523) (lf 123709890863261) (lf 1835104) (lf 102815948431523))) (node (node (lf 11678236816) (lf 34638307581975) (lf 16040960235) (lf 11678236816)) (node (lf 119307817394327) (lf 117111747322053) (lf 999532) (lf 119307817394327)) (node (lf 7084274890716363292816) (lf 990910679573217428) (lf 116558702215196) (lf 7084274890716363292816)) (node (lf 1062944631225090188) (lf 1008928926708973726) (lf 125359358771296) (lf 1062944631225090188))) (node (node (lf 14161191059) (lf 549473243359494186) (lf 1957999) (lf 14161191059)) (node (lf 1286173) (lf 5369307144) (lf 9408965512754617893054) (lf 1286173)) (node (lf 12148121765) (lf 123709622509781) (lf 1474612) (lf 12148121765)) (node (lf 12819226791) (lf 9445746397716005191840) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 13221601413) (lf 1450129) (lf 1062975421309026468) (lf 13221601413)) (node (lf 99516339626117) (lf 106115691405471) (lf 2056439) (lf 99516339626117)) (node (lf 14966579351) (lf 14832738445) (lf 3260721) (lf 14966579351)) (node (lf 11208532105) (lf 16846119067) (lf 117660227125306) (lf 11208532105))) (node (node (lf 86321394720901) (lf 1482805) (lf 7047274569) (lf 86321394720901)) (node (lf 819742003801809042) (lf 9371810785588483047582) (lf 16577650871) (lf 819742003801809042)) (node (lf 123705863954585) (lf 14295916691) (lf 100065759117336) (lf 123705863954585)) (node (lf 129204361715875) (lf 1826911) (lf 116561655005256) (lf 129204361715875))) (node (node (lf 3288604689) (lf 105015642841255) (lf 15772442795) (lf 3288604689)) (node (lf 972865490711134356) (lf 117111478853765) (lf 69826438225983) (lf 972865490711134356)) (node (lf 11476983971) (lf 1761367) (lf 139648446742556) (lf 11476983971)) (node (lf 3288719399) (lf 53332690051105) (lf 3288719399) (lf 3288719399))) (node (node (lf 29139004497941) (lf 1126004372998078634) (lf 17114718439) (lf 29139004497941)) (node (lf 990879889489084556) (lf 8560262142083443769540) (lf 17248821441) (lf 990879889489084556)) (node (lf 15369412773) (lf 123709622509721) (lf 123157382692916) (lf 15369412773)) (node (lf 1450033) (lf 15504023779) (lf 1450033) (lf 1450033)))) (node (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 6980165670) (lf 7231862348606289805445)) (node (lf 1237015) (lf 140200686117047) (lf 2056419) (lf 1237015)) (node (lf 53330676293663) (lf 184723389874192) (lf 3293521) (lf 53330676293663)) (node (lf 15637815461) (lf 53332555767837) (lf 116561118134336) (lf 15637815461))) (node (node (lf 112711552868493) (lf 29140413874196) (lf 15638257893) (lf 112711552868493)) (node (lf 18143619768341) (lf 4362469408) (lf 8523833403) (lf 18143619768341)) (node (lf 123705863938201) (lf 1744981) (lf 116558433779736) (lf 123705863938201)) (node (lf 1053944579064422562) (lf 1576329145188270110) (lf 139651399532616) (lf 1053944579064422562))) (node (node (lf 11879456905) (lf 135802505322647) (lf 15906726117) (lf 11879456905)) (node (lf 87421711769747) (lf 954875284611965060) (lf 140204578824415) (lf 87421711769747)) (node (lf 1351717) (lf 122610110881991) (lf 109962706092076) (lf 1351717)) (node (lf 7449600047) (lf 53332488618016) (lf 7449600047) (lf 7449600047))) (node (node (lf 86321931657363) (lf 9224227823600260169882) (lf 140203773452463) (lf 86321931657363)) (node (lf 4228128799) (lf 8560262142083443753096) (lf 3293449) (lf 4228128799)) (node (lf 125906229436549) (lf 119311307448473) (lf 105565330604086) (lf 125906229436549)) (node (lf 11879702701) (lf 15504007331) (lf 11879702701) (lf 11879702701))))) (node (node (node (node (lf 1335443) (lf 12953460909) (lf 59380608049188) (lf 1335443)) (node (lf 117110136283283) (lf 35738356211759) (lf 1153052362330144944) (lf 117110136283283)) (node (lf 10805829783) (lf 14027432133) (lf 3293455) (lf 10805829783)) (node (lf 15503515811) (lf 14967087323) (lf 123157516910646) (lf 15503515811))) (node (node (lf 10268778629) (lf 12148170899) (lf 8781695141208057757862) (lf 10268778629)) (node (lf 118207768879251) (lf 140200551866551) (lf 1728691) (lf 118207768879251)) (node (lf 53330676293657) (lf 15101206729) (lf 3309935) (lf 53330676293657)) (node (lf 127555161342088) (lf 121510733455517) (lf 1638472) (lf 127555161342088))) (node (node (lf 1302673) (lf 99517749035156) (lf 1908965) (lf 1302673)) (node (lf 88520954929301) (lf 1153027620231053472) (lf 16846119099) (lf 88520954929301)) (node (lf 123705863905425) (lf 119311307530437) (lf 102265050841116) (lf 123705863905425)) (node (lf 792728653582860428) (lf 123710025162911) (lf 139652204838996) (lf 792728653582860428))) (node (node (lf 7674638256168252833928) (lf 1107989974220062870) (lf 15906480301) (lf 7674638256168252833928)) (node (lf 981871590655615122) (lf 15436677319) (lf 9445881521099733975230) (lf 981871590655615122)) (node (lf 99517413499043) (lf 9076770979996205891734) (lf 100067638165556) (lf 99517413499043)) (node (lf 11745452199) (lf 141302345441489) (lf 11745452199) (lf 11745452199)))) (node (node (node (lf 13221568645) (lf 11879686289) (lf 1062977070778040516) (lf 13221568645)) (node (lf 99516071190661) (lf 96114251522628260181950494) (lf 1153051262549885104) (lf 99516071190661)) (node (lf 12819095707) (lf 15906480325) (lf 3309863) (lf 12819095707)) (node (lf 127005875298467) (lf 16846151899) (lf 1523770) (lf 127005875298467))) (node (node (lf 13490069641) (lf 12550824099) (lf 1908841) (lf 13490069641)) (node (lf 100615985488019) (lf 140200551833759) (lf 17114783927) (lf 100615985488019)) (node (lf 106113677910173) (lf 1008921229187940496) (lf 85772107743256) (lf 106113677910173)) (node (lf 129204227498147) (lf 121510330736797) (lf 1867876) (lf 129204227498147))) (node (node (lf 1187857) (lf 34088551858214) (lf 15906726059) (lf 1187857)) (node (lf 119307280507017) (lf 125907840344261) (lf 999516) (lf 119307280507017)) (node (lf 8265006124671624773776) (lf 972894631594852500) (lf 117658213859356) (lf 8265006124671624773776)) (node (lf 1062946280693858444) (lf 1144037465621479582) (lf 139653010145376) (lf 1062946280693858444))) (node (node (lf 10403111059) (lf 549473243359494170) (lf 201219084509230) (lf 10403111059)) (node (lf 121506572230805) (lf 6979919880) (lf 17249067233) (lf 121506572230805)) (node (lf 11611185285) (lf 119311441764553) (lf 109963242962996) (lf 11611185285)) (node (lf 16040452263) (lf 9445746397716005126304) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 11074183301) (lf 12953460881) (lf 1062977070777794724) (lf 11074183301)) (node (lf 117108525670533) (lf 140200686117051) (lf 2023651) (lf 117108525670533)) (node (lf 14966841503) (lf 8707854109071898083468) (lf 3277119) (lf 14966841503)) (node (lf 15637733541) (lf 9224371956933029675162) (lf 123157785346106) (lf 15637733541))) (node (node (lf 112709673787525) (lf 29140480991253) (lf 7047258185) (lf 112709673787525)) (node (lf 963857191877664914) (lf 1581121) (lf 2056315) (lf 963857191877664914)) (node (lf 123708011454623) (lf 14698602707) (lf 102264782405656) (lf 123708011454623)) (node (lf 837765199746654370) (lf 69825498701911) (lf 117661166649416) (lf 837765199746654370))) (node (node (lf 5436219409) (lf 100617327796375) (lf 9224444023324234498218) (lf 5436219409)) (node (lf 972861642219094152) (lf 125907571875973) (lf 69827176546398) (lf 972861642219094152)) (node (lf 12013854883) (lf 770135) (lf 98967589650476) (lf 12013854883)) (node (lf 4228259887) (lf 53332622934096) (lf 4228259887) (lf 4228259887))) (node (node (lf 46731190542357) (lf 1126004372998078618) (lf 16040911023) (lf 46731190542357)) (node (lf 990878240020267148) (lf 8560226109437932765320) (lf 141304291655872) (lf 990878240020267148)) (node (lf 15369281669) (lf 119311441666201) (lf 125356405981236) (lf 15369281669)) (node (lf 35737416622125) (lf 15772459235) (lf 35737416622125) (lf 35737416622125)))) (node (node (node (lf 1122313) (lf 3959873587) (lf 7382818854) (lf 1122313)) (node (lf 47830836387863) (lf 140200686117039) (lf 2056403) (lf 47830836387863)) (node (lf 35736342732825) (lf 184724396580880) (lf 3277151) (lf 35736342732825)) (node (lf 96768164659336) (lf 6510321693) (lf 117660629778496) (lf 96768164659336))) (node (node (lf 95118293049477) (lf 3557064724) (lf 15638257865) (lf 95118293049477)) (node (lf 13745439023113) (lf 141300197744817) (lf 17114816747) (lf 13745439023113)) (node (lf 106113677893777) (lf 753749) (lf 125354526933016) (lf 106113677893777)) (node (lf 1417261) (lf 123710025195735) (lf 117661971955796) (lf 1417261))) (node (node (lf 14026940553) (lf 855784546461073558) (lf 15906726061) (lf 14026940553)) (node (lf 102815008792731) (lf 1026932878649892996) (lf 140204578693311) (lf 102815008792731)) (node (lf 55528894341157) (lf 122610110881943) (lf 116559775957036) (lf 55528894341157)) (node (lf 11879702699) (lf 123710025212113) (lf 11879702699) (lf 11879702699))) (node (node (lf 99516071190675) (lf 1564735) (lf 1144045712696983726) (lf 99516071190675)) (node (lf 6375612447) (lf 1794253) (lf 3326217) (lf 6375612447)) (node (lf 1368103) (lf 123709622395033) (lf 1490998) (lf 1368103)) (node (lf 106114751783085) (lf 15772442787) (lf 106114751783085) (lf 106114751783085))))) (node (node (node (node (lf 10872832132) (lf 1450157) (lf 6980149284) (lf 10872832132)) (node (lf 86321931657349) (lf 35738356211743) (lf 1071986469257216176) (lf 86321931657349)) (node (lf 12819112095) (lf 14832771277) (lf 3326223) (lf 12819112095)) (node (lf 12282355879) (lf 14832853203) (lf 125356540198966) (lf 12282355879))) (node (node (lf 110511187370117) (lf 12550856883) (lf 9076843046387410583718) (lf 110511187370117)) (node (lf 100615985504407) (lf 140200551866543) (lf 1126035161941164210) (lf 100615985504407)) (node (lf 53330676293649) (lf 123709085524113) (lf 3342703) (lf 53330676293649)) (node (lf 127555161325704) (lf 123709890928845) (lf 1736788) (lf 127555161325704))) (node (node (lf 1433745) (lf 12148048020) (lf 15638241481) (lf 1433745)) (node (lf 84122774184073) (lf 1153027620231053472) (lf 8255283293) (lf 84122774184073)) (node (lf 123708011454617) (lf 119311307415701) (lf 105563585773596) (lf 123708011454617)) (node (lf 1062946280693907620) (lf 140202833862815) (lf 125358687682646) (lf 1062946280693907620))) (node (node (lf 10134659219) (lf 9076653868811560468630) (lf 130307497500845) (lf 10134659219)) (node (lf 981886983952629915) (lf 15436792007) (lf 9445881521099197104318) (lf 981886983952629915)) (node (lf 125905692565667) (lf 9076798002144061472918) (lf 102266661453876) (lf 125905692565667)) (node (lf 12819226795) (lf 123709622460577) (lf 12819226795) (lf 12819226795)))) (node (node (node (lf 10000375941) (lf 12953460881) (lf 1062977070778040484) (lf 10000375941)) (node (lf 117108257235077) (lf 106115691405495) (lf 1007667) (lf 117108257235077)) (node (lf 14966579355) (lf 13758931085) (lf 3326247) (lf 14966579355)) (node (lf 1035927981531652258) (lf 14967070875) (lf 109963645616186) (lf 1035927981531652258))) (node (node (lf 13490135177) (lf 12550824083) (lf 7047274597) (lf 13490135177)) (node (lf 118209782145171) (lf 7084410014100092207262) (lf 16577781975) (lf 118209782145171)) (node (lf 123705863954589) (lf 14430150867) (lf 94568200896536) (lf 123705863954589)) (node (lf 129205167038635) (lf 1008927827197329612) (lf 1884262) (lf 129205167038635))) (node (node (lf 3288473609) (lf 34088551858198) (lf 16846282987) (lf 3288473609)) (node (lf 88520954912905) (lf 112713432342661) (lf 884828) (lf 88520954912905)) (node (lf 11208532131) (lf 990909030104334484) (lf 123155772080156) (lf 11208532131)) (node (lf 1433647) (lf 1144036915530088606) (lf 139653278580836) (lf 1433647))) (node (node (lf 7748434236364146507923) (lf 102816351084699) (lf 16040943847) (lf 7748434236364146507923)) (node (lf 720662262378037388) (lf 114912455614661) (lf 17249067201) (lf 720662262378037388)) (node (lf 15369347237) (lf 119311441764505) (lf 116560312827956) (lf 15369347237)) (node (lf 16040583343) (lf 9445746397715736690848) (lf 16040583343) (lf 16040583343)))) (node (node (node (lf 13221666949) (lf 1466419) (lf 1892455) (lf 13221666949)) (node (lf 117110136348821) (lf 106115691372719) (lf 2023635) (lf 117110136348821)) (node (lf 1318945) (lf 1712209) (lf 3350935) (lf 1318945)) (node (lf 11879637129) (lf 1810525) (lf 125356808634426) (lf 11879637129))) (node (node (lf 95118293082253) (lf 3557179428) (lf 15638257893) (lf 95118293082253)) (node (lf 963870386419859607) (lf 4362584112) (lf 1040507) (lf 963870386419859607)) (node (lf 88521223381137) (lf 14430134419) (lf 1245208) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 53332690001951) (lf 125357748158536) (lf 1053937981860438178))) (node (node (lf 10805715085) (lf 105015642742935) (lf 1941613) (lf 10805715085)) (node (lf 972865490711134344) (lf 125908377247941) (lf 69827176546366) (lf 972865490711134344)) (node (lf 15235113123) (lf 6308945942) (lf 100067101294636) (lf 15235113123)) (node (lf 7449485359) (lf 53332622934048) (lf 7449485359) (lf 7449485359))) (node (node (lf 46732801155093) (lf 1126004372998013082) (lf 17114718383) (lf 46732801155093)) (node (lf 990879889489035404) (lf 8560262138234951729288) (lf 3350935) (lf 990879889489035404)) (node (lf 99517413499013) (lf 123709622493385) (lf 139650057355316) (lf 99517413499013)) (node (lf 35737416605713) (lf 15369789603) (lf 35737416605713) (lf 35737416605713)))) (node (node (node (lf 40133852274697) (lf 12282405043) (lf 127008828350631) (lf 40133852274697)) (node (lf 47832447000599) (lf 140200686117023) (lf 2056371) (lf 47832447000599)) (node (lf 53328528777241) (lf 14027432137) (lf 3318163) (lf 53328528777241)) (node (lf 127555161342116) (lf 6241820701) (lf 123158187999296) (lf 127555161342116))) (node (node (lf 112711552966797) (lf 12148162724) (lf 1908967) (lf 112711552966797)) (node (lf 17593863946260) (lf 106115624206496) (lf 17114816731) (lf 17593863946260)) (node (lf 123705863938193) (lf 6174711828) (lf 139648178307096) (lf 123705863938193)) (node (lf 59926672416811) (lf 140202833862875) (lf 123159530176596) (lf 59926672416811))) (node (node (lf 11879587985) (lf 1107989974220161190) (lf 130307900350637) (lf 11879587985)) (node (lf 102814874558611) (lf 1026937276964839556) (lf 140203773386943) (lf 102814874558611)) (node (lf 11611185315) (lf 9076798002144061571270) (lf 117659287601196) (lf 11611185315)) (node (lf 11879702695) (lf 141302345490653) (lf 11879702695) (lf 11879702695))) (node (node (lf 117108257235091) (lf 35738356244535) (lf 17248919729) (lf 117108257235091)) (node (lf 4228112407) (lf 1925325) (lf 3162383) (lf 4228112407)) (node (lf 161631833538599) (lf 1008925627905638600) (lf 109963377180726) (lf 161631833538599)) (node (lf 12953460911) (lf 1053968771944571042) (lf 12953460911) (lf 12953460911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd622e8c2d10691 0x62c0d245d3813e 0x5c400345d5887e 0x12a2ecc1610baf) (w 0xc0a2edc13f025e 0x8fa2eec4bd097e 0x14ac28845df82d6 0x144602181f909fe)) (q (w 0x132a2f0c2070909 0x115c26545e38972 0x11402382ae8bcb 0x17a610c82388bcf) (w 0xae22f5c21b046d 0x17424645ed8242 0x17be2228213034e 0xdc0e645f182e6))) (q (q (w 0xfb22fac2130be7 0x5cc12145f78656 0x17ee09282b88bf3 0xada2fec21b0471) (w 0x17fe13584cb037e 0xb12300c211033d 0x54c0c746038416 0x181e0ae82368c0b)) (q (w 0x141a304c39d07ad 0x133a27bc04309ee 0x182e22b8507872e 0x302306c0970489) (w 0xe7c19f460f803a 0x184e110823e8c23 0xd7a30ac39f0999 0xe8c1814617865e)))) (q (q (q (w 0xcbc1b146198756 0x187611580068c37 0xaea30fc3b309a9 0x1b40594621823a) (w 0x88c00346238216 0x10ec2114625844a 0x4841eb462787e6 0x902315c39b0c53)) (q (w 0xd92316c225010a 0xd14208462f865e 0x44405a43458942 0x902318c25f04c6) (w 0x392319c0910932 0x8442454635821e 0x18e603f80068c6f 0xbe231dc42f080d))) (q (q (w 0x1fc06a463d864a 0x5ac0ce463f86f6 0x1f41204641840a 0xd8a322c2250c87) (w 0x18e41a646478956 0xd2a324c4a107ee 0xa5413a464b8662 0x193e0b0823e8c9b)) (q (w 0x692328c1ff0095 0x972329c1ff030e 0x41c0254655852e 0x99232cc1e10caf) (w 0x195414b865b8932 0xa4c0254655830e 0x197610f823e8527 0x98a32fc2190499))))) (q (q (q (q (w 0x682330c1830452 0xb4420846638302 0x199e24982748ccb 0x132a334c4b90999) (w 0x19b625b866b88b2 0x19be17084af06c9 0x69a338c18b0345 0x8fa339c16b040e)) (q (w 0x594122467582ca 0x19e61f9840c8cef 0x1a33dc1e70095 0x69a33ec22f045a) (w 0x71a33fc20702de 0x61c02546818356 0x6940a781a68d07 0xa7414f804a8d0b))) (q (q (w 0x1a2604082408d0f 0x972345c4a10695 0x982346c1870542 0x7ec025468f854a) (w 0x19ee083867a83f7 0x1362348c27504f2 0xa441494693876a 0x1a560d582788527)) (q (w 0x187234bc49d06c5 0x12ac27246998452 0xaa4025469b8786 0x5ac309469d854e) (w 0x1a8625682608d3f 0x103a351c2a104e5 0x12cc13046a587ee 0x1aa6168840c8d4f)))) (q (q (q (w 0x1a8a355c1eb0349 0xa8c13a46a38352 0x1a8e351804b01ba 0x93a356c48f0999) (w 0x123c26c46af8516 0x1ace25d826a8d63 0xba235ac0770681 0xf32028c2ed00a2)) (q (w 0x8ea35bc10f071e 0x12dc26546b98436 0xb9c22082e28d77 0x17c0f1804a8d7b) (w 0x1b06194804a8d7f 0xd32328c2150ca1 0xfd420646c3811e 0x12a363c45b0d8b))) (q (q (w 0x45c15c46c98402 0x11bc1fc84208d97 0x5d416c84108d9b 0x1b460ba81a28d9f) (w 0xa3428185230a29 0x83c16346d38086 0x39236bc1430dab 0x67a36cc0690712)) (q (w 0x2ac13146db8876 0xc3400682da8dbb 0x5d40d1840f0822 0xb54208400d8d9e) (w 0x7940a981ba8dbf 0x1b8601f81cc8377 0x97a371c17d0835 0x3240ce46e58306)))))) (q (q (q (q (q (w 0x1ba6108848c8dcf 0x17f2375c0ab04c1 0xfc07b46ed80f2 0x1bc603880f68ddf) (w 0x97a379c43b081d 0xe6c1a146f584fa 0x1bde05583648687 0x98a37cc11d0571)) (q (w 0x5cc11f46fb815e 0x1bfe09082ba8dfb 0xb1a380c0970481 0x244120470384fa) (w 0x1c1e04f80be8e0b 0x7f610481fd0095 0x18c2384c09f049d 0x86411b46318306))) (q (q (w 0x1c361cc833e8e17 0xd3217bc02f05ed 0x912387c243094a 0x64c1214711894a) (w 0x12e4335471384ba 0x9840f586568e2b 0xdb41a5465784c6 0x125c1a44717865e)) (q (w 0x1c6e11082448e33 0x133238ec44b0915 0x1c8625c871f873a 0xc2391c079067d) (w 0x33e02c8009019e 0xf32392c2050581 0x1c9e1b28367066a 0x1ca625483fb094d)))) (q (q (q (w 0x1cae25484730841 0x69227cc52909f1 0x12dc26c4529805e 0x1cbe01681a48e5b) (w 0x562398c0df01e1 0x6ac0e247338356 0x5d4207473582be 0x1ce622881b68e6f)) (q (w 0x1cee1f983f508f9 0xb1a39ec6ad0471 0xfcc395473f8422 0x1d0625b84cc8e57) (w 0x1032368c0290da1 0x1ab411b47438886 0x1d1e18083ae8e8b 0xb1a3a2c3970e89))) (q (q (w 0xfd42074749852a 0x11143a6c45b0e97 0x13a424984e68e9f 0x13a6015806489cf) (w 0x35a3a8c20f0591 0x1c419f47538156 0xaac156804a867f 0xa6414b804a8eab)) (q (w 0x187e235861e852f 0xe1e1c3838506bd 0x1234188844b0605 0x61c12f47578916) (w 0x97c05386828eb3 0xe5c3a0475b84c2 0x29605283628ebb 0x13923afc4c30605))))) (q (q (q (q (w 0x12ac1e183710d2e 0x1d8600e82f88d2f 0x1923b1c0790bd1 0x11cc2454765805a) (w 0x18642a24767887a 0x1da61cb873c8c33 0x12223b5c16d034d 0xdc077476d88ca)) (q (w 0x1dc618883ae8edf 0x9c613b849f04e1 0xd6213bc6690b19 0x148c281424b8496) (w 0xd8424b83668a07 0x118c0b7841486c3 0x13fc295850886cf 0x1dce03b870c8a13))) (q (q (w 0x138a284c5090085 0x9d424c822d0e72 0x13bc32880dd04e2 0x80e26082950406) (w 0x3423bac4450919 0x55425347778056 0x80e101874882ab 0x138a3bcc4630829)) (q (w 0x6bc139477b88e2 0xd823bec2270986 0x127c272477f8156 0x12cc05882608f03) (w 0xc4c00780408f07 0x1e1601584e901b2 0x142e28985230a15 0x9ca289c3990cd1)))) (q (q (q (w 0x6ac13945238986 0x7ee10681fa8f0f 0xf0c192837107d1 0x1e2e1cf87228f13) (w 0x13223c6c0af04c1 0x126c21144c9896e 0x1e461fb81588f1f 0xcf202fc05f0cb1)) (q (w 0x13cc2d546598732 0x6b60d681c689e7 0x16aa3c9c7730b09 0x27c2c947958a26) (w 0x7c60c481f08f2f 0x1e6625684c109d5 0x10a3a4c4ef0e91 0xb8417b45038a06))) (q (q (w 0x1e6e04f835685ef 0x1e7625782e10841 0xb1a3cfc3c307d5 0x1b623d0c29b09de) (w 0x7a439c40ed81da 0x18160f286048db3 0x1e6233ac2230ce9 0x111433f4739854a)) (q (w 0x1abe10e86ae8cff 0x1a3233bc2230ced 0x10bc202468d844e 0x1d2610587488f33) (w 0x80a351c2270d45 0x140402142038e92 0x13fe27f80428a03 0x13fa021c5050085))))))) (q (q (q (q (q (q (w 0x147c27d44ff8a56 0x141628f851a89f7 0x13f2021c51f0085 0x145c28744fd8a2e) (w 0x80e27782028a1f 0x10a228bc0e3000d 0xd3a212c425092a 0x8b413c4429894a)) (q (w 0x147e24c86668a37 0x192295c4c10c99 0x130413940658046 0x9d2326c227054a) (w 0xd3a28bc4c50a2e 0x129a333c311061a 0x12bc172474987ea 0xe523d1c36106c6))) (q (q (w 0x148c18147a5898a 0x81415f45238356 0x1e9e015804a840b 0x1ea619584ed0919) (w 0x1eae19584ed07e1 0xb6a3d6c49d0695 0x1ebe208840f061a 0x3dc079808101d1)) (q (w 0x1a26112868881d3 0x8e23d8c09301ed 0x12ec34947b380ee 0x49408e854e8f6b) (w 0x12ec14186928f6f 0xb3421c840c8f73 0x1d0e16687428f77 0x1942282c5050a19)))) (q (q (q (w 0xa0c26c47bd8532 0x1f0623584228f7f 0x3f607d80fd09b1 0x15f23e1c21f0481) (w 0x1a3e2c491043a 0x1f2604087c78126 0xaea3e5c0ff017d 0x26c13047cd824a)) (q (w 0x1f4619083ec8f9f 0xae23e9c03f0629 0x1ef416147d58232 0x1f242a747bd8592) (w 0x1a8614d86a08faf 0x13820bcc179047d 0x9b23ecc471097a 0x12e430a40f981f2))) (q (q (w 0xa0407c82b884db 0xa0623584d481f3 0x1d02177c2ef0905 0x1f1c2a147db873e) (w 0x88c0bd80068fbb 0x1f7e1208247044a 0x13623f0c20b0591 0x12841a647e38512)) (q (w 0xa94256877a8fcb 0x185a3bdc4c309da 0x1f9420847e78786 0xc8c3b647e985a2) (w 0xc5c243420d841a 0x1db610f82628647 0xb723f5c48f09ad 0x2ca3f6c34b002e))))) (q (q (q (q (w 0x84c36447ef820a 0x8bc06f82748d93 0x1e1e11687868fe3 0xae23f9c31f0629) (w 0x1a08dc2870236 0xdec1a647f585b2 0x1fe6252834a8fef 0x1fee04d83b30f45)) (q (w 0x1fd23fec3f3084d 0x90c38782250446 0x18c611186308feb 0x1eca3ffc13d0ea1) (w 0x78c23e48018432 0x1b0a0f1c48d0906 0x22412046c385a6 0x201619783489007))) (q (q (w 0x1c9c25281150f05 0x2ca1b0c36106ca 0xd7c089872780ce 0x1e04130480786ca) (w 0x1c3e048870e8f03 0x1822404c3b30c2d 0x540d1480b823e 0x5f420e480d8012)) (q (w 0x4140848780883b 0x203e08b80d08f03 0x302408c09f0181 0xb417a47978f2e) (w 0x2056224848a9027 0x139c19583c70095 0x45427148178912 0x206623984a909c2)))) (q (q (q (w 0x206e1e184ed09c1 0x2fa395c4370e55 0x2064360481d822e 0x5bc20746c18ece) (w 0x12a3b3c3f308c6 0x81c370481f825a 0x11bc1fc84228dc3 0x11bc1fc879c9043)) (q (w 0x207e09e881e9047 0x97a412c02f034d 0x352413c18b0962 0x1c8a414c0d9020a) (w 0xa7427147238736 0x123c265447b88f6 0x20ae0ae8459046e 0xcf223dc4a908f5))) (q (q (w 0x1cc39e482d873e 0xdbc317473d873a 0x18fa417c0ab0966 0x29c13248318146) (w 0x83c0ff82970096 0x20ce10c860684cb 0x20d622c815d0809 0x7ae0f381eb02b1)) (q (w 0x9d212ec65b04b9 0x58c003465b8442 0x1bea41cc175106f 0x12dc38f46fb8456) (w 0x67c02d81a29077 0x34c00480d6907b 0x8a40c68262907f 0xefc25f84e49083)))))) (q (q (q (q (q (w 0x2d608580b49087 0x982422c02d034d 0x8ac14b804b015a 0xa7423b84e2908f) (w 0xf5618b83d49093 0x1a425c1e7036d 0x213e1a5884d810a 0x193a16fc30d05bd)) (q (w 0x5d40d3464f8446 0x2d2429c02910a3 0x62c131406d80da 0xa416a82f4816b) (w 0x2156250834e8053 0x1b9242bc6cf012a 0x2c0d246e58452 0xaac12f400b833e))) (q (q (w 0xe741ed4859830e 0xc2c16e485b823e 0xc0a42ec34d0696 0x215c1fa83ad074a) (w 0x1c421fac6cf05b2 0x97a388c3330bb2 0xd52088c2630222 0x10c420d4857876a)) (q (w 0x218606f80f490bf 0x49e18c812707b5 0xc6619b80af06d1 0x218e1fd81850845) (w 0x10440ef83f3031d 0x244068017034e 0x7fc40f40098006 0x69a0efc2c10586)))) (q (q (q (w 0x1a011c20f0046 0xd241a5801700ce 0x61c150825e83ff 0xc40d142a1844e) (w 0x1e0c0254865907a 0x9541b44867852e 0x10ec3fe4255894a 0x77c3ff82968ffb)) (q (w 0x1ffe041800683bf 0x111c3624869812a 0x111c36846c585a2 0x21ae259806c8da3) (w 0x21b6147822704bd 0x1ff60c584b10ff9 0xc0428b884b04f1 0x38c11780050002))) (q (q (w 0x145e218840481c7 0x212e27b85210771 0x21be1d083a70605 0x9e2438c2d10699) (w 0x5c41214873835e 0x101a43bc08d10eb 0x37c00344318862 0x21e607b80f1007a)) (q (w 0x79e0f381ef08a9 0x208a0b3c1670359 0x12cc18c41ad887a 0x1bee25986fa8633) (w 0x1eea3a1c4610e85 0xfcc37947bb87e6 0x1bde25986f68de7 0x216240dc4ab1035))))) (q (q (q (q (w 0x13bc4244823895a 0x214e22388529093 0x952014c4470051 0x131407142558932) (w 0x59e22f816681c7 0x1e02370c4650dc1 0x1b440064781855a 0x148e1168522801b)) (q (w 0x1d9a318c0050c61 0x12840ff46d1886e 0x1d9e276881683ff 0x1e0240bc3990e81) (w 0x1d43084781895a 0xb441bd87e480eb 0x1f9420646118d52 0x21ee250840c90b3))) (q (q (w 0x11523d2c0e10f49 0x21f60d7845d08de 0x2ca3e0c17d0f81 0x201c089885d0002) (w 0x1cca059c32f0c2e 0x1cce11683fb02be 0x1cc2284c5090251 0x292398c07d0276)) (q (w 0x88c12040a5866e 0x21fe01980f6900f 0x220626280e104e9 0x146a441c22f000d) (w 0x1c43b4451b8986 0xb0c10a86868ed3 0x10c29248858592 0x149601e81cc8087)))) (q (q (q (w 0x1cb2443c211057d 0xc0a444c3b304fa 0xda2445c46508ba 0xc24242488d85ca) (w 0x1304424488f8916 0x224e16c84289123 0x1a52424c49f1091 0x1a5607084c50cfa)) (q (w 0x1d1a44ac2210481 0xa2c126474785fe 0x7bc0e18454849b 0x43435182b303d6) (w 0x1a741fe851b0986 0xfc01b83030526 0x6ac0018695045a 0x7ae0fd87348387))) (q (q (w 0x61439942b381ba 0xfc0e185228e67 0x3ca0e1c0030d2a 0x22412345238622) (w 0xc0c159851a912f 0xc34a81ab0386 0x70c15982708a37 0x37429142b38356)) (q (w 0x17c0af81eb0396 0x6ac0e182b30e6a 0x87412641c38a36 0x11140b986008397) (w 0x93613f82b683d7 0x1492159c4570d75 0x56c123451b82da 0x14960b5871a8a47)))))))) (q (q (q (q (q (q (q (w 0x98a300c4b30dd5 0x87c12146958146 0x226604682468e6b 0x1a380c2210e01) (w 0x21c07b489b8666 0xed41ab489d807a 0x97c435825c913f 0x22660b8889890d7)) (q (w 0x1bae25982270dd5 0xae2450c22704c5 0xb441a848a38506 0xe8c19a87a4914b) (w 0x22a61b685d0914f 0x21f61fc84c310f9 0x6921c6c38d094d 0x2192455c05d00c6))) (q (q (w 0x21961f98839001a 0xd261a480170695 0x1b6a432c43b10c9 0x8b439446db9072) (w 0xcbc45447298982 0x22b62e983ba9153 0x2ce19780b306c9 0x120a1b2c4770095)) (q (w 0x1a3a457c473087a 0x119c20a468f844e 0xb5c181446785ae 0x22c619a839485af) (w 0x129a459c2d70821 0x10ec1f986cf0d32 0x22de00e82ec916b 0x2e0c5800b0d31)))) (q (q (q (w 0x108a3c7c78f1035 0x1e3a215c42b0d7a 0x1a35ec473087e 0x540ce478f80f6) (w 0x9441f80d500be 0x3621d800c9173 0x2c406805f01a1 0x940c5825d04c6)) (q (w 0x22ee053804a901b 0x1d6a0a6c0470299 0x1d543c148bd8eaa 0x63421347838096) (w 0x120c0318484831b 0x22fe36485d480c7 0x127413084dd06c5 0x4dc02544dd893e))) (q (q (w 0x230e16684109183 0x12a462c27d0571 0xf2427041898312 0x10fc2f048c7897e) (w 0x50c098804a8bc3 0xebe18583ae9193 0x13aa465c4c10fe1 0x992466c4bf0792)) (q (w 0x62c12e48cf8316 0x203434c826291a3 0xc5c17448d38316 0x62c006869891ab) (w 0x10fc406400d8946 0x14401048d7800e 0x13e627c802185da 0x1a46cc0df00dd))))) (q (q (q (q (w 0x63246dc0850132 0x5c442e418d87f6 0x1adc18c48dd8486 0x1ade19b80af00de) (w 0x1e9246fc1370cad 0x21c00348e18662 0x237a472c07b11c7 0x33445f48df8196)) (q (w 0x128c13180cd8222 0x62c258843f084e 0x21062588840884f 0x16a2473c3cd06d1) (w 0x10fc00548e990ae 0x98c13e82b703e6 0x62c25880ab11a2 0xadc10b86f491d7))) (q (q (w 0x6940ad81f3046e 0x12c401784410ce2 0x33445046f58316 0x23b6258818b044e) (w 0x11ac12f84a30855 0x12c434984d504fa 0x235a215c3b50316 0x12c405586fb1082)) (q (w 0xb8c21344d58316 0x1a4e47586f5084f 0x159c26a87b90ae1 0x1a4e349857711da) (w 0xae40438025101d 0x2344420827d000e 0x109c0c580ab0df6 0x1ee634985730dea)))) (q (q (q (w 0x22842df86ed0b29 0x1bd421380ab06de 0x1a4c2b987b90a9e 0x10aa213c18b0962) (w 0x1674476858b0976 0x109c2cf85a309aa 0x1f40468006884f 0x62c066876c89ab)) (q (w 0x3362588427043e 0x54e133815304e5 0x152a213c1f70575 0x7ec0e6454f9076) (w 0xf4e1e982b88b3f 0x60c0688025000d 0x12cc13188df0d6e 0x12ec3df45a38156))) (q (q (w 0x1a4e36580d08b7f 0x168a341c68304b9 0xe6c3a046b7810e 0x4ae09588c08d97) (w 0x16fc2c846ed81a2 0x198447285a3044e 0x3422dfc4b306de 0x1baa37ac02b026e)) (q (w 0x228c15c859104fa 0x1ee61b7854b0242 0x168a358c6b10471 0xda433084a511ca) (w 0xecc2df45a38966 0xb9447487b90b46 0x169a2d1c817019a 0x2ac47445bf86f6)))))) (q (q (q (q (q (w 0x168e40b85bf0b46 0x198437a86b70f1d 0x1a3437582a30096 0x151a2dfc4b3044e) (w 0x162c2df868d8e46 0xdd417284d90976 0x21c37645bf819a 0x1c34686ed804a)) (q (w 0x97413081870456 0x12cc33085bf04fa 0x1ee61aa859c8b7f 0x1ee41b785bf0b35) (w 0x16722dfc5a30ad2 0x16fc04d80ab06ae 0x1adc34645bf8b46 0xda418c84a5000e))) (q (q (w 0xdd4330859b05ca 0x167425980ab06de 0x15a42df83b3076a 0x90a066c0cd0b46) (w 0x168e2ec8007011a 0x16fe3e1864f09a9 0xac2066c5ab019a 0x16c20a6c107029a)) (q (w 0x110c30840cd819a 0x34c02c86568563 0x184625980ab01aa 0xbca013c0270d31) (w 0xb92346c2d10886 0xd8430880d5004e 0xd5a013c4b30156 0x2ac1b046b781fe)))) (q (q (q (w 0x9c33088e286c3 0x53412e47b98156 0x10bc20d414d9142 0x1cdc16d840c8f7f) (w 0x9c03d87b88e6f 0x15d439185508f73 0x22e400345518b82 0x2ac37d88d10cc2)) (q (w 0x34a407c18b0962 0xd5c038809b029a 0x62c215848f0472 0xed406684b1101e) (w 0x10ec41c8670829b 0x10ae3df85a0876b 0x153a338c08f000d 0x20ec2a0454f902e))) (q (q (w 0x18fe31f86709143 0x1984172802f0a9e 0x2ac01383610f72 0x16f2013c0cd0966) (w 0x1a6432b4361902e 0x35406986f5004a 0x9c474454f8116 0x22c3ae834a804f)) (q (w 0x98c45c861c8ce3 0x62c25888d11082 0x187404d889e8c3b 0x227c2d4436186c2) (w 0xd84258854f0136 0x16a40a688a086c3 0x334013880f06c2 0x28c06a40278b56))))) (q (q (q (q (w 0x176411f414d80fa 0x334013814d043e 0x943278006819b 0x334013821f0c86) (w 0x33644d885c804f 0x16c20a6c4310b9d 0x641a64027804e 0xcdc46c436190ba)) (q (w 0xa2414185788863 0x6c1c483ae8a9f 0x6e01e80f701de 0x3be235817d0849) (w 0x1a1c4c22f0861 0x4c16e43af82ee 0x10960bb824485bb 0xc0a218c1650d01))) (q (q (w 0x187611780df10e6 0x392321c2211005 0xb5420a4681821a 0x1d041e987e285ab) (w 0x9e21e9c4b70512 0x1242340c2730d02 0x1fec26c47b9896e 0x191444c80068ff7)) (q (w 0x1541ed48038c9e 0x21060b58896901f 0x205c2c083d30b35 0x1fb44024897804e) (w 0x90c0b988dc8fdb 0x22861b788e8900b 0xcbc41d86710a85 0x230610c87b88ce3)))) (q (q (q (w 0x225c01388a10ce2 0x19c41e985648ce3 0x1762013c8e9004e 0xf4e04882470c5a) (w 0x9e2cc8897004e 0x19c6112807d0485 0x682013c0270b55 0x142244bc15f030a)) (q (w 0x864248450981fa 0x235e25182429143 0x16c246cc08f0c91 0x1ad429b4027804e) (w 0x205c2d548dd8b4e 0x17d62fa86a291bf 0x9022efc21f0bbd 0x238e10f864f0fae))) (q (q (w 0x91c475c1c30f91 0xcdc057836291db 0x23c6231848c91df 0x1a92479c01305b5) (w 0x1f0426b416982d2 0x1edc15c41cb8396 0x18f6224863c8d4b 0x35a3e0c02b01b1)) (q (w 0xb9c31e40a98152 0x1b24422804a8c7b 0x36c03748458892 0x61c0cf40ad815a) (w 0x36e22486c9108a 0x187247ac3ab01ed 0x70c43c461d8ebe 0x6a42ed80f28ebf))))))) (q (q (q (q (q (q (w 0xfc30e487984e2 0x5dc38d486190c2 0x1b7625986dc91ef 0x23b2377c3ab0ddd) (w 0x14c4296852f02d6 0x23e641385ae91db 0x1a47dc0b10095 0x22763f88787113a)) (q (w 0xb7247ec02b0339 0x12c40c642dd861e 0x1a3e256868e831b 0x2332463c4ab118d) (w 0x12cc47748cd8956 0x1dde0a1877691df 0x2b2361c37b0d85 0x13bc44240ad8456))) (q (q (w 0xbde1ba82f6910b 0x137235ec4ab0d79 0x12c446744dd895a 0x260ba8008919f) (w 0x22d221dc43b11a5 0x8a40a948b58962 0x5e6110817882a7 0x22f217bc44105ed)) (q (w 0x12c421d48bd895a 0x2036258880c8877 0x2d23f5c7eb0e11 0xf400340b58962) (w 0x12ec3e248d381ee 0x62c13348ff8b1a 0x143c29342678962 0x240626984188a1f)))) (q (q (q (w 0x5ee046817b0485 0x2176017802510b9 0x89c3be88810605 0x240648083548efb) (w 0x26c269841d04b9 0x107613e835906aa 0xbc37588270c79 0x6400344d386fa)) (q (w 0x199446c87e88c7b 0x94246cc2d1088e 0x3be04f87eb01de 0x91c11f82230f91) (w 0xc8423287d2847f 0x1fae1a487fe8fa7 0x1aba3ffc349109d 0xd2a3fdc4bb0ff6))) (q (q (w 0x131416b47eb8fd6 0x240e230840c909f 0xc72128c17d04a1 0x1d22482c4ff0a32) (w 0x89c37e47498986 0x1836110860c920f 0x242625083fb0ffd 0x10443f483f711b5)) (q (w 0x242e168844702e6 0x23b2486c21f0c01 0x16fc14185350fb6 0x5941d745bf8466) (w 0x14ec2ae86450cba 0x234a0b2c66d0b7e 0x4ec04487310386 0x153c2ab87db0a86))))) (q (q (q (q (w 0x19b40b285330b02 0x209c2dc41658512 0xebe113842f086a 0x4ec0e188e50ebd) (w 0x101a2aac5550a82 0x16e61a08491046a 0xebc25b86150aaa 0xa0c29b858d04fa)) (q (w 0x170a2aac1650cda 0x1bac41385bd1202 0x14ec2c883af044e 0xebe141827d0aaa) (w 0x159421a84b70b71 0xa241d7857f0b02 0x21e20b2c5ad02ca 0x1f4c167800701be))) (q (q (w 0x14b43be81c3007e 0x9f4336852f0fb6 0xa2429982830a6a 0xbc33943af8a76) (w 0x134e11384d28a5f 0x1556141858d04fa 0x1f4c07b82cf0f1d 0x130c2628303007e)) (q (w 0x150c09d81c3113a 0x153c33685570fb6 0xb3e144827d0aaa 0xb3c2c884d30b01) (w 0xebc144828304fa 0x134c2cb42cf82ca 0x594167853d0b0e 0x596144828304fa)))) (q (q (q (w 0xad401388df0a75 0x1d740b242cf89a2 0x142c0944165859e 0x75c02980fd03f2) (w 0x3f626b82b70572 0xb3c1e884b70cda 0x4a62d687db02ca 0x17020b2c3970f49)) (q (w 0x112429741f98cda 0x4a609485a6875f 0x1bac47c841d0b51 0x9f42be858d044e) (w 0x107629b82890506 0xae40fb81f50a11 0xf4425b87db056e 0x3f2269c41d059e))) (q (q (w 0xb3c1e884b70fb6 0x23ca07ec4d3083a 0x13c28842cf861e 0xc3e2618872809f) (w 0x91220ec18102b1 0x1a7c2ac44d382d6 0x16b4483857c8a13 0x142628482890cda)) (q (w 0x1de1a080770ad5 0x17e42d645098a12 0x1c411085110cda 0x12dc26b81d70682) (w 0xae408c82b700a6 0x1632284c0770a12 0x103a284c5090506 0x16b4222817311ae)))))) (q (q (q (q (q (w 0xd0403885110cda 0x1aec26b845703ae 0x46415b8053096e 0x142603b85090572) (w 0x1c4285c5250ab1 0x14f6276869a8a5f 0x158c2b0855f0982 0xaec02780c28aab)) (q (w 0x14be29787cb0a5e 0x14bc2dcc1d50575 0x16fe29e85a88a5f 0xee42d8879b0982) (w 0x148428483990b56 0xa1c19e81f709ee 0x16fc2d843b984fa 0x241c2e745218b56))) (q (q (w 0x14861cc85208b7f 0x132c2c484590b7d 0x14822c4c4b50982 0x1b4c07f810306ae) (w 0xcf42c4826904fa 0x14bc28481f70772 0x129a1dcc5b90576 0x9cc19c86d902ae)) (q (w 0x130444087f109c6 0xeac01f87b08673 0x1fc4290c303000e 0x154c3c381af1102) (w 0x1f1a297c5cd0ac6 0xfc3af80f300d2 0x154c18181c30756 0x130c26285cd0ac6)))) (q (q (q (w 0xe437845898982 0xc0c1d5804b0682 0xf0c27581e908a2 0x9d413980dd0956) (w 0x15242d885a91102 0x88413e85090b56 0xee4092811d022e 0x1c3a3887e88a3)) (q (w 0x3da2dcc1b70fae 0x138c049803307be 0x1b64003804b0e72 0x1edc29e854c8067) (w 0x12b40a9803287bf 0x6f408b857d0067 0x2e41a9806d04e6 0x88413a80dd0fe2))) (q (q (w 0x12b40a985b88b7f 0x3742df85850096 0x6f408b833b0fe2 0x88413a806d04e6) (w 0x6da2dcc0b906a6 0x150c25681530ef6 0x49408e85b90f6e 0x9d40368273037a)) (q (w 0x16c405c83530442 0x174c36981cf0a12 0x9a413e850908a2 0x54e1dc81230232) (w 0x54c228c4c10b61 0x14242aa41538a12 0x1e1c29085aa8b73 0x1fc44408273035e))))) (q (q (q (q (w 0x16e41ef82210b12 0x45c08e81250b12 0x212c3cd45218a12 0x9f428482850a42) (w 0xee409281230232 0x1f74377452182a6 0x23d22dcc5850606 0xdc00383030126)) (q (w 0x9cc0d785b90d46 0x88444087f10f0e 0x16c2f945bf8b12 0x3dc0bb87710036) (w 0xdc2df87d7000e 0x1e1c0d785b90d46 0x9cc44087f10aaa 0xcec1ef82210b12))) (q (q (w 0x47409285090b12 0xcc2ab401b822e 0x3743f882730ac2 0x16e2019c22104ea) (w 0xcc3c381af0d1e 0x162413988810fe2 0x1a3c2a140338442 0x6c1a9806d0066)) (q (w 0x2e429086d3039e 0x9d4091811904d2 0x47409281530b12 0x9f428483b9022e) (w 0x1624139852f0442 0x45c08e812502a6 0x88413e85090772 0xce04984248037)))) (q (q (q (w 0x1d9202dc38f0c69 0x9f429e406d8d92 0x15e42e985928233 0x1f1208cc1190036) (w 0x46608c81538972 0x16120e7c01b0b19 0x4640e7827f0a26 0x138c1e383648233)) (q (w 0xd520e7c4ed09ca 0x13942c982698766 0x6c25684ed0d36 0x16521b2c11904fa) (w 0x6c1b283b98cb2 0x1eac224838086cb 0xf7c09f854887bf 0x13b40f9848d0676))) (q (q (w 0xe403643df8656 0xd5a212c0450606 0xcac21245218f9e 0x14842a64425822e) (w 0x45c3d58381084a 0xe5c22b83df0576 0x11c413684cd0996 0x139427188430766)) (q (w 0x2e427681cf0d36 0x12e4256821f0676 0x9f408c83650f2a 0xd9628485b08233) (w 0x1a5c44641198232 0xf7e1e18493093a 0x139c1f684770bb5 0x142619083ab084b))))))))) (q (q (q (q (q (q (q (q (w 0x1422297c4ed0786 0x14bc2c9879b0766 0x15e42ee86150a8a 0x15f229ec4ed096a) (w 0x6c13e853d04fe 0x1c440e453d8232 0x175c01a824300ca 0xf7c04d849f000e)) (q (w 0x13b41e184e708e6 0x1b9436483030656 0x2c425e84bf0926 0x11cc1ef88fb015e) (w 0x13b41e184e708ee 0x136c3648766806b 0x11243d440b1878e 0x1e040a586bf0702))) (q (q (w 0x139c21283ed07d2 0xc84181438189da 0xe5c22b80b10702 0x2e441184cd0996) (w 0x12fc25a833b056a 0xd4058c49f097a 0xd629e811904fa 0x1e5401a801b0771)) (q (w 0x159200dc365006a 0x59418140358f26 0x142424b8471067a 0xecc2a084e509ce) (w 0x15c404f835700ea 0x159c26084ed0d36 0x6c13e827f1002 0x20042b541198afa)))) (q (q (q (w 0xd600d8119006a 0x1a6c27282690ae1 0xd4256827d09da 0x9b42a041198036) (w 0x15c41d9852082cb 0x12b4276852f0a12 0x12fc25e8303093e 0x464260856702ca)) (q (w 0xd600d803504fa 0x1ada07dc0fb0f95 0x1ad401a41198206 0xd432c8572806b) (w 0x11cc275401b8036 0x6c3b985aa82cb 0x1a00dc365006a 0x9fc2c240358066))) (q (q (w 0x11c418142698b2a 0xcf61d587d084db 0xe0627084710606 0x45c25583c3114e) (w 0x16ac2d4801b0572 0x152400d82b9024a 0xf7e00d85fa8773 0xee61dc84ed0b56)) (q (w 0xcf430c88b10605 0xf0c270854508e2 0x179c02544258956 0x109434d81ef021a) (w 0xae408b84ed1036 0xad42c983df0b2a 0xcf21dcc3b90036 0xf0c15c811709da))))) (q (q (q (q (w 0x17ec2c985450b2a 0x6c1dc84c10bba 0x174c2be415382a6 0xe4074415382a6) (w 0x6ac01a40398756 0x130432687f10672 0xc0a074c21f095a 0x73c238813f0072)) (q (w 0xf1c07480b109c6 0x12b4421833b0786 0x139c284826c8073 0xe625688430072) (w 0xf0c3e186310f91 0x12d426640b1895a 0x17dc1cb83a30702 0xaac25687550bb6))) (q (q (w 0x13b405c80390162 0x54c1ef88e30a92 0x6e00d82b88073 0x1da058c4ed0f11) (w 0x86c2bc40398072 0x47400d40778432 0xd8a00dc3650072 0x3c201cc3350792)) (q (w 0x1f9a074c0f500ae 0x57428b415386d6 0x5cc30641cf88b2 0x67e0b1819e84db) (w 0x240a183c3070ead 0x1cc2f4433585ae 0xd961b5879e867b 0x1d2a1c0c22b0f19)))) (q (q (q (w 0x118424643b988be 0x109600d85a687bf 0xb9419581890d79 0xd9405883e9020a) (w 0x12ac0a987d910de 0xdac1e1832f0c8e 0x54e2e985a88163 0xada08cc1190da5)) (q (w 0x17fa0c4c28503ea 0xd9625c821d04fe 0x2c422fc1530af9 0x141c07840b1884a) (w 0x17642e580df08b2 0x1762136c60d04da 0xc6a26dc60d1196 0x13fc20c85190866))) (q (q (w 0x16bc0fb85ab07b2 0xc6e14381890576 0xc6c27fc1250b55 0x139423584730766) (w 0x16aa284c27d09c6 0x13042c645178bf6 0x156428b827f0a12 0x109a058c0b10956)) (q (w 0xa1c3ea41238246 0x15f40588152884f 0xc0c18587e48163 0x107c410890911b6) (w 0x884253843f0e52 0xe4317832f0982 0x10bc2d640398956 0x10c236441f9216)))))) (q (q (q (q (q (w 0xb9420f84188087 0x12ac31780390b5e 0x48c0c484270086 0x2334181403989a2) (w 0xd2c3f286d90616 0x9ec038815708a6 0xe404d8623017e 0xcbc11084a70172)) (q (w 0x176201cc4ab0982 0x152404b860d0712 0xda41d985ab1016 0x9fc2c6832f0956) (w 0xd6c0b282e4817f 0x11dc0db41658956 0x9ec275815708a6 0x59405f862306ba))) (q (q (w 0x884253803906da 0x12ac05c858d0982 0x9fc13e84ed065e 0x1edc26d82688073) (w 0x13b413e8039024a 0xd9413685948073 0x1a9415c8097022e 0xe627680390bf6)) (q (w 0xfd41f9867d094d 0x15242d6831b088a 0x147439e88330776 0x140c021856b0982) (w 0xd4c26885ab0b1a 0x9fc091832f0956 0x13fc28b8287050a 0x109405884ed0072)))) (q (q (q (w 0xe62be81530ab2 0x9a058c4330835 0x69a013c1451192 0x144205fc173088a) (w 0x3e415b81d1037e 0x48e25c84cb04d6 0x133a0abc409094d 0x87c43a416588b2)) (q (w 0x1b4c28e88ac837f 0xf6c08180550a06 0x1f340ea87211016 0x9a6092839d0e82) (w 0x133425c85d30519 0x14741dd85030a2a 0x4941eb81030a06 0x9b622288f084d7))) (q (q (w 0x11a2042c0850e35 0x104a13dc2fd0602 0xca4245428d90aa 0xc6e261884e8617) (w 0x1fea1adc4b90921 0x1b3c41b435d8516 0xc0a1c4c8d9088e 0x19c3f743bb8596)) (q (w 0x50c1494067818a 0x209a062c2c90582 0x8a1ebc43f0016 0x12ec248402382ea) (w 0x111c16a43f58436 0x198431f80d485ab 0xbc1b784b30156 0xbc22081a28813))))) (q (q (q (q (w 0x116c23083028827 0x3f600d80fc883f 0x8a40c188fd1179 0x136e13485ec8883) (w 0x91a27fc4590805 0x1c0b885038132 0x1bf2284c62d0c9e 0xe6426745158442)) (q (w 0x13f627e85268a2f 0x1466197836f0695 0x21420cfc183033d 0x212445e451d804a) (w 0x1e8425686d71192 0x8ea290c21109de 0x824149423b80e2 0x1d4a104c2c90586))) (q (q (w 0x32c32a452f86ea 0x16c13a40cb9192 0x16a29ec005045a 0x1b641398271045e) (w 0x130427184e50a7a 0x9c622c879880b7 0x14aa29ec2110ee9 0x10dc2d7452b8442)) (q (w 0x150e2ea85ae886f 0x11f2172c41705c9 0x105c173447d882e 0xfce1f985ae85cf) (w 0xffa1fcc3f90b5d 0x11cc2d743ff882e 0x108621085ae88e7 0x63a211c4230b5d)))) (q (q (q (w 0x105c302418f882e 0x10f621e85ae8aab 0x16ba21cc4390b5d 0x10fc2d744b18962) (w 0x12be25785ae887f 0x16ba254c4a90b5d 0xfec2d7418b8316 0x11be23785ae87f7)) (q (w 0x16ba23ac4750b5d 0x6142d742e185c2 0x155e33785ae830b 0x16ba0f8c1f10b5d) (w 0x1cac2d745618f76 0x161640c85ae8ae7 0x16ba2c4c6f30b5d 0x19e42d741ad835a))) (q (q (w 0x16563ce85ae8b27 0x16ba2dcc6c10b5d 0x105c0f145bf8da2 0x105e23d85ae83c7) (w 0x16ba23dc7330b5d 0x21942d745c390fa 0x173636d85ae8b97 0x16ba21dc43b0b5d)) (q (w 0xbdc2d745d5901a 0x6360c685ae85ef 0x16ba2ebc8b50b5d 0x23442d745db915e) (w 0x17ce45f85ae8bcf 0x16ba2f0c5e10b5d 0x342d7400b8016 0x17de31385ae801b))))))) (q (q (q (q (q (q (w 0x16ba2ffc8cf0b5d 0x225c2d743b5876a 0x18363fe85ae8c0b 0x16ba05ac0b50b5d) (w 0x99c2d7461590c6 0x3be07785ae84cf 0x16ba30cc6cd0b5d 0x72c2d746279212)) (q (w 0xf5e1eb85ae8397 0x204a209c4130b5d 0x239a2d7c4490652 0x12cc37b80ab06e6) (w 0xd7e1b6835e8c5f 0x129a31ac39d099d 0x1a0231fc32f095e 0x1600281ab0386))) (q (q (w 0x1072323c20f09d1 0x7f220ec22d0362 0x31610480c50262 0x972326c09f0d5d) (w 0xaf4328865d814e 0x148614d8520857b 0xa5a337c297058d 0x9d21ebc3d70056)) (q (w 0x1d5415746798526 0x18c08a869d03c2 0x18e27184e1090a 0xabe20482e5105d) (w 0xe22204c8c901ad 0xccc2e6438986f6 0x17622e6c18b0bae 0x175e1208247044a)))) (q (q (q (w 0x1842340c47309c1 0x87c0bd469786de 0x1a6e098865082f7 0x138a34fc3470485) (w 0xd3a352c4a908e6 0xd1616887e9068a 0x11b2357c3f7000d 0x207c10146b583b6)) (q (w 0x1af610f80b48407 0x232414b871301a1 0x1afe10f86550eee 0x16e2360c02b034d) (w 0x50c34345b98ca2 0x1f02366c8850582 0x8741ad46d18286 0x1b6e22386de86b7))) (q (q (w 0xd12121c8db0485 0x110c33243458886 0x2244101805a8ccb 0xacc2c4420389de) (w 0x8ac34a46df82e6 0x1bbe22488248d2b 0x3c2378c0a30d1d 0x150a074c0e90d22)) (q (w 0x1b9c32a40f187ae 0x1b321ebc8c9030e 0xa44160469189de 0x824096881f03fa) (w 0xa4604c88f683fb 0x1b36168837b0c91 0x72a18fc31f0bb5 0x146c00341cb8516))))) (q (q (q (q (w 0x15640e1861d08ba 0xa2e2a4830105fe 0x16aa28dc2110a51 0x5042d5437786ee) (w 0x13c627885aa8283 0x16aa1bcc3790b55 0x4ec2d5413f827e 0xea61d485aa8277)) (q (w 0x16aa276c4ed0b55 0xe9c2d543ab8756 0xc8619085aa874f 0x16aa1e1c3c30b55) (w 0xf042d543bf877e 0xf1e1e385aa8783 0x16aa1e2c3c50b55 0xf842d543dd87ba))) (q (q (w 0xc9619285aa87c3 0x16aa193c3270b55 0xcac2d543e587ca 0xf9e1f385aa8657) (w 0x16aa1bec37d0b55 0xdcc2d5437186e2 0xdae1b585aa86e7 0x16aa0a3c1470b55)) (q (w 0xf8c2d543a18742 0xe8e1d185aa87c7 0x16aa1dec3bd0b55 0x4cc2d54135826a) (w 0x4be09785aa8267 0x16aa0a4c1490b55 0xfc42d54145828a 0xfa61f485aa87e3)))) (q (q (q (w 0x16aa1f5c3eb0b55 0xfbc2d543ed87da 0xf2e1e883ca87df 0xcb21e6c3d10799) (w 0xf441c1432d87a2 0xec61e883b08707 0x13d21bfc3d106fd 0x11141b343d187a2)) (q (w 0x9e023802686cf 0x191a27ac3a511c1 0x112428d41438286 0x116022806c8a37) (w 0xcd2036c2950405 0xce402d420385fa 0x194423a848a80b7 0xfc408481490096))) (q (q (w 0xc94246433587d2 0xfac03083e88673 0x16ae170835e8a53 0x10e621c83f30d51) (w 0x176e19083a707d1 0x1d3230ec32f0fd9 0xeec179464782e6 0xddc1de82e1035a)) (q (w 0xe1c1dd42f3864a 0x189c25782e1035a 0x5cc338438786da 0xc9c0a483ee8c4f) (w 0x1b9e10882c0864f 0x193c0c746f389de 0x1a1c14e829b107a 0xe4c253471382e6)))))) (q (q (q (q (q (w 0xe2c1c643918722 0xe360c585f68717 0x18340c586fb05c5 0x5cc07e856e8727) (w 0x12bc19785aa8bef 0x1a0625486808b57 0xbca36ac1490da9 0x12bc170835f087a)) (q (w 0xe8418142f3865e 0x1b1c394c3a706bf 0x1742395c2d11152 0x22ca2e8c3310742) (w 0xe3c1e647318e9a 0x131407080e88e67 0x3a4430803481d3 0xd60e182210f92))) (q (q (w 0xa4a0e1c4b10719 0xe3610482c10292 0x1c3aa822b0eb5 0x11040d380250056) (w 0x112419c4441895a 0x1ce62f185908673 0x93415c80530245 0x19ba091c21d04fe)) (q (w 0xfba10ec32b07ce 0xc9417c424d8656 0x9f42fd83a285f3 0xcc465800687cf) (w 0x167e445859e8067 0xc0c0d4804b0076 0xe3c0878273035e 0x5ac260822104ea)))) (q (q (q (w 0xd4072403b89be 0x43c29280ed00d2 0x1f8c2c04069871e 0x14ac44485c481cb) (w 0x524025452580d2 0x1494392452b826a 0x171413080e48a4b 0x9d428f84b50982)) (q (w 0xecc1108113022a 0x136c2a540e58b36 0xe140bc80350252 0x5e62cd85c5079a) (w 0x12221e6c7c90edd 0x17b42a5466f83f6 0x6ac13e869d079a 0x5e426082790cb6))) (q (q (w 0x1494072859b0442 0x231432d43cd80d2 0x5e41e684c1022e 0x14942cd806901ca) (w 0x5e639685c481cb 0x171414485df0b01 0x88413e82750982 0x1a429281790b36)) (q (w 0x83434e41798766 0xec1df865b0606 0xc3c07281790982 0x14ea01dc22100d2) (w 0x5ac420859f07ce 0xd414a859b0552 0x9e201ac69d006e 0x91c0ce80ed0aaa))))) (q (q (q (q (w 0x14ec195802b07da 0x88408b811d0242 0xd42a5816b0572 0xa5415281fb0b36) (w 0x1a0413e82a90d3a 0x1c1a01ac4c10076 0x1c6c29d8071023a 0x1a62c0816b1006)) (q (w 0x152a072c0350e49 0x3942cd80690066 0x1e1c25684ab0b7a 0x884260803509ca) (w 0x1be429d40338076 0x23ac144854b1006 0x5ac2ef871b0b02 0x166a01ac0330b8a))) (q (q (w 0xa4a01dc03503fa 0x1c9410481cd00ae 0x166c105845702d6 0xe742644069806a) (w 0xec2a58069071a 0x171401a859b0416 0x33c16440338066 0xee45e853a806b)) (q (w 0x19ea034c0330e71 0x33e0e681c700ae 0x5ac03484570fc2 0x166a034c7250416) (w 0xcc2c880690246 0x18a019c5df0b02 0x11cc21e831f0bba 0xb0c09a865080c7)))) (q (q (q (w 0x1a242ec40698582 0x5243de40e5847e 0x84434840ed852e 0xecc31483c282f3) (w 0x56c309873883f7 0xcc2ae84590f32 0x19ac2ae41fd8b82 0x1b42c884b90b82)) (q (w 0x1b60fe80330952 0x1574036866d0b89 0x20a2036c5c10066 0xbec36482df011a) (w 0xbc192837d0916 0x6b418684688413 0x16141e541ad85ee 0x6b426584b50d02))) (q (q (w 0x14ec031827b0412 0x10b421a84250b66 0x11cc25485c108b2 0x1b42cd81f90b8a) (w 0x6b60fe80330aba 0xa9c36486c10095 0x56c35285850b22 0x132c20284b50972)) (q (w 0x7e42e28459087e 0x17040d680330aba 0x109429d41ad83fa 0x1b42cd81ad03f3) (w 0x10dc177859280db 0x16e20d6c4730ae6 0xc0c25f8585082e 0xfcc3a181ad08b6)))))))) (q (q (q (q (q (q (q (w 0xc1439b41ad80da 0x10dc03185930906 0x18e239806d07e6 0xb8a0fec6df00d9) (w 0x1094463859b035a 0x7f42e2857308e6 0x1b40b98589083e 0x8fe0b9806c8413)) (q (w 0x115c0d686bb0b89 0x6b6036823f0b12 0x1eba13dc3bf0d01 0x8fc10881ad0a3a) (w 0x14ec03683f3086e 0x231c20f41ad8412 0x12a4239806305c6 0x18e0d6806d0ae6))) (q (q (w 0x18e03181fd0b89 0x104c3388185000d 0x18c1f981730db6 0x18e03682090a76) (w 0xc1416d80170489 0x1d3420781e30946 0x13440b98445082a 0x5e031806d0566)) (q (w 0xc0a0c2c6710a75 0x1c0f1830501c6 0x5cc16a874d082a 0x5a426880630066) (w 0xacc03680170886 0xc942fd818481c7 0xb543a6800703c6 0x18c26882330bee)))) (q (q (q (w 0x1b400b844302d2 0x38c2c882830566 0x7b439d40178b36 0x844159840f090a) (w 0x13440b9844503d6 0x2fa00bc06d002e 0x1bca071c21500b2 0x5c2e280e30d0e)) (q (w 0x1c4c16340e380da 0x171407184450422 0x18e0368063002e 0x171401982490071) (w 0x38e031859b002e 0xdf4192813307dd 0x1ebc31a83bf108a 0xfdc22b841f083a))) (q (q (w 0x190c003854b02d2 0x5c2e2822110ee 0x1b40b98671088a 0x6140918590830b) (w 0x18c2cd80e30a76 0x616222806c81c7 0x1e0c109844103f1 0x171403681731046)) (q (w 0x87c031859b002e 0x6160718581030a 0x6b620683050905 0x87c21285f10075) (w 0x38c2c080170b8a 0xee03680630b36 0x12e42c882a500b5 0x1604256821f0996))))) (q (q (q (q (w 0x61400b85c501c6 0x5e01d803308ae 0x342019c13f0095 0x10cc20c403b814e) (w 0x10ec05183b480b7 0x1bd4056804a80c7 0x1bba036c0a300f6 0x28c35f407b82b6)) (q (w 0x8040c740ad80fa 0x9428e817b0346 0x10a001c1730006 0x4442f940e383b2) (w 0x10120bdc21f0316 0x9c32b41858a46 0xbea013c52f0156 0x38a0d1c449064a))) (q (q (w 0x217c20c80510202 0x1f82071c35506b2 0x1d42a9410189e6 0x1d6401853f01ca) (w 0x1d603a85090b89 0x219a072c4f30439 0x78e25982970eb2 0x173400681110d91)) (q (w 0x7c2088c4b10316 0xc8416d41eb88ea 0x1c0bb850283e3 0x13cc07641f98c5a) (w 0x3b427982c081db 0x19d40fc40ed8422 0x13cc0a382c683f3 0x8260ba86da83fb)))) (q (q (q (w 0x14ec29a87010a59 0x8fe1928482843b 0xf3a16fc4f30e7d 0xbf419083ed022a) (w 0xddc19283f085df 0xc16195829285ef 0x12a0e9c1d30a21 0x3c2099c1450266)) (q (w 0xf5c15f40f18bfe 0x992186c02b052e 0x99624c830d032e 0x6741eb8253057d) (w 0x1bba132c2650422 0xffc1c5430d8422 0x1ac18c862f0602 0x18e4172837f000e))) (q (q (w 0x120406884e9001e 0x60c12b8259088a 0xa64015819d034e 0x8444438691052e) (w 0xc3407880cb04ca 0xa5c15f400f89e6 0x67412cc02b00d7 0x34a132c2bd07ae)) (q (w 0x34e46486d11176 0x35c015819700d5 0x9940c388c9001e 0x1ae12b82be801f) (w 0x3c05386511192 0xf5a007c265030e 0x3e00787bd0d36 0x65e017837d01ad)))))) (q (q (q (q (q (w 0x996020831305dd 0x64c015829704b9 0x23240684193801e 0x195420442bd8caa) (w 0xc3600a800685df 0x5b4187c66d0ab5 0x3c29085bb0b6e 0xc7e3da83788627)) (q (w 0xa5c18f823b0da1 0xc4c00386e504fa 0x21b42c7821b0d2a 0x16d4007819502b6) (w 0x14842dd82e5105e 0x57c187423b81e2 0xc3e00a807f000e 0xd8412d80cb057d))) (q (q (w 0x8ec24b830f057a 0x66c2db85210b76 0x1fc15e40cb801e 0x32c2b6423b8146) (w 0x3c0b181610197 0x5c40ba80ca84b7 0x16cc11d825b000e 0xde406c40cb801e)) (q (w 0x19b42af425b828e 0x20bc42b830f8b8e 0x3c0ba816d05ca 0x764236431381e2) (w 0x173c0e78562863f 0x5d4290816d0626 0x15da189c0f1001e 0x96c189857110ae)))) (q (q (q (w 0x3c0b880150a42 0x3c4172882f0196 0xcac3c283f082e3 0x57c0fe84f3052e) (w 0xc4e0a3800f0336 0x7f4279824d052d 0xc4c003438d828e 0x215c1bc825b0116)) (q (w 0x58c187425b8476 0x3c12d800702be 0x8ec07882e5105e 0x73c2bb425b82e2) (w 0x58429085630b9e 0x3c4007815f02c6 0x8ec0b8825b000e 0x215c07640cb8196))) (q (q (w 0x1bec35085bd0b8a 0x50a0b8c22b0146 0xa5c0ef832b04ca 0x215c0a381fd09e6) (w 0x1b742de85210b8a 0x66c003815102be 0x13a20a1c00f032a 0x7f406c829701ca)) (q (w 0x17142de8857028e 0x4415e85210156 0x32c0b88143002a 0x112400781950336) (w 0x39611d80068197 0x19440a1c2990cb9 0x53e007814f0d0a 0x29c328806b0349))))) (q (q (q (q (w 0x3c0728015057a 0x1ae0a786531192 0x1b5c1f285af06fd 0xb9c0d2806504ae) (w 0x29c05586510096 0x5400882bd01a6 0x232400780f10032 0x46065806b0ca6)) (q (w 0x3c00cc191057d 0xa3c35c859080cb 0x972069c00f02b6 0xaf403880d300ca) (w 0x1c05680a30ade 0x23240a7806b0022 0x62008c0cb0ca6 0x6600781871192))) (q (q (w 0x3b2032c29b0b61 0x4400c8065102e 0x146c1bf80ec8033 0x1ae00c80110676) (w 0xe1414b832b07e1 0xe340fe84f3079e 0x50c32881470a42 0x16ea056c06b0032)) (q (w 0x215c0a640cb913e 0x101c2e340cb8196 0x694216815b06b2 0x26c00c81430ca2) (w 0x3c0b1806b05de 0x1724365854c81a7 0x56c28d85210196 0x26c00c80f1001e)))) (q (q (q (w 0x4e400880ad05de 0x1a008c06b01b2 0x28c007801102ea 0xc34069806b05de) (w 0x1ac17780a301a6 0x19841864011801e 0x2ac25986fb057a 0x4600780190022)) (q (w 0x6640c980c904b1 0x6e2007c00f0022 0x29c12e82a30e9a 0x67c0ee86c9040e) (w 0x8a40c181630f22 0x66012876a8023 0x1632035c27d0d25 0x982053c0710bfa))) (q (q (w 0x28c11584ad00d6 0x16c401586f1014e 0xcdc0c3806c80d7 0x16c2053c22b0dba) (w 0x1ae115806b117a 0x39a056c7230b4d 0x4341c787330d1e 0xcdc036806f0632)) (q (w 0x1b630883730156 0x18441ba82e50b46 0x1db435384d5030e 0x2ac330821f016a) (w 0x1c341b940b58966 0x2d42b480790193 0x9406a836f0b36 0x3c05586ed0a8e))))))) (q (q (q (q (q (q (w 0x32e21f85d4816b 0x5d421684070b41 0x7840ce81a502b6 0x11c02481870d06) (w 0x3c0558025016a 0xdd4172806c816b 0xe0430881870316 0x2d4003822b0df6)) (q (w 0x2d625980ab0cc2 0x1c417280c90ded 0x166c37d818b066e 0x3c2d480b500fe) (w 0x69c0ab82fa81a7 0x1374030842b088e 0xdd4013865700be 0x62c069802f0a5e))) (q (q (w 0x1bec19b838102fa 0x3c25980ab0456 0x17c37740278b52 0xd8c08480da80c3) (w 0x2ac0308601094a 0x2d41ba80150966 0x1bda030c0250a5e 0x18042f384a505ca)) (q (w 0xd0c0a240d38156 0x22e408381870096 0x9403880d701a6 0x23c2cd80870a8e) (w 0x9c0038061016a 0x16a425980ab0cc2 0x23c2cd80c9001e 0x2d40388027000e)))) (q (q (q (w 0x12cc0558661001e 0x144c2a240278b52 0x1bb400340618c56 0x2b42a5406180c2) (w 0x184003856f0dda 0x198417282550766 0x180437584b30702 0x2434157825d030e)) (q (w 0x9c2d480ab0bce 0x1a64104855080c3 0x2434017852f0256 0x9740c386010946) (w 0x16a405585e7055e 0x9740be87bf00c2 0x1862d480ab0bce 0x20fc1e281450d05))) (q (q (w 0x1841b9869906c6 0x12cc0558601094a 0x94c32b40618b52 0x2ac41f88b9028a) (w 0x16a41b980610966 0xac0a280d6810f 0x454172877e815b 0x195c0258197016b)) (q (w 0x1b740c3818b015a 0x2ac1b980870d32 0x21e03085a90966 0x61c0c580b50095) (w 0xbc01586990dba 0x16a405580d7107e 0xae401340ad80c2 0x2b4030811704fa))))) (q (q (q (q (w 0x17f43478544815b 0x1c407e80b58b62 0x484068854b0a82 0x9f401382b9022e) (w 0x1bb4012808700c2 0x1c43b86dd030e 0xcdc25980ab0cc2 0x16a4056836f094a)) (q (w 0x1d60fd80748193 0xda403a81fb0aed 0x3f405584b30192 0x1c8c2d480ad06de) (w 0x1d6043839b004e 0x34e01388c500c1 0x6740ba81290b61 0x2e40c382ab03c2))) (q (q (w 0x2b41b78061004e 0x150206ac5a9004a 0x1c404680fd016a 0x45c09080d10a96) (w 0x9406a86ed01a6 0x2b41b78087004e 0x198400385a90156 0x21e2d480ab0966)) (q (w 0x1ac2d380750a81 0x2b41b7802709a2 0x61c036807d014e 0x16a4030822b0df6) (w 0x3f42bb4075810e 0x1ac4035408d8ade 0x9f40138075011a 0x12cc06483690766)))) (q (q (q (w 0x1b403e80710156 0x18411586fb030e 0x16a4056836f010e 0x1bec0658006804f) (w 0x9c172818b0cc2 0x2ac25980ad06ea 0xdf417c40278b52 0x81c3774061805e)) (q (w 0x186224806080d7 0x1cba036c3f908a9 0x1d614c82970ca2 0x147a03ec10b0729) (w 0xca4022408790d6 0xbec1b682e6808b 0x29e22381a6811b 0x5fa055c3f70cc9))) (q (q (w 0x2b620c841b03b2 0x2d60ed81d7056d 0x56c03883970519 0x3262f585fd0cd2) (w 0x1d2065c4f30671 0x122a03ac18b087a 0x13cc03440d3887e 0x13cc0a382c880d3)) (q (w 0x35e328870281ab 0x32206dc47309d5 0x2412064c4b90bca 0x6c094405580aa) (w 0x29e01780a681cb 0x1742073c287049d 0xdac1a540f186ee 0xd7c1f44107865e)))))) (q (q (q (q (q (w 0x43c1e5410b8bb6 0x12ec0e5410d871e 0x45642b8570821f 0x2aa08bc8570b79) (w 0xc940f840ab82c6 0xce09780328253 0x1432095c36b06b9 0x2b6056802109f6)) (q (w 0x13fa097c21d0a61 0xdac30b4143886a 0x4ae197812a829b 0x1b640da81e50845) (w 0x5464348540829f 0x172a0abc20b0ab1 0x15620afc3930316 0x10d42b641718ef2))) (q (q (w 0x4cc1f741838aea 0x64e12580b08323 0x23e20cac3b70d6d 0x1a140c7400d801a) (w 0x22ac023805d031f 0x11e245888f065a 0xc0a02ec16f0ab1 0x21c445283310622)) (q (w 0x646192819082df 0x16520cbc4630ab1 0x8342ac4199887a 0x69e23081ac8337) (w 0x14420d6c1731185 0x1d400641b583a2 0x128436186cc801b 0x406080855880eb)))) (q (q (q (w 0xecc1e280d709b1 0x7142ac40d789e6 0x6a60d485588373 0xff40c081b302b1) (w 0x6060b987f482b3 0x6120d9c4310ab1 0x5ac2ac4185867e 0x716103855882d7)) (q (w 0x15620bbc1770ab1 0x11942ac416d82da 0x73e22e85588397 0x15620e6c1cd0ab1) (w 0xfc2ac41c7838e 0x7260e48558807f 0x15620dbc1bd036d 0xf42ac41ab8356))) (q (q (w 0x6be0d78558807b 0x1562020c1bd0081 0x19042ac4037806e 0x75e339855883a3) (w 0x15620ecc6a30ab1 0x19dc2ac41db8cfe 0x77e0de86d883bb 0x15620f0c2050ab1)) (q (w 0x1b842ac41e58c06 0x7ee392855883e3 0x15620fec7870ab1 0x16fc2ac416782ce) (w 0x81e2338558840b 0x1562105c5df0ab1 0xebc2ac420d8bea 0x8a61b38558843b))))) (q (q (q (q (w 0x156211dc3b90ab1 0x6f401c424b89a6 0x93e13685588073 0x1562129c5e10ab1) (w 0x11ec2ac42558b86 0x966302855884af 0x1562002c0050ab1 0x3142ac425b8522)) (q (w 0x33e0678558818b 0x15620fcc1f90ab1 0x1ac2ac425d8cde 0x53e0de814e80d7) (w 0x226a00cc0190ab1 0x5de0ee824502ee 0x127412d80051135 0x160400d8532837b))) (q (q (w 0x63c0d241dd8af6 0x14e400d85b2831f 0x28605080e6834b 0x103442c80150c91) (w 0x104200ac19702e2 0x11842b040e78d3e 0x1cac363830305ce 0x110c168868d01e2)) (q (w 0x1872078c377064a 0x1442132c36b0742 0x75406180fb003e 0xa1e19083de84db) (w 0x236a146c1c50671 0x6f2148c50b04ae 0xc7c02d41bd8662 0x792058c5730162)))) (q (q (q (w 0xa5e27981e58a56 0x15220a0c1410a91 0x192c18142998752 0x7b40d0429b8e52) (w 0xa8e0b1866283db 0xe2403f83330fed 0x226c3f542af85a2 0x22c2a442bd8a92)) (q (w 0xe5c1ce83510117 0x4ee09d854885df 0x21c213dc27b0b61 0x152217cc32f06da) (w 0x41c05b4097812e 0x1222033c10500ce 0x41a05bc32b042a 0x41603880730532))) (q (q (w 0x6e20f2c1a903c9 0x6ee0e881570376 0x1fca0e8c3a50a91 0x162201fc3ad007e) (w 0xd1c47742158bca 0xcbc1c8838b00de 0xb2c01f406f815e 0x23604682f4807f)) (q (w 0xd2a07bc0f70a91 0xbd619883790742 0x5de1a587f902ed 0x35217dc1570371) (w 0x115c05b40d58422 0x135c1cb846b0992 0x1b5406b827d07da 0x12dc279832b0292)))))))))) (q (q (q (q (q (w 0x35e0bc85b0816f 0x13d20bcc3c30b61 0xa2c0f88303077e 0x12e42a4858d038a) (w 0x1244039815b0b62 0x20ac11c82370f72 0x1692186c0b911ba 0x10d412a8303007e)) (q (w 0x1524203863b01d2 0x85c0388073046a 0xc0a01fc21b0b1a 0xa2c10681f1098a) (w 0x13a039c1c50a92 0xaec06180fb03aa 0x56c039811d0df2 0xe5c22b803f047a))) (q (q (w 0x1ab4265857d0b1a 0xc3424782190436 0xfe05c882b11ba 0xf6406083170ec1) (w 0xb842ab83b30136 0xdb4197843d0b56 0xf642558808809f 0x68418b83d105e2)) (q (w 0x115c2248487090a 0x100c0ad846b02fa 0x10bc31d84190836 0x5fa027c36d009e) (w 0x106420d86b50a1e 0x127c1334073885e 0x15f4256807301b6 0x174c2d8809b0766)))) (q (q (q (w 0x16a4474835906aa 0x131c135407384fa 0x100c11a87b90922 0x10d41368051080e) (w 0x20ac039804f0b4a 0x49415d81f303aa 0xad42d3803f0bf6 0x1064239403f8036)) (q (w 0x107c243404f88d6 0xc5c222804f119a 0x70c01c404f85d2 0x13c219820508e6) (w 0x17ec13e803f0b5a 0xe609282bb03e6 0x13e454876905f1 0x10cc3d282d70b25))) (q (q (w 0xc5c1ec82e90766 0x12cc3a48445091a 0x115c2be83970b1a 0xa243a083f5042e) (w 0x16c41e887b90d76 0xcbc02785a50072 0x16b400d85a7056a 0x17ec1348549007e)) (q (w 0xe609282bb03e6 0x149c219805109ed 0x169417180b10ae6 0x7dc0ec404f8b62) (w 0x163436984c1009a 0x15f402782d10192 0x23a40ca85d30b62 0x6c2d380390b52))))) (q (q (q (q (w 0x9a42a4803f0b5a 0x17ec09282bb03aa 0x12e410d84908073 0x5fc282831c809b) (w 0x106420d82e9016a 0x56c10a843300a2 0x8e411e85e9091e 0x16b401c80f10b4a)) (q (w 0x13e00d85a7007e 0xae417581d500a9 0x27405d80bd0576 0x13c08285a906b2) (w 0x16b401c80f10b4a 0xe601f801b0b4e 0x1b201fc4ed0b61 0x10fc00c404f835e))) (q (q (w 0x1cf42b74055838a 0x15540e4406d8a76 0x27632c85a680e7 0x2a632881310151) (w 0x16c2058c2ff0405 0xe9c18140b5877e 0xce01985488177 0x9c306835305c5)) (q (w 0x1d603a82ae817b 0x169a060c4470359 0x3942d340c381fa 0x39610f88f881b7) (w 0xb52074c4b30701 0x2640df40fb82ea 0x3f611081bc8133 0x33a082c1c5049d)))) (q (w 0x1114323405f80be 0x32e10880ca819f 0x42053c173014d 0x8b40024011888a) (w 0x4c60b582fa800b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8560320674031970852967),(2,1126019766160744492),(4,1044961019846369413),(5,1044935730877825126),(6,1031434828539945062),(7,12953510041),(8,125906363637913),(10,70126147119328881762574380),(11,140751716917332),(12,1044931880841945132),(13,5704785945),(16,145142514786328),(17,1044961020584534149),(19,12282175574),(20,1031438677367636101),(25,95668316930076),(26,9445633791779448987785),(27,86321394720812),(28,4362510361),(29,6752228994339518447752),(30,86321126219820),(31,17248010336),(32,918820095353978925),(33,567514579031277584),(34,110511657197708),(35,633897239760571841378322800737),(38,483381),(39,75566645439072126391599148),(40,6979919889),(42,84121565839404),(45,7382818889),(46,15369281580),(47,1062954526427062316),(48,110514207400032),(49,1031424930250555494),(50,106115691372670),(51,66498779211523657947078752),(52,12953567328),(53,110511925698604),(54,7822230218755170533405),(55,4990032377592689599402955450499219),(57,584362711161498060632718368812),(58,125908377215129),(59,102266795630643),(61,110512731004965),(62,75566055071195379098968215),(66,959369537115160723),(67,74658179966225108746682520),(69,117108257234972),(70,70125556787483128968052839),(75,117110136283164),(76,117110270763141),(78,1736801),(80,391848905400533023),(82,9076798002144061104275),(83,1031434827734581401),(84,7969961819877162557576),(85,125908377215139),(86,468430990994751512),(88,1044961022799683789),(89,4990037328446152376214733440073880),(90,122610244370528),(91,968380032488562784),(93,1053963823471042656),(94,1031434278112796774),(95,125906229526664),(96,1031448573240746165),(97,14228119617),(98,1153027620029538348),(100,1031441425810022453),(101,129755862540384),(102,68916741670850388150091908),(103,15772459189),(105,1153052360450637926),(106,12953264224),(107,12953264254),(109,125358553686081),(113,4649047937567681077321),(114,104465887043686),(115,574473397570495104619438817444),(116,118210252169363),(118,12953509984),(119,574464024742419781414476505113),(120,125908377215072),(123,990879888884989980),(124,549474892626935839),(125,129757741654149),(126,959382731657486380),(128,106113610285100),(130,140752857989164),(131,990910129816895584),(133,77379886531480642079293536),(134,122609909063777),(135,74357498213433237096063031),(136,1126025815219691622),(138,963869284827406388),(139,963886877013450836),(140,38084373335088310451027984),(141,53330676473887),(145,4362559543),(147,436899746289295377),(148,954878033189175392),(149,64987622018051469314842679),(151,5608188532665729908760),(152,869294245294473260),(153,95668317397088),(154,106113677910112),(157,88520954478620),(159,88521223315552),(160,106113677393948),(161,6778593325),(162,88520954880096),(163,106113677860960),(164,106113677795424),(166,9076798001594171441248),(167,609136625364710828609026965549),(168,7859123712403637174300),(169,14361747481),(170,9224480046622017118371),(171,12953460780),(172,1058443780712333475),(175,1031434278112788582),(178,6778748973),(179,1058471818325942316),(180,1062977070777671843),(181,12148056108),(182,11074052140),(183,71637488919836350890975380),(184,1044961020786016300),(187,8117540287061851013164),(188,122609975935072),(189,1107986125794902118),(192,1031443076219314324),(193,1026930678283706420),(194,6678207800623997091925),(196,35737819275309),(197,12282290278),(198,1044943977483362406),(199,8560109002102114680935),(200,77379443782593026330927200),(201,463918595274432567),(202,53332152934431),(203,15906676780),(204,1071980970558169190),(205,1153052360249057324),(207,1044961019913699491),(209,972888033585070176),(210,954873082366459969),(211,9445804950009323208909),(212,102816082649132),(213,102815814148140),(217,8707705475438841454636),(218,220700573882892304),(219,1053937981793255469),(220,792727003912568876),(221,579414275919358411632326803500),(225,130857253134438),(226,1450028),(227,1062946280492531756),(228,8707655929794820931628),(229,15906480172),(230,1062946280089681964),(231,15906725932),(232,121510733455388),(233,220700573614456848),(235,127555496640556),(237,15369044012),(238,954868686333870134),(239,131403116462125),(240,106115624075308),(241,968380035039117456),(242,77378373754335464082112556),(243,9224435015574619676847),(245,855780697969082470),(246,8818588599115484266632),(252,14295670828),(253,140750441922604),(254,1126004372997955628),(255,8375812720143709257879),(258,15368765484),(259,8560320691627646812204),(260,125909249630341),(261,12282404908),(270,110513066549292),(276,15369535532),(285,1058473471150161964),(287,9445804952208547586144),(289,959366238378950818),(293,99517748903980),(294,9445732883614561083488),(296,91813382119446),(297,1153052362329079852),(298,129205166456876),(299,102815276777516),(300,8560081973354974461996),(301,959369537114906668),(302,9445804952206936621100),(306,68916852360329179306721376),(312,56631627194404),(315,1523804),(317,9445858986051112845408),(320,131400163344478),(323,9445777926760680521824),(326,1153051260468592684),(328,959369537114652716),(329,106115691405456),(331,869299193364873260),(332,121510329843740),(333,8634049121127261962336),(336,135252481073327),(337,8560320671284668424328),(344,8707894644217054699668),(345,1941631),(350,8117540287060575813660),(359,116561655931021),(363,1053968221517553861),(366,125357748953229),(367,106115624075360),(370,13423403111),(371,14362927207),(375,7969952814325564186717),(377,968391031362732128),(378,986405426651365472),(379,9445723874768790487136),(380,1031442526463664276),(386,941358437811839072),(387,9445777922363506663600),(389,9445804950007443751057),(396,999917328065290387),(397,1130529414847176891),(400,14027432032),(401,1071986469256953937),(402,14027399264),(403,77379443782593027605930080),(405,14026940512),(406,941364485729419361),(410,633895425929192633554361434208),(412,1153051260469248096),(414,30240126771225),(418,8449599694788474732692),(420,990910679573217413),(429,483383),(432,68916741670855888258506900),(434,35738087776301),(437,119311441764448),(440,119311441666144),(441,119311441272928),(443,119311307448416),(444,119311307055200),(446,119310501748832),(447,977398781112287329),(449,977398780306587745),(451,68614473322459135542206566),(464,121510733455456),(465,121510732996704),(467,121510330736736),(469,121509793472608),(472,995415378107793505),(477,1053962173867958469),(478,122610245099616),(480,122610244640864),(483,140202699120736),(489,14295670937),(490,114905475432540),(494,122610379268192),(496,122610378874976),(497,141302076547168),(500,9445732885817342951520),(501,9445732885817342558304),(502,9445732885816805687392),(504,9445723876418527690848),(505,15369789542),(506,8523309109),(509,15235047526),(528,9076870068534930620518),(529,9076870068534930358374),(530,14227611673),(531,35737819144217),(532,990909029164671124),(539,15638241382),(540,1062975420436652134),(542,15638012006),(543,1908838),(552,16845856894),(559,14362787865),(567,16040943718),(569,17114718310),(574,1144045712696524903),(596,17114783846),(599,16577650790),(600,16577388646),(612,8523710556),(621,53330676260889),(627,1153061708313116862),(632,141304358510688),(633,17248559200),(636,218260038033432),(638,3006729),(639,6980149293),(640,217706389553168),(643,1810540),(645,102816485113900),(648,220701673461628944),(650,15369461941),(651,7248552021),(652,990910129816936596),(654,1044961019443748997),(655,135802438246554),(660,9445732885817342435424),(661,106114550341728),(670,1153051262348558529),(673,100617126215782),(679,837769594772398143),(682,100067035111527),(708,129757741351014),(727,110514207752337),(745,5838921753),(747,1482900),(748,12148056210),(749,9445732883618118344800),(753,884795),(754,1941626),(757,3959857188),(758,53330676531229),(759,1153051262348198033),(760,1153051262348337297),(764,125906229543060),(765,53330676531225),(771,55528894382125),(772,53332622442525),(773,1941725),(774,125907370434662),(775,75318694191126),(778,1108016365787439206),(780,1108014716520284262),(781,9076798002144061595798),(783,131406605836410),(784,35737349365785),(785,100065961246871),(786,12148170884),(787,125906229338259),(792,9076761955202818662552),(793,135803981701273),(794,7248551965),(795,1153052362061512897),(797,6913040420),(798,108312969625746),(799,9224389968582357172326),(802,12147957907),(805,990912329042010260),(806,572004985391734809),(807,1482915),(808,12953460894),(812,794709),(815,34088551882790),(818,1031448573777617060),(819,1067470223769706644),(820,753723),(822,8523653165),(828,9224241334399142150288),(830,12550824068),(834,127555161317512),(837,1022438076189417620),(843,7933059319032997683348),(852,8707908163813708046537),(853,1044940128723001480),(854,753715),(855,125909316288644),(857,571991241496346666),(861,1040492),(862,100617461874790),(865,959382182840967301),(866,1062978720045375689),(867,129208187396292),(868,1450142),(871,1044961022799683717),(873,38083487868852574695440400),(881,11208032359),(883,17181450430),(884,1153051262549885121),(887,110512731095193),(892,35738288889881),(894,15369412786),(895,53330676416541),(898,117110136520857),(900,391847256133091353),(901,3691421732),(902,6510256148),(903,7969952814327443783833),(904,117112149811348),(906,6778478637),(907,990910129817329812),(908,1112510068736827588),(910,9445800448059164459184),(911,8188076061),(912,6510043165),(913,53332018634781),(915,819742003801809045),(916,128657693253728),(920,8560320698775345209508),(922,100617461989524),(926,53329870954521),(927,140750441922720),(928,1040476),(929,125909249663177),(930,14831493156),(932,9076856556085707235506),(935,15772459172),(936,140750441676945),(941,9076653868811560362128),(942,1810559),(945,46732935602205),(948,14832279605),(965,5704687645),(971,64684393799417097904922632),(972,59380540940324),(977,8191327264458147430550),(979,95668116070537),(982,1130524467246309524),(983,70126147164364328548991108),(985,46732801359897),(988,1040434),(993,12282405012),(1005,8523522077),(1007,15369412756),(1009,572024229194113079),(1010,1022435876964696212),(1020,990910679572963476),(1023,8117540287063797440674),(1026,65289853518031260761866388),(1027,12148039828),(1029,53332622417945),(1031,436899744678412305),(1032,391843406298685448),(1034,1153052360450842800),(1035,8523620437),(1044,972864940955304072),(1045,6778429485),(1046,696349),(1048,7859218299540953260168),(1049,55529028624429),(1050,57181383073837),(1052,15369281682),(1053,8523620381),(1059,9076667379610173989008),(1062,959366237305086084),(1065,125907571703941),(1067,8523620439),(1069,53331682893849),(1070,68916741670855885104251017),(1085,1062977070777917636),(1089,102816351010948),(1091,12953567392),(1092,14966841471),(1095,1153052362061488304),(1097,8449599694786998206597),(1098,12550840468),(1100,12147957893),(1101,117112149655684),(1104,8187732021),(1105,69823350923296),(1108,1031445275377049801),(1115,9194766409),(1120,8523276341),(1124,106114550341785),(1130,14026604617),(1133,117110136389781),(1134,14228324405),(1140,14362337377),(1148,104465887019110),(1151,12483739775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x135a027c4c3009d 0x1114001417d896e 0x5fe1be81908007 0x57a0c8c7111009) (w 0x8ac037415f817a 0x6b61b6861a80df 0x16c20d7c4ad0b61 0x12f42d841bd8956)) (q (w 0x76625f85b0837f 0x16c20f8c4a90b61 0xa942d8420389de 0x85626f85b0841b) (w 0x16c211ac4730b61 0x11dc2d8424f88e2 0x9a614a85b084cf 0x16c2135c3c90b61))) (q (q (w 0xaac2d8426d855a 0xa5614e85b08517 0x16c214ec29f0b61 0xa9c2d8429f8552) (w 0xa9e23c85b0854b 0x16c2154c4f10b61 0x139c2d842ab878e 0xabe27185b0855b)) (q (w 0x16c215ac4e50b61 0x134423e42b989c2 0x37e06f854885ab 0x152206ec0dd0a91) (w 0xeb42a440e181c2 0x226044854885c3 0x1522040c0810a91 0x4e42a440838106)))) (q (q (q (w 0x4de09b85488273 0x152209ec13d0a91 0x2542a440938126 0xf601e8548812b) (w 0x152201bc0370a91 0xe8c2a4412d825a 0xbae1d5854885d3 0x152209fc13f0a91)) (q (w 0x3cc2a440f581ea 0x106075804081e7 0xec20a5c0eb0295 0x1c741dd40eb81d6) (w 0xfa408480b50d92 0xbc619282f70892 0x97217dc267055d 0x1b2440a425d839e))) (q (q (w 0xc3e155804a861b 0xc460498081000d 0x9e2189c20d11f1 0x160d5800501c2) (w 0x192a070c20d055d 0x22c28c420d8742 0x8fe21e823e863b 0x1e8a18fc03701e5)) (q (w 0xdac0de8179035a 0x174c2ce4329865e 0xc2e21e830a8663 0x55219bc43f0dd1) (w 0x44c03e415587f6 0x7640df830280fb 0x6bc03282b48227 0x44c13d8302867f))))) (q (q (q (q (w 0x18da1a3c03f0687 0xd56224832509e6 0xa5614e82950095 0x24438883610e1d) (w 0x63c015829486b3 0x402015c1ef05aa 0x6bc07041018a56 0x5e40de814c81c3)) (q (w 0x5e40de82b886bb 0x160419e853a86bf 0xd8e212853686c3 0x236a1b3c0971129) (w 0xa640bb41fd83fa 0x25c1204177812e 0x7f60fe850a86d3 0x181c35980530369))) (q (q (w 0xa0c45182b701f2 0xa82029c21b0976 0x21e1138187010e 0xaba07cc1a904e5) (w 0xb8a0d4c2350406 0x15c20dac42106be 0x15aa10dc59d0072 0x74407a42838072)) (q (w 0x199c0e7826f0606 0x5b40e281cd0372 0x3d601e8095094a 0x5b62c781430b2d) (w 0x5b438a83650b0d 0x10a41698893043e 0x1c00d85a711b6 0xa0c1108223044a)))) (q (q (q (w 0x7142f281cc82db 0x1c44982d305ba 0x169c46d84290c7a 0x5b411282230036) (w 0x100a0dcc4b90506 0x7140e6826f88ae 0x163c21a82dd0c7a 0x224c2cb842905a6)) (q (w 0x88c112800711b6 0xa0c110801b0b4e 0x9da0b6c16d0372 0x5b414183970442) (w 0x6e60bc82b482db 0x91a0fec45103f9 0x84405342778112 0xa5408981a886cb))) (q (q (w 0x1c640a6438183e2 0x14c2c6414d86d6 0x115c237866d009e 0x13e2cc85ad0d76) (w 0xada029c0370095 0x9d20e9c65f03a6 0xa9407c42b781ba 0xa7c15b40f988a2)) (q (w 0x6cc3ff42b788a2 0x1334265839708ae 0xa240fe40fd81fa 0xa2c12f41fd84fa) (w 0x5260a4875084bf 0x12a145c13d0095 0x1a06ec67901ba 0x6f4086403d807a)))))) (q (q (q (q (q (w 0x43622882ad055e 0xad210ac21507d9 0x9a4157438584d2 0x1611680048713) (w 0x8b60418095000d 0xe2e0a0826905bd 0x50410884f30591 0xc4e1138312871b)) (q (w 0x37409e820f057d 0x5fa113c2270542 0xbc40d142a18556 0xafe146802f0c16) (w 0x1b9a1c7c60b07d1 0xe021c8c2a900ca 0x80c21e830b111e 0x114415282fa8617))) (q (q (w 0x7bc14f804a85f7 0xe0601f82f6853f 0xadc07c805301ed 0x1406f800680a7) (w 0x1144002439388a2 0x38622880e0800b 0xe4a049c093000d 0x4fc18f80f7012a)) (q (w 0x3e415b804b006e 0x12415040958ace 0xaac1ee825c8093 0x66c18140f7849e) (w 0x93c1af413f84ba 0x14a40a5419b837e 0x7641d0807d07d6 0xdac2ed819b0606)))) (q (q (q (w 0x1f60bc8329065e 0xc0c1dd81cb0629 0x2d402b813f049e 0xbdc19281090296) (w 0x52e136804a827f 0xc0c1dd83a706a1 0x4fa106c377041a 0xc9408580b50176)) (q (w 0x8d412940bb86ee 0x61e0c3825e8217 0x2132129c097048d 0x26412381af0c62) (w 0x97e198857a84bb 0x11441af829f0569 0xc3214fc179037a 0xc9411a82a18092))) (q (q (w 0x61e0d78186862b 0x169213bc16b04ed 0xa3408585a901c6 0x12a071c40308ae) (w 0xd0a025c2b701f2 0x10bc08581cf0396 0xc0a071c03f01c6 0x4ec1f582e905d6)) (q (w 0x3e60cd837302f2 0xa36192838f0671 0x3e20a2c1450499 0x38c01f85a7105a) (w 0x38e2cc83630b5a 0x8d2069c23501a5 0x124030830d05ce 0xc9415040f9864a))))) (q (q (q (q (w 0x1692126c2350b4a 0x16b401f80f90286 0xa8601f831481f3 0x163a15bc8330ad5) (w 0x8040bf42e98e2a 0x51414f82e9051a 0x5e42d68143007e 0xd8c07180f906e6)) (q (w 0x25c12540e38b32 0x1864447830281f3 0x9ec0f88235087e 0xddc30582f0828b) (w 0x64c02881d28497 0x86421780a10b4a 0xc2408981448143 0x16a4050810b01a6))) (q (q (w 0xafa050c1c505c6 0xb941a1427b86f2 0x5e41ae819b0bb6 0xde42d6827b0142) (w 0xfc2b5859901c6 0xae2050c5ad056e 0xf840df82a70c66 0x364394813307c6)) (q (w 0x244388885d0696 0x169206cc0e306f2 0xd0a14fc42f015a 0x42c0698309039e) (w 0x9ec01f81c5053e 0x28407185ad007e 0x10d412640a181b2 0xfc0ae883504e2)))) (q (q (q (w 0x16b406c856b0142 0x25c1a540a18a6e 0x48c04a40d38532 0x5b401c829901f2) (w 0x7c4088570812b 0x15b4288803f00fa 0x25408e80390172 0x1f400f879681b3)) (q (w 0x7f42c78511007e 0xaec142827f01b2 0x25408e86f9084e 0x3dc09f401f8172) (w 0x71401f828d0176 0x2e400f8377012a 0x10d41b382e8803f 0x16b400f856b09fe))) (q (q (w 0x25607185990072 0x1c0ac80330701 0xd4419985d905a6 0x2541bb820d01a6) (w 0x15ac0b68299012e 0x25607185990072 0x12d42d2805b0289 0x7dc21384cb0086)) (q (w 0xb8c15d81f303ea 0xfa205dc03f023a 0x8fc186860b0556 0x366192803f046a) (w 0xddc06c842f0805 0x25401f807d0176 0x16b4071801f08b2 0x7e2cc80a10172))))))) (q (q (q (q (q (q (w 0x38c04ac0f90ad5 0x1664050816d0072 0x60c1bb80d88177 0x16b407184ff085e) (w 0x2ec2cc80a10072 0x15fc070858e81ef 0x13fc2178435046a 0x38601f84590bc6)) (q (w 0x125c12581e7055d 0x1eb43458033049e 0xbdc10680d306a2 0xfc04b829906ee) (w 0x16b405d80f701c2 0x15f2019c01f01c6 0x2e40b580bb84ba 0x2e4141803f00fa))) (q (q (w 0x1c5408c857081a7 0x7dc01f807d0df2 0xe405c862103ea 0x50c2da40e181a6) (w 0x1b4c08180ff06ae 0x178c0fa81f70df2 0x3de22c811d0576 0x364138815b0175)) (q (w 0x1f407080f706ee 0x166400f80d3007e 0x28405c80e30b5a 0x11441c2401f8066) (w 0x1f613383548067 0x7c14a82a90291 0x284034801e8143 0x2860de81b8803f)))) (q (q (q (w 0x14e02981370095 0x2ee02980f50cf9 0xbbc069c6850c79 0xbc22486ef1062) (w 0x115c19140d986f6 0x1fe402940e187b6 0x145c2d340538116 0xa1427c850081c7)) (q (w 0x73207ac11b03a6 0xc4a002c005007a 0x3d42be858d015a 0x12a01ec1270cd2) (w 0x131c4504037806e 0x2b400e85428097 0xf4025857d05da 0x7620181c50ad6))) (q (q (w 0x49c0ea81030a21 0x48437f85ed0c12 0x9dc00e403d873a 0x163a00ec537007a) (w 0x8bc01b403d80d6 0x56c01e8005039a 0x71433486ad046e 0x100c22b82770ad6)) (q (w 0x169406c857c800b 0x15ac00284c71142 0x1620181c504ee 0x169201bc80f0a21) (w 0x1ab411b815b00d6 0x46c01b404b873a 0xaec2f681d5073a 0x1cd42bf40378242))))) (q (q (q (q (w 0x15ac0b58091043a 0x74002804b006e 0x14a002c09d0a6e 0x2ec01e401d86f6) (w 0xe5c247823702b6 0x22c2f184cf0996 0x15fc00e8578806f 0x7406c85a4803b)) (q (w 0x8dc2f586ad072e 0x71401b84010e16 0x954181401d886a 0x9dc00e856a806f) (w 0x7140708634803b 0x74090839d046a 0x1429b842f085a 0x166400f85ad013a))) (q (q (w 0xe426d8094800b 0x6c2d3801f02da 0x6da002c599000a 0x9d413c82a508a6) (w 0x6e22880df094e 0x6a00ec45901c5 0x17643cc833303e2 0x884403824502b6)) (q (w 0x25c22c85e30b16 0x16b44158569003a 0x15aa00dc005003e 0xe640b2401d9056) (w 0x22540a182e8807b 0x16b4002801d0112 0x1b0c31287048097 0xf42d387110096)))) (q (q (q (w 0x7c002801d0112 0x20ac298401d8b5a 0xe42b2403d8506 0x56c129404b8a66) (w 0x14e22c8435080a 0xdb40cc83870699 0x54c29b4089865e 0x2ec28387168177)) (q (w 0x169c04b80530b4a 0x692029c4590a2e 0x2bc35e40bb8286 0x5841c18271000e) (w 0x264123819102b6 0x50c29c857f02da 0x52a04cc0bb012e 0x10bc0bd80e5005a))) (q (q (w 0x6bc10f8185030e 0xb62d381dd0732 0x2be11985e3025d 0x3942c181950da5) (w 0xaec13e81f503ee 0x2bc09285fb0bc6 0x25c19d82350112 0x22421784fe8113)) (q (w 0xf40298099005a 0x16b400d801d08b2 0x63a00dc005003e 0x116431a401d8d56) (w 0x16b400d8005005b 0x4241454005803e 0x9a417d82c5056a 0x77a00dc20308a2)))))) (q (q (q (q (q (w 0x9cc08680dd0362 0xb1424c851f027a 0x80c13484510036 0x6bc113401b8422) (w 0xa5201ec26908a2 0x14e16082c9027a 0x194414a812d0585 0x80c0168053041e)) (q (w 0xb62d68005003e 0xc2a044c00f0b01 0xe2204cc2350422 0x178c2b340af88a2) (w 0xa2a06cc01b0177 0x55c02940dd825a 0xb400280538406 0x4c422681ba81bf))) (q (q (w 0xa5402f805700b2 0x55c0fd82c904d2 0x15e002820302d6 0x31402cc7210b19) (w 0x7c002802d0406 0x7a02fc0df0a6e 0x17e06f805f0e7a 0x1c842b382690581)) (q (w 0x55c00f80df00be 0x160028203005a 0x1200fc0970f85 0xad2002c02d00ae) (w 0xb60de81d904d6 0x15e22c86bb0009 0x16b202fc08701b9 0x20ec002405780ae)))) (q (q (q (w 0x37e3278310818b 0x386048871110b9 0x38e326812b0b39 0x12072c1e905a9) (w 0x222418c40f5902e 0x115c0d940f781d2 0xe9c190833481ff 0x2304002410389e6)) (q (w 0x424076857c8213 0x159c13280368213 0x141b5812b0206 0x7aa01bc43f00ae) (w 0x159c13e829703ca 0x15c4171864d01de 0x714002843f006e 0x9ca01bc4f300ae))) (q (q (w 0x79405984990926 0x4ac2b380b70526 0x14279805706d6 0x2cc2e985708167) (w 0x7e42b2803705ca 0x7e429880ed00ae 0xa3201bc0570212 0xdc1bb83550c3e)) (q (w 0x15c0e28005096e 0x166201bc0d509e6 0x2de29b80b38072 0x15aa059c0b30ad5) (w 0xdc02b80b70416 0x1594091856881df 0x162a05bc0b70ace 0x1be2071c57b01c6))))) (q (q (q (q (w 0x38e07181038a9e 0xb74311806701e5 0xecc37c814d0f46 0x12c3ae87e30512) (w 0xcbc1b584b70b32 0x19e002853705ca 0x19c0bb80fd01c5 0x1429b84b700ae)) (q (w 0x944211406786d6 0x1e8c235809b03fe 0x1f8c14483b302fa 0x95c2cc804b0eba) (w 0xdac00284b7016e 0x19c257843f065e 0x38a04dc057038a 0x19c04d81770522))) (q (q (w 0x14dc02b81c506d6 0x3fc0034067800a 0x38c12d80850d76 0x5b42b5816b01f2) (w 0x14dc02b825f0072 0x7140778067000a 0x121a033c03700ae 0xa240be846b04de)) (q (w 0x142d6842f0096 0x1be407e854e810b 0x1664042c08502ee 0x15c0e284b705e6) (w 0xddc19280050a6e 0x15c042409b8892 0x12a042c005096e 0x12e29b821b0ba6)))) (q (q (q (w 0x12c148810302ed 0x3bc04d8599010a 0x19c19283770892 0xdc02b81c50a6e) (w 0xa7c2d6404b800a 0x332033c2490172 0x6340058263018e 0x12c42a1818b00aa)) (q (w 0x7141718067087e 0x9c1a9805706f2 0x34c0d1400b8096 0x1124017806b1062) (w 0xde402b81c50016 0x23042be400b8096 0x14033c56b00ab 0x7242aa843e80d7))) (q (q (w 0xb740eb819d0c16 0xd6407087110696 0x714035809102d6 0x2c025837900ae) (w 0x56c37181a08017 0x15aa035c42f0c76 0x12c0058057043a 0x214027829a810b)) (q (w 0x1ac12c800700fe 0xbc0d182cb05a6 0x12c1bc800b0892 0x142d681c5006e) (w 0x1f6c002400b80ae 0x4040f78354806f 0x2c2d3404b80d2 0x91a01bc38d006e)))))))) (q (q (q (q (q (q (q (w 0x13e02b816b01be 0x2c06d80370b31 0xde07a800b800a 0x782034c083000d) (w 0x54202fc28f00be 0x15ac285806b812e 0x23fc10c82570107 0xdc2d380570922)) (q (w 0x20a042c57d000a 0x12440e382190356 0xdc2d3863b02b6 0x15c0ab857d0b5a) (w 0x12dc22b88ff010a 0x2142178403000a 0x20e00284b70b5a 0x17c026c04d0b19))) (q (q (w 0x20c00f856b001e 0x7e02b80370b4e 0x14dc01c816d0129 0x166401b85a700ae) (w 0x1a5c474401f803e 0x1ee410b82190afa 0x7c045804f0ad6 0xdc00580050b4e)) (q (w 0x14062800a800b 0x2e460856a800b 0x1f7a00fc2050009 0xd1a01bc005012e) (w 0xfcc21b80b10c32 0x1a01cc00503e2 0x10dc3678627100e 0x13e002809107e6)))) (q (q (q (w 0x36002800d02bd 0x15e00282350385 0x1202fc5ef0009 0xb440024083888e) (w 0x2561668004810b 0x1204dc1730009 0x65c00240b7888a 0x31e1fb8004818b)) (q (w 0x12066c4150009 0x103400240d3881e 0x37e16c800481b7 0x12070c40b0009) (w 0x5d400240e388c2 0x3ce0b1800481df 0x1207ac45b0009 0x1b3c00240f983b6))) (q (q (w 0x3fe37e800481fb 0x12080c1710009 0x1aa400241038e86 0x2600480048213) (w 0x12085c8530009 0xa4002410d9072 0x46643d80048053 0x12090c1670009)) (q (w 0x22a400241238d8a 0x49e16b8004824b 0x12095c7af0009 0x5a4002412d8562) (w 0x4c63a48004825f 0x1209bc2290009 0x8ec002413d8be2 0x8e0118004827f))))) (q (q (q (q (w 0x12082c1050009 0xc6c00240bf817e 0x3ee07d80048287 0x120a2c5890009) (w 0xfcc0024149833e 0x53630680048297 0x120a8c6c70009 0x82400241538a3a)) (q (w 0x18e031800482b3 0x120aec3450009 0x1cc400240cf819e 0x586332800482bf) (w 0x120b1c1c30009 0x69c00240038006 0x326064800482cb 0x120b3c4390009))) (q (q (w 0x2ac00240a7814e 0x4600880048157 0x120b4c16f0009 0x81c00240c18182) (w 0x17602e800482d7 0x120b7c1810009 0xbe400241718546 0x39e073800482e7)) (q (w 0x120bac2870009 0x1d40024015802a 0x446088800480eb 0x120bbc5f90009) (w 0x1d3c002417b8a2a 0x60629e800482fb 0x1205ec0bd0009 0x2c400240f181e2)))) (q (q (q (w 0x60e35780048163 0x512002c3650009 0xb8a0a2c6bb08ae 0xfc01c83470336) (w 0x10fc078814b0162 0xd3c17083028073 0x13140a1883b012e 0x86409884a70ad6)) (q (w 0x16340a587b9042e 0x16a419784af06b6 0x9a40d441318ba6 0x1144253816d0b32) (w 0x16a4257832f0262 0x52c1ad85d30b1a 0x15aa098c57d0a6e 0x5140ad809b0e16))) (q (q (w 0xe609880390afa 0x36c171806f024d 0xacc258814b02ce 0x534088810d089e) (w 0xe40b1843f028a 0x1bc02b803880df 0xe4027800a8073 0x13c2b5400b8afa)) (q (w 0x1d405e404f8072 0x2e00580578072 0x185417188830c7d 0x108401c807501fa) (w 0x7c411a843f0296 0x38422a406f88a2 0xd34135815f0606 0x53c118807f014a)))))) (q (q (q (q (q (w 0xdbc197863f02aa 0x1084211811305c6 0x52c11a843f0162 0x1bc03a81f10072) (w 0x2c01c804f0466 0x732005c057003e 0x27200fc101059e 0x25406640398016)) (q (w 0x8940048006809f 0x10fc07f85d70c9e 0x15e15980ca8013 0x30c2cc406f8072) (w 0x1be005806f012b 0x262052c7b30a6d 0x864052409980de 0x15ac00585a703ba))) (q (q (w 0xe403780990542 0xb7c182833680df 0x50435d845709e6 0x12bc2b840998072) (w 0x14c42b385d3021e 0x169a058c14b0aca 0x2c403b800b014a 0xe406a8099087e)) (q (w 0x6d203bc00b012a 0x7c40a58235007e 0xfc0b28112812b 0x1dc04a814b046a) (w 0xe601c843f00de 0x169a00fc0c5003d 0x1602037c7630016 0xe4037800b0f16)))) (q (q (q (w 0x34004c0090ad6 0x2e00583630b32 0x18a006c72300d9 0x2400580bd005e) (w 0x89404082408013 0x744116815c8017 0x1740b5813f0606 0x226a01cc0ab0106)) (q (w 0x18e0ae834f01de 0x1be474875d0249 0x1de092876902e5 0x18a040c06f0405) (w 0x2ea031c0ab010a 0x48c22b844b015e 0x18c17081d10606 0x14d204ac0ab00d6))) (q (q (w 0x32403b845f0036 0xe4042806f012a 0x115c06c40778102 0x117c38585328103) (w 0x42403781bd0102 0x12540b0815b0106 0xf201cc03900ee 0x48c22b80bb0992)) (q (w 0xe5c17081d10606 0x18e055806b00c6 0x3ec08c8069069d 0x1aec3a08457072e) (w 0x1a60558083010a 0x324034803d0b19 0xdc01c808500c6 0x20c0e5804e806f))))) (q (q (q (q (w 0xdc2d3403980ba 0x37444340378cb2 0x40a01ec28f010e 0x84400e404f8936) (w 0x24041802f110e 0x4b40a88168803b 0x18e042837b0116 0x18a00ec1390039)) (q (w 0x3c00e40638106 0x1aec05a401d806e 0x3d407183ed0606 0xc9427984570c16) (w 0x7600e81410196 0x6b201bc30701d5 0xb4135829d0e4e 0x20ec0de8203006e))) (q (q (w 0x5cc092801d0422 0x342b540378106 0xde00e8037001b 0x1c074874100c9) (w 0x20c10881490216 0xde01b801d073a 0x1660bd80590039 0x183c0464037806e)) (q (w 0x15c42b28317013e 0x21408f873d10b6 0x115c06640658012 0x86411b84cf02b6) (w 0xe7403285330a62 0x61c4234065810a 0x1c115883b035e 0x19410885af0216)))) (q (q (q (w 0x20c00e803705ce 0x3400480ab010a 0x1ea006c059003a 0x15bc044870b0422) (w 0x29a01bc0d7102e 0xdc1ba802f0152 0x5201bc00d00ea 0x1d8c08b40158106)) (q (w 0x3401b80d7022a 0x1c8c2c04037803a 0x1d400e80370aca 0x14006800f001a) (w 0x21400a4005801a 0x1402b400d86f6 0x1944140848a802b 0xfa41f883b3026a))) (q (q (w 0x13c181403789e6 0xa5401680a1037e 0xaa41b88179064e 0x114187402d800a) (w 0x14ac071804107da 0x7403e80cb0052 0x14192804b0552 0xb9c00280cb0c16)) (q (w 0x1600a8009005a 0x55c02e80b7003d 0x128c0f14015800a 0x3dc003802301fa) (w 0x1417288570ae2 0x2405b82110292 0xf41fa858c803b 0x20ec033800f003a))))))) (q (q (q (q (q (q (w 0x5200ec8170b4e 0x7402940158676 0x159c1d98032803f 0x14c410187211016) (w 0x17c0b5832c8047 0x1405b805d020a 0x740368203018a 0x13200ac015003e)) (q (w 0x15ac00a801d0036 0x123c0c98708802b 0x8c0de871f0ae2 0x142b685310aca) (w 0x1cf429b401b8012 0x6e00e80150036 0xcfc0c083b307a9 0x1c7c26784b508ae))) (q (q (w 0x6c00a8203073a 0x93c0154015803a 0x2dc10882c7008e 0x6e0048203000a) (w 0x6c02382671191 0x80c00280b70422 0x3c00a801d0012 0x3cc0af400f802a)) (q (w 0xfac15e83bd018e 0xdac19782990692 0x50427980b711ba 0xda00ac00f0ad6) (w 0x10cc266839711aa 0x2425b80050b4a 0x1f6c1b0800f06d6 0x5400780b701da)))) (q (q (q (w 0x3c06a85a90ad6 0xc40f682d4802b 0x6e00480df02fa 0x15429885d30ac9) (w 0x35400a800f01da 0x182c10a4015801e 0xa5419581810916 0x7e1c5804c803b)) (q (w 0x7610882a90039 0x7c2be833d0a6d 0xe4400780150ad6 0x1cfa00fc015001e) (w 0x51c15480b7003a 0x3e007801f002a 0x193c04d8093048d 0x2e41d800f0016))) (q (q (w 0x2440b7822301cd 0xc0c1812b000e 0x191404d8005016e 0xe32001c009001e) (w 0x6c00b40158016 0xe7c09e8485019a 0x1426584cd08ae 0x844007809b096e)) (q (w 0x5400584f3016e 0xd42eb40038006 0x3c05f800f000a 0xe00182030422) (w 0x3e2002c5370166 0xd8c2cc400b916e 0x560018598801f 0x5426d816d06d1))))) (q (q (q (q (w 0x97a00bc537000a 0x4bc46d87c3020e 0x1d0435d839708ae 0x1429b80b70006) (w 0x4bc121401b802e 0x14dc0b686bb08ae 0x1405b809b0036 0x2a001c003001e)) (q (w 0x12005c0090866 0x25c00a816d02ee 0x11ac02d400f800a 0x5d418180b5055a) (w 0x7cc00280b7019e 0x169437c827d0576 0x4740788003007e 0x2400b800f002a))) (q (q (w 0xe00a83630a6e 0xc7447440058172 0xc41d8741072e 0xc00685a4801f) (w 0x144021400b8016 0x10cc08d81890832 0x14010400d8012 0x10cc00680ac802f)) (q (w 0x1400480630b4a 0x54005800f0006 0x8dc0e08634800b 0x15ac38f86ff091e) (w 0xf4c00a800b000a 0x49c3f240058006 0xbd41bc817d02be 0x2e05b8003000a)))) (q (q (q (w 0x15ac44d87450695 0x2c0ad80f301de 0x16001800506f2 0x8f422b815b01a5) (w 0x1c411c848f0996 0x1403f808f0306 0xf4c2b58003016e 0x2e2d380058006)) (q (w 0x682006c0050139 0x174012801300e6 0x5c2007c0030012 0xc0416d82d5005e) (w 0x14004800305fa 0x72417f80e48027 0x1400482cf05b6 0xe409083028037))) (q (q (w 0x121c01f80130036 0x3c0038129020a 0x1740e28137001a 0x3600280c5016e) (w 0x7140088019000d 0x360068003016e 0x1841f4817905cd 0x2401f832506fa)) (q (w 0x13f4236400f8006 0x10cc20c8189002e 0x2406185a50afa 0x182c19c4009800a) (w 0xfc024800f0d92 0x1406180090006 0x3400a809d0013 0x128c0ac400d800a)))))) (q (q (q (w 0x9b4414875b06fe 0x940a986c90426 0xd4c40b8007035e 0x3405b80270022) (w 0x3e0058003000a 0x80436481330075 0x44003802502a6 0x340078003016e)) (q (w 0x361a0800a800f 0x30a003c00700e2 0x4a4082400f800a 0x3c01f8005026e) (w 0x5404e80070002 0x5404e8009000a 0x1e9c0684001800a 0x61c130813b04da))) (q (q (w 0x6bc006807100f2 0x15ac061800b0006 0x27400080a30456 0x140018007002a) (w 0x1e386800a8003 0xa002c0050255 0x226400140098c8a 0x3605380028017)) (q (w 0xc0c1e0817f0005 0x11fc00382010d92 0x14069800d0182 0x2c2eb818300e2) (w 0x2404d80b702fa 0x2 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h28 h30 h33 h44 h56 h58 h59 h60 h62 h64 h84 h92 h94 h120 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u120 (R u84 Z1215 84) 120),Z2554,(R u65 Z21 65)⟩,⟨Z472,Z1556,(R u120 Z2902 120),Z472⟩,⟨(R u7 Z723 7),(R u101 Z1901 101),Z3385,(R u7 Z723 7)⟩,⟨(R u84 Z944 84),(R Z2273 u124 124),Z4041,(R u84 Z944 84)⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),(R u121 Z1268 121),Z2641,(R (R (R Z162 u2 2) u3 3) u20 20)⟩,⟨Z512,Z1590,(R u121 Z2942 121),Z512⟩,⟨Z774,(R u120 Z2051 120),Z3757,Z774⟩,⟨(R u84 Z1019 84),Z2356,Z4073,(R u84 Z1019 84)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u84 Z2683 84),(R Z298 u69 69)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1654 u92 92) u94 94),(R u121 Z3144 121),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z800,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3962,Z800⟩,⟨Z1089,Z2412,Z4134,Z1089⟩⟩,⟨⟨(R u71 Z369 71),(R Z1390 u92 92),(R u120 Z2791 120),(R u71 Z369 71)⟩,⟨Z635,Z1799,Z3258,Z635⟩,⟨(R u84 Z892 84),Z2218,Z4010,(R u84 Z892 84)⟩,⟨(R u71 Z1163 71),Z2465,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1222,Z2577,(R u65 Z63 65)⟩,⟨Z478,Z1560,(R u120 Z2909 120),Z478⟩,⟨(R u71 Z740 71),(R u101 Z1934 101),Z3469,(R u71 Z740 71)⟩,⟨(R u84 Z950 84),(R u101 Z2311 101),Z4049,(R u84 Z950 84)⟩⟩,⟨⟨(R u84 Z183 84),(R u121 Z1276 121),Z2645,(R u84 Z183 84)⟩,⟨Z526,Z1595,(R u121 Z3036 121),Z526⟩,⟨Z780,(R u120 Z2056 120),Z3854,Z780⟩,⟨Z1051,Z2368,(R u33 Z4087 33),Z1051⟩⟩,⟨⟨(R u71 Z330 71),Z1341,(R u120 (R u84 Z2692 84) 120),(R u71 Z330 71)⟩,⟨Z577,(R (R Z1658 u92 92) u94 94),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z577⟩,⟨Z804,(R Z2164 u122 122),(R u33 Z3966 33),Z804⟩,⟨Z1125,Z2420,Z4146,Z1125⟩⟩,⟨⟨(R u65 Z418 65),Z1447,(R Z2804 u126 126),(R u65 Z418 65)⟩,⟨(R Z651 u69 69),(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),Z3262,(R Z651 u69 69)⟩,⟨Z899,Z2222,Z4019,Z899⟩,⟨(R u71 Z1171 71),Z2482,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 (R u84 Z1226 84) 120),(R Z2591 u122 122),(R u65 Z67 65)⟩,⟨Z482,Z1581,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z482⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),Z3545,(R u71 Z748 71)⟩,⟨(R u84 Z997 84),(R u101 Z2320 101),Z4056,(R u84 Z997 84)⟩⟩,⟨⟨(R Z189 u67 67),Z1282,Z2650,(R Z189 u67 67)⟩,⟨Z538,Z1603,(R u121 Z3040 121),Z538⟩,⟨Z790,(R u121 Z2096 121),Z3942,Z790⟩,⟨Z1060,(R Z2379 u126 126),(R u33 Z4101 33),Z1060⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2742 101),(R u7 Z341 7)⟩,⟨(R Z593 u92 92),Z1752,Z3211,(R Z593 u92 92)⟩,⟨(R u65 Z845 65),(R Z2169 u122 122),Z3974,(R u65 Z845 65)⟩,⟨(R u7 Z1132 7),Z2435,(R u7 Z1132 7),(R u7 Z1132 7)⟩⟩,⟨⟨Z440,(R Z1494 u94 94),(R u120 Z2834 120),Z440⟩,⟨(R Z701 u94 94),Z1851,Z3300,(R Z701 u94 94)⟩,⟨(R u84 Z904 84),Z2254,Z4026,(R u84 Z904 84)⟩,⟨Z1177,Z2487,Z1177,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 Z1239 57),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R u65 Z71 65)⟩,⟨Z486,Z1585,(R u121 Z2938 121),Z486⟩,⟨Z764,Z2029,Z3689,Z764⟩,⟨(R u84 Z1008 84),(R u62 Z2341 62),(R u33 Z4065 33),(R u84 Z1008 84)⟩⟩,⟨⟨Z288,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2676,Z288⟩,⟨Z546,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u62 (R u57 Z3112 57) 62),Z546⟩,⟨Z796,(R Z2112 u97 97),Z3948,Z796⟩,⟨(R Z1073 u69 69),(R (R Z2406 u39 39) u45 45),Z4109,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),Z1385,(R u62 Z2771 62),(R u71 Z365 71)⟩,⟨(R Z598 u92 92),Z1758,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z598 u92 92)⟩,⟨Z859,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),(R u33 Z4003 33),Z859⟩,⟨(R u7 Z1148 7),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z459,(R Z1498 u94 94),Z2847,Z459⟩,⟨(R u7 Z707 7),Z1869,Z3353,(R u7 Z707 7)⟩,⟨Z908,Z2262,Z4034,Z908⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2525 121),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1217 120),(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u65 Z22 65)⟩,⟨Z473,Z1557,(R u120 Z2906 120),Z473⟩,⟨(R u7 Z725 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3386,(R u7 Z725 7)⟩,⟨(R u84 Z945 84),(R Z2274 u124 124),Z4042,(R u84 Z945 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1270 121),Z2642,(R u84 Z179 84)⟩,⟨Z522,Z1591,(R u121 Z2943 121),Z522⟩,⟨Z775,(R u120 Z2053 120),Z3823,Z775⟩,⟨(R (R u84 Z1020 84) u92 92),Z2359,Z4078,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1338 u92 92) u122 122),(R u120 Z2685 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1655 u92 92) u94 94),(R u121 Z3149 121),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z801,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z3963,Z801⟩,⟨Z1121,Z2414,Z4135,Z1121⟩⟩,⟨⟨(R u71 Z370 71),(R Z1391 u92 92),(R u120 Z2792 120),(R u71 Z370 71)⟩,⟨Z644,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3259,Z644⟩,⟨(R u84 Z894 84),Z2219,Z4016,(R u84 Z894 84)⟩,⟨(R u71 Z1165 71),Z2477,(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1223 120),Z2586,(R u65 Z64 65)⟩,⟨Z479,Z1566,(R u120 Z2910 120),Z479⟩,⟨(R u71 Z742 71),(R u101 Z1936 101),Z3472,(R u71 Z742 71)⟩,⟨(R u84 Z952 84),(R u101 Z2313 101),Z4050,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1277 121),Z2646,(R u84 Z184 84)⟩,⟨Z529,Z1597,(R u121 Z3037 121),Z529⟩,⟨Z785,(R u120 Z2057 120),Z3866,Z785⟩,⟨Z1054,Z2370,(R u33 Z4089 33),Z1054⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1358,(R u101 Z2729 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z579,Z1749,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z579⟩,⟨Z805,(R Z2166 u122 122),Z3971,Z805⟩,⟨(R Z1127 u94 94),(R Z2430 u103 103),Z4147,(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z1469 u30 30) u157 157),Z2806,(R u65 Z422 65)⟩,⟨Z652,(R (R (R (R Z1840 u34 34) u35 35) u44 44) u164 164),Z3263,Z652⟩,⟨(R u84 Z901 84),Z2250,(R u33 Z4020 33),(R u84 Z901 84)⟩,⟨(R u71 Z1172 71),Z2484,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 (R u84 Z1227 84) 120),(R Z2592 u122 122),(R u65 Z68 65)⟩,⟨Z483,Z1582,(R u121 Z2935 121),Z483⟩,⟨(R u71 Z749 71),(R u101 Z1940 101),Z3548,(R u71 Z749 71)⟩,⟨(R u84 Z999 84),(R u101 Z2322 101),Z4057,(R u84 Z999 84)⟩⟩,⟨⟨Z284,Z1288,(R u60 Z2655 60),Z284⟩,⟨(R Z540 u67 67),Z1604,(R u121 Z3041 121),(R Z540 u67 67)⟩,⟨Z791,(R u121 Z2100 121),Z3943,Z791⟩,⟨Z1062,Z2382,Z4105,Z1062⟩⟩,⟨⟨(R u7 Z342 7),Z1378,(R u101 Z2745 101),(R u7 Z342 7)⟩,⟨(R Z595 u92 92),Z1753,Z3231,(R Z595 u92 92)⟩,⟨(R u65 Z849 65),Z2170,Z3979,(R u65 Z849 65)⟩,⟨(R u7 Z1135 7),Z2439,(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨Z452,(R Z1495 u94 94),(R u120 Z2837 120),Z452⟩,⟨(R Z702 u94 94),Z1865,(R u120 Z3310 120),(R Z702 u94 94)⟩,⟨(R u84 Z905 84),Z2256,Z4027,(R u84 Z905 84)⟩,⟨Z1182,(R u121 Z2516 121),Z1182,Z1182⟩⟩⟩,⟨⟨⟨Z87,(R u57 Z1242 57),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),Z87⟩,⟨Z493,Z1586,(R u121 Z2939 121),Z493⟩,⟨Z768,(R (R (R Z2034 u38 38) u39 39) u56 56),Z3694,Z768⟩,⟨(R u84 Z1009 84),Z2342,Z4070,(R u84 Z1009 84)⟩⟩,⟨⟨Z289,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u84 Z2677 84),Z289⟩,⟨Z547,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3118 57),Z547⟩,⟨Z797,Z2117,Z3951,Z797⟩,⟨(R Z1075 u69 69),(R (R Z2408 u39 39) u45 45),Z4113,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1386,(R u120 Z2780 120),(R u71 Z366 71)⟩,⟨Z626,(R Z1760 u97 97),Z3251,Z626⟩,⟨Z864,Z2201,Z4005,Z864⟩,⟨(R u7 Z1149 7),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z467,Z1499,Z2850,Z467⟩,⟨(R u7 Z713 7),Z1870,Z3357,(R u7 Z713 7)⟩,⟨Z910,Z2264,Z4035,Z910⟩,⟨(R u84 Z1209 84),(R u121 Z2529 121),(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u84 Z1219 84),(R (R (R Z2563 u49 49) u58 58) u178 178),(R u65 Z31 65)⟩,⟨Z476,Z1558,(R u120 Z2907 120),Z476⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),Z3388,(R u71 Z736 71)⟩,⟨(R u84 Z947 84),(R u101 Z2304 101),Z4043,(R u84 Z947 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1271 121),Z2643,(R u84 Z181 84)⟩,⟨Z523,Z1592,(R u121 Z2944 121),Z523⟩,⟨Z777,(R u120 Z2054 120),Z3824,Z777⟩,⟨(R (R u84 Z1021 84) u92 92),Z2362,(R u33 Z4079 33),(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1339 u94 94) u122 122),(R u120 (R u84 Z2686 84) 120),(R u71 Z320 71)⟩,⟨Z573,(R Z1656 u94 94),(R u121 Z3150 121),Z573⟩,⟨Z802,Z2145,Z3964,Z802⟩,⟨(R Z1123 u94 94),Z2415,Z4139,(R Z1123 u94 94)⟩⟩,⟨⟨Z386,(R Z1392 u92 92),(R u120 Z2795 120),Z386⟩,⟨(R Z647 u69 69),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3260,(R Z647 u69 69)⟩,⟨Z895,Z2220,Z4017,Z895⟩,⟨(R u71 Z1167 71),Z2478,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1224 120),(R Z2588 u122 122),(R u65 Z65 65)⟩,⟨Z480,Z1579,(R u120 Z2911 120),Z480⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),Z3505,(R u71 Z745 71)⟩,⟨Z958,(R u101 Z2316 101),(R u33 Z4051 33),Z958⟩⟩,⟨⟨(R u84 Z186 84),(R u121 Z1279 121),Z2647,(R u84 Z186 84)⟩,⟨Z531,Z1598,(R u121 Z3038 121),Z531⟩,⟨Z787,(R Z2059 u103 103),Z3939,Z787⟩,⟨Z1056,Z2373,(R u33 Z4091 33),Z1056⟩⟩,⟨⟨Z334,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2736 101),Z334⟩,⟨Z581,Z1750,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z581⟩,⟨Z808,(R Z2167 u122 122),Z3972,Z808⟩,⟨(R Z1128 u94 94),(R Z2432 u103 103),Z4152,(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z1470 u30 30) u157 157),(R (R (R Z2830 u39 39) u53 53) u56 56),(R u65 Z424 65)⟩,⟨Z685,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R u120 Z3298 120),Z685⟩,⟨(R u84 Z902 84),Z2251,Z4022,(R u84 Z902 84)⟩,⟨(R u71 Z1174 71),Z2485,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u120 Z1228 120),(R Z2593 u122 122),(R u65 Z69 65)⟩,⟨Z484,Z1583,(R u121 Z2936 121),Z484⟩,⟨(R u71 Z751 71),Z1957,Z3610,(R u71 Z751 71)⟩,⟨(R u84 Z1000 84),Z2325,Z4058,(R u84 Z1000 84)⟩⟩,⟨⟨Z286,Z1296,(R u60 Z2661 60),Z286⟩,⟨(R Z541 u67 67),Z1606,Z3105,(R Z541 u67 67)⟩,⟨Z794,(R u121 Z2102 121),Z3944,Z794⟩,⟨(R Z1070 u69 69),Z2388,Z4106,(R Z1070 u69 69)⟩⟩,⟨⟨(R u7 Z344 7),Z1381,Z2748,(R u7 Z344 7)⟩,⟨(R Z596 u92 92),Z1754,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z596 u92 92)⟩,⟨(R u65 Z851 65),(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z3999,(R u65 Z851 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z453,(R Z1496 u94 94),(R u120 Z2839 120),Z453⟩,⟨(R Z703 u94 94),Z1867,(R (R Z3313 u124 124) u126 126),(R Z703 u94 94)⟩,⟨(R u84 Z906 84),Z2258,Z4028,(R u84 Z906 84)⟩,⟨Z1184,(R u121 Z2519 121),Z1184,Z1184⟩⟩⟩,⟨⟨⟨Z141,(R u57 Z1248 57),(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),Z141⟩,⟨Z500,Z1588,(R u121 Z2940 121),Z500⟩,⟨Z770,(R (R (R Z2035 u38 38) u39 39) u56 56),Z3754,Z770⟩,⟨(R (R u84 Z1017 84) u92 92),(R u62 Z2345 62),Z4071,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨Z290,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u120 Z2679 120),Z290⟩,⟨Z548,Z1641,(R u121 Z3142 121),Z548⟩,⟨Z798,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z3954,Z798⟩,⟨Z1076,Z2409,Z4132,Z1076⟩⟩,⟨⟨(R u71 Z367 71),(R Z1388 u92 92),(R u120 Z2783 120),(R u71 Z367 71)⟩,⟨Z628,(R Z1761 u97 97),Z3253,Z628⟩,⟨Z882,Z2203,Z4008,Z882⟩,⟨(R u71 Z1158 71),Z2463,(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨Z469,Z1553,(R Z2858 u103 103),Z469⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),Z3359,(R u7 Z714 7)⟩,⟨Z917,Z2267,(R u33 Z4036 33),Z917⟩,⟨Z1210,(R u121 Z2532 121),Z1210,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u120 (R u84 Z1221 84) 120),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z477,Z1559,(R u120 Z2908 120),Z477⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),Z3390,(R u71 Z739 71)⟩,⟨(R u84 Z948 84),(R u101 Z2307 101),Z4044,(R u84 Z948 84)⟩⟩,⟨⟨Z182,(R u121 Z1274 121),Z2644,Z182⟩,⟨Z525,Z1594,(R (R u121 Z2945 121) u122 122),Z525⟩,⟨Z778,Z2055,Z3825,Z778⟩,⟨(R (R u84 Z1022 84) u92 92),Z2366,(R u33 Z4085 33),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u84 Z2689 84),(R u71 Z321 71)⟩,⟨Z574,(R Z1657 u92 92),(R u62 Z3166 62),Z574⟩,⟨Z803,Z2158,Z3965,Z803⟩,⟨(R Z1124 u94 94),Z2418,Z4141,(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z415 65),Z1393,Z2798,(R u65 Z415 65)⟩,⟨(R Z649 u69 69),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3261,(R Z649 u69 69)⟩,⟨Z897,Z2221,Z4018,Z897⟩,⟨(R u71 Z1169 71),Z2479,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u84 Z1225 84),(R Z2589 u122 122),(R u65 Z66 65)⟩,⟨Z481,Z1580,(R u57 Z2925 57),Z481⟩,⟨(R u71 Z746 71),(R u101 Z1938 101),Z3506,(R u71 Z746 71)⟩,⟨(R Z969 u67 67),(R u101 Z2317 101),Z4053,(R Z969 u67 67)⟩⟩,⟨⟨(R u84 Z187 84),(R u121 Z1280 121),(R u60 Z2649 60),(R u84 Z187 84)⟩,⟨Z535,Z1600,(R u121 Z3039 121),Z535⟩,⟨Z788,(R u121 Z2093 121),Z3941,Z788⟩,⟨Z1058,(R Z2376 u126 126),(R u33 Z4093 33),Z1058⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2740 101),(R u7 Z340 7)⟩,⟨Z583,Z1751,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z583⟩,⟨(R u65 Z840 65),(R Z2168 u122 122),Z3973,(R u65 Z840 65)⟩,⟨Z1129,(R Z2434 u103 103),Z4157,Z1129⟩⟩,⟨⟨Z436,Z1490,(R u120 Z2833 120),Z436⟩,⟨(R Z699 u94 94),Z1845,(R u120 Z3299 120),(R Z699 u94 94)⟩,⟨(R u84 Z903 84),Z2253,Z4025,(R u84 Z903 84)⟩,⟨(R u71 Z1175 71),Z2486,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1235,Z2594,(R u65 Z70 65)⟩,⟨Z485,Z1584,(R u121 Z2937 121),Z485⟩,⟨Z758,Z2011,Z3613,Z758⟩,⟨(R u84 Z1002 84),Z2329,Z4059,(R u84 Z1002 84)⟩⟩,⟨⟨Z287,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u120 Z2674 120),Z287⟩,⟨(R Z544 u67 67),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u62 (R u57 Z3106 57) 62),(R Z544 u67 67)⟩,⟨Z795,(R u121 Z2106 121),(R u33 Z3946 33),Z795⟩,⟨(R Z1072 u69 69),Z2389,Z4108,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z362 71),Z1384,Z2753,(R u71 Z362 71)⟩,⟨(R Z597 u92 92),Z1755,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z597 u92 92)⟩,⟨(R u65 Z856 65),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z4000,(R u65 Z856 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z456,(R Z1497 u94 94),(R u120 Z2841 120),Z456⟩,⟨(R Z704 u94 94),Z1868,Z3328,(R Z704 u94 94)⟩,⟨Z907,Z2260,Z4033,Z907⟩,⟨Z1196,(R u121 Z2523 121),Z1196,Z1196⟩⟩⟩,⟨⟨⟨Z159,(R u121 Z1265 121),Z2636,Z159⟩,⟨Z503,Z1589,(R u121 Z2941 121),Z503⟩,⟨Z771,(R u120 Z2049 120),Z3756,Z771⟩,⟨(R (R u84 Z1018 84) u92 92),(R u62 Z2348 62),Z4072,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z293,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u120 (R u84 Z2680 84) 120),Z293⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1653 u92 92) u94 94),(R u121 Z3143 121),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z799,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3959,Z799⟩,⟨Z1080,Z2411,Z4133,Z1080⟩⟩,⟨⟨(R u71 Z368 71),(R Z1389 u92 92),Z2786,(R u71 Z368 71)⟩,⟨Z631,(R Z1763 u97 97),Z3257,Z631⟩,⟨(R u84 Z891 84),Z2217,Z4009,(R u84 Z891 84)⟩,⟨(R u71 Z1161 71),Z2464,(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨Z470,Z1554,(R u120 Z2900 120),Z470⟩,⟨(R u7 Z722 7),(R u101 Z1892 101),Z3382,(R u7 Z722 7)⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R Z2270 u124 124),Z4038,(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨(R u84 Z1213 84),(R Z2537 u97 97),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
