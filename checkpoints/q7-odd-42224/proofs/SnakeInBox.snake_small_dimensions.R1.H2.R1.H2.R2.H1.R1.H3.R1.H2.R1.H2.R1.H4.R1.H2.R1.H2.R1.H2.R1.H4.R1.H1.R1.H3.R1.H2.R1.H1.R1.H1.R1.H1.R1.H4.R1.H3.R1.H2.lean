import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1191667 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 94905178124557991190806554) (lf 140754602934462) (lf 1884360)) (node (lf 99516339658901) (lf 13691846853) (lf 3440961) (lf 99516339658901)) (node (lf 53330676293663) (lf 122060220711062) (lf 12483354682) (lf 53330676293663)) (node (lf 792728653582860428) (lf 1925227) (lf 100067101294636) (lf 792728653582860428))) (node (node (lf 1368199) (lf 4362444829) (lf 3285391) (lf 139652339056726)) (node (lf 819742003801809030) (lf 1679437) (lf 3490135) (lf 819742003801809030)) (node (lf 8265006124671624741008) (lf 122060556427418) (lf 16912539772) (lf 8265006124671624741008)) (node (lf 16040583343) (lf 1135037413930401964) (lf 105565196386356) (lf 16040583343))) (node (node (lf 647199) (lf 34638576148511) (lf 3293455) (lf 647199)) (node (lf 1269787) (lf 1695943) (lf 3211631) (lf 1269787)) (node (lf 95119098552483) (lf 139103322218653) (lf 94568469331996) (lf 95119098552483)) (node (lf 3691421747) (lf 1007667) (lf 117659958689846) (lf 3691421747))) (node (node (lf 5436088337) (lf 140200551833775) (lf 3522861) (lf 5436088337)) (node (lf 990878240020267148) (lf 51132995510293) (lf 3416479) (lf 990878240020267148)) (node (lf 96768365985928) (lf 9371954918371161129118) (lf 11544100908) (lf 96768365985928)) (node (lf 12148048020) (lf 2072701) (lf 12885450816) (lf 12148048020)))) (node (node (node (lf 2483101701) (lf 104466155389082) (lf 141304359002305) (lf 1884367)) (node (lf 116558702772373) (lf 127008023060679) (lf 3227975) (lf 116558702772373)) (node (lf 35736342700049) (lf 123709622509769) (lf 1638535) (lf 35736342700049)) (node (lf 1062946280693858444) (lf 16040943787) (lf 13423181868) (lf 1062946280693858444))) (node (node (lf 92919001391241) (lf 8389042221) (lf 3416479) (lf 139653010145376)) (node (lf 1261021641035644936) (lf 6241755205) (lf 3211615) (lf 1261021641035644936)) (node (lf 2886000675) (lf 68725987057749) (lf 94568200896536) (lf 2886000675)) (node (lf 1369121227842879504) (lf 140203907735787) (lf 13893009460) (lf 1369121227842879504))) (node (node (lf 1433745) (lf 69823216672815) (lf 3277077) (lf 1433745)) (node (lf 119857371906203) (lf 53331750395921) (lf 3359091) (lf 119857371906203)) (node (lf 98967590576290) (lf 8265136760400524181660) (lf 105563585773596) (lf 98967590576290)) (node (lf 3959873587) (lf 974935) (lf 138550679928886) (lf 3959873587))) (node (node (lf 1543675923) (lf 1581121) (lf 3506485) (lf 1543675923)) (node (lf 6375612447) (lf 1531274456545656852) (lf 3441023) (lf 6375612447)) (node (lf 102815948431523) (lf 1585320401457348640) (lf 12886278208) (lf 102815948431523)) (node (lf 11437512784544503578646) (lf 17181941980) (lf 116561118134336) (lf 11437512784544503578646)))) (node (node (node (lf 4630814725) (lf 4362559517) (lf 141304224555201) (lf 16913129596)) (node (lf 30238650343447) (lf 972888033719779464) (lf 3342667) (lf 30238650343447)) (node (lf 87045020344130017658339344) (lf 123709622395033) (lf 14228185172) (lf 87045020344130017658339344)) (node (lf 4228243495) (lf 8389501005) (lf 117659287601196) (lf 4228243495))) (node (node (lf 9887797112474236461060) (lf 1564735) (lf 3178761) (lf 16913399932)) (node (lf 119307280507029) (lf 13758931085) (lf 3342687) (lf 119307280507029)) (node (lf 11476983971) (lf 139103322218715) (lf 105563317338136) (lf 11476983971)) (node (lf 132503030849705) (lf 141303419347121) (lf 15436513332) (lf 132503030849705))) (node (node (lf 927837191354318982) (lf 106115691405471) (lf 3375385) (lf 927837191354318982)) (node (lf 121506840682651) (lf 123709085556881) (lf 3408249) (lf 121506840682651)) (node (lf 100616656707747) (lf 53332690001951) (lf 13892812828) (lf 100616656707747)) (node (lf 92484965266054652776169490) (lf 7986667575) (lf 13893058618) (lf 92484965266054652776169490))) (node (node (lf 46730922074131) (lf 106115624206496) (lf 3506487) (lf 46730922074131)) (node (lf 10671579287) (lf 12618104422856248672326) (lf 1376263) (lf 10671579287)) (node (lf 129205167022243) (lf 9445746397716005126304) (lf 14228455508) (lf 129205167022243)) (node (lf 12752183462) (lf 69827243532351) (lf 16107700288) (lf 12752183462)))) (node (node (node (lf 319495) (lf 8389091381) (lf 3195139) (lf 139652204838996)) (node (lf 84023517546408279781031942) (lf 745551) (lf 3391829) (lf 84023517546408279781031942)) (node (lf 106113677893785) (lf 6376104027) (lf 15033491552) (lf 106113677893785)) (node (lf 11745452199) (lf 139104396091597) (lf 138550008840236) (lf 11745452199))) (node (node (lf 112161729937549) (lf 35738356211743) (lf 3162383) (lf 112161729937549)) (node (lf 972865490711134356) (lf 663631) (lf 3514795) (lf 972865490711134356)) (node (lf 3557072931) (lf 123709890928845) (lf 15436283928) (lf 3557072931)) (node (lf 132503030833297) (lf 1007735) (lf 102266795671606) (lf 132503030833297))) (node (node (lf 2214731785) (lf 105015911309471) (lf 3244315) (lf 2214731785)) (node (lf 121506572181645) (lf 5704933395) (lf 3539321) (lf 121506572181645)) (node (lf 792726454291169416) (lf 105785658223678075989245982) (lf 15436316700) (lf 792726454291169416)) (node (lf 12148048020) (lf 8523833451) (lf 15436562490) (lf 12148048020))) (node (node (lf 46732801155093) (lf 565315) (lf 3309885) (lf 46732801155093)) (node (lf 14966579351) (lf 122060287959238) (lf 12080021511) (lf 14966579351)) (node (lf 7315267629) (lf 1925283) (lf 1966248) (lf 7315267629)) (node (lf 1531963) (lf 14093884496544365527102) (lf 14362001475) (lf 1531963))))) (node (node (node (node (lf 1335431) (lf 105015911211163) (lf 140203706269886) (lf 14228774996)) (node (lf 117108525703317) (lf 14228750533) (lf 3522881) (lf 117108525703317)) (node (lf 35736342732825) (lf 123709622509781) (lf 12885426183) (lf 35736342732825)) (node (lf 1062946280693907620) (lf 13355992209000642732074) (lf 102266124582956) (lf 1062946280693907620))) (node (node (lf 1630343) (lf 8389140525) (lf 3293443) (lf 15436873824)) (node (lf 963857191877664902) (lf 5436448837) (lf 3178845) (lf 963857191877664902)) (node (lf 1335331) (lf 1810525) (lf 17046757502) (lf 1335331)) (node (lf 1450033) (lf 1957999) (lf 12080144436) (lf 1450033))) (node (node (lf 647215) (lf 69823216705591) (lf 3326223) (lf 647215)) (node (lf 10404368998033204142098) (lf 1827023) (lf 3285391) (lf 10404368998033204142098)) (node (lf 99517145063587) (lf 139103053717709) (lf 98966515908636) (lf 99517145063587)) (node (lf 3959857203) (lf 679987) (lf 123157516910646) (lf 3959857203))) (node (node (lf 5436219409) (lf 140200551833759) (lf 3178801) (lf 5436219409)) (node (lf 990879889489035404) (lf 1531274456545771588) (lf 3441021) (lf 990879889489035404)) (node (lf 1400875) (lf 1843297) (lf 12080971828) (lf 1400875)) (node (lf 1499191) (lf 1711436586065690716) (lf 13423345728) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 12550750362) (lf 141304358904033) (lf 1966159)) (node (lf 116560313385109) (lf 1035941177416278150) (lf 3195211) (lf 116560313385109)) (node (lf 53328528744465) (lf 119311441666201) (lf 1105999) (lf 53328528744465)) (node (lf 1433647) (lf 1941613) (lf 11543371820) (lf 1433647))) (node (node (lf 110512261177481) (lf 8389042205) (lf 3449251) (lf 1966310)) (node (lf 1261025489527685128) (lf 14027432133) (lf 3244383) (lf 1261025489527685128)) (node (lf 11208532131) (lf 53332555767837) (lf 98966247473176) (lf 11208532131)) (node (lf 97318524526761) (lf 140203907735783) (lf 116560312827956) (lf 97318524526761))) (node (node (lf 1302663) (lf 69823216672799) (lf 3211543) (lf 1302663)) (node (lf 1286173) (lf 1513254010252525584) (lf 3391859) (lf 1286173)) (node (lf 1368103) (lf 1826911) (lf 10469531676) (lf 1368103)) (node (lf 3691405347) (lf 974903) (lf 139650191573046) (lf 3691405347))) (node (node (lf 3422740499) (lf 4362592305) (lf 3522869) (lf 3422740499)) (node (lf 4228112407) (lf 120960776315028) (lf 10200743943) (lf 4228112407)) (node (lf 129204227498147) (lf 1585320401457250336) (lf 1638568) (lf 129204227498147)) (node (lf 11437512780695877238806) (lf 140754468831452) (lf 117660629778496) (lf 11437512780695877238806)))) (node (node (node (lf 1105927) (lf 8389140539) (lf 1157564759124213952) (lf 123159530176596)) (node (lf 47832447000599) (lf 972891882211819656) (lf 3178833) (lf 47832447000599)) (node (lf 106113677910173) (lf 1008925627905638600) (lf 14362001415) (lf 106113677910173)) (node (lf 7449468967) (lf 139104396091627) (lf 123156845821996) (lf 7449468967))) (node (node (lf 95118293082253) (lf 35738356244535) (lf 3211529) (lf 139654889193596)) (node (lf 119307280507017) (lf 15906611405) (lf 3375457) (lf 119307280507017)) (node (lf 1400995) (lf 123709890977949) (lf 10201096216) (lf 1400995)) (node (lf 106114751766697) (lf 1153054011731837104) (lf 16107601972) (lf 106114751766697))) (node (node (lf 1187857) (lf 140200686117051) (lf 3490073) (lf 1187857)) (node (lf 86322065875085) (lf 132506252353737) (lf 3424633) (lf 86322065875085)) (node (lf 100617059377319) (lf 69825498701855) (lf 116558702215196) (lf 100617059377319)) (node (lf 1482805) (lf 3080310) (lf 116560715481146) (lf 1482805))) (node (node (lf 46732801122323) (lf 140750441922736) (lf 3359035) (lf 46732801122323)) (node (lf 12819095707) (lf 12618104422856248672278) (lf 1376391) (lf 12819095707)) (node (lf 1053937981860438178) (lf 9445746396616225063072) (lf 14362673238) (lf 1053937981860438178)) (node (lf 12752183446) (lf 14093884496544902529118) (lf 138551351017536) (lf 12752183446)))) (node (node (node (lf 581639) (lf 4362510381) (lf 3227907) (lf 123159664394326)) (node (lf 100615985504407) (lf 876623) (lf 3490133) (lf 100615985504407)) (node (lf 123705863938201) (lf 14967087323) (lf 1884295) (lf 123705863938201)) (node (lf 12819226795) (lf 139104396091565) (lf 139649520484396) (lf 12819226795))) (node (node (lf 253969) (lf 69823350956087) (lf 3211535) (lf 253969)) (node (lf 972861642219094152) (lf 647239) (lf 3391845) (lf 972861642219094152)) (node (lf 3557138469) (lf 139103322218709) (lf 16107372568) (lf 3557138469)) (node (lf 106114751733905) (lf 974931) (lf 105565330604086) (lf 106114751733905))) (node (node (lf 3288473609) (lf 140200551866551) (lf 3522845) (lf 3288473609)) (node (lf 720662262378037388) (lf 5839151123) (lf 3187075) (lf 720662262378037388)) (node (lf 96768366002340) (lf 140202833862871) (lf 16107405340) (lf 96768366002340)) (node (lf 1482916) (lf 8523833435) (lf 16107651130) (lf 1482916))) (node (node (lf 46732801187861) (lf 581699) (lf 3326269) (lf 46732801187861)) (node (lf 14966841503) (lf 122060287959190) (lf 12080701492) (lf 14966841503)) (node (lf 90673421184014633310388236) (lf 565285) (lf 16912810108) (lf 90673421184014633310388236)) (node (lf 4228341811) (lf 14093884494345342271550) (lf 15033172035) (lf 4228341811))))) (node (node (node (node (lf 1327238) (lf 12752216234) (lf 141304359002353) (lf 14362001487)) (node (lf 117110136316053) (lf 1630279) (lf 3547567) (lf 117110136316053)) (node (lf 53328528777241) (lf 119311441764553) (lf 12886007872) (lf 53328528777241)) (node (lf 1062946280693907596) (lf 16040960235) (lf 105564659515436) (lf 1062946280693907596))) (node (node (lf 1122313) (lf 8389140509) (lf 3326211) (lf 16107962464)) (node (lf 1253401) (lf 6241787981) (lf 3244381) (lf 1253401)) (node (lf 2617548835) (lf 53332555817045) (lf 85772107743256) (lf 2617548835)) (node (lf 35737416622125) (lf 69826438324271) (lf 13423247412) (lf 35737416622125))) (node (node (lf 9961593105864873607174) (lf 69823216705583) (lf 3358995) (lf 9961593105864873607174)) (node (lf 102815008792731) (lf 1958095) (lf 3309935) (lf 102815008792731)) (node (lf 99517413499043) (lf 139103053717661) (lf 100066027552796) (lf 99517413499043)) (node (lf 3557187619) (lf 1666398940255895602) (lf 15436529718) (lf 3557187619))) (node (node (lf 11879456905) (lf 7084410014100092207262) (lf 3309875) (lf 11879456905)) (node (lf 2214846487) (lf 1531274456545771540) (lf 3359103) (lf 2214846487)) (node (lf 58826892337187) (lf 53332690051105) (lf 12215189558) (lf 58826892337187)) (node (lf 11437260579116744491030) (lf 140754468831452) (lf 12885549120) (lf 11437260579116744491030)))) (node (node (node (lf 4630618117) (lf 4362559541) (lf 141304224686305) (lf 1966287)) (node (lf 1237015) (lf 1035945575865442438) (lf 3244363) (lf 1237015)) (node (lf 53330676293657) (lf 123709622493337) (lf 1695879) (lf 53330676293657)) (node (lf 3288719399) (lf 8389501035) (lf 13892943916) (lf 3288719399))) (node (node (lf 110512261243017) (lf 11658900736126495326236) (lf 3514795) (lf 16913318012)) (node (lf 1261025489527668744) (lf 14832738501) (lf 3277151) (lf 1261025489527668744)) (node (lf 11476967587) (lf 105181121531399715726917660) (lf 100065759117336) (lf 11476967587)) (node (lf 132503030849709) (lf 8855513644349823500462) (lf 117659824472116) (lf 132503030849709))) (node (node (lf 1433735) (lf 96114251527134608856825886) (lf 3227927) (lf 1433735)) (node (lf 85837127537679366701088780) (lf 132505178579145) (lf 3252619) (lf 85837127537679366701088780)) (node (lf 30239724199971) (lf 69825498701915) (lf 13423050780) (lf 30239724199971)) (node (lf 3691405331) (lf 8523800663) (lf 105565599039546) (lf 3691405331))) (node (node (lf 82814444134824463330082835) (lf 4362592289) (lf 3359031) (lf 82814444134824463330082835)) (node (lf 6375596055) (lf 118761551593620) (lf 10201653272) (lf 6375596055)) (node (lf 129205167038635) (lf 1585320401323032608) (lf 1376335) (lf 129205167038635)) (node (lf 11437512784544503480342) (lf 16980476124) (lf 123158187999296) (lf 11437512784544503480342)))) (node (node (node (lf 73735) (lf 3959857197) (lf 1157564758318907584) (lf 15436775508)) (node (lf 47832447049751) (lf 647245) (lf 3211601) (lf 47832447049751)) (node (lf 123705863954589) (lf 1008925627771322520) (lf 14362402902) (lf 123705863954589)) (node (lf 7449600047) (lf 132507057873069) (lf 15436447788) (lf 7449600047))) (node (node (lf 112710479126669) (lf 69823350956091) (lf 3326217) (lf 112710479126669)) (node (lf 720660063086346376) (lf 14832738445) (lf 3440993) (lf 720660063086346376)) (node (lf 1351717) (lf 139103053766869) (lf 116558433779736) (lf 1351717)) (node (lf 97318390276241) (lf 1085498367919390896) (lf 138550545711156) (lf 97318390276241))) (node (node (lf 1140957193) (lf 140200686117047) (lf 3522841) (lf 1140957193)) (node (lf 121506572230805) (lf 5839167571) (lf 3449251) (lf 121506572230805)) (node (lf 127005875314855) (lf 105784551419033653416149022) (lf 117658213859356) (lf 127005875314855)) (node (lf 3557187621) (lf 8523849851) (lf 117660227125306) (lf 3557187621))) (node (node (lf 46731190542357) (lf 140750441922720) (lf 3195197) (lf 46731190542357)) (node (lf 14966579355) (lf 12618104419007622332438) (lf 11543085063) (lf 14966579355)) (node (lf 1417261) (lf 1925351) (lf 15033761888) (lf 1417261)) (node (lf 12282282134) (lf 14093884496544902529086) (lf 139650862661696) (lf 12282282134)))) (node (node (node (lf 1122439) (lf 4362510365) (lf 3252619) (lf 15436791894)) (node (lf 118209782161559) (lf 12175328519692063703106) (lf 3359063) (lf 118209782161559)) (node (lf 106113677893777) (lf 14832853147) (lf 1966215) (lf 106113677893777)) (node (lf 16040452267) (lf 132507057627309) (lf 100067638165556) (lf 16040452267))) (node (node (lf 647185) (lf 69823350956079) (lf 3244303) (lf 647185)) (node (lf 972865490711134344) (lf 778319) (lf 3424613) (lf 972865490711134344)) (node (lf 3557072901) (lf 139103322218701) (lf 138548666662936) (lf 3557072901)) (node (lf 132504104607913) (lf 974899) (lf 13893025846) (lf 132504104607913))) (node (node (lf 5435957257) (lf 140200551866543) (lf 3178785) (lf 5435957257)) (node (lf 990879889489084564) (lf 1744981) (lf 3219847) (lf 990879889489084564)) (node (lf 92919873962120) (lf 140202699612375) (lf 138548935098396) (lf 92919873962120)) (node (lf 1482900) (lf 8523833403) (lf 138550948364346) (lf 1482900))) (node (node (lf 46732801122309) (lf 680003) (lf 3277119) (lf 46732801122309)) (node (lf 1318945) (lf 118761685827734) (lf 12214255623) (lf 1318945)) (node (lf 130303739125901) (lf 195720318058532) (lf 17047027838) (lf 130303739125901)) (node (lf 4228341787) (lf 140754603065566) (lf 16912449603) (lf 4228341787))))) (node (node (node (node (lf 872488965) (lf 12752216218) (lf 141304359002337) (lf 15033172047)) (node (lf 117110136348821) (lf 1468216364241534982) (lf 3211591) (lf 117110136348821)) (node (lf 53330676293661) (lf 119311441764505) (lf 1105987) (lf 53330676293661)) (node (lf 1062944631225090188) (lf 15906726059) (lf 11543273516) (lf 1062944631225090188))) (node (node (lf 1188959098322862084) (lf 3557138461) (lf 3350935) (lf 138553498501216)) (node (lf 1261025489527685140) (lf 7315529805) (lf 3277149) (lf 1261025489527685140)) (node (lf 3422855203) (lf 53332555767885) (lf 11275534360) (lf 3422855203)) (node (lf 35737416605713) (lf 1648378493627121710) (lf 12080242740) (lf 35737416605713))) (node (node (lf 1187975) (lf 69823216705567) (lf 3195157) (lf 1187975)) (node (lf 120409073885339) (lf 1712209) (lf 3342703) (lf 120409073885339)) (node (lf 99517413531813) (lf 139103053652125) (lf 102265050841116) (lf 99517413531813)) (node (lf 3557187603) (lf 1040503) (lf 16107618358) (lf 3557187603))) (node (node (lf 11879587985) (lf 9371810785588483047582) (lf 3391797) (lf 11879587985)) (node (lf 4228128799) (lf 1531270608053633044) (lf 3383707) (lf 4228128799)) (node (lf 102816082665643) (lf 1585320401457348688) (lf 12483625018) (lf 102816082665643)) (node (lf 11437512784544503578662) (lf 17181941996) (lf 13893107776) (lf 11437512784544503578662)))) (node (node (node (lf 4630683653) (lf 4362559533) (lf 141304224686273) (lf 16912449615)) (node (lf 30238247673875) (lf 936859236700815496) (lf 3260747) (lf 30238247673875)) (node (lf 53330676293649) (lf 119311307448473) (lf 14227767303) (lf 53330676293649)) (node (lf 7449485359) (lf 7315742765) (lf 116559775957036) (lf 7449485359))) (node (node (lf 1155085) (lf 11658900732827557789724) (lf 3547567) (lf 17047535742)) (node (lf 84122774184073) (lf 15906480325) (lf 3318163) (lf 84122774184073)) (node (lf 1351843) (lf 123709890978005) (lf 102264782405656) (lf 1351843)) (node (lf 106114751783081) (lf 141303419363565) (lf 123157382692916) (lf 106114751783081))) (node (node (lf 1433759) (lf 106115691405487) (lf 3277079) (lf 1433759)) (node (lf 88521223397525) (lf 132506252353741) (lf 3375481) (lf 88521223397525)) (node (lf 96218610196643) (lf 69825498701911) (lf 10469629980) (lf 96218610196643)) (node (lf 3959840787) (lf 8523800631) (lf 13423296570) (lf 3959840787))) (node (node (lf 1220629) (lf 1441187619047604256) (lf 3424567) (lf 1220629)) (node (lf 12819112095) (lf 1761367) (lf 10470088732) (lf 12819112095)) (node (lf 102816082649251) (lf 8302034753247350751392) (lf 1695912) (lf 102816082649251)) (node (lf 104465886920854) (lf 2089087) (lf 15436611648) (lf 104465886920854)))) (node (node (node (lf 188423) (lf 3959857181) (lf 1157563658807279808) (lf 138552693194836)) (node (lf 84023517438318590189256710) (lf 876621) (lf 3342673) (lf 84023517438318590189256710)) (node (lf 88521223381137) (lf 1794139) (lf 15033171975) (lf 88521223381137)) (node (lf 12819243183) (lf 139104127639725) (lf 16107536428) (lf 12819243183))) (node (node (lf 112711552966797) (lf 35738356211759) (lf 3178765) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 3490145) (lf 7969714099905612644488)) (node (lf 3020202019) (lf 139103053766813) (lf 123155503644696) (lf 3020202019)) (node (lf 132503030833321) (lf 1153054011597390000) (lf 139650057355316) (lf 132503030833321))) (node (node (lf 5435957261) (lf 105015911309487) (lf 3195163) (lf 5435957261)) (node (lf 88521223348365) (lf 6107603027) (lf 3506553) (lf 88521223348365)) (node (lf 8486285992611741450374) (lf 105785658228184424664121374) (lf 123155772080156) (lf 8486285992611741450374)) (node (lf 1387137825643986964) (lf 8389615707) (lf 123157785346106) (lf 1387137825643986964))) (node (node (lf 46730922074117) (lf 140750441808032) (lf 3244349) (lf 46730922074117)) (node (lf 12819095703) (lf 12618104422856248573974) (lf 11543830572) (lf 12819095703)) (node (lf 3288703013) (lf 1892515) (lf 1884328) (lf 3288703013)) (node (lf 104465886920854) (lf 14093884496544902398014) (lf 14227767363) (lf 104465886920854)))) (node (node (node (lf 1237127) (lf 8389140533) (lf 3260675) (lf 138552827412566)) (node (lf 118209782210711) (lf 128657491869900) (lf 3424599) (lf 118209782210711)) (node (lf 123705863938193) (lf 14967070875) (lf 16912449543) (lf 123705863938193)) (node (lf 12819226791) (lf 139104127393965) (lf 102266661453876) (lf 12819226791))) (node (node (lf 385055) (lf 69823350956063) (lf 3260687) (lf 385055)) (node (lf 972865490711117960) (lf 909391) (lf 3359083) (lf 972865490711117960)) (node (lf 10773132750418740527108) (lf 123709890863261) (lf 11275567132) (lf 10773132750418740527108)) (node (lf 132503030800529) (lf 1007699) (lf 116560447045686) (lf 132503030800529))) (node (node (lf 3288604689) (lf 140200551866527) (lf 3309861) (lf 3288604689)) (node (lf 990879889489084556) (lf 51132995624981) (lf 3391869) (lf 990879889489084556)) (node (lf 96768366002312) (lf 8265145767599913156766) (lf 139648446742556) (lf 96768366002312)) (node (lf 12148048020) (lf 8255266875) (lf 139650460008506) (lf 12148048020))) (node (node (lf 83417800140907063963435012) (lf 5704818693) (lf 3350935) (lf 83417800140907063963435012)) (node (lf 35736342749209) (lf 999917878962077846) (lf 12214919222) (lf 35736342749209)) (node (lf 130303739076749) (lf 130857387475110) (lf 98967589650476) (lf 130303739076749)) (node (lf 8254906427) (lf 140754603065534) (lf 14362935382) (lf 8254906427))))))
set_option maxRecDepth 524288 in
private def p1191667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14401481b502b106ce0d982708d8707140e3841c8cfb07040f445118382079a286c1690985141e0b3816908ea0142277c185072a0a7a273c16909a913861e8867c89bb146400244db8a420012266c4ed0009132e27f80048987144400244bf8a2a001225cc4ef000912be2918004894313cc00244998a120012244c50d053d1216285800488ff004c002447b80460012160c50700090a36160828c85170b0414544758a1a0012143c2bb04f60a1a232c47f08f510d623f8434808b12bc0224001895e000220fc4c3083d1136266844c88c31334244444789ba1b0a20cc4dd0831111626e847488831374223443189b610c221ec48508c10f1627083c4887312e4250438389ce0e0a036c4e700d90f1626583c4870712fc1c141d188ca0742036c44500d901162208044886310e40224423887a0112000c4230001107e20f8000875b005c24c435187a20d4214ec2bf05390e9e00a843085970ae4165435f857e0e9a1acc2bd06b10d5615e835486af0af41ab4027802a009a143c01b050d026600b8098812f005c04b40a3803e028a050c01f0141055e0108156858b0b141d642c385860d7a383c19d0e0d035606a86e081eb0b0c07a464d803e193233ec2d501260bca264c44f087f10fc02243fb80020fec2254419883200020b5c16b03050f8e19483e288e7139c239406780ce19f2214c3d5078e0f8e21483e2835b06e40d680508983139c264448b8a0a191220dc0c30002106c22c429d853a0e9c24584dd09811c9e27284ce8dfb0d2c17c409f813e07ca336c31b080114062e8850088fb19b40c141ef803e00840f74467826a117603c846709c213441e983bd07761bf40eb4111808a044421c84db08b90bfe14482fe849b093423e8044887f130c21f472587460dfa15ac0db056a00e218ec31d040d1c8e1e483cb0b811c862eb85df069e175237fc2d50dfe0f4a38fc16d04091c7616a82e48e37146c0024719878e18ba0b8c17104151c5e010802306fd098e130826300a11c5624e84ce8e270efc171471185aa0bd2387c1f3003e0012386c1f102a6014404d81f28e1705540fa45018a020142384c08d05f70d2c17d4707871205ca382c14102d20602271c4e307c51c0e1ea83f68e03024c05446ff8cce0b8a37ec42d05c91246248829c8df708cc22a445388a612e426b83d289bf08342ef44d383ea07cc0cf84d2885310a426f46f987120ed237bc07901591bd619482e48de70efc17244998122023c320446788ce12640eb83c305c91bc61a583008cbf054432f445581260f440f4442f885e115221dc43b00891236246829c8ddf027417e46ed86ca029a375c10d014d1ba611881f08dcf00dc07146e580f20b9a247c15103e1108614e8421091d062601b81888dc7005c00c81ea893b139c24e46e1863a032223ec43f098611f236fc3c707a506c60d880508dbb156436dc4ef0db30ddc00246d787320a7a36ac09d05f51b4e14482f887f7137420c436180b6016413740f581ea0c7c1b043f985aa0bca1dcc3fb07720fe2368c3bd07820fda367c40d0cf11b360b482048d971b0402886c9818a096410346c182ce1b02363c38b07d91b1614483008d87122c14e46c184ae081232ac5050ca91afe10785dc8d7b189c11185928d77101c35cc35b08011ade062820a8d6b0d0420383e88d6705a4105469d81061a72128c25903e5093e12782508d330d3c1fb46458c8a0812077c207041603bc34c41ab83560142358c08103b91abe0a9825703dd1ab6111857a8d570d041f446a98a2219521b9c34102360b4c18883728d4f0f2c1e946a5843608342c146a3843e14f2350c25b03e51a7e10d821f0b311a761a282ea86f30de414f469b8462081a34cc19b00a11a5e0a281e08d2b05140ed43e586460f92349c1b707360eda348c3c907a51a3e0a381b702c11a361d583fe8d170e6c1f246898c76077a343c28905f910a621484d107a51a1627686548d07141433646818382075a33fc1510009094612880508cfb065c269c0ef00a112ee0a881f488b710bc22d442b89c212ea0a4c16102be04ac0a442ab8286076a149c42b09a60f4a148c29305220aac141467b85aa0b9a33cc39b07cd115e26e84568cef14740024675828e077a339c673036606dc2f846738b0a06f42cb467189f60012337c4f7000919b60a080048cd70cac174466983660562333c63f09a11996288860300a113562828004897b135425e46638a020012259c4e509650ab607a80c885030ab4140446d800a04bc0ed4451814e11b427384508cc3011414e843b09ba122a32fc1f103ea03dc051465d868a0fa225bc4b9096d196e04281dc8cb30c3417546578656041c1b444e589ce139232ac63b03b5194e102865182660012327c4d509a5193607880a08c97031c1904649869e0da224fc34507d911be26a846e88d713a426a849e88d310bc235442d885a11a2264c4c9078910c602280270872136c2184647810e0782322c1690009110e0198188884f0114213844289370b9403781dc885b10b424d464389ce11b2320c001008a106426e843a883b000420dc41d0835120e21784828c7f138424c446380de0782212c001084e10920d4c045035210e426d84628c7b051c0ed4115823e0454028463b8286001231cc15502bd18de19b8347053d0d4604a8351047218d617983c303d1) (q (ReplayFast.packedGroup 6 0x65c2504379832e12ba089c379022503de1bc80f683cb0de40f2403786f200da0cbc379032d06c61bc81b084e30de4138429f86f20a7a033c37900cd098e1bc82628e1b0de438641ad86f206b2269c37909a503be1bc80ee8d970de4365405186f2014208ac37902291f5e1bc819709a91f063e0862c8fab0de40cb84da89df13bc2e447d386ee12ba3e8c69f0be608a42c247cf843e1e123bfc77f0aba087c2a447cd86f2157c0cb84ae8f970d1422f816d0a811f2603c86ea8f8f087c30f47c5841a159a3e1c37709951ede10e853e8f6b087c316478d843e15ea394c21d0aa91c1610e85588d6f17242df83450a890a961b482a506d51ace226809888bf0d1419a83430aa110e61a78438836704640d9413f8002117c09f464b871605ea304c34f07f111d61a083ea877b07243db43798c120ddc23a42b5838208ec394424f866e192a0f6c133040906ee10d85b0822706ec127811281ef03dc12b805083cb065c0018051018a0ad2075c0eb014d06ae04081d8830f07b41de81e4806f1ed40b48037030e0de40d5418782d200dc0c341ab8af61adc0d544ef843e16ea0cbc1970d9906ae0018705036a06aa0cbc19709de15e20cbc03700061c140da81970f1a1aca3e0c21f0bdd13be0b48205041603cc01b80030f6a06b42774187825e061a3dfc3d50d311ee63dc826e8f7b087c2f647bb838211523dcc10d0d4614aa01bc7b5006d1e36079805086f30e7c3c64037806e0de2277c185073a13ba159c2b307cd1ede12187288f6b031c35947b380f20b923d8c0710e7106561fb819507e51e0e06382068eb70e1c102419f87ce047419b8393033d1cee3d386d8879f0f3c3c146ff84fa1d6a138c00304e11a4e1e486fe894701c439d43cd857a128a1ddc3bb0d250bc61e682f08c6b0f4431a42c188fe0b0239ec2bd0e791d6e00b875a89a71e9c269465f8006197a0c4c39d03111cee0e6873a8daf183436b4087810e130a3d7c081099918361cb860c8b1b163414f428d80460a32145c02305151eb60b6820a8f170e5c1f342fd81261e2a13ac2ab095d09ce00f802305f9095e0a9825703e106be1a383ea822709cc13a81af02251eae3d3800485e30d3c34c83bf05e103de0fa80f703e119fe33f81f48f530aac26d42ed86660c82140c28105d91e9e00f802103e909860a9826103e119fe010867e8f4b0aac26e4143828612fa3d1c1430cdd1e860ed8143099512f625e837c81e303c40f842af82861372141c2af05051e7e00e802102bd1e760a184da8edb0f3c3b6843b02c30d4c1fb40f182a2136a015c02b02c1028e07880a280cb056c032815c8eff08ac3bf45518aa20a7a3b9c3c70dbe08ec076437f85120dfa349c3bf0ee60c820b5c39502d51a36202868c8c6f1034349411d868e0e641f64113823a044a2e8c5d10c6d06260db81888227044c02842b5856a037213bc11904ed1e6e02e805906d5068e0d1815e8f3306dc1d947898f12076a274c32906d112ce1e182f488e30fdc259836885f30be42ec446f80e201dc20c44518d86130217cc3770cc503e6228867c81430bf417c80f9014110e6238846f087213a43c74797886210dc018479585aa0bc23c9c43b088a08ba0acc025034605623c8c33505d51e3e17983bf0d310ace15983e8837704740dd827688f311e4116478d872e0a7a3c5c105014d1e260a1866285030a04175472f843e084c2cf41bf84261cba0ccc199037d1e1e09e81d68f0b1b3426d41bf826205ca0d8c1bf03611e0e0e0823b03d11e0610e85b48eff08742f9446188c212323bec3c107e91dee0e581cd08311cbe10f82230b3e1cbc2c14779879a0d3c1f940ed8e4e0fda072c0e501da0da2120c1c9012209023bbc3a907f91d3e10982190b4119861d283f485730ae415e83668b1709f413c82e289fb1b8c27e41ff8b1613d42c386608303159c2bd83e90af606042b4840f0af106062bd8579041e1d3c2b0410986c20422069c0d3026606020fdc1fb03fe1302120c24103d11dd612a81f08c23184414f477386960fda301c603053d1dc62f383990be10dc616783708c1b0e6c1cf860d053d1dbe1e483f88edb092c124843a8213042405641cf839e1dae16c83c488430aa42104769831e0fd23b3c32506d1005600b801501551d9620384050c4919ee15282a305d111e60008478894f0ae415e836a85530b9415482e688431084253832c89470c64218843f094612b41aa82d50cf60b94154832c8ec709f413c82e68ec310643afc4a906a903fe07f80ed014d0c6616b831905c91d761a780988eb70b5416c83fb87f602623acc2bf057a0fca3a8c3dd06a61d422b7c56f053d1d5e0ed85990eab051426d475385ae0c941724751848e0fda3a7c39b07d9179e2f3829e8e9b005c00a80a88e9708f411f84228b7b0f7411a86988b5316a414f419f8b7a0a7a0abc19f0256055a3a4c07506560b923a3c3dd0d311d16192832709211a661e686988e87108c3a0c461050d1cfe20483e88e7b0d341a986608e770b64047806c8daf163436b85968e730b6417244c5841a1772022c045098a0d7a39bc6950ced1cd634a84dc8e6704d40ed4731841e15fa397c6950cc51cb634a84b88e571cac2a0820f0a8d1cae10882210b051ca61e781e68c8300cc0c044b1884e12c2160c2c1090a1902138c14102a207d40f8809b04ae) (ReplayFast.packedGroup 6 0x1eac2d741558ad200a40aa856a84c71c4c1fa4019802e00640c34257802e10e437141df8fb215820a4c6b10ad2158c0a487c482ab159411d8571061602c42b941498ac60a4c2b4406186d201841b341438fae1f4208bc41f089201fa07bc2a305c5027604e858880bf017c15740ed81c60fb415b803881771c941dc40b185de1b7c267849d09ca0bc43a1869905760a1c1ec83db0d26121c1938446808b1dcc36883b907b213f415f8044813b065c24c40298052196c04e40af86360baa014c029015e186204ec029013a16da057c0290bea02c405785b70c520f4c26b84b709a218fc358855f0cae0d2c36a849a815f00a404ec5f50137086c10e83790abd00a604d87e30162027400e80af0db200a2057c02d050100a605887e3013a00b414586ef0136188c014801d015e185438682310e36054425d80f7011a11ac2ec40af897e12ec0578142813b026c3f180b101761cec04e40bb810a02ec0ef801f0c75027630080b10fc602741468290817b02040a140b98f7a189a04dc7e304e21f8c0a480bd0fc602c404d809d0f8e1c2c0468155099e1b7a04dc0bd104202f413187e301621e9c2de80b90136045c01480ec822f02e404d8083017e045c076c05104ae03b205cc0830172208c26945bd8b7a16d43cf872e8b7b1b7c267849d0b7a023410f86088b7b12ec3a342638fc602c404e40bd8fc602f40a4c5050bde178c01681490136098a0aac34f093a139417983bf02a902f639d80bc891f007405d40bd8b621c143f180bd0162027434e828d0fe502f640887e301620a2c37787a70b621b7c267849d09ca02f43fd85bd0bb102f612b86c900a200a408b80bd011a001424782310bfe0d3c3c7409d813a1bbc25d847a8fff0d2c11883f68fef1cd42c94281810a0a023dac21d0ab51886310879f90121e3633881970d3d1d9e2ca8721832e1c6a370c61f044a1552357c037098519763fb87288c3b1b8417543b184420fa41f6878d0afd0d362a18313832e19c2157c06306d50a4e25081970ffd055e1a6876681631cec058862e82230d3c08840b38b66086c2cb40b182ae02cc189829301620aba149c0b30526055a157c2af03bd0c4e059815704e316bc2f68271041a175a138c5ed0436164c13884dc852712ec26e4251852612d20fac4cf07a5050e0a181de816707d4059873b0bdd052625d84d4816702cc39d87b50b6102ce30e81570e76094404e80b30d5e0c4c0a4881081db03b4390834f041a16b20a4c3450cba0fb420a839b07620522128c61d0e760944357c30f0c29094630e879f04a20d3c357872884a31e7c1a7834b0e760a2c0ab8301062616b4128820d0e411e7e30e81570e7616c430a80ed0e0a0946041882304a11abe183880084a30d14357865d04a20fb420a805107621e7a411c029022e02d23e3c7c70b592086310876f843a19fe11285b48c43150c10f855c8c3b188433f873b0616023430e834f0e2b1dbc38a83d28cff19fc0ab46218c42055a408c7050b61188616e8313013a19fa076c5d907ba08d407683d28937188416a86b10abe0cac24d47db8d62155a3d5c4dd0d2a08842c944df83ba021426185530d2a08842c7415789be1cec0ab41f583ba076c05887aa82af07740ed80b103ea055c0f947ab83ea04ac3d54689856618941c987da82230ca4344406180c20442344c70304da0da226fc6890ad10de62cd837909bd1a26408857d0d121edc2b14801900216aa394c7290b59207e187856a903b086c2d446898d1220742b385730b7a1c9e39386de903b12840cb87ff0ac5206e10d858e903311343a5413183ee04c41024817842209542cf43f387e620562bf82210a851a26185856a8c2f1e9c34446098c3e182430b48138422198a03dc32b00f61c72131c2630be11ba61bb867082ab05543748698902316bc407c20d0bae08742ab821b0b26065c26e479586d20a9419284468e870d3c3ca45f985761d0a178c4e5093a09ec17885f88e23005c00d87110a251a4e26b84b7099e139424e834f0d320bc4349836707b20f6c14382a308c120361ec848c90170c8c402c80507d120263c2869e900f0d1432e880587da1e361cd84148d3f1a7c2da82230afd1cc63c685628d4b1a94398859e8fdb1fb4338410182020da2401c72f098a16d23a3c671043e136a235c34f0e8e11ac1fc4801843a154a1f9c21d043615020cac195053a0fca3ffc21b0ac11ff63ea85988ff708342ea47f9806e13723fbc20d043e086c2ea85910c7300dc25f4263836218e204fc05104c6027a3fac397053d1fce01682908fd70b0c201472582960a143924785843e1f52351c6a30a611dd601b84cc8e9f0e7c1a383ec898b074c262874f043e1732262c4c50be51c663e885f3041a1e1212ac7eb043a08342a341ef8fc61c641e581ef0eea171412a848f0e351dd60f783cb0ee91fc61cf817283df07bc2f7821f043a086c10685590b2a176401b871a8f0b1e142ee47ef8bd21f0e10f861683df0f2c3e181ef0e32096c36c800309aa1fb6106866283df0f2c3e181ef0db11fae2e682170a911fa60da839f08851dd638c87c30fc605543ba47e7880a0fa23e9c0c7053d1c661e387d30e311f961d4829e8817101c20586308fc715dc1bb84a08fc31dfc10f820d0d3e1f542ee47718be20e4c3b847df80de029a3eec25b0f091f6e19b829e8fb3))) (q (ReplayFast.packedGroup 6 0x3c05c821d04361a742a08255100a1f2c22f839707ce10540db8183028212e2022c00f00c20c1c01481d3043601a41a7823b0382095c1e984cf0c86127427282f1056a0afc1af83510772043c0c9804480d31ca4403859080c300a400782dd07c2087410d86b7100a1602007c00f0172107c00785e900c21f0a00cc6b10d3d003e03080b90052003c2f981cd0355003e034800f00d2006414386e10f8e187c04081d90446051c2c8401985de01a411d80a50dbe133c26c84d109ae190c27284830c7e12dc00c82bf051605d403f80bb028e076403782490dea0ca41e181ca80ff01fc3bf428b8d3e092411186b10a8109262ae80810f3a0762034c5bb0b92131c03485c8839b08ac1fc400f839a087419580a5044a1b7c00785b509a20f0c0a3863f08c60b920e6c225044216620d5c28d07f105260a381aa817716d41898542812b1574111854080ff1e142624069843e167404081d9028e088c2c04061817201842f486a907c216ac10685d3043a154c357881a80c302e403483f900d205241e984d7096e134431f84cf093a070428185e10bca0254052807f0496092405d834f05aa01ec3a18061064e0c9426083d90e82123205dc0690292025403f82430b9a08c40b4822700fe0f4c268842b09b211a4052813b0d0202ec0aac2e10646045e363837c8177092412583d309ae12dc28185e500c20d2c2f582930bc501fe1e984cf017617ac1e984cf0c8619f404685e30d0e17ba034c14900d202e40e980a50dbe134431f807f001e0cac072c2ab0d6212e2007c23b0dbe133c27282bf0c86006426b84b709a218fc26c8483050e0404031800f0442072a03fc6b100fd01a60a48095014a039414385ad00d2045c195854302aa07241bc41558b5a1b7c26784e50c86168c11d81e703d202340e685a502aa0c941dc819304c507361ec82fb0ee5045e0ba86df09ae12dc268863f09b2120c26784e50c86169c2d184f9047604040e583c1039a0fd408b81070299072e11d80630202079c0078107012f09bc04b836c80d308ec36f84cf0c8601a40e581e9011a1a1c2d841cb89ca08ec3688155869605542d8400f83ce003c0f441178786072c17282e304fe045a080c35302010536137836d031e0a2a03ec07d04fe109421682e8812f0634145403f807e025c0a684c881cb05241f080e504360a1c3fd85910c721ca2131c327053a0ee2072c2ef029202941318441101608ec36f84cf09ca0afc32182b5079e006426b84b709a218fc26c84830b1601cc0728097007e113c0a6843f00c7043c137806306d9110636f84d908d201f409e868084c7052436f84cf0c860f3c046809504c6086c3438594884b01f43c342638436162204ac0b9012a098c20fc6a90b55098e04a80b904c60fe632a85a084c7098c0a4809501720fe4143863d0b590fe613180b90c7a0c2c04a85a486f3167c1f080370ce1098e0a480950172098c14385ad0b2202f42354287847602c2131c095061601a605c8069102a0aac25c82210cdd01fe1e182ab03ba01bc172832b097101a635885a4801f0afc00782e5077e0de41fa844f032610fa007c2bf00d2025c225844f088210fc03f8193001e098a04ac3e1012a0a1c2f4820d0ba608743578552850f02540a483e1050e0f4c26784d10c7e15ac2f5807b0a9202ec12185cd006e135201fc425083e10642278097007e00ec072876d07b21d12143c287029208ec04a80b103a60f8439486390ff50a1e04a821d0616083414342bf857e0af41dc428787c215342e780370931025604a881b0bd102560a481c1014a159410d85e50bc2140c1e984cf09b2134426b849d08d218fc21584b70ad617ac1a7807b0e860fe404a813b03ae02ec1248061064e0c94170837d050e0e3c23040bb869e02ec2f7456b8616178a2b2c1490b0a08ec2b2830b0b1115960588590829300a405c81490b02159431e859c8acb16ec1f0821d0a8a08342dc80370995052601480b9029213f63d0859c8293086c2dd40b9829217b427e80b90b5e1cd435e448b87c2122c2f644fd829217b427e85af0fee08843ed44fd87c2122e10d8593041a08742eb87f90aad05260a4856882d3122c2c240c989aa152411382550b0a20140b48335019113c61a2877107d9131e112854488d708842aa40c9840a0324105435f869e08ec3488773099e135c1e083d907b6190c24e84e5096e079c1a883b906d6064c138c35f053a131c1648426829311ac13881490af6158c112853f0c8e04bc25044d38c8613940f487090e0512ee11186be893716641098582890f1a7c189c3130e5d0526138846b0292158c04282eb066a0d0c2b783750aed0126024826688d71f8413881490d3a1eda224c5f304560a3614685488177190c24e84e5017510e600184a086f30b5416c809680e701cc39c43678e6e165a064c0f301910c6e396854085ff165c15dc1970ced02ee28880bb0e85095e12b8512855f0e4c36b427184e215a2149c6d30bdd0a360a184c484e300a413881070ada13c42b2857104760cac1e984cf09b2135c32184e5090612dc137865706da08841a9828b031a063c3be81e68517018c0d4427184e214fa144c10f034e09ba138c6b104e10556272864302a90a06111866e82ab0a2417f808d02a909c62b1820d0526159a0aac1e90dfa1b420a4c81f029205542f68557043a) (q (ReplayFast.packedGroup 6 0xb1c03e83930df102c62d285af01760c8c05885ad0192201435240c987d20fb408e88050b620e4c1d785a906fe031c0cc820a817716bc2d384f902020da41a585b106ea01f42cf83dd041e00fa03ec24f023a16a200bc00f002214ac34285268023005c22480bb0022003c00b85ed0bd214c403c85030bc217941e984d909a2135c21784b7019217341ee8243048a091c09c813d039e1064225843b021602b403e80a68193005c05d8011046204ec0b440bb802208c400b85e90ad217c400785ed0a6201e428285030bc217941e9845d099e1364268832b064e0c94234863f0a92075c34083c10786070c2dd86e50b9a043c10282070d92058c06381b104fe1dc436185e3091a0e041c785e707060b341d183b48023005c2f685e9001e041c008832b0a6201e41e984d10c7e1d4c26c842f099e139423986430be204d428185e103aa15a405d85cd07ba08543a883f70b0a19cc1b2839b030602b40b180090272073c20d8200817717b41958549026a0f8428285030bc2003c29881f9027204f409d8585045a0e6c06484770b761074047867c8023003c29885ed00f20f4c268863f09ae12dc26c842f099e139423985f1026a140c2f082e505d21ec40ea83bf00220fdc1a98569004e04142a481410b9a08542c286730736060c0b181390402107422c80ba804f0db4056805d0cf60b2c0138435092d05060fc801107c2140c2f080cb027204ec23c4107802e003c29885ed020e17a2087c1c307c2140c2f0822d08ee09fc361410780f2140c2f083d308ba133c26c84d109ca11a4217863f03ae1a041e083c3038a071c36886990dca0d4c1b286f7014e002c1fd40c98d9606e422140bd8f9e1f4205dc2d705b2030a039c3e9056601ca05cc39702da060a04bc17d041501ce18e834880771b3425c4017802e1fbc00b81d3001e1a8c10f80790c4e17f428f860f021a0f4c26784d90c86120c21786eb015a00ec0ea8009012e08ec0f387b906c201ca04bc10d00f20f4c26c842f015a087c2fe851f0c1e00ec268863f0ea6135c25b80b9047e08f404b800906da01741d340b9843e01e41e984d10c7e1d4c26c84d7096e120c26784e50c1e147c2fe821b0172025e1938096817304343d98101077e00fa01dc07907a6134431f810d09b210bc05686eb09ae12dc23486810076075a01fc14d07e9005e00b86130436164c405803e80c302b40ac826e807f003c29b83d309b208342eb84d10c7e10bc26784e50c8601e428b85fb0f6211743d9871d05d20efc16b8011007e170c15a83cf01221dcc0928760807f086c2c9821d0aae146428b85fb0c0e003c29b86cb00a604e420e84ab0e960fdc07f8354802f003c1e984d10c7e011426c842f002e135c25b84690906133c321821d007e14942a9854f021a1bdc3e4807902ae018419380970476070415a868104de0d842128073824a06341d6406183a60f4c26c842f0aa61f240468079021a135c25b84d10c7e0da438e834b0e5215343628810807f086c00783d309a218fc02284d9085e005c01f832300c220142c7406184360f4c26c842f08d2120c26784e50c8601cc11d82b5079e0afc030810d0dee01e413783610d020634004812507590186007832300c101ce192832700e6025e1e984d7096e0434253807909b210bc3e486f709a218fc23484cf007610940eb8139017208fc37f80970f360fc426040b987a61364234807903ae04e421284d7096e0434253842f0f921bdc24184cf09ca0d8404b83bf02c21bfa04bc027086613041ec844680770f0c0e281c70dca09fc20c84330896009c01d807d8eba1e6a039c3230436003c030c8050a5100fe10d800f07a6134431f804509b210bc00b84d7096e120c26784e50c860404030823b056a0f3c031807d021a14d40398287007d01f608082b9012d00fe0e082b900fa00fa030c20d05f2003c1e984d7096e0404268863f09b210bc05c852d00c216fa05cc21b0d9202e42b8858f0d8219940da8033100a0d1c19b86030a1a0e5c0c240b987a6135c25b81010436134431f84d9085e003c05c8061001e0f843ba40b98a52018608686f70f9211743d9800902721bfa022c27d04f217dc3728532802f005c28787c909d500a601b859a801f003c2fa80290c66084c2ef82230b3608943e64029801e17d401485b70d62157c25786950442166a01bc6cd095d00a600785f5043a157c1f085f5043608342cd85df006e12ba007c00f005217b405c8627044a155c10f85af010219d435e4029801e02e401487a50b5d00a6245800f8172011432a800f008a168401485bb00c217cc28280bb07a6133c27287bf0462090c2e686450fa102ee05d80bd048617342f9822b0286152205ec1c10be617ac26981f481770c3c2f14061808a003c05c80c9017a1e4403084f10175032604180c8817b003c18780450bc501861f483ed09e210541cc806081770d0c030c5e70a92089c12a858509ce0e5c1f38415036e1a0c0c14045801e196c022806100ff16d4034c225090e150a030c7e1008b02e4007804500c2196c27d869d0a86205c110857f07620cd41a185a9072e05b41f38415036e11f2030c069019602e400782dd008a0c1c01484fd00c2137c08384f90b46169c1af4069801e0114034865b0a8501a6007806901060772034c00f008a0c3c2d240618b5a02f426f4045808a) (ReplayFast.packedGroup 6 0x4400080990b5d00061f7826905ba0044007800700d203c429584f90b46169c00083d309b2120c267810d01ee00c403a807100ee00fc09f832705be049c0a084c0800303c41f7826905ba00442b1800f0a560f4c26b84b709a218fc26c845b085e043403485b5000e04d41188235047608fc2cf859d040e03040068543020215fc00080a7015a002409b86ff0221000607883ef04d20b740088007026a01a42da8563046208d42cf823b0b3a003c29584f90b4e0f4c26c842f08b6134431f84d7096e081c060800d0a8604042bf80f5021a055c26785a300e201dc05d832705be04dc20e800103a2203426040bb8ac608c411a859f04761674102810d017616ca080c2070e3e045a006c10d00ea0cac066866b001a040208bc4fb018e1b2c3f485a882230dec173410f82fa0822018c3d3099e136426884e5090618fc15f80f70ec600c207bc10d02ee09ba01fc4d7096e134431f803f01ee0db2018c10d09b2120c137842f099e13940568361021e0cac193814107ee0d4c018410f89a218fc379803e82030434013406984d20fbc16e801101e20f8403440f18e66001e1f7826905ba001a055c145094101f61128525044606fc0ee810f0a510176112834c800f003c0088007082601f40558101046208ec02e822301e2172202ec235022e0434083812106520f54086823d047e08ec1e983e3099e136426884d709ca10bc31f84b70eb204442c587b106520172090c2350b3204e42ee832b0faa157208bc53d0a5214bc11281470a4a0764087c1970f5d0406080810f021a088c08385fd0c1e1b7c26784d909a2135c2728483085e10ac25b828904de055c0d2817902d20532087c2230a79040608b810d020e04041ea83290dbe00fe23882bd007d040608681070bfa183c2cc810f0dbe051c1958327099e136408084e5090610bc1fb826f06a600c402d84630159045e29e852907aa0f4c1f184cf071613941fa83a30f3214ea055c007022e1ab411a857b0ace0894017405d82ae0db40908391071a017424686b3015504e6086810702790486213849706520f541b682cb072204e42714117801e001c29386ad021a041c2bd856d07aa0ca41e9803f899e136426b84e5090612dc01f410187aa17f40878327028101f629585b5021a0f5419483d307c61a7c26b838b096e0db416385630b6606dc1db403f820200fa003c00700fa02663d2857480d71084379405786c20f32027c18d035100c615f8142805f077c29f4017855618f43374007822e005c086807d001e041c035805704d60f4c26c843d085e0cac191823504620434003802f00de02b402a809902b100be11a823b0462043417c805309b210f42178175013208141f681e1005e01543ad812d015606640b9808d009e048407181f70a89001e08683d309ae12dc25384d9087a10bc193832b064608f411f8235046200c4056800702a905663c48566800f001c3cb4031847e08f42188437064608d411880770062055617c8099840a0fb40b1864a80af01ac00b8117021a041c11f823b07a6136426884d7085e10f431f84b70b161ec4253815706d20db41a781550592069c02e8057015a02ac04c844b088e11bc0b2838f02f5055608683d309ae12dc1b4834f094e134431f87b109b210bc11e823f04761d2c22680990dd602ac03b83a680d700441f08017021a045c11a823f047a041c0ac832b06460f4c26b84b7094e1e4c268842b09b210bc193823b045e058423b844d02aa029c056879b069e0264035876a82b3005c0868107022e0f84008813d847e08ec08683d309b2134426b842f0c7e12dc3d884a706d20db41a7813d00ea029c056809900ba206209ec10d07a6135c25b8369069e0db4268863f0f621364217823f046a08ec09e805d015602641178445089504f608683d309ae12dc253823d047e08d43c94117802e04341e984d7096e055c26c848304de133c27282bf09a210ac2178107022e04f41108179034a069c2a5815902d306141ec816907ed0616193873d04c504f600b810d020e045c1f08011021e0c8c19588050a81043e08683d309ae12dc0ab84cf09ca0afc268863f09b2120c2c5813d02020db403180750cf6043a0acc3d309b2120c26b84b7099e13940a6413d87a6135c25b810d06da0404268863f09b2120c26784e5057e00fc07bc58b077e03dc0a0411782b20c9c00b810d019600441e984cf09b2134426b84e5090610bc21584b7057e09bc08b828902f2069409e816986a60df4170827f074e02b209ec1690279045e086826f057e0c8c193810702c20fdc1fa8353031e06a41b08117015905a613c837c82c30f840a088050b0d0566393801702b2058425a415982b212040b0c64f0dbd05660868107029b018c086826f06da04040ab82bf07a6134431f858b021e0a5c15182e3077e0fd40c78270828705043b481a882830f741ec83db045e1194248411785c2045a09ec4a706d60fdc16583d90f2a125209cc2a3054e12f2087c2cb092a124c223843107b21982083c45300290416174800d004d01f600885b3002216bc00b86df09ae12dc268863f09b210bc086807d0a8601d419580c98cd602b4058c00b004d01f600885af002e1b7c26b84b709b2120c26784e50ac604340588231047608d42ce859f040a081c07a80bb064601f41c983ec817713ec36481b106da)))) (q (q (ReplayFast.packedGroup 6 0x602012c0070032005c0178755004a001c00b812d006200bc0db801909b6034c33a4025878e0f4c003802f0bba08d42908017003213642178483000200c40a3802501fa04540ec806f09b6053c0304025800e005c1e3812d003200c40a38189036e00bc2ee83dd07a6133c272823507ee0fd428f84d10c7e136421784830c8600041b184db02d6184419980dd00de03fc01285c9077a064c03e40318af600be00381be804b05440ad4007878e000400380250057156c2068176804b006400383c700021aac2068011824215e2003c02f012a00bc09680190062054c0628019078e0f4c26c842f099e139400082dd07aa088c01a806f01aa033c2c4866f05a6000c2b08007036200ac2c0823b0ee60fd41a583a306de00441418024806b077400c4031878e0f4c268863f09b210bc24184cf09ca00041b180670c1e17f428f8521006a00e403784db00d605c4022823107ee03fc018833f01be03f408a80ad0316015a018c5210c22082c1998030807302fc06d4035805e019c290851f0bfa183c1e383d309a218fc26c842f0906133c272864300020d8c01c806f09b603640358049054200d4103823107ee03fc18c820b0336014412c85c900d201f608483cc80d30fd40c983a5030e024c0ac404982e201a43ff807c807314841e3800100720cfc01a80ef01b900e629083c7000200e408f80dd066601243084067805e019c1c58429064605541d082b701be0f1c000811f044619bc00180ee80cf088c01783c7025a0f541e984cf09ca000403f85890cde000c0b8804504620fd41d1801100ce037c199833f0b1901fe111802f078e04b42b083d500320f4c26c842f099e1394000807100de035c06c866f000605c410382310e060fd41a583a300fa0b3c158836f0b12004401281b104b21602012c3090b2201fc012870080ff0c241478591050a053203ec321053d01c600381e0808b05c4001878304120a7c0b7833f00e100be017801905ba029425c80890d2d00be096802f072a0e743ea87d3071610a419183c707a6133c27283d50eb2065c0ba84d9085e120c000804508fe08c438183f5012e037c07080fd00de09bc05680ff031e016c0d440458f060824244817d013100be0cb8175078e04b400c83d3099e13943ea802f018e031400384a1031206dc0c1844302da1224283402f87aa065c1e380010d360fd41d184a1036e004424c4019878e000400c821d04421dbc2d986cf0afd00661e3800104d2006409f80e30d4a0d040ba802f041a176c206868a80330f1c1e984d10c7e136421784cf00020d8c16e80a50c420f8403f8079043601143a680190102182c2ad859700d60d0404e860d018e1a6c03e409d827a156a040c40d01021aac2a04081881a0e6c0db83eb01720c8c233407f878e00042d9840d01e101f618b80a505ba011403c84e507761b943d982a904fe0cb422884a4805f00bc2d9405d881a1aaa018c19b00e1005e25d849a80230b4c1da400d806205841f781630022005c006840d0d56005c36e402f881a150c040857e801b00342ad85970d6216cc1068126803300642bc400d84d2086c107802f081a003407280f0801b14fc0068566805f156c35885b2803310342b080810a7d005e0088161043a088400c802f002e15fc2d282d30c6d00be3678560803315e400b85b28023058c0b0807d002215ec2ae80190b3205243ea813e803315740ba8018802304b4111821300ba00bc10f822300fe00b4008868f0a8101f6112857b0442166431e878080bb153404e85ce8063058c018816102ca017410e821b00fa0b4c0b4853f0c6e150205cc11701720fac23a80f480fb10342a680810b11017602e807d0a8605a42d2407d8d621564358853f00fa185a02ec05d028a16c202ec22100b905de1f382b307d20e4c07a416582c605942d981770ab6083410d813682ef08742d941658d62156c110836682c700c40b281608063058c0bb80310436087c3fe855c806300c403f4177843a00c433f4169881a0dca0b2c1110a75058e018813e82c30f1c1f78269001e000429a41598eb2111c3af819482af021c0ee412f825e1c6a0aac387041502ae3da85b2806700cc0558640829b024c321849d0299054e3d4857a829b12cc22a4081873611d201fc03f0e5d01f604086da806300c40a9807d0299054e11282210ead0536358855c81db0aac387404982e20012006c3410236158c0408049001a0782071c2550a85012604083ed01c6078406e817f018a0124076406b87aa01aa088c40d0221051610e86e881f307bc07c401b803617e20a1c1ef0a2105060408670827f09a4401413d86820fb2008c311002104b60968630802300b4008406b87b20f6c1df806a82730cfc37340bb8176176209bc1270b2d00be0178566825b088c2cb82250ab6084c093c2bb0bb501f6112822300fa1ac418d4121855619da07bc72b022e0fa407b83e6822f0cf41cf83ea82230f9c1f482b307260406198829e81ef0e5c07ac3310aa103c607882210d56150a078c57f07ce0e7c1cb83e9066216a205fc11f01dd02ee3b385588157080c06d409982ce01c608a80de80d31e0c308405d800e076a01fc69f043e0172018c07d0a7900ae0d8802b02a6056a015c1b100560142008c11b010202fa006c4a1025a0812003c007028e1e8a003c0ab0ac100061f7826905ba) (q (ReplayFast.packedGroup 6 0x5c35a8005007600f435384d909a2135c241842f0c7e12dc05680a706c20244049800b0b2e18940d28753087e10c4256849306b20dac15282ca80171f9c2028323066e0f9c17480310016069400c401784d2005c3bf80250aba08842cc857b0c7a16d2019c6a70656136426884d7085e18fc25b80c8804b089436e4017806600fc09f8025002e15ec29080a5028e098426d81510cbe019404f403f806606fa012c033002e032c00281bf0c1e17f428f85dd0b920f2c0e480250c4e1a9c08684cf09b2135c3218473090610bc25b824108aa079c0f4826f011e00fc1e585dd03921a9c267864303ce063428f860f048205d40d4403f821a0014137800700c60d8402f8327064a02b41ac8077095612a420e8457088e04a406183df040100960198269037e17742e481c9000a1a9c267864308aa187c318840b004900ce01f81d30e6200fc10f82690fa207bc019862707a6043426784d90c86120c234842f0fba01e4002826909de050c340814b026a0182019c03f043e09a43e887dd007e087c13487d100f207bc16e84ef00920f4c290825f04ba074c05284d908d21a0409a808b0065012601f8269017900ce0288115036a00ca01fc78d007e18f43ec40438de213a201fc46d006f000c14085208063183436b83930b2d00be2028678804f0f4c35381ef0b39009635c835b0a420ff40d083a904ca0454079802505da1842012c33f06e1001600380050462009411880270a4608c42e582330ca6177a013c1e303b607c40958030804b16dc10d820d0b3600dc2ef401980b60e9a002c26d000a01e401281ef041a0f4c26c842f014e023404980190d420be200cc00500f207bc1e984d10c7e1c74191821b003216042e384050d150096136800503a6197400c800500f207bc012821d0436083401383d309b2135c21784b705f2029c046802f0d421512017c23105fe101420083ff06960d741d483690dae0f92013c025000a07bc106821b043a08c400c807907a6136426884d708d210bc31f84b70d021bdc0048027026e156a013c405004e10041ff832306ba0ea436b83ea804b08c400c86bb101e001200cc025000a08c41348718800b01ac002802f0462010c1b18049003200fc029404384621d9402e402f80d600141e483d3099e0b540fd823105de1ad417c82070f0603140174005800a08c403585b30d1a16c2020c2110db90016002823100d600e6076805d080a15e2002c005007200fe10882330a8900e617c823100d6001c012803f000a09b410380c10072144c302861b0b821c8c2aa823704720f4c03a832b09b2134426b842f08b618fc25b80ad019a1d4c0208656807308c40358025007e001401c404186b20154258403985ba08c40398405040e030413680430072156c1e5807506560f4c26c84d109ae10bc22d863f096e0414066400580d600141198231008203b40228578808301142e34005846201ac02280050bb500be02b87ea800b001411881e303da00c2002c2f904620094035803f00ce10142e3806b046209b4102802f040a1e0c0338405000a0e240ce82c5053e1d3c020400587960f4c26b84b7040a1e0c201834b06d20c8c1f6875b053e1d3c0998173009a001201fc4070d761aac01f855504221752035c0250b6a0094118806b01da15ea035c0250462172411985dd040a14843284069873206ba00cc231009210041a581f3011a0062024c2d5080a1d94024855a80bb0ffc1f4866d056601741f3406787fe0fa415983e7066e01761c2829e80af08143c18389033a04cc0b9874f053d014e16a82dd00e6175c2a380498d22199c3a44045880a04743f383ff0cda1f9201cc6bb0eca00e431240438b8e1a342e2404186ee1c1a01fc61f080e0acc1f383e9040a0e1c080403d8c0e0f2c0868251094d00ee28b83cb021a041a01cc40107fe0acc1ae87e4806b039c0754025804a0f8401f402584260be4012823105360a6414a8043008200f411181ff0d9a1212014c401063e0ab2012c2230462001c0148231007200d41188039004a0d8c136826907960f4c26b84b709d20d2c36683e10806100420b83ab0e3500e61188205044604cc3374025844608c40038029046200ec11180a5006a081c01282ef014600e2012c025040900ee11280450462088c01d8540808b08c41038045019e088c0384045846208e411b826d008a012436684dd04620814136823704720114024816702da0f4404982d505de081c0628783000e00641e984cf09b2134424e842f0e220bd4053827b00de01dc02b805300a204e42444057887e10ec256877b06ae0f5c1e2404987a2024c10380c1040a088c27a858707a6133c26c84a3085e029c03780770502048c0b781e5083a014c2114045840e03143c180a503c61934102822307c2011436684dd097e0d6c23d8300808b1af42c8835b080606741c487070b1a000c19f805105a20dbc184858880731604098866e806b1b34018c70f099500962c985910b020d6c201802503e100be09984dc804b0e240cc401987921c52003c3c7000200640038221004a00bc31e8597081a0fa41f38331055d00be01283c7000204442bc4025800e08942bd8007044a08842cc863d0031001e1e38001000e00942ad85470426157420680f6804b0f1c0008019000e009402e85db041e165c31e83c7000200941a083e1000e) (ReplayFast.packedGroup 6 0x137400b800b0012009c1e583d309a218fc00c84fb00f6008a00cc00309ba009c1e583d309a218fc00d84c3002e0cac005800903ba01bc38e8022802f000c005800909ba009c1e5804d0096011c25c80170a42006401583d3099e139410c8501004208c412985230f7e008e28a830b0a11008600c800b000612e401580170a4208a433781b309e50066001801709aa002c25c8015006e05242794017800612e4005801900de050421c802700160f2c1e984d908d21a0409a8021002e142200cc0190006135425c802309ee077410d84fa8047008c07e80270796000c26a83d309b2120c010801d09e600b40d1826e805b008c013800309aa01340258047046208cc280874f005a122419b80c707da043c070402d872e05b41f680d10411008e011800a8033000c25c800b003200ae08c801d0006007c0a080b48033002c00184b90232009c1e5801d003e0f4c26c8469003204d4340806f0169006600c84f3004200743344019804e0f2c1e984d908d213dc015806f003100ae00184b900160464011c01d003e02d200dc00b00120c3c284400f843a12e2005c00309ba009c1e583d3001e130c00d800b0a2a135c25b8023003e00ac02185208057000c266800f09860014282802d064600ac1f4402d8006137401383cb07a6003c00483150036002c28a84d7096e0da41a5801f0d8a0002015c40f0a39006e00184cd09ba0434009c505002313cc010801d02be06f428e400f8012002c28a83050a11002e00184cd004e0f2c00184dd07a6133c24e84e5001612bc38d80310e2d002e0138093069e0bcc1df877907461c5c28d40098036003c01383cb0006002c26683d309a218fc26c842f09ba00240088515004e078c01180a0802301bc013800305fa1c7404384b8801301bc01383cb0006002c26683d309b210bc23484cf0c861374285801309f60704340801107de09cc28a8093005a1eec0f580a9014e064409280590012043412682c103fa0b6c0364011801e000c00584cd09ba148c008802a8037006c015c2730a29006e000800309ba002c266800f03ba13ec00884af004e0f2c1e984cf0c861eec1188047009a012c015866505de006c018c3ab0a39006e0258403015e0b0a008c02707960f4c26786430f76024c0e081eb0322135c25b849d0022092c324810b003500be24483930a3900ae001800b099a003c01383cb07a6134431f871d00f2077427d400f8006137400584cd004e0f2c1e982730a2a003c0378323099e127417584c3000a0ca427085050a420d3c1f48409095d003e19184d9085e11a4267849d0c86009c1e5804d0096011c001809305fa00b400780a9014e12e4332805906ca0bcc31a83c305b607ac0c882eb010e13ec3408009024a0b02007c4e101261bb2005c00b0046007414885088017003c042800a801f000c01383cb003a007c27d802b001e00bc25c8083023202da017c02f00de002a017c02707960f4c26c8469004200740018681044e04d4337866909e500ae27d8003005e12e410e822b044e00ac28285210cde0d0c19a8409006100be00e801f005d00c63c58488805f020c34e80b702320052015c21d0456141439f85208053089425c40278f4e13fa006c003001a130a012c04d0006127c10287830eb61fc42444001804e16c401280010c4600a42f7841107d2000431180290bde009c2d883410ab2089c0154029805e00a42ca8027006216c2017c02f0bb100ae2ca80010c46104401540318e421c12015c0010056188a017c027041a16c2014c02703750006000862a803304ec34040018aee009c2d880190052146c00085ef003200bc08985d8805f00042f78019037a009c2d88217043208542ac862d0b2a09dc345839b0a720c8c1a28337068e0ecc30a829f0712119c0c140298ab208ac113862d0cf2165200cc0010bde103c3168027003216c2000c36304d2009c2d881ef0f82087410d85590b2a0e6c24f8615000200a2016c09109b210bc267849d0c86029c01a80e90c6900ae08b83e907ce0cc43fa4029805e18ba006c0050019009e09781da804b18b400cc2290456086405d4017805a057200ac50509f6087c2904011869e0bda005c01f091d001e0e486fa800b0014003800b013616da005c007000a09d42be4005800a002c3958017005e01042ed400b802e001400586a50022083427d85b3080a0e6c3458347066e16a41d4877707fe03ec0d683b28023001417c400b802e001400884050fce0f9c19b83930062083c2e840058016005c00280150156096c103840500510056002825b0f06002c00b80150062096c3c1804507da02cc1a3871f053d00560ba803e8017005c002825b00710016002800b02061b72005c00500160fcc00b802f0155002e0058017000a00540ee802f00de156c2e380330c49005600a85930a82160419580750d4e136426884d7085e18fc25b80ad01620ba200ac2210db9002e00b8005080e0fa41f38331006208840154005802e001408686b50eca00941f44005801601240ba802709b210bc00a8005090609bc2678643002e1ad400c803b007a16cc03c80f90dee050c0488361009d01260058017007f02cc01dc7e7080a01a419b83e700620e4c40e40258d120f9a005c017001600bc15d400b802e001400c86a709b20774241806f001609ba00cc5c70fce10140cf400b800e))) (q (ReplayFast.packedGroup 3 0x46c25c8813008e013402580050cca002400384ed061a021400e801f016e046c0058003002612e4110866f0f5a0044197833909110046023804d00960014332800709da021432c80088017012c30e40078012011c026804b000a1994009802707960f4c26c842f0016145404984cf0c86001c28080110a42000c014800302ad0046134802703c60134025800306760fa42038267004a12e408187df03b9002e023804d009600143328009060609ca002c2dd0006004426a800d000a14840018009095e101c1f383e905660cc401740058006004426a800509da002400e801f044a12e43d7811b01690026001801b0986) (q (ReplayFast.packedGroup 2 0x9a400a86b504d2009c0f1804d0096148c13380250019000e009800509f6000c0074007800a13ec00186630016141400382170971002e00180050fd9001e0018663000a13ec0048219000e104429040078006198c10c86ab0a410016004804d0096011c00e8003003e00143328013000e13b41868085016e) (ReplayFast.packedGroup 0 0x61b6400040038012001400380130006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1191667 : (runProg 6 (evenMask 217) (s1191667,get4 s1191667 0) p1191667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s1191667 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1473,(R (R Z3260 u123 123) u125 125),(R (R Z4109 u36 36) u51 51)⟩,⟨Z478,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3616,Z478⟩,⟨Z768,(R (R Z2222 u105 105) u123 123),Z3908,Z768⟩,⟨(R Z1123 u94 94),Z2700,Z4000,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u30 Z1514 30),Z3324,Z4146⟩,⟨(R Z540 u73 73),Z1905,Z3722,(R Z540 u73 73)⟩,⟨Z809,(R (R Z2325 u105 105) u125 125),Z3936,Z809⟩,⟨(R u71 Z1175 71),(R Z2804 u114 114),Z4019,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z315 7),Z1565,Z3388,(R u7 Z315 7)⟩,⟨Z599,(R u101 (R u71 Z1997 71) 101),Z3820,Z599⟩,⟨Z891,Z2371,Z3961,Z891⟩,⟨(R u57 Z1239 57),(R u57 Z2925 57),Z4042,(R u57 Z1239 57)⟩⟩,⟨⟨(R u7 Z343 7),Z1597,Z3534,(R u7 Z343 7)⟩,⟨(R Z703 u94 94),Z2135,Z3875,(R Z703 u94 94)⟩,⟨(R (R Z1022 u92 92) u116 116),Z2432,(R Z3980 u20 20),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z3158,Z4065,(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1497 u94 94) u125 125),Z3294,(R Z4123 u51 51)⟩,⟨(R (R Z488 u66 66) u73 73),Z1799,Z3645,(R (R Z488 u66 66) u73 73)⟩,⟨Z775,Z2254,(R Z3916 u36 36),Z775⟩,⟨(R Z1128 u94 94),(R u101 Z2742 101),(R Z4005 u36 36),(R Z1128 u94 94)⟩⟩,⟨⟨Z184,(R u30 Z1518 30),Z3331,Z4152⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 Z1910 37),Z3752,(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z823 1),Z2341,Z3941,(R u1 Z823 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2834,Z4024,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z321 71),Z1571,Z3417,(R u71 Z321 71)⟩,⟨(R (R Z647 u69 69) u73 73),Z2026,Z3833,(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z915 u66 66) u114 114),Z2377,Z3965,(R (R Z915 u66 66) u114 114)⟩,⟨(R u57 Z1248 57),(R u60 (R u57 Z3002 57) 60),Z4048,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z389 1),Z1606,Z3569,(R u1 Z389 1)⟩,⟨(R u7 Z714 7),(R (R Z2143 u44 44) u58 58),Z3883,(R u7 Z714 7)⟩,⟨Z1054,(R (R Z2458 u44 44) u64 64),(R Z3984 u20 20),Z1054⟩,⟨(R Z1364 u28 28),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4070,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u30 Z1503 30),Z3306,Z4129⟩,⟨Z499,(R Z1868 u116 116),Z3670,Z499⟩,⟨Z779,Z2267,Z3922,Z779⟩,⟨(R u7 Z1146 7),(R u50 Z2770 50),Z4009,(R u7 Z1146 7)⟩⟩,⟨⟨(R Z269 u5 5),Z1553,Z3351,(R Z4163 u56 56)⟩,⟨Z576,(R u101 Z1938 101),Z3757,Z576⟩,⟨(R u65 Z849 65),Z2358,Z3945,(R u65 Z849 65)⟩,⟨Z1215,Z2900,(R Z4029 u51 51),Z1215⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1582,Z3432,(R u71 (R Z333 u69 69) 71)⟩,⟨Z682,Z2052,Z3859,Z682⟩,⟨Z945,Z2389,Z3970,Z945⟩,⟨Z1256,(R u57 Z3015 57),Z4055,Z1256⟩⟩,⟨⟨Z444,(R (R Z1653 u92 92) u94 94),Z3578,Z444⟩,⟨(R u71 Z742 71),(R Z2191 u44 44),(R Z3899 u20 20),(R u71 Z742 71)⟩,⟨Z1067,Z2485,(R Z3990 u20 20),Z1067⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3227,(R Z4075 u56 56),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u30 Z1507 30),Z3319,Z4139⟩,⟨Z519,(R u37 Z1879 37),Z3708,Z519⟩,⟨Z796,(R u37 Z2278 37),Z3926,Z796⟩,⟨(R u71 Z1167 71),Z2793,Z4015,(R u71 Z1167 71)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1559,Z3382,(R (R Z296 u66 66) u69 69)⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1962 7) 37),Z3763,(R Z595 u92 92)⟩,⟨(R u50 Z873 50),Z2366,(R Z3955 u51 51),(R u50 Z873 50)⟩,⟨Z1224,(R u57 Z2919 57),Z4034,Z1224⟩⟩,⟨⟨(R u7 Z339 7),Z1591,Z3445,(R u7 Z339 7)⟩,⟨Z696,(R u57 Z2074 57),Z3864,Z696⟩,⟨(R Z1017 u92 92),Z2408,(R Z3975 u51 51),(R Z1017 u92 92)⟩,⟨(R (R (R Z1335 u89 89) u92 92) u94 94),(R u57 Z3116 57),(R Z4060 u51 51),(R (R (R Z1335 u89 89) u92 92) u94 94)⟩⟩,⟨⟨Z456,(R u37 (R u1 Z1666 1) 37),Z3603,Z456⟩,⟨(R u71 Z749 71),(R (R Z2217 u105 105) u123 123),Z3903,(R u71 Z749 71)⟩,⟨(R u30 Z1091 30),(R u121 (R u113 Z2532 113) 121),(R (R Z3995 u20 20) u56 56),(R u30 Z1091 30)⟩,⟨Z1447,(R Z3235 u64 64),Z4087,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1487,(R (R Z3263 u123 123) u125 125),Z4115⟩,⟨Z479,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3619,Z479⟩,⟨Z770,Z2250,Z3909,Z770⟩,⟨(R Z1124 u94 94),(R Z2722 u49 49),Z4001,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u30 Z1515 30),Z3325,(R Z4148 u51 51)⟩,⟨(R Z541 u73 73),(R u37 Z1906 37),Z3742,(R Z541 u73 73)⟩,⟨Z811,Z2329,Z3938,Z811⟩,⟨Z1182,Z2806,Z4020,Z1182⟩⟩,⟨⟨(R u7 Z316 7),Z1566,Z3390,(R u7 Z316 7)⟩,⟨(R Z621 u5 5),(R u101 (R u71 Z1999 71) 101),Z3823,(R Z621 u5 5)⟩,⟨Z892,Z2372,Z3962,Z892⟩,⟨(R u57 Z1242 57),(R u57 Z2928 57),Z4043,(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 Z344 7),Z1598,Z3545,(R u7 Z344 7)⟩,⟨(R Z704 u94 94),(R (R Z2138 u44 44) u58 58),Z3876,(R Z704 u94 94)⟩,⟨Z1023,Z2435,(R Z3981 u20 20),Z1023⟩,⟨Z1341,(R (R Z3179 u58 58) u64 64),(R Z4067 u36 36),Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1498 u89 89) u94 94) u125 125),Z3298,(R Z4124 u56 56)⟩,⟨(R (R Z490 u66 66) u73 73),(R Z1814 u97 97),Z3663,(R (R Z490 u66 66) u73 73)⟩,⟨Z776,Z2258,Z3919,Z776⟩,⟨Z1129,Z2753,Z4006,Z1129⟩⟩,⟨⟨Z186,(R u30 Z1519 30),Z3333,(R (R Z4158 u51 51) u56 56)⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1932 101),Z3753,(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z840 65),Z2342,Z3942,(R u65 Z840 65)⟩,⟨Z1209,Z2837,Z4025,Z1209⟩⟩,⟨⟨(R u71 Z327 71),Z1572,Z3424,(R u71 Z327 71)⟩,⟨Z652,(R (R Z2034 u36 36) u56 56),Z3835,Z652⟩,⟨Z917,Z2382,Z3966,Z917⟩,⟨(R u57 Z1250 57),(R u60 (R u57 Z3003 57) 60),Z4049,(R u57 Z1250 57)⟩⟩,⟨⟨(R u1 Z401 1),(R u30 Z1608 30),Z3570,(R u1 Z401 1)⟩,⟨(R u7 Z722 7),(R (R Z2166 u105 105) u122 122),Z3895,(R u7 Z722 7)⟩,⟨Z1056,(R (R Z2460 u44 44) u64 64),(R (R Z3987 u20 20) u36 36),Z1056⟩,⟨(R Z1365 u28 28),(R (R Z3208 u94 94) u125 125),Z4071,(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨Z88,(R u30 Z1504 30),(R Z3313 u124 124),Z4133⟩,⟨Z503,(R Z1869 u116 116),Z3689,Z503⟩,⟨Z787,(R Z2270 u124 124),Z3923,Z787⟩,⟨(R u7 Z1148 7),Z2781,Z4010,(R u7 Z1148 7)⟩⟩,⟨⟨Z287,Z1554,Z3352,Z4167⟩,⟨Z581,(R u101 Z1939 101),Z3758,Z581⟩,⟨(R u113 (R u65 Z856 65) 113),Z2359,Z3946,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1219,(R Z2907 u116 116),(R Z4030 u56 56),Z1219⟩⟩,⟨⟨Z334,Z1583,Z3437,Z334⟩,⟨Z683,Z2054,Z3860,Z683⟩,⟨Z948,Z2392,Z3971,Z948⟩,⟨Z1288,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64),Z4056,Z1288⟩⟩,⟨⟨Z450,(R (R Z1654 u92 92) u94 94),Z3589,Z450⟩,⟨(R u71 Z745 71),(R Z2193 u44 44),(R Z3900 u20 20),(R u71 Z745 71)⟩,⟨(R Z1072 u69 69),Z2487,(R Z3991 u20 20),(R Z1072 u69 69)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z3232 u64 64),Z4077,(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u30 Z1511 30),Z3321,Z4140⟩,⟨Z525,(R u37 Z1880 37),Z3713,Z525⟩,⟨Z797,(R u101 Z2304 101),(R Z3930 u51 51),Z797⟩,⟨(R u71 Z1169 71),Z2794,Z4016,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1560,Z3384,(R u7 Z304 7)⟩,⟨(R Z596 u92 92),(R u37 (R u7 Z1971 7) 37),Z3776,(R Z596 u92 92)⟩,⟨(R u50 Z882 50),Z2367,(R Z3956 u56 56),(R u50 Z882 50)⟩,⟨Z1225,(R u57 Z2921 57),Z4035,Z1225⟩⟩,⟨⟨(R u7 Z340 7),Z1592,Z3458,(R u7 Z340 7)⟩,⟨(R Z699 u94 94),(R u57 Z2080 57),Z3866,(R Z699 u94 94)⟩,⟨(R (R Z1018 u92 92) u116 116),Z2414,(R Z3976 u56 56),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R u57 Z3117 57),(R Z4061 u56 56),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z459,(R u37 (R u1 Z1672 1) 37),Z3604,Z459⟩,⟨(R u71 Z751 71),(R (R Z2219 u105 105) u123 123),Z3904,(R u71 Z751 71)⟩,⟨Z1099,(R u52 (R u50 Z2557 50) 52),(R Z3997 u20 20),Z1099⟩,⟨(R u30 Z1448 30),(R Z3236 u64 64),Z4089,(R u30 Z1448 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R Z1495 u89 89) u94 94) u125 125),Z3292,Z4116⟩,⟨Z482,Z1765,Z3620,Z482⟩,⟨Z771,Z2251,Z3910,Z771⟩,⟨(R Z1126 u94 94),(R u101 Z2729 101),Z4002,(R Z1126 u94 94)⟩⟩,⟨⟨Z141,(R u30 Z1516 30),Z3327,(R Z4149 u56 56)⟩,⟨Z546,(R u37 Z1907 37),Z3745,Z546⟩,⟨(R u1 Z814 1),Z2330,Z3939,(R u1 Z814 1)⟩,⟨Z1184,Z2821,(R Z4022 u36 36),Z1184⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1568,Z3401,(R u7 (R Z317 u5 5) 7)⟩,⟨Z628,(R u101 (R u71 Z2000 71) 101),Z3824,Z628⟩,⟨Z895,Z2374,Z3963,Z895⟩,⟨(R u57 Z1244 57),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z4045 u51 51),(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z366 71),Z1600,Z3560,(R u71 Z366 71)⟩,⟨(R u7 Z710 7),(R (R Z2140 u44 44) u58 58),Z3880,(R u7 Z710 7)⟩,⟨Z1030,Z2439,(R Z3982 u20 20),Z1030⟩,⟨(R Z1362 u28 28),(R (R Z3205 u122 122) u125 125),Z4068,(R Z1362 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u30 Z1501 30),Z3304,(R Z4125 u56 56)⟩,⟨Z493,(R Z1817 u97 97),Z3665,Z493⟩,⟨Z777,Z2262,Z3920,Z777⟩,⟨(R u7 Z1135 7),(R u50 Z2758 50),Z4007,(R u7 Z1135 7)⟩⟩,⟨⟨Z187,(R u30 Z1524 30),Z3337,(R Z4160 u51 51)⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1936 101),Z3754,(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z843 65),Z2353,Z3943,(R u65 Z843 65)⟩,⟨Z1212,Z2855,Z4026,Z1212⟩⟩,⟨⟨(R u71 Z328 71),Z1577,Z3425,(R u71 Z328 71)⟩,⟨Z674,Z2049,Z3854,Z674⟩,⟨Z928,Z2385,(R Z3968 u36 36),Z928⟩,⟨(R u57 Z1251 57),(R u57 Z3011 57),Z4050,(R u57 Z1251 57)⟩⟩,⟨⟨Z410,(R u30 Z1609 30),Z3572,Z410⟩,⟨(R u7 Z723 7),(R (R Z2167 u105 105) u122 122),Z3896,(R u7 Z723 7)⟩,⟨Z1058,(R (R Z2461 u44 44) u64 64),(R Z3988 u20 20),Z1058⟩,⟨(R Z1366 u28 28),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4072,(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u30 Z1505 30),(R Z3315 u124 124),(R Z4135 u51 51)⟩,⟨Z512,(R u37 Z1873 37),Z3690,Z512⟩,⟨Z788,(R Z2275 u124 124),Z3924,Z788⟩,⟨(R u7 Z1149 7),Z2783,(R Z4012 u51 51),(R u7 Z1149 7)⟩⟩,⟨⟨Z288,Z1557,Z3359,Z288⟩,⟨(R Z593 u92 92),(R u101 Z1940 101),Z3760,(R Z593 u92 92)⟩,⟨Z864,Z2361,Z3951,Z864⟩,⟨Z1220,(R Z2908 u116 116),Z4032,Z1220⟩⟩,⟨⟨(R u7 Z335 7),Z1586,Z3439,(R u7 Z335 7)⟩,⟨Z685,(R u57 Z2067 57),Z3861,Z685⟩,⟨Z952,Z2404,Z3972,Z952⟩,⟨(R u30 Z1293 30),(R u57 Z3106 57),Z4057,(R u30 Z1293 30)⟩⟩,⟨⟨Z453,(R (R Z1655 u92 92) u94 94),Z3599,Z453⟩,⟨(R u71 Z746 71),(R Z2194 u44 44),Z3901,(R u71 Z746 71)⟩,⟨Z1076,(R u121 (R u113 Z2525 113) 121),(R Z3992 u20 20),Z1076⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z3233 u64 64),Z4078,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u30 Z1512 30),Z3322,(R Z4142 u51 51)⟩,⟨Z529,(R u37 (R Z1888 u5 5) 37),Z3716,Z529⟩,⟨Z798,(R u101 Z2311 101),(R Z3932 u56 56),Z798⟩,⟨(R u71 Z1171 71),Z2795,Z4017,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z306 7),Z1562,Z3385,(R u7 Z306 7)⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1973 7) 37),Z3778,(R Z597 u92 92)⟩,⟨(R u50 Z884 50),Z2369,Z3958,(R u50 Z884 50)⟩,⟨Z1226,(R u57 Z2922 57),Z4040,Z1226⟩⟩,⟨⟨(R u7 Z341 7),Z1594,Z3469,(R u7 Z341 7)⟩,⟨(R Z701 u94 94),Z2117,Z3868,(R Z701 u94 94)⟩,⟨(R (R Z1020 u92 92) u116 116),Z2420,Z3978,(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R u57 Z3118 57),Z4063,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩⟩,⟨⟨Z460,(R u37 (R u1 Z1677 1) 37),Z3610,Z460⟩,⟨Z758,(R (R Z2220 u105 105) u123 123),Z3905,Z758⟩,⟨Z1112,(R (R u50 (R Z2566 u49 49) 50) u58 58),(R Z3998 u20 20),Z1112⟩,⟨(R u30 Z1450 30),(R (R Z3258 u123 123) u125 125),Z4099,(R u30 Z1450 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z1496 u89 89) u94 94) u125 125),Z3293,Z4118⟩,⟨Z485,(R (R Z1788 u36 36) u51 51),Z3644,Z485⟩,⟨Z774,Z2253,Z3913,Z774⟩,⟨(R Z1127 u94 94),(R u101 Z2736 101),Z4003,(R Z1127 u94 94)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u30 Z1517 30),Z3328,Z4151⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 Z1908 37),Z3746,(R (R Z569 u28 28) u44 44)⟩,⟨(R u1 Z819 1),Z2340,(R Z3940 u20 20),(R u1 Z819 1)⟩,⟨Z1196,(R (R Z2829 u51 51) u56 56),Z4023,Z1196⟩⟩,⟨⟨(R u71 Z319 71),Z1569,Z3413,(R u71 Z319 71)⟩,⟨Z635,Z2011,Z3825,Z635⟩,⟨Z901,Z2375,Z3964,Z901⟩,⟨(R u57 Z1245 57),(R u60 (R u57 Z3000 57) 60),(R Z4046 u56 56),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z368 71),Z1604,Z3564,(R u71 Z368 71)⟩,⟨(R u7 Z713 7),(R (R Z2141 u44 44) u58 58),Z3881,(R u7 Z713 7)⟩,⟨Z1051,(R (R Z2456 u44 44) u64 64),(R Z3983 u20 20),Z1051⟩,⟨(R Z1363 u28 28),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4069,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u30 Z1502 30),Z3305,Z4128⟩,⟨Z496,(R Z1867 u116 116),Z3666,Z496⟩,⟨Z778,Z2264,Z3921,Z778⟩,⟨(R u7 Z1139 7),(R u50 Z2760 50),Z4008,(R u7 Z1139 7)⟩⟩,⟨⟨Z247,(R u30 Z1525 30),Z3339,(R Z4161 u51 51)⟩,⟨Z574,(R u101 Z1937 101),Z3756,Z574⟩,⟨(R u113 (R u65 Z847 65) 113),Z2356,Z3944,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1213,Z2887,Z4027,Z1213⟩⟩,⟨⟨(R u71 Z330 71),Z1581,Z3427,(R u71 Z330 71)⟩,⟨Z679,Z2051,Z3858,Z679⟩,⟨Z944,Z2388,Z3969,Z944⟩,⟨(R u57 Z1254 57),(R u57 Z3012 57),(R Z4053 u36 36),(R u57 Z1254 57)⟩⟩,⟨⟨Z440,(R (R Z1631 u28 28) u64 64),Z3575,Z440⟩,⟨(R u71 Z739 71),Z2170,Z3898,(R u71 Z739 71)⟩,⟨Z1060,Z2483,(R Z3989 u20 20),Z1060⟩,⟨(R (R Z1388 u89 89) u92 92),Z3211,(R Z4074 u51 51),(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u30 Z1506 30),(R Z3316 u124 124),Z4138⟩,⟨Z515,(R u37 Z1876 37),Z3696,Z515⟩,⟨Z795,Z2276,Z3925,Z795⟩,⟨(R u71 Z1163 71),Z2788,(R Z4013 u56 56),(R u71 Z1163 71)⟩⟩,⟨⟨Z293,Z1558,Z3372,Z293⟩,⟨Z594,(R u101 Z1941 101),Z3762,Z594⟩,⟨(R u50 Z871 50),Z2365,Z3953,(R u50 Z871 50)⟩,⟨Z1221,(R Z2911 u116 116),Z4033,Z1221⟩⟩,⟨⟨(R u7 Z338 7),Z1590,Z3443,(R u7 Z338 7)⟩,⟨Z689,(R u57 Z2070 57),Z3863,Z689⟩,⟨Z966,Z2406,Z3973,Z966⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z3111 57),Z4058,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z455,(R (R Z1658 u92 92) u94 94),Z3601,Z455⟩,⟨(R u71 Z748 71),(R Z2195 u44 44),Z3902,(R u71 Z748 71)⟩,⟨(R u30 Z1087 30),(R u121 (R u113 Z2529 113) 121),(R (R Z3994 u20 20) u51 51),(R u30 Z1087 30)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z3234 u64 64),Z4085,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 Z1513 30),Z3323,Z4145⟩,⟨Z538,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3719,Z538⟩,⟨Z799,(R u101 Z2317 101),Z3935,Z799⟩,⟨(R u71 Z1172 71),Z2799,Z4018,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z314 7),Z1563,Z3386,(R u7 Z314 7)⟩,⟨(R Z598 u92 92),(R u37 (R u7 Z1974 7) 37),Z3801,(R Z598 u92 92)⟩,⟨(R Z885 u20 20),Z2370,(R Z3960 u20 20),(R Z885 u20 20)⟩,⟨Z1227,(R u57 Z2924 57),Z4041,Z1227⟩⟩,⟨⟨(R u7 Z342 7),Z1595,Z3495,(R u7 Z342 7)⟩,⟨(R Z702 u94 94),Z2124,Z3874,(R Z702 u94 94)⟩,⟨(R (R Z1021 u92 92) u116 116),Z2430,Z3979,(R (R Z1021 u92 92) u116 116)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z3123 57),Z4064,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z461,(R u50 Z1732 50),Z3613,Z461⟩,⟨Z764,(R Z2221 u123 123),Z3906,Z764⟩,⟨Z1121,(R (R Z2645 u116 116) u123 123),Z3999,Z1121⟩,⟨(R u30 Z1451 30),(R (R Z3259 u123 123) u125 125),(R Z4106 u36 36),(R u30 Z1451 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1191667 ok1191667)
