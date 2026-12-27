import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 286725) (lf 11745452199) (lf 123709622509769) (lf 17249050813)) (node (lf 14161240211) (lf 1581225) (lf 6913024035) (lf 3359011)) (node (lf 1279039888305586188) (lf 46734143692805) (lf 7449960547) (lf 3342673)) (node (lf 56627600613411) (lf 62128917192777) (lf 1974385) (lf 3473789))) (node (node (lf 11074183301) (lf 35737416572945) (lf 16846119067) (lf 3162371)) (node (lf 46731190509573) (lf 106115557187757) (lf 1062977070778040516) (lf 3440941)) (node (lf 14966579351) (lf 1026937276964839556) (lf 62129722712109) (lf 3318163)) (node (lf 10920940892388331929608) (lf 1728595) (lf 974931) (lf 126455112319016))) (node (node (lf 9887797112474236461060) (lf 132504104607889) (lf 16980222109) (lf 3178765)) (node (lf 14429708439) (lf 139100905906333) (lf 8781695141208057757862) (lf 3440955)) (node (lf 6510092321) (lf 99135754527527676485877768) (lf 139104396091627) (lf 3539301)) (node (lf 129205167022243) (lf 1531272257522516036) (lf 1859763) (lf 131955623329876))) (node (node (lf 3288604689) (lf 12550824083) (lf 1843297) (lf 3326231)) (node (lf 50029859659795) (lf 12819325103) (lf 132506789404901) (lf 3342663)) (node (lf 11476983971) (lf 1679437) (lf 9298226494919463764140) (lf 3441009)) (node (lf 8707709976289488486564) (lf 9076770979996205891734) (lf 1007707) (lf 8707709976289488486564)))) (node (node (node (lf 1335429) (lf 16040583343) (lf 123159866671304) (lf 7449862207)) (node (lf 3556941843) (lf 11585104751532957909034) (lf 15369789603) (lf 3309863)) (node (lf 2214846487) (lf 11953868503918762827780) (lf 15906726115) (lf 3473749)) (node (lf 15503532199) (lf 12396644407632368042000) (lf 13577312605488510795824) (lf 3383707))) (node (node (lf 2751537157) (lf 91882494649641645491191824) (lf 16980336853) (lf 3252619)) (node (lf 117110136283283) (lf 103916399665309) (lf 1062977070777794724) (lf 3178801)) (node (lf 35736342749213) (lf 179227241021511) (lf 68727060930661) (lf 3440993)) (node (lf 32438747504683) (lf 6107619411) (lf 1007667) (lf 1409068))) (node (node (lf 148437157003280) (lf 3557187603) (lf 1826911) (lf 3211535)) (node (lf 5972877321) (lf 35738356244511) (lf 1908841) (lf 3408193)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 139104127639725) (lf 3457383)) (node (lf 1417261) (lf 1531272257522401300) (lf 974951) (lf 1835104))) (node (node (lf 14026940557) (lf 169328347856916) (lf 1585320401457250336) (lf 3490073)) (node (lf 102814874558611) (lf 1441187619047604256) (lf 132506789404841) (lf 3457353)) (node (lf 125905692565667) (lf 7315497029) (lf 7584211047) (lf 3539313)) (node (lf 3288719403) (lf 53332287348821) (lf 16980599003) (lf 3288719403)))) (node (node (node (lf 4630618117) (lf 35737416622121) (lf 1827035) (lf 1720442135247568958)) (node (lf 46732801122323) (lf 105015911211163) (lf 1876069) (lf 3457321)) (node (lf 4228112411) (lf 112713432342661) (lf 16846282987) (lf 3408215)) (node (lf 1035923583082487970) (lf 132505178579145) (lf 9445818464107210014928) (lf 3539327))) (node (node (lf 40134926016521) (lf 132504104607919) (lf 16980386005) (lf 3350935)) (node (lf 954848892909928580) (lf 139100906021021) (lf 108203214755541699262988326) (lf 3375413)) (node (lf 2214830097) (lf 15436677319) (lf 68727060930605) (lf 3539297)) (node (lf 10994736874783114616866) (lf 14295916691) (lf 13651140118577370775602) (lf 131953475846196))) (node (node (lf 11678236816) (lf 1482931) (lf 53332690001951) (lf 3326223)) (node (lf 1261056276323024916) (lf 4228341807) (lf 62129454243913) (lf 3522881)) (node (lf 123708011454609) (lf 8560262142083443753096) (lf 139104396091597) (lf 3309933)) (node (lf 11068532859376786292748) (lf 47834326425623) (lf 2023655) (lf 131956831289446))) (node (node (lf 1543675923) (lf 12685058213) (lf 17248821471) (lf 3244315)) (node (lf 981871590655615122) (lf 175926222913568) (lf 128108474212521) (lf 3195211)) (node (lf 125906229469349) (lf 15906480325) (lf 7449960495) (lf 3252619)) (node (lf 3154468903) (lf 6510288983) (lf 2072701) (lf 3154468903)))) (node (node (node (lf 11074084997) (lf 26941055115281) (lf 14967070931) (lf 141304224686273)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 1603340847951945826) (lf 3244331)) (node (lf 6375858207) (lf 125908377247941) (lf 9224444023324234498218) (lf 3391835)) (node (lf 57727649128457) (lf 123709085524113) (lf 9445818464106941382832) (lf 105564391079976))) (node (node (lf 92368641532036) (lf 106114751766673) (lf 16980385949) (lf 3514795)) (node (lf 5838725143) (lf 139101174472861) (lf 131407277777063) (lf 3506485)) (node (lf 53328528777233) (lf 44535120453641) (lf 59930162339885) (lf 3391845)) (node (lf 102815948431523) (lf 981902380739747986) (lf 2056419) (lf 126456722931776))) (node (node (lf 5435957261) (lf 1532083) (lf 12913153249393756520478) (lf 3162391)) (node (lf 1269787) (lf 106115691405487) (lf 62129454227497) (lf 3342661)) (node (lf 6644097059) (lf 1794253) (lf 139104127590573) (lf 3309935)) (node (lf 95119232770189) (lf 103367511405016791359471638) (lf 8389615723) (lf 95119232770189))) (node (node (lf 10403094675) (lf 12819161239) (lf 6913040483) (lf 3440925)) (node (lf 10477894764999764770828) (lf 1613893) (lf 1080992018976014504) (lf 3342667)) (node (lf 125905692565637) (lf 1712209) (lf 132507192058031) (lf 3375485)) (node (lf 7449600047) (lf 5973385289) (lf 208915598884972) (lf 7449600047))))) (node (node (node (node (lf 286739) (lf 12819226795) (lf 123709622493385) (lf 16980484285)) (node (lf 7748434236364146507923) (lf 12886376616) (lf 13060772241828668530722) (lf 3457315)) (node (lf 10805813403) (lf 55530236715013) (lf 7449960491) (lf 3375445)) (node (lf 56628003282983) (lf 53331750363153) (lf 62129856946281) (lf 3506557))) (node (node (lf 13221666949) (lf 62126769446953) (lf 15101288661) (lf 3187075)) (node (lf 46732801187861) (lf 106115557187741) (lf 1062977070778040484) (lf 3457325)) (node (lf 14966841503) (lf 1630279) (lf 68726792478821) (lf 3342687)) (node (lf 1333122667527872520) (lf 5839167571) (lf 974899) (lf 131952670539816))) (node (node (lf 9887797121270329483268) (lf 1466419) (lf 1135030266031145164) (lf 3195149)) (node (lf 117658348609682) (lf 7084401006900703232156) (lf 9076843046387410583718) (lf 3277119)) (node (lf 53330676293649) (lf 99135754527527676485861384) (lf 132507057873069) (lf 3359079)) (node (lf 837765199746654370) (lf 1531272257522515988) (lf 1728691) (lf 1736788))) (node (node (lf 5436088337) (lf 1482805) (lf 1585320401457315920) (lf 3375385)) (node (lf 10404368998033204142098) (lf 12819325087) (lf 128108608659657) (lf 3375433)) (node (lf 8338730055520019054755) (lf 5436448837) (lf 1957999) (lf 3457393)) (node (lf 8707709976289488486540) (lf 9076798002144061472918) (lf 1007675) (lf 8707709976289488486540)))) (node (node (node (lf 1335443) (lf 1450033) (lf 1794139) (lf 1720442135784570974)) (node (lf 5704425491) (lf 11585104751532957909018) (lf 15772475619) (lf 3375401)) (node (lf 4228128799) (lf 11953940561512800755716) (lf 16846266603) (lf 3490133)) (node (lf 11745419427) (lf 12396716465226405969936) (lf 13577312605488242360368) (lf 3408255))) (node (node (lf 4899020805) (lf 97318524526761) (lf 14698586269) (lf 3285391)) (node (lf 99516339626117) (lf 139100906021045) (lf 1892455) (lf 3309873)) (node (lf 4362346527) (lf 179227241136199) (lf 62129722662989) (lf 3473761)) (node (lf 32438613270563) (lf 5839151123) (lf 811091) (lf 116560312827956))) (node (node (lf 1302673) (lf 3959840803) (lf 53332690034775) (lf 3244303)) (node (lf 2214764553) (lf 4362592315) (lf 62129454243941) (lf 3440961)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 139104396091621) (lf 3506535)) (node (lf 59926403964941) (lf 119311307415701) (lf 974935) (lf 126459138850916))) (node (node (lf 14026940553) (lf 169328347856916) (lf 12986944728738332016672) (lf 3522841)) (node (lf 120409073885339) (lf 175926223028272) (lf 128108608430249) (lf 3490121)) (node (lf 125906229436579) (lf 5167947789) (lf 62129856897071) (lf 3359091)) (node (lf 3288719399) (lf 48934106603593) (lf 16980598971) (lf 3288719399)))) (node (node (node (lf 4630683653) (lf 62125695688745) (lf 1794259) (lf 1720439936224313406)) (node (lf 1946329093) (lf 138001528610971) (lf 57731139264581) (lf 3506473)) (node (lf 6375596059) (lf 125908377215173) (lf 16040943787) (lf 3424599)) (node (lf 1384489) (lf 114912724066449) (lf 9445818464107210014896) (lf 116558702215196))) (node (node (lf 4899282953) (lf 106114751766697) (lf 15101239453) (lf 3449251)) (node (lf 1237015) (lf 139101174472885) (lf 108203214782563847118569510) (lf 3391797)) (node (lf 4362346525) (lf 15436792007) (lf 62129722466349) (lf 3228003)) (node (lf 10994736881380318601250) (lf 14698602707) (lf 2056439) (lf 1474612))) (node (node (lf 1187857) (lf 12550840499) (lf 6510338079) (lf 3490065)) (node (lf 1261056275651919880) (lf 4228341791) (lf 62129454243881) (lf 3547567)) (node (lf 1335331) (lf 876621) (lf 139104396091565) (lf 3162479)) (node (lf 1351139264859291660) (lf 52232641372183) (lf 2023639) (lf 1884262))) (node (node (lf 1812127763) (lf 846776247694688404) (lf 17248821465) (lf 3277083)) (node (lf 981886983952629915) (lf 17248559295) (lf 132506789159081) (lf 3244363)) (node (lf 125905424130181) (lf 13758931085) (lf 7449927727) (lf 3449251)) (node (lf 7449468971) (lf 5973401673) (lf 208915598884972) (lf 7449468971)))) (node (node (node (lf 13221568645) (lf 62125695672361) (lf 16846151899) (lf 141304224555201)) (node (lf 5704425477) (lf 9224227824150619963546) (lf 1603338648727339076) (lf 3309867)) (node (lf 10671579287) (lf 125907840311429) (lf 1941613) (lf 3211615)) (node (lf 1333091880732508168) (lf 132505178546321) (lf 9445818463007429755056) (lf 109962437656616))) (node (node (lf 24740957921293) (lf 132504104607917) (lf 16980287693) (lf 3547567)) (node (lf 47830836371475) (lf 103915996946589) (lf 131407143297191) (lf 3522869)) (node (lf 53330676293661) (lf 44535120437257) (lf 68726792233005) (lf 3424613)) (node (lf 129204227498147) (lf 1744981) (lf 2056403) (lf 131954281152576))) (node (node (lf 2214731785) (lf 1466531) (lf 123710025195735) (lf 3211543)) (node (lf 32437673631771) (lf 106115691405471) (lf 57731139051561) (lf 3162439)) (node (lf 10699552943005631823907) (lf 1925325) (lf 130307497500845) (lf 3342703)) (node (lf 103915728511141) (lf 9076798002144061571270) (lf 8389615707) (lf 103915728511141))) (node (node (lf 14161191059) (lf 1107989973884518550) (lf 7181475939) (lf 3490077)) (node (lf 10477894764999764770828) (lf 46734412161093) (lf 1925227) (lf 3178833)) (node (lf 125906229436549) (lf 53331750395977) (lf 131957436268718) (lf 3391869)) (node (lf 91277957943850287122169894) (lf 6510288969) (lf 25502392428) (lf 91277957943850287122169894))))) (node (node (node (node (lf 141839281831940) (lf 16040452267) (lf 123159866687700) (lf 1153060609606910140)) (node (lf 1220629) (lf 1531963) (lf 15504023779) (lf 3211559)) (node (lf 10537361557) (lf 55531042086981) (lf 109412288176133265261609002) (lf 3391829)) (node (lf 1324114368627269666) (lf 62127843385361) (lf 62129856946257) (lf 3539325))) (node (node (lf 13221798021) (lf 62125695639569) (lf 16980386011) (lf 3195139)) (node (lf 46732801122309) (lf 139101174472891) (lf 1044961022799544484) (lf 3522861)) (node (lf 1318945) (lf 56630687899719) (lf 59930565189677) (lf 3375457)) (node (lf 1400875) (lf 6107603027) (lf 1007715) (lf 1376296))) (node (node (lf 95118293082253) (lf 3959857203) (lf 1008926177527169180) (lf 3326221)) (node (lf 2214780949) (lf 9298010295745849426076) (lf 9076870068535266164902) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 128106595147913) (lf 139104127639781) (lf 3408231)) (node (lf 1053937981860438178) (lf 12544182333624451366932) (lf 1126035161941164210) (lf 1753174))) (node (node (lf 5436219409) (lf 169328347856916) (lf 12986944728738332016672) (lf 3408153)) (node (lf 10404369013426501148690) (lf 1581121) (lf 128108608659625) (lf 3408201)) (node (lf 95119098552483) (lf 7315529805) (lf 62129856929895) (lf 3482023)) (node (lf 8707709974640019669132) (lf 9076798001593970114710) (lf 8255266875) (lf 8707709974640019669132)))) (node (node (node (lf 10872832132) (lf 26941189365801) (lf 6376087579) (lf 1720442135784570942)) (node (lf 29139004465171) (lf 11585104751532957843482) (lf 15504007331) (lf 3408169)) (node (lf 6375612447) (lf 117111747322053) (lf 15906726059) (lf 3539285)) (node (lf 15503515811) (lf 12396716473473078755344) (lf 13577312604388730732592) (lf 3441023))) (node (node (lf 2751602697) (lf 106114751783085) (lf 16980336797) (lf 3293443)) (node (lf 117110136348821) (lf 103916399599773) (lf 108203214782563847118798918) (lf 3195187)) (node (lf 6509830175) (lf 127008023060679) (lf 62129722662957) (lf 3490145)) (node (lf 58827831877675) (lf 14430150867) (lf 811059) (lf 125356405981236))) (node (node (lf 1433745) (lf 3959840787) (lf 6510338139) (lf 3260687)) (node (lf 5972959241) (lf 4362592303) (lf 57731273498697) (lf 3473729)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 132507057823949) (lf 3178857)) (node (lf 59926672416781) (lf 972894631594852500) (lf 7986798679) (lf 131956697071716))) (node (node (lf 14027202705) (lf 169328347856916) (lf 1585320401054597152) (lf 3162395)) (node (lf 120409073901723) (lf 175926223028256) (lf 132506789388489) (lf 3539273)) (node (lf 95119098552453) (lf 1712333) (lf 7584210991) (lf 3391859)) (node (lf 4228259887) (lf 5973401685) (lf 16846250171) (lf 4228259887)))) (node (node (node (lf 9592613174099549683717) (lf 62126769446959) (lf 2056411) (lf 14093861976347205419070)) (node (lf 3557007381) (lf 7010609527555859234970) (lf 59930430971973) (lf 3522857)) (node (lf 4228112407) (lf 117111478853765) (lf 15772442795) (lf 3490135)) (node (lf 26940786663433) (lf 132506252353741) (lf 8892402629997261095088) (lf 1277980))) (node (node (lf 9740205152083120300036) (lf 97318390276241) (lf 16980385997) (lf 3457285)) (node (lf 2080563219) (lf 106115557073053) (lf 108203214782563297027211302) (lf 3424565)) (node (lf 6509830173) (lf 1646665) (lf 68726792429645) (lf 3309923)) (node (lf 96218878664867) (lf 14430134419) (lf 2023651) (lf 1523770))) (node (node (lf 2214731789) (lf 12148170915) (lf 6376087639) (lf 3358995)) (node (lf 1261056276323024904) (lf 11732417495893935505438) (lf 57731273269289) (lf 3178821)) (node (lf 2886000675) (lf 876635) (lf 132507057627309) (lf 3211631)) (node (lf 1351139265060642828) (lf 103367511432038939215151174) (lf 2056315) (lf 1966192))) (node (node (lf 3422740499) (lf 1564823) (lf 9445746397715736690848) (lf 3326235)) (node (lf 1286173) (lf 17248559265) (lf 1049465172316979368) (lf 3260747)) (node (lf 99517413499013) (lf 1941709) (lf 13503521126143666995246) (lf 3187075)) (node (lf 4228243495) (lf 53332287332425) (lf 208915598884972) (lf 4228243495)))) (node (node (node (lf 10000375941) (lf 35737416605713) (lf 14967070875) (lf 141303419248833)) (node (lf 5704687637) (lf 9224218816401005428890) (lf 1603340847750594628) (lf 3326251)) (node (lf 12819095707) (lf 125908377182341) (lf 62129722712165) (lf 3244383)) (node (lf 1333122667527872550) (lf 132506252353681) (lf 1007735) (lf 116559507521576))) (node (node (lf 24740957888517) (lf 132503030833297) (lf 14295867549) (lf 3178761)) (node (lf 1252047977422446610) (lf 139100905971885) (lf 9076870068535266394310) (lf 3359035)) (node (lf 4362346513) (lf 99135754527527676485877828) (lf 110016824881924623630434348) (lf 3457381)) (node (lf 129205167038635) (lf 48933972369477) (lf 2056371) (lf 1572928))) (node (node (lf 3288473609) (lf 1466515) (lf 123710025162911) (lf 3227927)) (node (lf 32437539397651) (lf 12953575599) (lf 62129453998121) (lf 3211591)) (node (lf 11208532131) (lf 1925339) (lf 139104127393965) (lf 3375473)) (node (lf 130304007577765) (lf 8191327264458147414166) (lf 8389615675) (lf 130304007577765))) (node (node (lf 10403111059) (lf 1581237) (lf 6778806307) (lf 3522845)) (node (lf 1279039888305635348) (lf 55530505183301) (lf 7449976939) (lf 3211601)) (node (lf 6641602578041397330052) (lf 62127843418185) (lf 131957436235950) (lf 3416479)) (node (lf 12819243183) (lf 123709622509781) (lf 16980598973) (lf 12819243183))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 123159866687688) (lf 7986733119)) (node (lf 1946329107) (lf 34638576050203) (lf 15772459235) (lf 3227943)) (node (lf 6936696433977169445004) (lf 55531042021381) (lf 16040960235) (lf 3424597)) (node (lf 127004935774371) (lf 62128917192721) (lf 13577312605488510992432) (lf 3359103))) (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 15101288605) (lf 3227907)) (node (lf 99516339626131) (lf 103916399665325) (lf 1062975421309026468) (lf 3359023)) (node (lf 2214846493) (lf 179226167279687) (lf 68726792478765) (lf 3408225)) (node (lf 25841543503907) (lf 5704933395) (lf 1007699) (lf 138549740404776))) (node (node (lf 112711552966797) (lf 3557187619) (lf 1135026967093543068) (lf 3162383)) (node (lf 2214780937) (lf 1564735) (lf 9076870067985174806694) (lf 3375425)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 130307900350637) (lf 3424615)) (node (lf 1053944579064422562) (lf 1531270608053633044) (lf 2023543) (lf 131956428636256))) (node (node (lf 82209907429036952849055752) (lf 20669964338) (lf 1585320401457315872) (lf 3424537)) (node (lf 102815008792731) (lf 35738356162593) (lf 132506789404873) (lf 3424585)) (node (lf 99517413499043) (lf 5436448781) (lf 7584211051) (lf 3506545)) (node (lf 8707709976289488437388) (lf 1777753) (lf 16980599019) (lf 8707709976289488437388)))) (node (node (node (lf 4630585349) (lf 35737416622125) (lf 12765696389844703002650) (lf 1720442135784439870)) (node (lf 46731190509587) (lf 11585104749883086422042) (lf 15772442787) (lf 3424553)) (node (lf 2080595991) (lf 125907840344261) (lf 16040943843) (lf 3359063)) (node (lf 15503581351) (lf 123709085556937) (lf 132507192107217) (lf 3506559))) (node (node (lf 4899086345) (lf 132503030849709) (lf 15101239501) (lf 3326211)) (node (lf 117110136283269) (lf 139100906021037) (lf 108203214782563847118798886) (lf 3227955)) (node (lf 53330676293663) (lf 14362935495) (lf 68727060930637) (lf 3514795)) (node (lf 32438747488291) (lf 14698586323) (lf 679987) (lf 126455917625396))) (node (node (lf 1433759) (lf 11289668610479358230546) (lf 6510338135) (lf 3293455)) (node (lf 1261025489326342152) (lf 4362592287) (lf 57731273498665) (lf 3506497)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 132507057823917) (lf 3441003)) (node (lf 1351139265060642858) (lf 1761367) (lf 16577781975) (lf 1867876))) (node (node (lf 7674638256168252833928) (lf 20669964308) (lf 15101321425) (lf 3195163)) (node (lf 120409073868947) (lf 1441187619047604256) (lf 132506789388457) (lf 3162443)) (node (lf 125905692598437) (lf 1679557) (lf 7449960551) (lf 3424627)) (node (lf 7449485359) (lf 53332287348809) (lf 16846119099) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 35737416605737) (lf 1794203) (lf 141304224686305)) (node (lf 5704491029) (lf 9224227824150620029098) (lf 13134568226422340206660) (lf 3195179)) (node (lf 6375596055) (lf 125907571875973) (lf 16846250155) (lf 3359067)) (node (lf 57727112241161) (lf 132506252353737) (lf 9445818464107209818288) (lf 94569274638376))) (node (node (lf 110510650499205) (lf 132503030833321) (lf 15101173917) (lf 3482023)) (node (lf 5838659603) (lf 139101174472877) (lf 135805726957799) (lf 3473717)) (node (lf 35736342732817) (lf 44535120453701) (lf 68726792429613) (lf 3375461)) (node (lf 102816082665643) (lf 14698569875) (lf 2023635) (lf 125357211287616))) (node (node (lf 3288473613) (lf 12148170899) (lf 6376054815) (lf 3490067)) (node (lf 1261056276323008520) (lf 12953575611) (lf 62129454227529) (lf 3227973)) (node (lf 3422871587) (lf 181426532859980) (lf 139104127590605) (lf 3285391)) (node (lf 103915460059301) (lf 103367511432038939215151126) (lf 1024123) (lf 2064508))) (node (node (lf 82814444134824463330082835) (lf 1368215) (lf 1859683) (lf 3391773)) (node (lf 15944730714125) (lf 9445602264933595480224) (lf 1080992019110232232) (lf 3293515)) (node (lf 125906229502117) (lf 1679501) (lf 132507192090855) (lf 3219847)) (node (lf 7449468967) (lf 6510288981) (lf 25502392442) (lf 7449468967)))) (node (node (node (lf 13221601413) (lf 62126769446957) (lf 14698569883) (lf 141303352131776)) (node (lf 29139004465157) (lf 9224227823600260169882) (lf 1603340847951945796) (lf 3391789)) (node (lf 14966579355) (lf 954875284611965060) (lf 68727060930667) (lf 3277151)) (node (lf 1333122667058085896) (lf 1008921229187940496) (lf 974947) (lf 125355600674856))) (node (node (lf 42334217805837) (lf 132504104607913) (lf 16980287645) (lf 3326217)) (node (lf 14429642899) (lf 139100905971869) (lf 9076870068535266394278) (lf 3391803)) (node (lf 6509830161) (lf 99135754527523827993837576) (lf 132507057873125) (lf 3506533)) (node (lf 129205167055019) (lf 46734814781461) (lf 1859795) (lf 1638472))) (node (node (lf 5435957257) (lf 12550824099) (lf 123160269373598) (lf 3277079)) (node (lf 50031738724379) (lf 12953575583) (lf 13282160193960349040712) (lf 3227975)) (node (lf 11476967587) (lf 15705260236) (lf 9298240007368015970476) (lf 3408241)) (node (lf 6936768500368374268044) (lf 9076798002144061571222) (lf 1007723) (lf 6936768500368374268044))) (node (node (lf 14161207443) (lf 1482921) (lf 7181492323) (lf 3178785)) (node (lf 1279038238836817932) (lf 55531042054213) (lf 7315742763) (lf 3293521)) (node (lf 1368103) (lf 62128917192781) (lf 131407344877742) (lf 3441021)) (node (lf 16040468655) (lf 119311441764553) (lf 17249050861) (lf 16040468655))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193630685870426182c2c38119044a0b5632682d4906b11641ab88350e35189631280048d7f1afc3be878a92af138425e46bd8f121af24aac48902c5254e2d68498900f08d4028423d8f12201a117c23d045e01424a8c1b9052d1d562f682968c4f038c00286270ce11bc61ab85750de21ddc3aa469788920f6a337c7770cde1a5c07180030361253e1ba837703c525362fb894b8ffe09ba444c8890bed252612c82ad1289251e12c89458bda06f414b494386da0dd42cb49418a9e12a249fc45708aa20da44ac89500910cde231833707a9225632387750cfd0f8e051889487bb0f742db83e28eaf175c2fb46c38b9e0cb41f1464d8d86012214dc7570c990a5614d85bd052924f620a8417053124ee135869103390efe2d583bf093524e61d183c2926f175c35a49358b32166c1ba850706bd24ce209841107b524c61b7836d068d20562b18814925f0b7c16e8050925b240c31982669243248424e492b8b3e1262494c25905460a62493c3a307b1249627684a09247168c2d08914912b09a435ac6b5112a17da490c2f906a1247e24284870afd247628981c4923705940dc81de923306e40b1444b8752112c1ea49178efe17ca426c5d70c1d18863ba862100091b5e3b886d68e27119c4268712916316ec302841311612456134891390120f0a488c6d105d91be637c8356921f1acc067490d84a60a9c139490b82fe09ea484c0d511820bc2483c6b304d12416394846c920716a42d685f90e7a1262480c5a70785125e17f849691ff09ac2d783c290a711241f2469190a61a4247ec5f9111322241e148fb8bea209c2c648f9864a12c247bc239045a01420a6c14d009123d609a846c90b717cc39ec85b0e7923361fd88e090ab0fec466466990aa19a2335c5290be9199e3b986668c7718ec33546498c920122479c6a90dc923c6122826584ca1acc06b48ef88f212b231bc6370d2123b602486fb0eea191a475c7ef03451a3e3b9868e91d305dc13948e789c2128a472c0971199238e0d182ef0fdf1fbc34748e1870211b2379c6f306ad237e09982ec905720ac469449788f2125a46ec2ff09ae127a46dc027034523661fb814101a1235e24d85ab0789234e1fa88d291ab0bfc42548d385fe0f22466c1351199234617c83c8919f0fe4466c03301ad232e04e83c4919308fc2cd46f58632129a315c3570c561bd2463c04703cd231639786688fcb121c3f248c3862e1292460c7ef0ccd18ce35a86b70c6618dc3bf873d11750cf62c5833d0ac60c8c26348bf890a173c19684e3098522f63f982ea917712642d285f4917318141b78874916f050441785f4916b0274137470f8f121c3a459c25905ae0a62458c3750a1a0d7a457c079082e03c2361c64d0eae1b0a456c4850626138c25248ab82e60c7425248a98a821642453c45b07660f6a452c7ff1131228e29f88a1890e1282377c24104620142311c6230dde0d5a44fc569089e184244ec24504cd226e3bb86249133175c2fa48978ffe17d244ac7730efd0826283857b0412081414b48938b7e130a02ec05d00b60bba20ec11f083a117a448c3a307ad223e04e83f90c2709a42d783c48c23184c2ce8610911b178c144488b8b4616a430747eb8fd6099a444c77f0e0f1dcc38348878b5217da442c67b00a2220e07382e3053119ee0db867a91031a840e8487f8626128243ec32d07c921ee24484a290f31bc41ab467b85c20a5a31cc6390cf50b6e0dc829c85b30b6416d4877889e183a115c22b00a121d62f385e906bd21ce40483c490e32024136486f8ad212ba436c485094121ae15e816704e519de3be867690d30bc441fc83f04dd219e2a584a290cb0cb42e783e090c7175c29b85f490c317742fb485f8b4e17da42ec5b5094521460ea88510be9216e3b2878090b309ac3f5849a85b70b6c02848578e7a1d9438448558e5e1e0a429c6370d6d19f631d867c90a31e04351c7650d45213e3af87398efa1ce2426c6330e51212e1d183c49093196c3bb866e908f1b2434fc77d0d3d211635a87730d4120ae236870590561c12421c5590c092106132883f8d521b2241ec7770d2d1fe63fc86768e771dcc39d483b847e166232cc7750cb120e64108724906f01241ab8649106b1ddc37848338da20bc2418c2f9079920be3f982f08e5b1cbc396482d88ce1dee3bd882b8efa1c9a414c3ad07c1209e3f8875e904b20843ae480d85de1e1e40687868e8f1dcc3a348238276119a410c7890f0d207e3a387730f1920762f585c4903715a42c34819889e119a40bc13305e12056224860a90271e34408c7730e25203e0a082ee901b1e2436346bb8c761aea405c3ad07b51ace359877d0cc91dae2d885f70ed61e243bc48098e161ae2403c76b0b6118f602480350c8e1dd431e4805815a09ca328c6e10c63012431886509007153c0bb84a2900309142fc82690fff1f7c3bf470b8c721c2a3fec24504d1071e0f381e302be071a3fdc7f305d91fe63be86c88fef0bb43fac5f70fe71b243f8c77d0ef51d0e3c487428fdf1dcc36547ed800a012431287770c9118a600286278c52189a3f5c6b70fd31d9439e46d18c761b423f3c77d0e091f96212843506bd1f8e00283570c4e1dc437947e1856618123efc6330d691f762ee85f48d531df4359414d8c8e1dd43544147829a051c02847db86fe11b23ecc21f05d5) (ReplayFast.packedGroup 6 0x1942520c5a1130519463288326898b0dbc26240938052024c06b49bf8a4a26fa51fc25b04ba00323f6c0b9016e1fb251ec313094a28ee2df83cc947322644138586946f1dfc2fd4a2b8cce1ca242dca2b0a6e216a51ac5cb089e182a519c529146317d4517c7ff04cd266e2e5870f10420f544cd860a945b27443ff8860945714dc24c4a2982ee250233ac489100513fe145807305120a2c27f80e30cea1be2513c0970266233a512c3a5144728442fb4a218a62086c47d4a1f817e0ed4432484b87da212a384c6810e11205e111881684ab095c12a800c943b0fb449c4a1b81b6049c07e4a198dce1dfa50bc3f7078520be41785f6942b0edc12b85c4942700fc41b4a118efe1c1c1e04a0f842e22da506c485100527ee04289fa8213042408b84668caf092c23e8656849b09341d38656941707dc0f7819c941304240694a0783de1bc2502c185033d280e379847d0c51280610882cd05d520f641e864893ff139c4fec5d1091a063425f46ab8e721f9c18388d684531aac11449fb82ee274a4fcc5710c1927de110813d05e127d6087828a93e7233c06b83c900520c2a4f8c47d093127be24284e309451e5e10f879693db00bc06b487d8b9e21f24f5c565095927a609e862c93cf269406a49e58912129a4f1c4ed063d271e28181b0934b26940d0452b8a3a271c29586e891db23b41c449e182820bb24efc22305d5277610c81a293b700b409880d693b3155c1af49d7858e242a4eac13b05d9274e12882728e5f0d8c1e446238df2188c31786d504961cbc18549b78052068a164c12b05920bb2085c5e3021626dc06849d1813a1ff24e7c3a5089a103a4e6c3a3074e226e44d80bc936f178c08b89b6821b19244b186248217042c086860e912b22540a243bf84960efa4e5c5e308a626da1dfc47d077e08f24e4c5e305a215b430649c78a3a127c18286e8938b178c11e49c38d0e06124e0c5690b92182a28ec51d137f11ec24c49bd816603424ddc3a507850bce179827a9373159c28e8586936f0b4c3074925861e24924dac30f09c612824d9c5cb0f89209641285869363088c4be49af8df202e431849ad859625124d5c2cb11bd184e24d87410e7e1aec3858612816b22d435b86a30d7225940ea81cf007e00f405a49a992d61a344d3c6a904dd26960bf8647816609ea05ac09d048a06ac0d481ad0de61be43148631074e037405a864692e30fe44b849a3916a1acc46749a1813a267e3fe86a90d92267616582ec930b26141f046838b921a0a4cdc3230ac612f24ccc6c710421842341c6df0e920c9c13584ad0d061ada4cbc2cd059e18b24cac7390935264e36388211311264623c84cf093126361c586230df5239604b898d11c9263e19f849b0e721b924c6c6650fce234a4c5c5570a8a0d7a4c4c5e3059621da4adc2230282256c17749878e5a119a427c84f0b0d2616060845f07b51d9e396876693070fdc04b83c292b71b3c396895a93030c5c250497f897a130c103c2070af5204e305881307a925f62f182cb12f70bac3c3897492f31b24354889c92ef1ce43af881a90ef172c43b49758b9215a430649738c5a1b7c19447618dce1d824b8c4db05fe235a4b7c44d08a620da4b6c02d027e035a4b5c03309ba068a4b4c5cf0992137425e832d0f7d259e0d5848102b5259610c803b03a9258e1d383c292c302ac053800c92bf0274134495d87be0ecc1af495b828223861fb88e0928b085c1754879826a0fdc43c88e4910b06a43f6430186020f2243cc3810cce2412400c21b0b191e262c6868f0ec11df6283857a86e312942518371063d1dde0d5888c8eeb230406b406780760e0c03341df855a01140ef477383721d541af477184c225141af476f84c224f421e80e906be17b414c476d873201ba3b2c3dd07be173c1984763890e17123a9c26104be00323a7c0eb0bde24a23a4c247049218a2076c5ef01da22ca38bc5ef0e2e0a6239ac0e705c60a52116c2a1045a08e4390473388f608f2397c47d04791c8616c805101ce0a5238cc25f053913162dd83cc898313042da84c48e2f03bc006471583c61bfe2a1835e8def0ab444246c58bba2002317c6c50c5d1a76362869c8ceb1b1433a46618d8a1982322c6c50c8918fe362863e86af1c841ab40498e420122002c72100091bae39086fe849f1dc412746558ee21952343c7710d0d19763b8865c8dbf1dc436f464f8eee193a374c77710f118963bb86248c871ddc32146358eea18d236dc7750ea519b63ba866c8da71dd436d46958da61a52352c6d30d4916c63b985b08dcf1dcc37346578efa195a329c77d0ca5191e397864680cf1cbc03346af8e5e1c52356c72f0dd5192e3b2864a802b1d9400a46a78eca1d8a341c7650e911a063b286e8881f1e2420741fb8f1207ea0adc78902b501de3c480768b631dbc2d846578eda16c2282c74f0a09120e39a84828cab1ccc241440f8e2e103a329c719081d0d5e37b8356849f1abc127464f8d5a093a0fdc6a703f5056e340815a8c971a0c0ad40778caa01da323c65700ed019e32980668093193c02446358c8e0122316c64b0091005631a8014800b18b4002462f8c5e001219bc3ef066d221612c888491cb0fd4472492985ae24a233dc2590cf521ae12a886a923b081448e48af820a22ba4acc5cf065a12f214dc29b0091226e002889b0cb5)) (q (ReplayFast.packedGroup 6 0x2416d8047008a0d7c2f686f6965f113c5494b2d8aba15241af471583c6155438a47d18ab60d7a3d3c79f0f4e1e8c57287a08f9b2cb43e887cb09a61f323e8c4cf09b21f42596c79f0f46132c3d04b2b8e320d7a594c00905b60ab4593c43d0ee52c96294849e96470254099886896430dd43024753813e1d22359c0950d650b6e15680eb0bde1d4c16d46ab81361aaa4b1c08b12c51a163428184945f28bc44c4b1f83821c62571c7df15c52296452826e90a314dc4284b1d8c1e07e4305413f827e00b406a4b1b848a28bc43048ff8fce23fa4f1c4a709460dbc4f147198bda1c6258cc53f09452c5e2f780eb05311d562868754962b15043024b1380e202f232fc29b0cbe02f2549c9e115261b1a588c6bb154d2c3e29a85fa92330bb436386c910421aa430685a304cd059612f848d02ca2462586c4db034504e6208813894cb1d0424d46ff8aaa1bfa51dc1bd0a8615dc28c498581460e8c1f48914912328ec2504031844a00c219bc5cb1309018e2eb85f70ef2208451a83e90e1e0e8c2e5844f07aa1dfc38383c10f061cb419b887703f2224408a846708c6018c31686df06520d8c31a86fb0ad20e2a19cc4d1067120562e78814903f172440f403189ba00c24c2c44f14c9204e2e588128273174c4c240678272019a390c2a30e411dce12f8772846f155411b4a258bb628924b3c24b12cd03be2f780ee892f133424b48e7890a239a4e7c5e1139d26d624289b4924b15344924aff8ba62bfa564c4e715912b2e2a58aca8edb01143b648d18b6a152c46884a093d70e941d3862f0dc21be419389ea906302144184b0b837a0a72584c31307992c1e2a48604960b2304068490787e6241a38bc7c3075a1f12101c479099a1262077c0ef04c2002c003835d0e2e080c14e4a4b8312174452541e78ab2079a581c2ff0789290e227844d1485228618984f11141292e2728a4a960305cc18e84a895bf14b456f4aff876a02fc1f24afd8706050c23648f9899a11e447c4afb87060d0a282c2fd06061f8a0d6c565035a141257cc3b90b892bde455848715eb10f4579c42b06bd2bc6289829e95df146c250411b8a62226203ec07d0235209e2948587104e17ca40ac32d12b220541ed4aed8b920b342b9860c951304ec5444ac18bae14a45604aeb8a5228e2574c09711112b9e2f5825305560a62572c529146e2b82571c77f10c5080e10181c495c314a456fc47909961262544ca8908cd2b7623c84cb095d2b6e15582b30f6a0b2c3de4ad98ba6113c3e24ad782822b4a08dc11b01850c8604c802b01ad006e00d8320954b0fe426d8aa4900f07f440346af8fce1ce446b46218d521fc4310826687df0c942e583ef089e1abc2d285ab10252b562a8854106bd2b4e01983fb01ad2b4648085f2959f0aec40249538492254a501c44d08cd11ee23d8a028c4316a42fa41ed8c421b54184411983da11b42338065023218b2343c6870c592b360f781eb095d2b2e270886c941b13845064ac98aee122c4ac48c78aee122c25f4237846e231a563c6d30df52b162ec85270be92b0e0a082f09583132c5594abf8a52226250bc3f7110d217e3f887e710be285a55ec56f106d2aee0a083f708cd2ae60a0887701aa18ec3c848398c1e20e42334825904a183255bc08b0136189255ac085019d2ace4ba856910492ac63f8868c9557176c2258aab0bed2abe2ed85f6955b08840a182f095571fc4388490f921e09ba554c09502662a32553c26f04ce02643a44953811209a2489c95304cd221e04e88870f0a1dfc35d870711fd221e04e88870bee257c2d38912954b0bfc3094a378e7628da551c4d903392a8636486a911692a7e35d88b4953b0b3416788369537147c2ec85f4953315b42b38836952f02741e14a958bae20b641685f6952720844264a9185da230406a477b8ef617da547c13508cd2a3606b89a7934e1992545c52311311c261e4870906852a2652e8726950f02744a587568ec3175c3fa403180620e1454287610b15207e2b482cd030625d440f84b2950b1344192834091df132c2e4856911dd2a0e17689f7132d2a0612d85d1031a09ea53fc47910b529f61c0846a94f721044f04a7992ea1694256483390661cc2382c70508cd298653084a094ef18d4320804094e7177c5394a7587460f5210ac2cd042a0bba539c5e1106d29c624585c494df17843054a6d8b5612724d1c09d134515fe2cd859103fe15fa535c09510a929a64c386ce94cf119c04a87310d7609ba532c3f113c21b1c387882107ae169c43b4a6386de2986012831e920f241c0684a5f8a5a161a52ec7e70785296e04a826e8e9711e440d875f0e721262359c26f0d662152357c4ad0e961d1c357878d07aa169c51a482b87f60e0404b8135105529662f3860494af086c4b54a55814609ba309c09d0c25294e11e86b094a304d4068472b8a96181445c85b909411a06340872a949f088c4b54a4d82d205e40064a4b890a130a475c8eb05e1292636889e090cf13bc43348d3825e0bb236ec6dd064d215e17f84db11a6215c24f4a45840229124a8c25f12a1291e13080e9053129160b081c486731b1c36586cd0e86199c35384ad01ae0ce42c5488f8d521f9c44748738fce190e04b8a1c8c27184c2d685ab10e609aa088c0fd0202044402186430c91290e19386df0de5194625784ad0306) (ReplayFast.packedGroup 6 0x171235ac5cb0d69201e3eb83bb0f8a1efc1ff843102711fae24585ed14751db63b6832d0fd51fce47982668d6b1f1435a83bb0b92168c2e387d708621e6c3e4809504d21ae446288550f7e0ffc09c47eb905209dc26147cb8b3e1faa35ac7c30d6a1eb63e483f7013a248a3b9c6b90e162a5a35ac6b50fae1dcc3de861b0f5a1f2c3d447ad8d6a1f5c04e85cb0f8a17243e985a10b46171c13586b90d6e201c38587e904361eb43ea87cf0fe62b2c1fc82f91195201e35a87d70b961f142e487d30b42171c35c86b70e1618dc3f487ad0f9e1fcc1fc896b11961f5417c8aca8fe71f3c3e287d30f7e1e74196840109c606344538a1f001a262c18b886c8f5b167c2e38aa50f7e1eb43ea87eb8a5a1f3626c84988f970adc3e3c435084a0d7c3e0c5e7160d1eee03980e3109202f23d6c32d08022b2445387ad06de0d7a3dcc5a10b4602744af83f90d721f7c385877f078a226417c8aee8d6b16742d186b512bd1ede188838f068d1dce3d387728f5b139c1cb83468ee71dcc3eb8435084a10c421c87ac8f630fe43df47ad8b9617243e987c50f860d7c3ca809d0f5a248c3ea83f915921efa3d7c09d07f2248a3b9c7730f911eb62d180951082205a3b9c5cb0b92171c230877307ce0fec1fb81398fa61f1438b87c30f7e0cb409c47a78b461e8e49b82668f4316743cfc82d0bee181c3fd41238bda0d7420e845f0246096414c479d8fa61f143df88bf0f9d1e6e3e1879992361e523b9c1410b46099c35c87df0e5a1b2c4f0860708cd1db62df832d07fe04e609c880a8ecf0bfc4654753801e18f239ac62f0dc1110e10f84428e3314bc2fd46878ea609ba0c2c68703091bde2d389c08aab0504111883314f9150e0b5817b09f30ec400644cb8ad2134c10d84438a6228e21a2c58d0ece29f216dc47d02b50a4e312856d0d0909e62eb882e846b05dc486422d84f2131a115c5d3101507f63f98898830f1fac4c841638a5a2b7c265884e820714b410f881a808f0bac3f988628013040c156800905b606e40238b3503fa097c39a822b09f21f3422182c712a216e41a2820b030e059c0f281630a3605fc3ea8235045a1d743a187d30f9e172456e42358b0e08b62b487d2830f277c15681b9008e07f439a84f9030e0d141058443058e25442ea800905b62cd411587cd0526155421b8543045a08d42fb87850d761a5413780cb034515563cf88070f4108d611a87ac845b20bc1164235846a1eba116c7b70f7208b43dd4345855a06e41a245438f821ec450b87c689f308bc2aa81e288870ab402381b90e6a08ac4ef800905b62cd40c382ad0886146c0f1820b164e1edc3dc8ac10f75110e3e685f115c21e9a1a2c94f03f908b6294897683fb0ab400482db0372011c1af8773091e1c642f680e7045a078c28c822f03fa040c2be422d855a011c0dc800905b60d7c38c80e7045608b41a281870f310d16116834508860ab400482db0372011c59a84d9030e1eda221c345045a146c156800905b61dcc16389df0372011c59a844302062acc3dc444380120b6c15682d70ee50d16116800905b60d7c2a182ad0ee60b5c3dd422d80120b6c1af85430faa002416d835f0a860ab402381b90e32039c1158b3513be08b408185f10f4d08b615680470372002416d835f0e32039c1158b350a86040c3e689df05ca146c3b982c7156622ec3e541ff89b20c1c592410382ca040c3d241dd865a2be2081c2ad0372002416d8047166a1f3c15681b90e6a040c11787d513be0a4c156800905b606e412f848d031a058c2e8810303ba08b439a822f041624ac1af81ff098e0cb421b87c30f8a018c3e4422d855a06e439a8103045e097c246818d02c60774105829300120b6c0238b35030e05944ef84f913fa07fc4a382c70f9e0d14294892b04590d1659387ba845b1e7c3ce87a30f3628dc46e4103845a06e400482db055a253c0818b2a845b06e402382ad03c617440c6848d13be17c4149800905b6253c221835f0bda141c37b89fd098e08b41a2876c845b0ab400482db0372011c59a81650e2a253c1af81e30a0e13e44fe41878372002416d82ad045a0b5c0c34443929e110a495c4d90a5217b44a38519058e158c2c385d70ebe209439c892a93bf011c0dc800905b60ab44ef86ff03c61cd411749df80120b6c4ef8b2d0fad25de26c89771321277e4ef87d68d2f1d0c41088ef13820c8c34b41ff83fe15ea4efc2ad0372011c0f1822d0bd610e430f86049387270c4cb4293887e1f5c0dc8047055a277c0f1851b00120b6c14981650e2a2ca43d28b35058e1f3c3ea88bb05ae1ef24efc1b905262ca41638165008e1e9421f82ad00120b6c59a822d16620474117891b0f9e1ef43ea8b39117713644ef86c90e721fc445d4b278bae2bae3fa82ea923710fc3eb4187929e1dca0b2c18702c9201e105822f0f4608d62b48aea8457246c11a822a85270ab4149800905b62c9a149c047055a2cc408e8293100e246a149c047055a10fc59882931666002416d81b9166a2cdc59cc7cf0faa14a43eb4b37887e0b5c16387d70f4e1f34570c7d50fa62ace2eb897515661e2c111873915c21eda59ac1690fa20792599c25f03720ab414b829d023a011c00482db045e1c5237ac1690ab61bd23c4c96b07021e2243bc5d710ed2cc60dc800905b60ab438c843d06bd1f462a387d0808f))) (q (q (ReplayFast.packedGroup 6 0xfdc0a0846d06f20194097882314060bbc3d485530b0221ac0d381d184fe1e920d3c20b042223945398b770f9d04fe19d886a808304fc30f87d507ba1ea410f80f502820bbc1fb81410d9e1cb43ed8a030d921f9c34f86c71042087c097846d070e2d9c5b685d50b4e177c4b1860507861be428d809b0c8a18bc02081a703a10f763e08840827f04fc13f8b74827f1e9409f8a490e6104fe5ba89e10d8e208436586670d1e0f740a083f714061604097846d027e085c110876510d62de43e7413f93c21b2c1fb814108ce113c3e2844908da04bc5ba86c71042199c34783dd0f7e280c2c089f90f9e2de4435802d027e068c0cd80b30992133c0bf87d30b9e0cb4449887c96f30d8c1b28a6c93f3278436583f70282119c227846d025e2dd436388210cce1a3c1ee86c90d3e280c2c084910eca27e4435896d005a04fc04d808b033605fc3ce8181113527e61b3836503a921ae1c586fd0df61ba431a85df13f11d963df84ed0f52200c243884087bb05041fb833500662b5c20480d5010a02cc4e98467066a112422787c507ba1d9419883b5088221ac59587a90f9e085c5864b778c1a158c2ca84e1166a1f4a088c0970cca199c33b87e70d9604041e482f105da28044fb801106d6085c0884b7596e61eca3b3c5d30ecd07d60fa84ae8c7f1ae43858a1c806b0fdc1e4846d01ae017c397833b071600d431f870096e704643de4b6d8c1a2db43074b718ec22782001c3f7021a000c40c80bc927b00a406b483f842e20fc17447d993a20b2c3ef86cb0fb1089e590893d088905360a6822696df0c141e44b6d88a62a625b5c8ff0e4d234e398846c91970c1c46541198f921f0c1fb809d028223fc36486650e4e234c4f082f111b2119c08c844f0cba02f4048c2490121150e18988ad0a860f3235fc6bf111929e62b48743104229e2419c487106510765718266853f107414f4b618efe29b639d870714da0f02097c453025d0296052830716d6050e40483c8812302445b0406582860bbc032846c96d7029413541638ad2058a08ec297023a0a7209dc13b0ff52da621487b689530c5c2544b498ad22d225b3ca9914e618325b2c6110c1e178454c411d823a03c24ccc2230ad226641774b6384c203a4585835e96c30e9c48a4b5f88da016407d4b41889e2d02435c86b02ea00325aec05f08d904de110813705dd2cc62eb8b308ff71fec3ab4b5b842e011a39ac73506512b061308ac096b31f4c5abc4d50f7d2d56129881c96a705fc2604b51860e126a5a7c0e9148e16ec0414b4d82f605ac0064ac1876a2b025a5c3e90f852d263a18821095e16944e046f78dee0f5a5a3c2b10c0a1d544204b458f520abc49585490f592d0e243851896830fa4411419183220bb208ac11507ad0ee620f83b8967f10f4156894715e52a0e3c28756825328040948a82898b13141af48618fe2218259ec78b16771fc43ab416184b2058259bc83f05d916c62d886c080c7018c3eb49f584ba27d259ac60d15da15bc4b7492b8bd624aa47fc6a911fd064636386c910421aa4445826682c305840c84b338a9613b4251416184f6058414b419184f60a5c10081909663113c09d882c9273085c178483d814624e20d8c83d036104a609481370c59234e16788d294eb113c53a46878d0e099a596c62d132e0844177412f825e119a595cacb0a960c7c01288e6901b2b6c15e82ab0f521ed410b880d13112ca62f58604964f1cf424f47ef8de228043f78a0a963b2c74378860a93270b2c4c989d4964b1ea457cc21710d10f8e05185d707c616bc444418f8ba2063c170827a95df1aec570c89d0f6927d61da80bf0106107457f44ff93ea13fa3cfc1410b3a0fdc3cf476784ba0ed405f8767010524163838379120929c62f38a709237123448d4adf803200941a54add815202bc0064ac181d2020a559c023094929ee15b88429477008c2534a37891a131a517c25d100d14ce299803f03a90906120859a94230c744efc179094d1bfe37f87a893af153429f835e937b21043ca4977931627ba495c2af0c0901b60368592924710bc1af491b831a130a479c7630f6d237617589d7033522ee21a86b491570b2c3da48558a962b2c53188e6909f28443ab48498a3628ba3ddc10f0f752106216844106bd20ce2a284a689cb139424288ab147e1712403c3b50b891ede18c835e8f5f24941af47ad964210a41af47a7843e2b0a325c1810c951e8605988288ecf10741ef455b8ab605e418d84a88d6b24f41af44eb8b8e1ad43d285c90fa6172c3e284eb0f6e1efc3d687d70b42168c3d083f912be1ae438587670f9e13943d347a18f5a1f5c27585a30f861e8449b82688f4302543b6c4330f2913ae3d687d70f92172c3e285c90fa61ad43d285c7142e1f0c27587ad0fae1ad43d282810f7a05043d044eb8f920f9c1fd87bf09d61db23d6c8070b8e1ad43d285c90fa6172c3e287ad0f6e1ebc3df47b7831213ac2008a1f065a229c261848b091a0d7c3db800c8f5b1eb4403c7c308621f2435a87a505021ef40a088070f6a25e44ce48078b8e17242e585f10f86201c3e483fb04b220cc04a879a90671ad43d282810f7a05042e487d30312168c2e38a7b04d20b1c35c827b118a26f2417c43f0f291ee6214843b06bd1e9e24287b88d6b1e9c35a481b9592139c196880b126210441af441b8836) (ReplayFast.packedGroup 6 0x162c1b283888e03030402840ff807e03fa37ec4390f2916260d087d68b0b04cc04b80d083432a1c0d04583843e22f408d41a18342110e13f87b283431f5c54381a086c32c5c19ec43706bd06863eb87d50f4a110c0d085d70c82088c09784610f661f4c3ca848501960bac36386c90d961b3441087f10dce1a9c306811b0f5205dc15d89d31132258428d85850b0627bc25387bf05f217440c683f90679032e3e984850f66175c320879504460b1c16582cd059e1ed43fa82530552046c29885d1162e1de43c287810da21a9c4fb82f10c621c0406584c90b120d841af85ed0eaa291c5a684a28b13137426483890b12158c3048a9912d20e943e283ed1335032e3bf87070f0a1a5451080cb0345068611185d7025e11843e78b3909b203340d044438dfa1f5c3ea87a50ad2175c2698641088626c43fac7b30f521ed400782348dfb1f5c37e87d48f1f14d42f946fd95ca1f3a33fc553125519b604e878f11a9038e071866d0cfd054e0958152867315a419c468b843e2c8a1dfc2cb0bc60bfc26d803307f204bc2308217161a1a2c34686930d1e1f9c39c86ad0d9625c424f834305d20efc55b8539027a1bf41c643678bd60d9a3e0ca27118226aa25ac90b09691e3e54f870c8f070d1c3b2c34f1262006a3a9c5d70f4617dc2d6877f0e76126a397c6290c4e1a6414681f3138d193e3768791067e0f4c42641578da21a544fb8a010c92193c0ab819e8d5f1de43ab42918522041a088c3f902210fae17f83ea8ce704ac4f4458d89b20fe417f8a4f0d5e1a32088c1330222289a0d0c8250ada17cc26c8223025e11843c2877f0f021b4434a87070e761a9c17789f10b1a04ac09e80cb030a0682066c5290446175c2fa87850da20bc44fb877f0e761c1c34a82cf059a13644f888fb0196270c0d040cb819a032c397867280b7016c0d1474b8b5612ba339c02d006623b2338c427086e2d8c2f6835e8cd30fe444346538cd20342322c1330ff5069e26981a68c831fd440b462f844625ea24bc171037d03ce079808288db10d4212835f15aa29621f5c3a307d6288a1bec37d127d05d6277854b0fca12820b3c17502ce00321c5c8630a6e2c9a1bbc6170baa178c3da83678556181419dc42515a9085626a87a4840b17d43bf873b092e1f3a0dfc7e510cd069e296874a833307bc0a64153827a192209fc16b10f504be00187c8803f007c18f400f8f52003c3ca400385ca0eec001410582ee153c401859503c206dc48f40fb813624f202fc3b5017e0f7a007c00912c1000e5b987b304fe2dcc00787b300be000c3d28141042e09e43eb40038f4a05041fb82cd059e03ec04b87d70eae217c3bf86c90cca1c9c3838129155a024c46c865d000503ee0a083f7059a0b3c16587d70f2a1ea43da82a9001209444b088e90f9e1d5c3c287830da21cb45618aad044618c438085d7140611b407d88370716148c17f8b610be503ee29a8b79122d03962eb852909b217cc41387830c121cb455d405f801e2dc43eb405d834a073a021c94f06ee250c10281c680832c14177400f8f922dd400782bf0f2a2b6c04b814107ee275402e86cf0e5a05041fb80430081017636586cf0cce1cb45ae80d68087114c09788390e4e1f9c480404187ee11b450186c70d921b2c41087e70cce0fdc06b83c912021cbc02e400f8082050400782cd059e0b2c1638b750f6a094457380d904fe1e9410b804300a6017c3ca8065812e039202fc5eb052e220c0758051088206fc1af40438bd60a5c0d28ae701b205041fb806501ca1e5452380eb08820d7c27d81c1020a010c006827302f6017c3e740e585e21fe407e40658c9217ac14b81a515ce03641fb8085012e2adc139879502a6291c075800d088205ec1af87cf09f6010c02fc05f060a14e42368a6d0e51017e5bc836706ca2202021c96f106e29cc23383a50ca61c9a020c141001e0b3416782cb058e0fdc5ba87b50f52251c2f58ae701b2105c42084450f2a0d8459080970c3e160413f87a5008601044ed86650cce19dc3948b5e808318c431a87010c820e2c02088d28087025c0a083f702222b5a020c63b0cfa024c02180fa801f01043ca809702820fdc00789d50d8e1b2436586cf104219dc3f386670e5a04041e4890101ae280c097846d06d600ec02ec33b16da21aa007c0410f2a025c0a083f7001e1f5402e87910f161e3c368863b0fce1cb4177821501ae0f24097806511c2088c3a9405d801e1f540208795012e05041fb8b7500ba1b2436586cf0fce199c396890101ae280c097846d0fb6183402f8a9880bb0504177803584460742007c0410f2a025c0a083f70b0201743c8878b0f1e1b4431d87e70e5a0bbc06b83c9025e11b4032800f0e5e0cec1c580350df6084431a405d8b0201043ca809702820fdc02e86c90d961b3c3f386670e5a0f2406b8a03025e11b402f872f027d01762c087a900821e5404b814107ee2dd417780e50e621c9c31d87e70e72035c1e4805d05f2240441c860d08a607bc0a680330332069c3df83050f9e13b451441a7889a18342c08b350fa6281c50684fd0a0212643e740e58f2a26ac0a082ef012e0fdc5018823168204bc236806508921f140d3836106f60d9c39784450f7e1c0c38684130e8618ec33e80d101f602cc03980e510fa19c433987d30dbe0a6c576832703de07ac2d284b4834f)) (q (ReplayFast.packedGroup 6 0x26cc410884d08aa11e419284db0e8612b42b785cd0302175c0c483eb0f86096431a83f30066136c1768a910da202dc282864e8c6b1ea4099879501e22b3a1d5c7c5064a0d541f989b30066136c16782cd07561b1c371833f06820bf44fb838c87570c9423c84db0e1e1d0c2e684ad030218242b783d507520eac282898e871b18d437d838c87d71f143eb85d707d50d8615683608ca7025432987568fb317bc2e244d58bde1eda225c44f064a135422585e507de0dec1c18abc8ce704f409580330ce618d437d8aa70d721f7c356877f067e0d0444c836907191f1e23f84ac8f3b04cc04a899e8f2f21843644769954e19ca3aec0890cbd1d4e431821d0f0a2c4431645b18bae16c21c2c4eb01ae099433185af0e1e1d0c1c283d48e8f0b343f689970e92241a39ecb1b0f691c4e16682cf0bae13ac4cb8049154e1d6435887df10421dfc44c8a8b0a6a15d449f860a8b3b14a426b892c8b1b11e42eb802b005e265c2c6859c8d8713ac59741918bae0bb40c8891911d61b2422b857304421aa4344caa70c591a0647581a30ce61a343548aa68ce304cc04a8b368cdf0fec01986670dce2b5c418833e8c83085c475434589b614a41118381068917fe01983f1089e05042e585d7099e0c941f7856f0ae617941bd838308962a7441b80b910d5112e389844a8bcb11ac340834086ab0c9426785d70446207c1aa88ee8b8f14a45278ab1113107f629481fd102d0c0e09985d71522242406a82210cca1fc418185f48b6305042d1c44f105907162eb81c50eae0be43c283cd0c762ad2181ca8b04932abc29a8a9c800b136c3d187530eae091c12483030f0a001436886950d122804502459d89d62a9c3a48a528b1b16bc3d145678a6e283a281c48716311406211892289a315a426884ac88e7121427088e709422094238c02500190f7612287b4870b18242564371859a270a1b2c5ef06bd0d562b485d70e861d1c3ae878d0b0e162c4e0851f0a5e0e1449f41b1842e08840d8422d95161fba113c4870a7e21fa104c5d709b228cc294890283cb0af40b38272838b133c23c849b0e7a17da0c4c4cf14fd047e306860f0aea0d54281850108b222341d185b081e319c40b340b1823e13ac07880b10f6a27444d085e30fb20914358813302561af4410888d05162724306860f081a054c2b3866e823f00743d940f1816222aa065c5d1031209ea058c01d01e202c441180ca821f043c039865e816300743d98aa102660bb400e80b101e313ac3d940b182660bc406582c7043e1ea40978065855e251c12c88ba80831ecc59287a4804704cc40b879705e100760e882230196160417280230b4217242e589b30fa6010400e87c90c3e256c40787bf0d920cb43f3873913061e541ee87a90f961f3c3ce818d12c210b44fa80f0803b032c21c8023019626cc2e487d3008201943da85a30b8e09441dd879511be1f0436386c90f7e1af439c832d0802287c44688a7034a03c43e787cb0f520af43e3816704e602c400e85ff03c903c65a6897680cb09441118581055603c2020c0230b921f4c4d98251019616041dd82e5058e0b2c56d87b50bd6047c30f8867044d008e09780cb0dfa1674011806500821ed42f185d1025e237c3e086c70f7e208419684010c1e183422485630d860f6c2df8277098d01063da812f01961f1437e83ed0bc6088c09988df012e010436386c90d9602e441086770fce199c307860d13b6115454c83c906d60402032c0230b3a04bc128822301961604155806501e3047c37e82e10bd6174407a813305de1b2c3338a270f7e0cb42008a1f114e04740788605086a11c41af86c30916144c11640f18bd60824286835f0aba291451b81c480cb032c2ce812f0f8a1bf4099822305de21cc364402384461f4c011897d0f69008e3e9859d025e032c32083cf00ca0b8c170805106ca1bf415585eb09a615a412880f502660dc44cc8605089210d4212847300be0d7c0788b4d163e0034419802304e50d9602980cb08c21f3c37e84d30ad2088c099858d05de1b1c36685e50d4e0c9c563836480cb0194065464181961f4c2ce812f0f8a1bf41f684d3044604cc04b82ef0082266436383d30bc9019657380d900c9047e15585eb0ba209441dd811f090a10e44038b5504e60ed41d980b1131628ea08fcae70dfa1f3c2e880f50b1a1efc1968401143e229c07880c1023e1b0a2c6c0970b190ee604083b88b3b0b2c3da82c701962b9c06c812f00cb032c11184390f2a04cc03243718446146c2c387690da2205a072c27315660dc2065c5810b1213ac3d981d10b0216243eb859d0446032c3da82cb15d5032e2c085890b3a1f5c320879513660a1406585830f52003c06681671219033605f8ac0819716042c4859d0fae190411185c909d603343fa80cb0a6222da066c2230b0216243eb85c90f9e039406648078b9e12144038b4c90370e8c43d41a78436069a2aac3fb0aa914861ff881a835b14840d6483d87d220f2413c3e9104d21ee2d089ea90d70fc455c48678bd62d1a40dc5cf1035217e2e48b488bcb172453c44e58ba213920d6c5e50359207e269881e8ce30ab4338446d8c2e11b21eec2c107b9209e2e58a7484c309845a745cd8b9a23e237ac4890de9017e2e9805e831f09640c748258ba2246a411c6fd025d200e2d583c68ff317443e943658b0e) (q (ReplayFast.packedGroup 6 0xaec4e98961015612244f142118ec226b2088ca2d0f6501c63d282e500e204441418259000a1efc10885d303de1f2411b89e10f521b2c11a8667010a2b5a11bc0750fad08463df87c507e6098c1428033000a08443d487f5046a04cc042877505d908463df832f136600cc3eb85d7042e251436386cb10421a3c3068563042108b629d85270df108460d1819b09922d4c5ac41118fae01c43e180050222081654387b282231e94322828504c61fd403ac761128901c63d282e500ea0a0c00282cd059e0b1c3df80330fae05b43d4821702221f240a083fb1586242436386cb0d9e2084333872d15ae01c410283cf15fa197a102c5d70f7e1f144d9832f089e112c51a8a7d0fa61fe42b187d5090a255a088c005058e05b43d4843302221e520f7c3ad0a02077e2f6876282db08d415380af0152251c00686f506ca2542088c2170fae04cc13c40758fae1f0c03a80e58f921e7c001407585ca0a0c3df87c307f21f5c1638259050a1e9401980050bae098c08887950fea0aa410b8b1700ea04f40ef8085014e25840b68b4d09121f1407285d3099207bc1028785158a226429d8a9c840b18ec34a89a501a507be1d2888883bf0aa44e98b4d148e17b419e416d8f860e8c3df87d707f2175c042888880eb0aa41fc87a500660bc448486cb0166199c467808513a609845a6400580ea064c3eb87cf0f7e00140b687b4800b00143e481410fae175c3fb825900ea1efc00287c907f605043e787d705ca0b1c0ef827f0f662dcc0ab83ad0f520b840f4c5d3152a194c22480b307ca032c19841df858e01d43df80050f920fec3eb87cf0f8a26cc598827f025e1e543d987c302ae054e59f87a880eb00143e481410fae01d40a987b480eb1f5c00287c90f4a1efc03a8b71079e1e943b082cf00660fec0a08aad165a1d5c32e87850c762b5c58980d480eb1f5c3e780050f92175c2b387a90f7e0fec0a087c51366113c2ff8b31025e0d143e987950f861f543f58af4800b1efc3eb87cf000a1ed403a819302db110c16585d709d61e5c1228047133a0b24175813d0b3a05340f781e90d7e1832045c3a30bae1b1c36486bd10421f9c3f88657109a1834425886308ae022c04d872e80eb1e9400287b505961f5c03a87c30ff60596099876c82a70b2c3fd4075800a1ed416587cf0fae1efc01984db08c2175c1fc87c105fe289435786bd1042054c0b283cf00ea04ac09e816d0b42213a0b6c5d7109a183422c871d0e3e1b7c14d832b0ae20bbc315407585da2a4436487bb0fe21aac145878f151601d412587e282cb0fac3df415387f20bfc512803309b6175c2e4820515da213429a85230dd21c6c0a982ed15221b44327811708b1001600287bf04fe1ecc0b286710f2a077c0b6404790c6011c3c2820f0ea61b4409582ec83bf19a43eb416d88661f0a0b2c7cf000a077c13f87b309d609643eb87bf058e055c3d482910fa6032c0b280b3017e00340b682110f2a0ab412482370b1210f43e1421182ae1ea410883f90f86167411687d485231f5c3e7800504fe1ecc0ab87a9058e077c2e983cf0f7e12ac19886690f861c5c1fe83e101660a44170cb3f0f290a4604a81330b1a243a0efc27f0f661f5c3df87c5019a1f0c0ef824f8ce21db2124c2ad04b2252458b835e83bf1f1406687c307e6096416381df0fa6032c059876d042304cc04a89a701a1077e06687c30eda0c94266847907e604cc04a858d0709055e16682cf10c61e143a986d10d761da417840cd87e619b2002c7a50f9e1efc0ab80050f662a94338876d0f8500163d287cf0fae055c5ad8259000a1efc06687c3028f18d43fd40cd96b61ea415380b10c8a08443ea8795001e0b8c17080cd045e051c0288167008a0a440ef415785ca0a0c16382590f7e1e9401987cf09b61f5c0ab87d304221f0c2e3824f0faa19043d4822d8fd61402108c25909b60bfc088838b0f2a064617e89490f51055e3eb82590bae1efc0c487a9054e251c17e81110a021f0a002c7a50f7e00cc3eb87cf07d61f0c0c88157042200143d9421196b6096431a82ed0f0e1f144d9884d08aa175c30683f30066136c1768a910b8e1b241e987f105de08b20abc7c500661f3c26d82cd02ae1ecc104871304421a020abc1570d8e1de44fb8a8b049222620abc259049e171c3fc87c507e626cc01984db02ae0842127c03305ce18d44318ab11619055e41085d702ae1b2436587f10cce2a2c44c80d50a6a0f4c5578b1c82af20841638263059a0b3c12c82850bae27dc17889970092085c3ac87a9054e251c17e8303016e0f4c1e881570c1600042ba824f0e650bf63d483610f29055e16682cf00921d6441085d7016e1fb41e983d108fa182c11e857502ae1e14545422385522012108c2590f8a0fcc01984db08c2175c11182ef027a171c1084223859a0b3c16383f30066136c2eb82ef04461b2436587f10cce1a3c373889913ce0d0429485048447175c26d803307e60bbc4fb82f104460842177c2fd0a6a0cfc50c85f484230b34167838d06822cec37241918f7e1f3c3e283f30066136c23087d706aa0c941d581910cc61b1c371833f06820bf4108812b027a28041c6421181aa0bbc05c82110a0b08841c641918f7e1f5c3e7846107561f14192835507e600cc26d85d710422bb428287b30ce60642282c7c50f7e1f5c3e784610756) (ReplayFast.packedGroup 6 0x1e9c10f8338810f00142188066810b01f401787b3000a0ac43ca809502660abc3d4806700060f3c3df87cf04de1ae435b87df118a18e43f486cb08621f241fd89e11646034416382cd043a02cc12c80cb021e1f4c07c81cd040501f601787b3000a0ac43ca809502660abc020406780ce1e94002802f0f660b945b987c301621f543df80790f9e05d453181be80f302741fc82ff00e3050c1374067805e1ecc3e1809d0f7e0fe400183cf000a00cc03387b50596178c12289d104ca1ac435c8133025604f435e88c50f2a0a2414580d3058201cc3d481a90cbd019e1588aa90f2900be13f8071005e1f240a08003079e1efc00287a5012601e403e87b5059620bc46f86cb00ce199c3d489fb15a501f61d682530f72174c0ef407981260eec00285f10f9e1e6c1728005000600bc03880930f9205043d287bf0066136c32087a900f21ed42f182cb075a0fec1e789ab15221b1c36580b30d7a2084333868f15a6021404389d302ce067c4718257010607ac11080d900fa197a03cc5eb04a610a43dc843f0a9206f4495829d023a187c03c87eb066227d2049c071005e001400187bf0f861024058812f0faa167c2e487d3012621543e740938f4a00cc3e4814109b60bfc532863b0d2a233c04289d30ece059c0d182170f5101c63df802f0f92001400183cf05562b6c15e82bf0f6a1ea43ca81d100cf275436386bd1042033436586670d9e178c1fd81410066085c569809300ce24240438070819b178c06d807d88a6222c14540718cbe02f40d4865b0512092c312402f800a05cc00281a1005e001415f879505561ed43df80b10f821f5424b87a4805f001415f8795057a1ea415587b515b610c446f86cb0cce1b243f386c70d7a1f3c09985e300060f3c3df87c307f20bfc04b858501ae0f1401785af05120a2c0d4810e800700143e280710f6a00743e4800302e5007616581528007000c3d980710f6a001400e87a905821e743ca401d800601c400282e5039210e4161400380e21ed44d987c5000a17c400e87c90006058200ec005003a001415f8795026601c43da85e3059601f419782ed0d8e208406687a5092e1f5452580d4819b01c43da82cb02660bb43658667000a1efc51381a080e31efc3e283f3136600142f885eb019a1f240018141089e1f0c03887b90f36119c39886d113aa07a60a0844f08ce1cc433e86d1058e09644a382990f52036407e82f1012a085c0e887b280e303343e487bf0f8a001415582b10f661e541f98095028209bc2278070819b0014066817388da1f5405881a081ab25d43e940cd819a1ecc00282b10f2a025409982af0f5201f4020868b0faa05d40df836f02e610c418f40cd800a0aac00ec46d0faa00740d0407d8f7e00143e2807d0f6603343e481411366000c1f985f101aa1e6a066c7cf000a1f1403e87b3019a068621887c2819b03343df407d84fe1efc3e283f3136600142f887a5006606841dd807d0f662aa43cd407d83d21f2400289b303420eec3e285f100fa1ed40b0c9930f3501f63d281e90f9200140a087c5101a1efc4d981a1089e07bc3ea84070f9e136c019807d02c21ea42a987b90fd6113c3e787bf0f4a136c01983f30fa613d419283ef0bca158c1bc8595128e0b8c1174161842e238a03ec253000a1e940a087c50f7e0fcc2278033058e2b9c03e81610ba209ec0bf819f130e1a4a0b0c0050bd61e940a0880d089e1efc1f987d302c20c942db866f0e52119a0f7c7a50aaa1efa0f4c005136610c40d0c7a50f9e1efc00287c3016204bc55287d50c2e1ecc2368367057a1ed41df87a8833329a449c4153828226244888790829b025454640d5889e299a038c9870d7100ae1298222800b1f5c00287bf00e200ac13c87b303d21ea40cc87c3029a1e5406a82610f6903563df87d7000a01c401582790f6607a43d481990f8603542e9825902a506660b784eb0326175c05881a109de250417c888f0d921e2c17682eb0c1a04ac09e819883d31f5c13c87b300561efc33487c3029a1e5413087b5000a1efc3eb80710056035413c87b30cd21f0c2c187d509de05343ca8af7147e174c0a9c1ef16e21f220a6c7d704f21ecc00280d50ba600ac3ce813b0f6a1f2412c81ee81ab0014038832f14961f4c01581930fae175c13c87b301aa1d8417682eb025604f459e897515da053206aca830da21aec17682eb025604f41078688805701c400287d70f7e0b1c16587b504b200ac1e785d3046e1f0c38b81ef0f9205041fd827f0f6607a43ca815307f60b34167828515060504368863b1586035c06a821d0eb908de13f86690f6500ae0028071065e292c3e987bf0f8a0fcc4d982cb0f6a09640c987d7046e1f0c13c87b30b621f2414187a902de1db419283f3058e04cc04a802b01ae099433186650b5a16bc38787430fe20e141ea83d91132132430480b30a36217425a402b812a04cc19282cd059e00ac0178747048e120413486b10fbe1d0c36584d1029a0bc2141c2cd15061aec3b4863b07e60c8436882f1043a0a0a142c02b005e0a0e4cb87490f4509e613f8070846f0fcc3eb827f0157221c3d940718fae01c43da82cb015608dc3ca82618f2e2784124c4330f9108de16588df0d921fc411ac7570fad0846165864481571f5c03887b50f4a00143df87c301621f043ea879504221ea4088854f02ee))))) (q (q (q (ReplayFast.packedGroup 6 0xae3e180b10faa00140018adb08da1f2409783f70b42172401589b2810f0e8c3b988b480d702c43ea800508da0af415f87a90f2a074404b81330746085c1748a5d0d91011e1f387c30f9e001400180470f66046420087c5074601ac33886fc80d700140018335058e0b2c16782cd0f6a01943d486fd0266027457c88b516462aa435c821d0e16232c31e40478f8602c43ea80050006011c0358795057e11b409784050b9201d63e98ac9108101ae001813305da1b243f3806b0f922904097406b8fce025c2008a1d0f89011e00283e70f8602c43ea800315b611b43e4812f080a16842e4802b8c0e1f4c56489bd001f025c54440058fae011c03a87c90282003c01587b3000a1b0c176813b0f2e1e5404387b4800b003c02387d700ea1f240a085d705961ed40358795000a021e12c83bb0f8a1c5c2e9843d03be2bca035c02b0f6600bc3eb402b801e000c02383130fae01d43e483bb005601ac4f086c70d9220843f888770e2e0f3405780a90bf62d34006851b13c901ae001800f008e00ac04387a506261f5c03a87c9058e0b2c3da816d0f52085c56186c90fe2046c3ea84ed0bf6146c04980a9112100ae00787d700ea1f2400183ff0f8a26cc2278a93001e011c16382cb0f6a01ac3ca802b05521dbc5a6406b80ea1f24007800307fe1f1406a87d6808f01d43e48141001e0eec3eb87cf00d61ecc27580470f52032c04486c305da04ec54987c50e2e1e5c3ca844915b21ed41ef8275167d02263eb80c700d702243d4825101961f5c03a87c9001e01ac09d89e10f2a1b1c0568acf1042059c43b87670f8901ae04487a904a2032c00787d700ea1f240a083bb00060cd416382cb0f6a2cfc3ca827f0eae03543d287790f0a1f1438b81fd0e861b442e987d502522b0c36f832700d603c629087d281ab0fc459840cb801e0f9c00183ff0f8a01d43e485b10fad022603a87c90fae175c2b381d080eb03543d987d700ea000c00784030bae021c04487a501961f5431780e58fa622b42a180a91699035600782350f0a1aec52d876c81131f5c03a8003001e100c04484330f521e5409980870f4a085c17886c90fe2046c3ea80cb89da089c2804087862613c40b884a5010e28f203ac0cb00ea1ecc127800e81971f3c3eb8075018f1ecc02387a9001e0b1c16587b5167e03160178794808f055c02340758f9e003c3b687d700ea08443da4075801e01d43d4808904a2051c3eb4089858e0b2c3da82a7128e140203ac7d710c61e14368800f03a2085c0b282f0801f1f5c3e180e50fae02243e1800f0f6a01d4088408b926e1ff203ac08b0c8a1e5400180b10faa13b412880750f5219d40bb82bb12c209ca03ac1d1011601d2049c13f169a12a4006400f840a022c322800f04fe01d43d2408b81621f542eb8003058e0b2c3da820504b20e5c0e884ed01161e5409985f70f0a1b44178820b042e1ea4153810481170aa458b808b12c2274c5a68a470b7217b43d7408b89da12240b589250a060d7a044c7c30fae03943e187d7040a1f0c3e787d7011602240018401079e1f0c05887d5072e1f3c00d87d303a219142308b5b001e1ed43b084cf08f227dc50082eb05921abc00183350c621b8419387230b92175c35e874310421944258884d0ade060422c81b1081a0a32044c00308020f3c3e180b10faa0e5c3e782c705960b343da801b0fa6074423c85c90bae000c19a84cf0312022409985f7012e1de43c287430da218ec33e89f705e204a407e86df021e0c9c06781950961006e1968a1f09ce20941a3834f001a0c4400d408b8fae07443e283a307da175c04582cb01261ed43fc818915d2003a045c4610c8a2d6c00787b5136619143e280b10bae031c06286c70d921b2c41087f10d1e2134306878f11322a2c22a808b0de2125450540c593661f1405885d700060cd44fb8a0105da0b24318862d12e61c8c3ad875707da1de43bf870f10421c1c493811f016e03141258629060e212a063c9b30f8a0e8c1f685d700060cd423c80c713ee2804164864911121dac1258ab6818f11e426783a307da175c36386c90da220843f886ab049a2994426878f15161154311400f8f2a1ea415d8251001e03c4139409384a226cc3e283a307da175c0018335058e0b2c16782cd0f6a2ba404482170312218c3bc87850e1e1b4434a89f705e225cc49380b3018e2372044c79504a20642043c48915b901f65618847039d015e02b810080d717242678479096205fc0ca827b0166071200bc313069a0d1c03580390032005c51e406787e22062017c757012a252a002c3f10b45000e01787b300061ed416580050f9225e44f04005800a10c403e4003805e1ecc002800300ce01f41dd85f1010a0b1c338879a810b0eb412c85d3103a17ac14b85150f7101f6033802f0f66001417287c316e602c423687d480cf00bc3d984eb0f7e001417280670f6a0b2c2f18245010e1f240a083fb13c21b1c36586bd1042199c145888d1396183c190844d00fa02143d482c10ce21e52042c1c903560b0c07a862680fb022403980d080cf001401787b305621e5433880870f92021403e802f0f6600141588795012a04cc15787a90bd6000c03383ad09d61efc16385d304b2139440e87630fa60cc423b848901261f54277854b019602fc580800c819709642e9827b07ca291414f409387f6) (ReplayFast.packedGroup 6 0x7ee45f87d283e721943e941ef89761f4a0c6c18d0fa507a619687d283cb15e43e941dd89721f4a0edc5770fa5074624687d2839b173c3e941c589d21f4a0e0c4e30fa506fe27387d28363131c3e941a189821f4a0ccc4bf0fa5065626187d2832312f43e94189896e1f4a0bac4ab0af905ce24587d282e312143e9416d89560cca0b5c4ab0661059e27087d282cb12ac27b41618a7e16420abc2d704b20a5a0aac2b7160d054e35d87fc829b20243fe414789da21fa0a1c21b136d019e3838066819b0b4c06641418fa2279209fc6190c0902de1eb83d5016e1cd209ec135029904ee2758245138904e610d826d108a0752043c087026f179c3dc41338bc60a2c44680db01ba2212097c30d06bd04ae18481b30d3a1b62094c53903aa0dac24f41238b961c3c41086f6823f15ac08dc18309650466276872a8227026c18040678e52019a088c135152904162f684d482070e0451040f9844a084c41b40d58bda1712065c2d30516044c30740c7854a2ca205dc5650f8d007629b88630f0a1dfc35d873b003a099a058c1c1052d02be005848d03b902b6168828903e61832054c26d0e7616b43e640a786b20d742b0408982de20ca043cb150f5902161d0885280fb06040ad4075835207ea002c5dd000901ae122891480cb0dbc2ab886c808f06044b340418fa21ea201ac513148900ae12587768047152c302401f8bda2c2a00dc373003d003e53084a2800b091452987fc8007003c002800305ca006c21880230f521564015843b0f7221d4243884310fe13b430f402b8036003c00280030626008c3d4802b0f660b0415787950f3a1ed2015c17710661ee2011c003000a003c00d84310f9205041dd85f10392008c3d984290f721e6c4c5809511420102011c005001e006c21887c902820eec128827f0f4a085c17886cf0e5a10ec3dc806710ea1f1438b85d30ec5006e00285f1001e0eec00d879a803b16b424e401b80461f3c00d801d0f661f240998095133e1ed4007800504de19c435c82c70e5a021403387c480471f3c00d801d0f661f240998095133e1ed40118259001e001400182af008213cc13788690d72082c3968067006a1ee430086030a1e164a011c0050bd6003c17287d50c3e1a2c5a2401d8f9204cc07a8005001e0eec128802300561ea415e827f0f4a011c21d84290f7221d403287b5003a1f1438b85d30b8a123c56e876703c901963d482510f921fac09181bd0fa6047423c84cf01520ec402f83cd0f8a0be403389950e4d011e00287a9057a04cc007800307ce0ffc3e289b3089e264c3da85eb0f72019c27d87eb03d21c9439887270fa620e438788210da21a5439c8479099e169c2f08611026e282c24c849b07ae0da44d7402b84a21f240998005001e0eec001802b04fe1e9410b82f10d9e1cb421d87b910ea019c3e287170ba617142478add0ece0f3418a800c806b0eec3e287170ba62072015c133001e000c1f383ff0f8a113c13f81990f49008e002800f05ca187c01187a9057a10ec3dc8875160d008e3e487d505ca187c0118035001e0eec00183350a5a09fc3d387a50d8e1b2436586cd09b2208434f87390d1e1a9c4b2807d03aa127c3e5819d136e26e42c3810303e6055401f896f0ff20dc45b281ed027202ec19b4023800a003c00183ff0f8a008c3d489930f721ed42a4892a8047003c00183ff0f8a113c1f38133039209fc534802280370014218800f80061f0c05887d5003613b4002854b001e1e5421c812f09d617244d987b30fa6024c19680a713e9003e00187c301621f5400d84ed000a152c01587c9025e0fdc2d084eb0b9226cc00787b30fa61124049832d15fd00ae3e18097026603d400180b10faa006c27680050a960b9430b839708da1f942cd859116662494250820b03b6009451f802b0f660b0c45a85eb0d721f7c31c86cb084a0ba407e835f058e0364578402b800a006c00187c301621f543f28b3304e211b200dc00500ca1ecc08c86fd0f8601943d984eb000a046405887d50006185c1cb88b50fbe1b2c35b87e90d7218e446286b10e86027401580470f9e04cc174820b00d61f142e9801b0fa611e403a80cf0166021c3d485530b3613242798acd0f4a088408780fc810f0e5c30b80ad15aa15442a0845b12b901d623c820b09d6009c03a87a90aa6166c2cb84c909e6158c25781950f4901d641f80ad0f4a146c279892080d70fb404340658f8602c43ea8005000601943ca82bf08da04bc2e480751365019602387c301621f540018133012e01943e4812f07ee16840448905078501963e1809702660014015804701621f540018617072e0ddc23682ab057a1ed43d4808900ca01ac1f687c500361f4c21a84250c060d7c05684fb05d21b1c36488210cee185407e8101143615cc06f80ae80d7000c00287c301621f54023802b08da0aac3da82bd0f5201941cb808906ee185c04b813300d61f1400d87d3086a1094301835f09f602b417486c70d92208433b87e70c2a040450d89bb0ae602be01d8a1280cb0e5c30b813300ca1b2430182e9015b082c10b859b09e61e92044c5c91366006c3e940658fce19dc2308097086a109450e8a1b01fa04041af80df007e13ec41a402b800600143e180b10faa0b1c16587b500561ecc08c809d08721e5403283970c2e1ecc0998b230082082c279833b0b35)) (q (ReplayFast.packedGroup 6 0x22604487a8803f007c3d44035839200d223ec7150f5103be0e480ee88ef07245224475949a1ea2239c7710f5111be47b87a888db251c3d444698cf61ea2022c0450f5107660ec87a8836b06d43d441bd837a1ea20ddc1bb0f5111860e4855e88bf151c3d441b983721ea2119c2330f5105f60e4817c838707240e141c7838e1ea20f1c1e30f5107860f087a8858b0724162445d8aa61ea2221c5590f5105e60bc87a883af075c3d4423984721ea215ac2b50f510ab615687a883eb00b44ee40758e86282c106818303ea01d21c3c13d14f506de0db87a88587113c2214061870e162c0308468856f0adc13382c30f51103e19384ed0b3505060a087a884530124114423b8fe2103a113c1e9044d010e2ae82b70c3208ec02142bd857a1ea222dc21b14bd1166296880085070c9c0df828288af13bc007417b82f6070446144258ba6109222ac54f0f51108e41b80df01fa19e43ef826e822b134c2b48381070e0dfc38787431042108c229885f0c22182c0c185a50b4e177c53984ad0dd2045436e445389a615a41c0838706fe113c229865108fe25bc521811e854308ec15082f688a3085c5b48268889b0e8c2eb844f07d2204a225c5e716290d6619c830186020d7a0bbc17113ae21fc0bb421f8a6228c20bbc2250f6e087c0ed81cd065e0682049c359012605dc252416982d21ea2222c89d0ffe1f720bbc1770abd024e50a809288871c1441e443f848a26120b7c16f0f5106b623f81ac822b114408a440d8902103221cc9df0f510afe0b882be886f1dec231443584761ea2219c2a10f510ece06387b4852f170c2dd83b3076a0a5c4a8800d037a156c1af4431864e06fc1bb442f923a070c1008198884f0adc3d444258666202a211c44d14dd10861d383a50fc507d60fc81f480db01b41a741b183a206343fc82050361107e4dd87e2816317b412f80b083e707340f9441b82e2212443f44198bb2176c37942a9827a0aa20f9c3ad07fe07ca207c719155e1a1c54d86f281ab1fe406a41f383d207cc090880a81ab05cc06a412182420d32206c18110dd004655f87790f0a1dfc352873b002100fe01e803e88130d9c0434407866620a20f3c2b703cd00fe01f83d282230fc4088440582e61462201c39f0f4906c619781b085f70bec41b4401889e217a1fec2ef0fa90fae10c889487cb05c425143d989fa15d21ebc6190e550d1629b892c81430284183880316a1004e009826e82930b6414b413382920c541a2405989e608fc49a401190421af42eb852d04361364510885b10a21f2c4df89f10252127c51c85ad0b5601644e4801101962a6453b813307a6182420743d381ba037c3f1422f845e165a0a8c14902a201421d8c2a51629008e159813d00450dc6151814f05ed093e279837082bf05c40ed8503114614fc2f68519049e0efc0af8470872b05c41898337124a228c1af4369864e06fc19881e90eca0dda141c2ef02a205241b4412f875a07340f48283037e04ba140c0950729094612887f90b8905860ed816080e3128417c8070827b0aec09bc87507620a0409b85eb0b720c041e68441027a025404e8792827b17243da87c30f2a09141fb889d026a268c09e898511fe1ae43df802d0cca1e2c31c892501a203f43ea89c9021d0f4604e87c2879b09f43d943b184fa1ecc1d8887504220c0414081370bd61ed43e187bf048a0274220879504da1ae44628a6a877f001c005817c85030a043d243b18bd2179c4ec43ab90e20f221cfc28105750e765b588f48733000c3d9839784fa1ef21cac21b13510e3e2fe80868717106420d4385883e10842e2437783d20cc41a3412f864e0b9c19e81e9044204bc1a34373838205c443f4371864e166a1b4c0510dde07942cc40ad8bc602b2065c5e3019500162758004823f134c08f43678c320aea1b2c46108110d86230840486ab1184222434f88c20e7a1a6c46108bd0d1623a87c882a305443e4414982921f2219ec45b0f910cee21387c8867310943e4433788461f22199c3fd0f910cc620087c8865b0e743e4432b87321f22193c3970f910c8623787c8862b11743e4430d872a1f22184c42f0f910c0e21b87c8860310d43e442fd871e1f22178c4390f910bbe30e87c885db10c43e442eb8c2e1f220a7c14f0f910ba630d87c885cf100c3e442e3809e012c39042e183b622a2167c54510fd0b362ab8210859707340f481948593146c3ee42c38d220472160c243048a17142f787b4857f0644113850704490aee00187bc85630fcc54242a792060a9a157c21b12d6188434642ab81462452154c1710b890a9e319826c853f152c10e429b8bce05cc0ed85188523071430c823f0a82076c2c9402b805604ca12dc1d10ff2096c2e2419d85b20a6208ec21b0339002600581b900120472088c44f02210a363fc827a850b0eb40e685c485070ffc1ed427f812a294213cc0a304e609b435c87df0e161dfc56842738b5216bc47e40af815e1f4a032c0650fa509c623987d284d321543e9426196561f4a0c7c18f0fa5095e53887d284a720943e9424f8fd61f4a126c87d0fa5092e40a87d2846f12ac2bf423592b21f4a113c97f0fa5089643687d284472a043e9422195921f4a10fc8c70fa5087647387d2842f2b2c3e9421393361f4a108c9b50fa5083e4f787d2840b27fc3e9420393fa1f4a0fec8ad0fa5) (q (ReplayFast.packedGroup 6 0x1f3c18981fd06e603940208351077e00640068039040601343be401780d2012c07880b70816132402580030f7a005c07987d700d2024c3e785810bae26cc3e2844f046e1ecc04181110a4614d43ca8b1d00da1e4205bc19100d203cc3eb801700061ef402584c903e626cc3e280b7086a0724392872710421fc421a85d7146a158c2ca839106be13ec22780930f9e160410b83a90f1e2c720e4c3f1089e2a3c3ca843d06be076c0e44217886a085c1f8844f01261f3c19a83d506521b7c20c421787e2113c2eb870f10221c943c68a350ac607262ca837908c502de3e289b301e61f5c264804b00061ef400b806901261f3c19a827d0a6e0fc422785d7016d064607987d70992012c00187bd002e01a404987cf0bae0cd428d819103e626cc3e2844f07e21bfc13e80b78f66107400e848f0b5e091c2fa80b70f0a1aec00941918a36000c3de80f30fae08dc041c7b3005e020a0b6c4450f69024e0b8837313ae089c1d787b30582106a034c04b0faa13643e7837300d2142c20a837506bd01a602587d509b21f3c264801706260afc0f487c506e603cc3eb8093008205c42eb815d0b8a0e8403486ae82bb05c4121815d02f609520aec21f0f65024e0b883130fae0d741d780930b8a1ecc121841a81e7012c26480f30faa13643e78171059e1ee2079c0030f7a132430c8087084e0e3c21d82a5002e03cc2e085c304b607242148ad505360d7a079c0030f7a005c30c8087054a109c264843b01e616fc1d78ad506be076c14d8203039103ce12b87b8802f1fe42da80030f7a012c26484cf09a61f3c3ea887f0a96275c3eb85b510fe146c0c980f3002e174c0b640f3866e0ffc3e2827d0f660444041c8990f2a1e14036c74f15dd01a622783f10425012e025815e80bf117c240404b837601b400184c903261ef45ab8171042e089411b87b30096076c3db83af00be0b0410c405f96ae1fe2025c23f0ff2089418c831d07ca05c40c88199065e05741d6800d02fa28fc05f8435050a1654082834f00d2012c04187b7069a145c02f847d07960ad40794083817e0eb41c2838b01060f2c02f423f844a0c741f2817105de093c2c9823f086a0cbc0be81cd02ba0662127c22503b60cdc3db423f8ff2064211bc003072d089e1d78171082a094210bcb570ff206ec4eb83af16ae05c410b8223882a171210bc1bb16ae05c403684c9048616f410b84a5043228545a642198f461eca10bc1bb063a28fa0ddc7bf09b61f3a036c06d02bf1f5426e87be80db000c26487bd16ae1f5c30c8015042e152c228831903b601b40b0415b839a089a0aac54d06de089207fc42d0f29037e12c87d881bb10ac3ca40db862e10e204dc09508fd01f60e081cd03d20afa03cc00b0186088a03ac2ef0575016e03c87be802b0ce400a405983ca164a011c097012a1eaa00ac2bb05d600542648ad5004608fc03a859b0f7e0c341af829105da133402d87ce80472b5400a87a5004601f43e784db0f7e0164180407d802a132403282ed06be0164130402389920bac2678b570f9e0c9c08c840f018e008c11b82b90dde1ed43d982ed11461e5412287c305f2028c13686b90e160f241e383e7074604cc3e2401585e200543ca405985d6026a00ac2eb0602150417687c300b200543d280750f61016e2a0835b090e115a00ac2ed0f8603743e7801505f2228c27687b0802b0bac2a085e70fc21ecc17687c3014603740aa80c70f6a1ff435b86370d721c2c31c86b10d7a091430287cf09f60f1c2d583a5074e005402d802b00fa0b4416980ff106d016e10c803b00b6040203ec0db0d7a1ecc122819300560b44143862d02be01f43144015807a00a400a40dd85d615042f387e10f660bb43e180a309d613ec0ad87b50bc609143fe86b10d721adc35e870b0fd206ec2d584790536069414780df01ba0f1c17f8305060e188a0ddc13b077a126a0adc2eb0a82031a02cc2eb0602150402c83b281370c9c0df82e080eb08fc127405985d60c042a085e70fc21ecc12282ed0f86028c27d815500ea1f3c13681bb0d621ae435b87bf0e161fa4193809b1376235c0478a1d060a11ec3e287e306d206ac0ad805903021e9203ac245014613ac27d826d0d621ae435b86390e1618dc50d89bb07920f0c17c85ab1146085c27784ed0f4a1efc0fa807505f509ce04e83ed074609cc48a449585de125218dc5c109420c6c00744a9875a0ffc58443c58b56124c1e241bb85fe09b442c86b90b561c2c581417582ea06ea24ec2b50f2911fe1248794854f02543ca41b5848a177410f418b831606d44aa429f81460a9a11dc6a90475057e243854b0ff2059c14f81db0536057c10181c903ad08e610d8532829f053c3ca404388fe010a0a8c2ef02a20a820f0c2a502ad052621989e50372097c082814904720782096c12d106d0af629e83570ea1010e22e82bd0c0a000c2f387bd008621d224cc2d7054105060b48140892f0cc409944958dde0dc2247cb3b0e2110662fb8b0f0831123629b8278891718a4096862c8377123c0dd8518811f0e9c04783c280cf019c50e409b860e026c46b4485919a28ac569442f8bce05521c3c3870f51010e02187a885430a843d441c9839210ba14bc2970f51079e0f387a8845f08bc3d4448194221ea223fc67f0f51002600487a8877f07241df415582aa1ea2053c1c9014d) (ReplayFast.packedGroup 6 0x16441b781c50b7a06e20dec619037a112c590835e837b01b430c81bf0b7a179c1af83910aa2055404988b90b22094c0dcc06d03d207bc0de41b1810e01b430c81bf001a06c40dc844b06be0e442a881550622024c0e285bd037b09f40de41c58c322c820dec06d010e06fc00a892f051a0d8409a802301660d4401380cf0cca1aa402641b9837e18640dc839106be179c0ed854101820ec42c98201038610d20dcc1bf002a1864170835f0aa20c442c881ef06c20d1a0d8c06d010e06fc00a822103d20d7c1c8815506220d2c1a3802707ce09f401187b3026a2a32043c619010d01b603681b10c321ecc1598086836301b43df840902ba00540ccc6b3080501b620187bf033217a413481b10f8603fc04b87c3002a18643d987cf0566010c036885683631f3c55287c281d703ac45941998f7e18640cc85410bce1f8414882690f661f3c3e18aa50f4906661af86190f8609a400a855106da05543df87cf032e23943d24197838a2322032c32507e60cfa004c06503720024075829c8323025409a8484824304841f0418f87f200cc50488ce803f03a400f418b8b8a0ee414c40f581ea0d520bec0f50589041e083879482f70bc43ca417386061e520b0c33b0f29011602287948297052c3ca415f85461e520aec2b90f29056e21e879482ab11043ca40eb81d61e52073c0e70f2903a60748794829b16ac40d41158b9204520a4c5c908a504de1f482c2825f04bc1b4407d844201f2099c1690291044e26c84588223136422d410f8b921032080c3f711e903ee05188fe80c717b403140f382d2062a004c25f0011035612c80d481cb059c0b040c587f2044a05bc5e7016d017e243805e8183150414d40b78a8a2d0a052c5d301820c541ef407986f2119201fc015012a04d452d86b10d72011c31c87b901fa040427d803e80db146c29b86050fad01a604b813502010196156879480c706f4202405d866e0c4c27688a306120d7a00bcb170f29002e1cc800b0f9e13643ea84cf002e1f0c00187bd03760f440318283002a0da43eb87c507460fb402e87b5000a124c07d405d85de0b5c1508537091a09bc3ca86b706e21254351820b00ba0b8a031c00b0f9e13643ea80030f7a005c3e183d1142e1f5c032879504de1ae438580170f8620f403187c480cb186442082b90895018e00b87c307ee002c3e783d109d613643ea84cf00061ef40dd83cf0442285c3eb861900c61ed42f1824504d61ac435c88c50c721c2c4b683c5047a21043ca827f026a029406b80fd143627340cb810f035e0b6a031c2a50bd6096416b8b210d69002e005815f16ae005c26480630fae019413040638992005c0058b5700061ef40af85d704fa1ecc3e188b50fbe1dfc036817102aa003a025c5311149002e03480030f7a005c264800b00c6031405b87f907ca0894025847104a6080c03c857b06ba144405740c58016132403480b70ff2005c00187bd02e203141018199001a0c5c0bd84a50f6605e4072850d08ed039628d87c30f8a0e8c1e883ed114a1f5c09e806b03c21ed2062c4c900d2018c00580170f8602dc3e283a300061ef4283857b009e09f43d983d101860fb40c780c480f30b74027807880c7002c2648069016e000c3de83350922005c2c084df0e9a1b4c36d832902e224943e280e50826018a072c9d706be0f9411281db036211c2031c7f90f8605c406f87b500c603943e183ed074605c412887b307a201aa031c5810ff205c407985c50096152c03140f3904e20443c687110fe2175409b87d7089a21dc0fc83d90be503960b8892505de0c9c0b0841506bd002e12e80690ff205c4072800b000e132403480030f7a05c40c980f3061e084408884a481e7132403480b70f8a005c00187bd06be03cc2f6850b0f6a089417c83cd01f71f0c1e8814d109503ce264806902e2097405b87c50ff2000c3de8017032617141dc807b01e609f44c5822507ca0be407d83bf03ae22c40ec82f505d2041c1aa40f380d205c426480b701e50446020827d02f903ce3fc801704ba17141dc80f281f71f0c1d187f902e209f41df8427070e055c17487b507d2113c1e085e304261c0a079c7d7002e1f0c00187bd088e09f449487b301e328b43da40e5876e088a05bc7f902e207a411a8253016e003451f83b515fe17141c585110f5e056a05bc171046a07a418b82bf044a12942c78ade80d308dc034409387360902034c01709a61f5400187bd099201a43d9801709a61f543e180030f7a13241e88093016e1f12062c06b0f6902de31f88b481271ecc2eb8a1701070cc4177832702661bbc2cd851b129617e2036c51b0bf101a63d987c30fae00541b3854b07ae0e1c06382b90f6a1e5412280a3130a09b435886b90d7a231431c801907ee04d44b68a1b01f6024401582d10cbd012e2e08981147d00661fb827e802f000c264804b0f7a005c26784d30f9e1f5418988a300321ee43eb401984fa1ecc18988a300320d7c21e80c480331ecc01780dc802f000c3de804b0992005c173833700320c9c17e832b0faa0d7c26c81730f9e0dcc0728041059e146c3d987d7036a175c0ae85f50f6a1e1416c87550d760a8c153826e8033012c00b80030f7a132400c82ef04920bb41ca89350f2a1f5c3e784350bae14dc2fc87850d7609f4026ca5b0f650066025801705ce13240c987d509b2)))) (q (q (ReplayFast.packedGroup 6 0x10cc3e78403012e0b5c11b87b300f20ff43ea826f02a20a8435c81b7024a18e4041404f80061ef4008804908661f5c16b846d06b101263e787b50806012411b87b3014601e457086c50d621ae435b851b0a4614d4552870b0fd2190c026c7bf00061ef41fe87cf00221f543e28435025e0c9c23c84cf0b2e2d4409d8563074a03f2024c01100061ef43eb803d85d210bc1ac403b8bd611a200ec2bb08fe09f43d9803b0faa004401e827d0f6600ec00e87b508061f3c04a826f0d6e1fa431b86b90c721ac43a183fd09d60b9c1728435064e0cdc02c89350b2e13240df856308f212b4257849b0646060c17c83490092236a00ec2e708660b5c23687d5003a05442348337098900f61e6847f080606ec172801100761efc04a803304de1ae435b88c50c7218dc0d1819f02fe07ac01e87b50093286c114813100ad00f621982d704b21f5417782a102a2049423480cf0b66191a01dc7cf08060824015c2ed0fad007621982d702a2013c0db88af0529004e499812107b5004600187bd079a0044009808f0f9d004600187bd04fa1f5c00e817b0806064c00880130b02030a00ec7cf0022004c2c0806d080614b410d80f68023007419a87cf002614b401585d70cd61e143bf87810d4a1cec353803b0776100c10d84d9002227c40888851039e26fc24f81290ada00f4095403b8056175c00987cf003a19ac3c086a70efe1cec3c286a50ef20cd429687c30806086c26c8011144225940ff89f10222073c09489bf0ada06cc34c869b0c521bac024835701c2273c1c4402b80061ef413e87d700560bb419a801d08061ecc01583bb0f9e004c26c821b0fae000c3de852d00761ed415285eb02ae06940e786a10d3e1cec050875f13e2127c04f808d02260dfc0f6403b8026086c3e787b302c6007427584d90a5a091404a804d1276016c09c86b70d821e3401d87e9019a27244f88184805700743d980130806086c3e787d700061ef429687c30146028435081cf034a01a406c801d01461f3c009852d0436028435081d5007a073c4b286c1048a1ff40d481ab00561adc1698637030a2a8a034c01304361f3c29687b30f86028c05086a1039e069400187bd00d203663da82a50bd6055a050c7df01510076009801d0f9e000c3de840304120f32047c2090805007600e806f82f61f5a01fc23500de081c165401d8f32000c3de827d003a004c3e787b30f860f441fb803f080622d429686b90d6e1c2c31b87e90d4e26ec08e89f1022214ac0fb8684807f1f3c00981a7080500763e7801309b2100a009c0030f7a09f400e85d70f9e14dc00988970099007600e87d70f66004c00187bd0faa1f0c0438027054a1ed401f840280d31f3c4c8806902a61d02034c08d013e09142f187cf13221cdc3a086bd008e1a9406c862912ca06a401582d30c5900763eb87b300261f3c00187bd0faa005401384790806133c52a86b90d6e18e438587e9132202844df853907ee01a44c1808f039616bc3254013827e1ecc07684030f9e14dc43187850d761a944a98aa7083a00741a2889d0d32091c00984db03da0d4c1b581d503a608340d9413f8f6603b41dd85d70f9e14dc44b83d104dd03b600187bd0fae057407680878faa021c3e140ed8fae1f5400a80030f7a1f5c20187b30f9e1f5401384cf07ee184c182830701da1f3c23c87b30f6a227412281870d6214940238421027503b630c815d0bd603b2030c96300c2122c23340fd8d061bca07bc7890f7d03be0ad835e811f025c047841e81db181407f8ad481b3074c07b828e81871e94060c7d50f660a043df40a7829e127417b40938642165a041c0fd01b20a5203cc4d90a520a7a037c5090a0e08d2004c25f001101460ce80e700a101b63ea87cf09ae1efa01bc037072601ba02dc7df0e76244a02cc0150fae016c4eb87cf0a360aec02c87bf04fa1ecc49684db0805016e15d805900da09f43e7805b0f6501b600a87d70a36275c19b81610f860f3405188a480b300543eb851b04fa1ecc02c84ed00ba1f0c1e882730f8a175c0414059802a1f5c13e87b30a36016420a8417066e029c1e886c50f6a10cc45940598f9e00543eb827d0f660dd428d86ff06be141c49680590f4a133c09787c504e61f0c23f8ae30099016e19b805b0f850166279832705de20ea013c03900da06fc30c8603004e08c402c4027804e00e421382a500f2070c06087b880f301b4013842908760d7c0ed8204804f00e4159815d054a01b40df8015012607340f480c307ce1f0c3da87b3026a008c4e8824500d6099447f86b90742009c33287270e1603441e480b305f209341a5844900f1030e499893101e9024e3e2803905660574152801501261f0a01cc13f08ba01b40ca81e9007217a41ae8087002a1fe413e81a102ae03b407784770186096416b827a8343065c07f413f807217a409f41958ff200e42f4835d010e01b430c860508ba03fc2098411032a11dc0ab81a104ee09320d0c01504fa065a0cac0390bd201b430c8119010e06fc30281a10b1e1e0c1f3819503a20794208841301fe00541b0813515fe093400680b30e0200dc13e834b00460be406886650fce0f243e141978f861f14049c7b5087e1eca01cc06d037e18640de81b1000e06e4225835f07221544049819706de00e41a541b980da06fc30c844b06be0e442a881550126) (ReplayFast.packedGroup 6 0x10c4033807d06ee0bf4230404b8f6600b6001807b07a20aec02580f70faa0ff4193809701ca05841af400580f61ecc00183d1057603a43fc80f7007e1f5403f8a3f0b8a0e840028433006900163da80050f66100c00183d10ffa1f7c3bf86b70c6e1ac441086bd048a13ac0658aaf0e322a6c05686f301f220dc046802d02b2066a03fc06f0282020a03dc7b30073000c50b87c2806f1fe407b80df01aa0104061835e806b0b5c07b87f90b8a03a40018157031608d40738035023100be07e87f9000603dc09c803d01b600e451f8112800f05740aa80ff027200dc09987f90006001c12e835f063e044c04f807f010201ec17982f5020e0774017408b8ff209741df811301d60edc047406384ba04ec02d401784b20b5c0af801680bf0ba40858339011e1f8201fc2ef064e10d4027859a807703dc198824a8073104c07a4037800603dc076836f001d00be0ec80b6805703dc074803e804b03441df80cc8007000c20182bb00be09f401387bf0f661f54005c5f100560644417400387321f5c01780030016009404d804a804b01643ea400b8806064c13181110f7e002c3ea8531055d002e07b80e1029e054406840038806002c2eb800309d61fe407b80250a3622643bc87850f02208435d86950d4e2274133895304de1ed41238099007204f43ea811d05261932012c403001604443df83fb0066009408187d4804b04443df84030016064c13187f901ee03840688067077e0be4012800d019a0634191832f02420cfc1d682c10fe500be1cc87d70ff203dc01d80f702561f5c1cc82bb005e1fe401b8129001a1cf401c82d708660c2423940378fae0e6415d802f006e1ed423f8095011500be3fc80f7005e00ee28d8041007205b2017c40305761fe407b811102561efc51f83fb006600ec3ea8063025213e42e2802f00d310540ad8b1b06be17b43da406382221efc1c08403001603dc02d82f906861bb435d8ae1006f03dc02d806900c604ac51f87f9007200dc1af403b880604443df803307f6002c15d800309d603dc2c080e100ce0be4017803b0f6a091444e86b10d721adc35e88210d5a18dc4e580ad15f608a40d1415180ce080c1df847080bf0444214808e809b01343ea401180be004202ec05d0021053e127801082970c6c00840db81b6004205bc0b7002101f603e8010828f12a400840f381e600420a0c179002102260448010827f05bc008413d93ae004209dc475002104e6221801082670e1c008404180820042097c40f002104ae2408010825305a4008412182ee004208cc2970021045e0f3801082270aa4008411186e60042085c13d00210396072801080e301c40084105828e0042080c119002103f6166801081ef05c400840ed844a0042075c20f002103a60e0801081cf07ec00840e182ce004206cc1410021034610e8010819b09c400840c384220042054c8f3002102860ef8010801f003c008409f9066004204ec8d10021025e4928010803b00744f9408f93160042046c01d0ca9021600e848281071294008407989da0042037c317002101b600e830a80d30c64008406789420042031c4a30021016e253801080af12240084051890e0042027c4550021013627780108093152c00840438626004201cc3af01bd00de0088171090204cc031810509f206242e2401d8922004601b87c30806004415d827d0f6600e401b801d00861f5c213808703221efc02480110576010c3eb8427003a00dc043804f0f8a0fc40268050809f1f3c15d827d0f660eb42e983ff009e1ed457085e30d2e1ac2021c2bb04fa010c3d9404980220aec13e87b3080600e401b801d005e1f5c213808703221efc02487c507e2013c028c4030f9e136400e82bb04fa1ecc01c8095026a13ac57087b50d621ae435b824511e21af4410872d0fd200b405689cb0fb61474211404f80220aec213804d84b20b5c236843b0d6901263fc801d075a07a41ff8012808700bc01cc2bb008620bc01c40438fae00e413e87b316361ed4008803b893a0b5c236815b01ba0d7a01cc7c3006f00dc04b801d026a0fdc02487d70806000c3de87cf0022019c01c87d5004e186402184790b92133c3d98aa50c2623fc18287450cca1c9c00c896d0202280c2338117131a15bc328403980061ef41e6801d0f9e00dc41587bf0806136409a809700ce1f142e983f711fe1d1433287270032040450184670166045c2248149049a07a41d08039130614ac386865b0d76254c05e403987ee1d0439f863b0e161cb406883c308ce02cc0424037803a0fdc00883bb00061ef402487d7084e100c3e7827d0f660f4455287bf00121ed4122826b0d721adc38587e9006e2dbc4dd87d5007226f44c884fb057900de00187bd04fa1ecc00e83bb0092100c3e784d907ee1f5c00187bd002213ac1e88aa50c2623fc3df83050cca1e2c4b680090f6a091408589c904d61ae435b870b0fd226ec28e88368013109c2f5803b001222cc12c82d701d603a4073805108da00342378045029600dc1af404985760f3450b801d803a1f0c02780030f7a01240a780110806013416b827d0f66027402b83fd05421f5202bc5d70f9e14a42f987850efe1aec054404d8806013c3e787b5046e1ecc04e87fd0d8a2a9435886b90d6e146c29485230a6a1c2c3f48a1d0099013e0378049809e000c3de80110092)) (q (ReplayFast.packedGroup 6 0x1adc09381310d5a18dc0328341033e0d8c0c1838c801b00041f98325012a0ff401984eb009e10d424c87b5048a1ff413286b10d72049c09887430d5a01941a0837906c6165c1c68563023500160008007000605ac2e98333075a08ac2038309014a0cf405f86ef06be0014008800d02fa09d417b4011867a04f41d685d3002204ec51f805b01521444049400f8002000c3df840300661ecc5ab800705ca11fc3e183d10f62003c54688b50d721adc4628637031e00dc0d1400f8faa001c1fe804f086a1274007801705ba0b7c497832d008a08bc0f18513038d003e21a80a6801700c405d811f06f9002609889ec800f001c00580030f7e0fd43d9801907760f4400780090805003e00187bf0b020eec00788790805003e0008139000626f40aa8051001e0594119813f0112006c08b40078016000c00c87d50c32012400380c700021ecc3da824501461f543df83f5077605ac1b286b312be065c03587a50d720e84026870b013a004a00cc00b00061efc1fa80ab0fad002e3e1801900061ecc3df8403003a002c043401d8d66057200cc7c300061ecc00c81990f7d0066000839f0b92000c3eb87bf0bae0fec10a80190f8a0c9422783ef155615cc2b78437105a0dec1c1812c80330eb42e9815b01ba01a43d1800504861712006c2590141001e085815d0c0a03fc0474003800e000c02f80010006003400382e902f600f400a833500461ecc3ea802d0f860a943da82450806134c10d826f056e1ac435c86b70fbe060c0c087430c721c2c31b86a3035a050c0fa81a3047205341e98a1b021a192406480770c4900361768006800709f400f800d00321f143d980030f850066000800d003e001c0ae80210f8a1ecc20187c30faa2d2c22783d107462a5c47f87030e4e0454231400d803e0f3c3d984030f860f4400680250faa009c000813507ee04541bf86630e061c9400e801912c61b5408486590179009e1fb839c804b000409a83f7000e18640248133018e09bc3da88ff01222a3435886b90cca00a402386390032286c44d400d80020fdc3d98403000e057401087d50ad2134c006821b11fe1d1434687270ebe043c08e81430b16060c08a81490e060182006c001000e0574010810b027203fc0aa89bd000a036c0128a3f001a03cc0ba40258ba6042c5174021800e1864080401f8002001c172801f00421f543e287b30806113c1f8882f026a0254012846b022a1ac452d40258002134c1f8844f0ad21c9439888210802048c31d889f146a060c05c89db0bc60b52010c04302160eb40a385d3085210ec002835f0b8a027c0108a3e803f010c0038079009210ec03384290009001e3eb827d000e175c3d980951299001e13e8001000e1f5c00f8403004e1ecc02e8075064e1f0c1e888b50d721c2c02c8a1d025e1f1424b86ee803f1ecc23f87c301e2005e16b8024800f09f400387d7142e1eca003c7c304fa1f5c3d9801f00ae001c01587b505ae057c00b80b101dd00ae44e87df0efe17740da85f50faa146c082401f803e056c06e835f0e7a0004028840304b20b5c0af8755020a009e26587d4803f010c24e815b01ba01041af805100220034031801f0e79001e02180dd01b10016028835e800704d409b4001857609f420180050002001c00a8003018205ea001c2bb004e00142018001000e00543ea821b0f66000c3e1802b0f6a00bc28d808f081602d2017c40303260014000808b01d2001c08587f9000603dc0758067067201bc2388a3f015e094a016c10b0c0a0ce4047402b821609641528034804f001c0bd8000800f0aec00187c307ee1ecc20183d1000a000401387d5000e1efc004ca5711fe1a32003c001004e03a400187c307ee1ecc1e880f704de1ae43858071143a00ac3e240058002001401e82ba800b0aec00080270faa100c00187c3000a00bc43c87be800b000c3e183f70f660f440008139000e00241ee8004800f26f400187c307ee009c3ea84030f7e001c26e8381006604ec04f82f90e11001607b80e900ce0be41d54001857600143d987d7000200b417284030f7e000c3e183d107f200cc4d188b50d621ae435b86bd118a1c2c31b86a3031e034c4dd8a5701661f5407085d7007e00dc01d819b058e0b5c01c87b50a76091427f403f916a1ae438582790c8602441168661017900ee2018003006e066c0bf828d007228fc28d814a8073073c0ea81f100aa225201bc20d07d500b615d840300021efc01980030f860fe43d983d105ca00143eb85d7005a0b1c16b892f0f6a014c12289d104ca1ac435c86bd118a1c2c144828b031e034c4dd8073006e0aac32180c50cbe06bc4e6403781c60512016c0010f7e000c3e183f90f661f5c1f187d700061f0c3d9800501e2009624e801708da05cc1af40058f6600e43eb40018fae1ecc201819300061f0c00285d5000222d435c87df0e161dfc01686430bf21f1428d853103d200943ea402d8f6600b4000c5bb00f60aec074803f006e1f543da87b300060f443fe87df0efe1ae438586b110421774122807b01d20cd427587c31132147c297803b155e1bcc1ab87c50dae0e8c425823d00da000404240058fae1ecc00180e90f8603dc45a87df0efe001451f825900de1ed41648066800b1f5c3d9800500061f0c45a86b90e1601ec1e880e90ff203dc2e283a10096190c1e387c505f2) (q (ReplayFast.packedGroup 3 0xf40bd82810fa900063d980030f7e001c00280010cd21f0a000c0010ad2175c00187bf080600cc5ab84eb02d611fc11d87450dca1e2c3058449084a1f1419283f300160ac2002c00100061efc20180330f662d5c00387d5001e025400287c30f6203ec332818f01a60024137803f0d721c2c4dd4009800200cc04a80fb0cca035c092800901a6063c3a2809107fa13ac24c800d0f6a197c035857303061d2a002c0010f66003c04a80030f7e100c019816b000a04941378a8d0d720f9c1f988c50f8a033c2e987a0800b00043d9800f012a1f5400383fd0be2000c3df840300662d5c00287c5064a0fcc1378a8d0d72) (ReplayFast.packedGroup 0 0x2bb04fa000c3df87b3000e100c00087d7002a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h18 h27 h30 h58 h60 h63 h64 h92 h110 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u91 := (R (R (R Z4047 u27 27) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1167 71),Z2254,(R u110 Z3200 110)⟩,⟨(R u65 Z431 65),(R u92 (R u91 Z1425 91) 92),(R u57 Z2503 57),Z3477⟩,⟨(R (R Z678 u30 30) u46 46),Z1727,(R u37 Z2712 37),Z3696⟩,⟨Z921,Z2028,Z2859,Z3877⟩⟩,⟨⟨(R u65 Z69 65),Z1199,(R u101 Z2322 101),Z3317⟩,⟨Z458,Z1528,(R Z2588 u122 122),Z3530⟩,⟨(R u71 Z749 71),(R Z1763 u97 97),Z2757,Z3756⟩,⟨(R Z995 u28 28),Z2064,(R u57 Z2921 57),Z3994⟩⟩,⟨⟨(R Z269 u5 5),Z1228,(R u110 Z2375 110),Z3372⟩,⟨(R u91 Z538 91),Z1546,Z2643,Z3593⟩,⟨(R u12 Z777 12),Z1843,Z2781,Z3783⟩,⟨Z1067,(R (R Z2138 u46 46) u58 58),(R u121 Z2943 121),Z4136⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1280 121),Z2435,Z3430⟩,⟨Z612,(R u91 Z1590 91),Z2674,Z3651⟩,⟨(R u65 Z849 65),Z1905,Z2804,Z3828⟩,⟨Z1124,Z2220,(R u63 (R u57 Z3117 57) 63),Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1175 71),(R (R Z2275 u76 76) u124 124),(R u63 Z3231 63)⟩,⟨(R u12 Z443 12),(R Z1469 u30 30),(R u121 Z2523 121),Z3505⟩,⟨(R u7 Z710 7),(R Z1734 u33 33),(R u101 Z2732 101),Z3712⟩,⟨(R u91 Z952 91),(R Z2033 u39 39),(R Z2883 u64 64),Z3881⟩⟩,⟨⟨(R u12 Z155 12),Z1206,(R u110 Z2361 110),Z3322⟩,⟨Z476,Z1532,(R Z2593 u122 122),Z3545⟩,⟨Z761,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2764,Z3760⟩,⟨Z1025,(R u57 Z2076 57),(R u57 Z2925 57),(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1245 57),Z2382,Z3384⟩,⟨(R u12 Z555 12),Z1556,Z2647,Z3615⟩,⟨Z794,Z1866,Z2788,Z3789⟩,⟨Z1076,(R (R Z2143 u46 46) u58 58),(R u63 (R u57 Z3010 57) 63),(R (R Z4150 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2459 u46 46) u64 64),Z3437⟩,⟨Z631,(R (R Z1627 u28 28) u30 30),Z2680,Z3656⟩,⟨Z897,(R u37 Z1911 37),(R u63 Z2811 63),Z3832⟩,⟨(R u7 Z1132 7),Z2224,(R u121 Z3137 121),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1187,(R u110 (R u101 Z2304 101) 110),(R (R u63 Z3235 63) u64 64)⟩,⟨Z450,Z1487,Z2541,Z3512⟩,⟨(R u7 Z719 7),Z1751,(R u101 Z2740 101),Z3718⟩,⟨(R Z966 u67 67),Z2049,Z2906,Z3886⟩⟩,⟨⟨Z160,Z1217,(R u110 Z2367 110),Z3328⟩,⟨(R Z488 u76 76),Z1536,Z2618,Z3563⟩,⟨(R u12 Z769 12),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2768,Z3764⟩,⟨(R Z1046 u5 5),(R u121 Z2100 121),(R (R u57 Z2929 57) u58 58),Z4030⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 (R u91 Z1265 91) 121),Z2389,Z3390⟩,⟨(R (R u12 Z569 12) u28 28),(R u63 Z1568 63),Z2653,Z3619⟩,⟨Z804,Z1870,Z2793,Z3816⟩,⟨(R Z1099 u18 18),Z2185,(R u121 (R u91 Z3040 91) 121),Z4158⟩⟩,⟨⟨(R u1 Z389 1),(R u92 Z1325 92),(R u110 Z2464 110),Z3445⟩,⟨(R Z647 u69 69),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2689,Z3663⟩,⟨Z905,(R u101 Z1937 101),(R u63 Z2821 63),Z3854⟩,⟨(R u7 Z1141 7),(R u12 Z2230 12),Z3158,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1194,(R u101 Z2313 101),Z3305⟩,⟨(R u12 Z454 12),Z1496,(R (R Z2563 u18 18) u58 58),Z3521⟩,⟨(R u7 Z725 7),Z1755,Z2748,Z3735⟩,⟨Z989,Z2055,Z2910,Z3984⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1222,(R u110 Z2371 110),Z3337⟩,⟨(R u12 Z500 12),Z1542,Z2627,Z3569⟩,⟨Z773,Z1825,Z2772,Z3776⟩,⟨Z1054,(R Z2112 u97 97),(R u121 Z2939 121),Z4074⟩⟩,⟨⟨(R u7 Z338 7),(R u121 (R u91 Z1274 91) 121),(R Z2404 u39 39),Z3422⟩,⟨Z599,Z1581,Z2660,Z3641⟩,⟨(R u1 Z827 1),(R u101 Z1891 101),Z2797,Z3824⟩,⟨Z1108,Z2194,(R u57 Z3110 57),Z1108⟩⟩,⟨⟨(R u65 Z418 65),(R u91 Z1384 91),(R u57 Z2490 57),Z3454⟩,⟨(R Z673 u30 30),Z1712,(R Z2699 u124 124),Z3670⟩,⟨Z909,Z2011,Z2839,Z3873⟩,⟨(R u7 Z1149 7),(R u12 Z2238 12),(R (R (R Z3183 u30 30) u46 46) u58 58),(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1169 71),Z2260,(R u110 Z3204 110)⟩,⟨Z436,(R (R u92 (R Z1446 u76 76) 92) u124 124),(R Z2511 u33 33),Z3483⟩,⟨(R u110 Z682 110),Z1728,(R u37 Z2716 37),Z3707⟩,⟨Z924,Z2029,Z2860,Z3878⟩⟩,⟨⟨(R u65 Z70 65),Z1200,(R u110 Z2356 110),Z3318⟩,⟨Z459,Z1529,(R Z2589 u122 122),Z3531⟩,⟨(R u71 Z751 71),Z1765,Z2758,Z3757⟩,⟨(R (R Z996 u18 18) u28 28),(R u57 Z2067 57),(R u57 Z2922 57),Z3995⟩⟩,⟨⟨(R Z270 u5 5),Z1235,(R u110 Z2376 110),Z3373⟩,⟨(R (R Z541 u67 67) u76 76),Z1547,Z2644,Z3610⟩,⟨Z778,Z1844,Z2783,Z3784⟩,⟨(R Z1070 u69 69),(R (R Z2140 u46 46) u58 58),(R u121 Z2944 121),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z343 7),Z1288,(R (R Z2456 u46 46) u64 64),Z3432⟩,⟨(R Z621 u5 5),(R u91 Z1591 91),Z2676,Z3652⟩,⟨Z859,(R u37 Z1906 37),Z2806,Z3829⟩,⟨Z1126,Z2221,(R u63 (R u57 Z3118 57) 63),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2276,(R (R u63 Z3232 63) u64 64)⟩,⟨(R u12 Z444 12),(R Z1470 u30 30),(R u121 Z2525 121),Z3508⟩,⟨(R u7 Z713 7),(R Z1735 u33 33),(R u101 Z2734 101),Z3713⟩,⟨(R u91 Z954 91),(R Z2034 u39 39),(R Z2884 u64 64),Z3882⟩⟩,⟨⟨(R u12 Z156 12),Z1209,(R u110 Z2362 110),Z3324⟩,⟨Z483,Z1533,Z2594,Z3550⟩,⟨(R u12 Z764 12),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2765,Z3761⟩,⟨Z1028,(R u57 Z2080 57),(R u57 Z2926 57),Z4025⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1253 57),Z2383,Z3385⟩,⟨(R u12 Z557 12),(R u63 Z1557 63),Z2648,Z3616⟩,⟨Z798,Z1867,Z2790,Z3791⟩,⟨Z1086,Z2158,(R u63 (R u57 Z3011 57) 63),Z4153⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1312 u18 18) u28 28) u58 58),(R Z2460 u64 64),Z3439⟩,⟨Z635,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2683,Z3658⟩,⟨Z899,(R u37 Z1912 37),Z2813,Z3833⟩,⟨(R u7 Z1135 7),Z2225,(R u121 Z3138 121),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1189,(R u110 (R u101 Z2307 101) 110),(R (R u63 Z3236 63) u64 64)⟩,⟨(R u12 Z451 12),Z1489,Z2544,Z3514⟩,⟨(R u7 Z720 7),Z1752,(R u101 Z2742 101),Z3719⟩,⟨Z970,Z2050,Z2907,Z3971⟩⟩,⟨⟨(R u12 Z161 12),Z1219,(R u110 Z2368 110),Z3333⟩,⟨Z493,Z1539,Z2619,Z3564⟩,⟨(R u12 Z770 12),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2769,Z3769⟩,⟨(R Z1049 u5 5),(R u121 Z2102 121),(R u121 Z2935 121),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z334,(R u121 Z1268 121),(R u63 Z2392 63),Z3397⟩,⟨(R (R u12 Z570 12) u28 28),(R u63 Z1569 63),Z2654,Z3620⟩,⟨Z811,(R u37 Z1876 37),Z2794,Z3818⟩,⟨(R (R Z1101 u18 18) u30 30),Z2188,(R u121 (R u91 Z3041 91) 121),(R (R Z4159 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1339 u122 122),(R u110 Z2473 110),Z3446⟩,⟨(R Z649 u69 69),(R u92 Z1639 92),Z2692,Z3665⟩,⟨Z906,(R u101 Z1938 101),(R u63 Z2824 63),Z3861⟩,⟨(R u7 Z1145 7),(R u12 Z2232 12),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1195,(R u101 Z2316 101),Z3306⟩,⟨(R u12 Z455 12),Z1497,(R (R Z2565 u18 18) u58 58),Z3524⟩,⟨(R u71 Z742 71),Z1757,Z2753,Z3752⟩,⟨(R (R Z991 u18 18) u28 28),Z2056,Z2911,Z3987⟩⟩,⟨⟨Z261,Z1223,(R u110 Z2372 110),Z3339⟩,⟨Z506,Z1543,Z2639,Z3570⟩,⟨Z774,Z1831,Z2773,Z3778⟩,⟨Z1056,Z2117,(R u121 Z2940 121),Z4075⟩⟩,⟨⟨(R u7 Z339 7),(R u121 (R u91 Z1276 91) 121),Z2409,Z3424⟩,⟨Z602,Z1582,Z2663,Z3642⟩,⟨(R Z833 u18 18),(R u101 Z1892 101),Z2798,Z3825⟩,⟨Z1113,Z2217,(R u57 Z3111 57),Z1113⟩⟩,⟨⟨(R u65 Z422 65),(R u91 Z1393 91),(R u57 Z2493 57),Z3456⟩,⟨(R Z674 u46 46),Z1723,Z2700,Z3689⟩,⟨Z910,Z2022,(R (R Z2856 u103 103) u127 127),Z3874⟩,⟨Z1151,(R u12 Z2241 12),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),Z1151⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1171 71),(R (R Z2272 u76 76) u124 124),(R Z3206 u122 122)⟩,⟨Z440,Z1447,(R u121 Z2516 121),Z3500⟩,⟨(R u110 Z685 110),Z1729,Z2722,Z3708⟩,⟨(R (R Z943 u3 3) u27 27),Z2030,Z2862,Z3879⟩⟩,⟨⟨(R u65 Z71 65),Z1201,(R u110 Z2358 110),Z3319⟩,⟨Z460,Z1530,(R Z2591 u122 122),Z3534⟩,⟨Z758,Z1773,Z2760,Z3758⟩,⟨Z1023,(R u57 Z2070 57),(R u57 Z2923 57),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨Z287,(R u57 Z1242 57),(R u110 Z2377 110),Z3380⟩,⟨(R u12 Z547 12),Z1551,Z2645,Z3613⟩,⟨Z782,Z1854,Z2784,Z3786⟩,⟨(R Z1072 u69 69),(R Z2141 u58 58),(R (R u121 Z2945 121) u122 122),(R (R Z4144 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1309 u18 18) u28 28) u30 30),(R Z2457 u46 46),Z3433⟩,⟨(R Z625 u5 5),Z1606,Z2677,Z3653⟩,⟨Z891,(R u37 Z1908 37),Z2807,Z3830⟩,⟨Z1127,Z2222,(R u57 Z3123 57),Z1127⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1183,(R u37 Z2291 37),(R (R u63 Z3233 63) u64 64)⟩,⟨Z446,(R Z1471 u30 30),(R u121 Z2529 121),Z3509⟩,⟨(R u7 Z714 7),Z1749,(R u101 Z2736 101),Z3715⟩,⟨(R u91 Z958 91),(R Z2035 u39 39),(R Z2885 u64 64),Z3883⟩⟩,⟨⟨(R u12 Z158 12),Z1210,(R u110 Z2365 110),Z3325⟩,⟨Z485,Z1534,Z2615,Z3555⟩,⟨(R u12 Z765 12),Z1799,Z2766,Z3762⟩,⟨Z1032,(R u121 Z2093 121),(R u57 Z2927 57),Z4028⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1254 57),(R u63 Z2385 63),Z3386⟩,⟨(R u12 Z564 12),(R u63 Z1562 63),Z2650,Z3617⟩,⟨Z799,Z1868,Z2791,Z3793⟩,⟨Z1092,(R Z2167 u122 122),(R u57 Z3013 57),Z4154⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R Z2461 u46 46) u64 64),Z3441⟩,⟨Z641,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2685,Z3660⟩,⟨Z902,(R u110 (R u101 Z1933 101) 110),(R u63 Z2815 63),Z3835⟩,⟨(R u7 Z1137 7),(R u12 Z2227 12),(R u121 Z3149 121),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R Z61 u18 18),Z1191,(R u110 (R u101 Z2310 101) 110),(R u63 Z3237 63)⟩,⟨(R u12 Z452 12),Z1494,Z2553,Z3515⟩,⟨(R u7 Z722 7),Z1753,(R u101 Z2745 101),Z3722⟩,⟨Z976,Z2051,Z2908,(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨(R Z164 u3 3),Z1220,(R u110 Z2369 110),Z3334⟩,⟨(R u12 Z494 12),Z1540,Z2620,Z3566⟩,⟨(R u12 Z771 12),Z1818,Z2770,Z3773⟩,⟨Z1050,(R u121 Z2106 121),(R u121 Z2936 121),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z1270 121),(R u63 Z2394 63),Z3401⟩,⟨(R (R u12 Z571 12) u28 28),(R Z1574 u27 27),Z2657,Z3632⟩,⟨(R u1 Z823 1),(R u37 Z1885 37),Z2795,Z3820⟩,⟨(R (R Z1102 u18 18) u30 30),Z2191,Z3105,(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z401 1),(R u92 (R u91 Z1373 91) 92),Z2486,Z3449⟩,⟨Z652,(R u92 Z1651 92),(R Z2697 u124 124),Z3666⟩,⟨Z907,(R u110 (R u101 Z1939 101) 110),(R Z2829 u39 39),Z3866⟩,⟨(R u7 Z1146 7),Z2234,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1196,(R u101 Z2317 101),Z3310⟩,⟨(R u12 Z456 12),Z1498,(R (R Z2566 u18 18) u58 58),Z3525⟩,⟨(R u71 Z745 71),Z1758,Z2754,Z3753⟩,⟨(R (R Z992 u18 18) u28 28),Z2057,(R u57 Z2919 57),Z3990⟩⟩,⟨⟨Z264,Z1224,(R u110 Z2373 110),Z3351⟩,⟨(R (R Z519 u3 3) u27 27),Z1544,Z2641,Z3589⟩,⟨(R u12 Z775 12),Z1839,Z2777,Z3780⟩,⟨Z1058,Z2119,(R u121 Z2941 121),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 (R u91 Z1277 91) 121),Z2415,Z3425⟩,⟨Z605,(R u91 Z1584 91),Z2666,Z3644⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),Z2799,Z3826⟩,⟨Z1115,Z2218,(R u57 Z3112 57),Z1115⟩⟩,⟨⟨(R u65 Z424 65),(R u92 (R u91 Z1421 91) 92),(R u57 Z2497 57),Z3458⟩,⟨(R (R Z675 u30 30) u46 46),Z1724,(R u37 Z2703 37),Z3690⟩,⟨Z911,Z2023,(R (R Z2857 u103 103) u127 127),Z3875⟩,⟨(R u71 Z1163 71),Z2250,(R u110 Z3194 110),(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1174 71),(R (R Z2274 u76 76) u124 124),(R u63 Z3230 63)⟩,⟨(R u12 Z441 12),Z1461,(R u121 Z2519 121),Z3501⟩,⟨Z699,Z1732,(R u101 Z2729 101),Z3710⟩,⟨Z947,Z2031,(R Z2881 u64 64),Z3880⟩⟩,⟨⟨Z141,Z1205,(R u110 Z2359 110),Z3321⟩,⟨Z472,Z1531,(R Z2592 u122 122),Z3536⟩,⟨(R u12 Z759 12),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2762,Z3759⟩,⟨Z1024,(R u57 Z2074 57),(R u57 Z2924 57),Z3997⟩⟩,⟨⟨Z293,(R u57 Z1244 57),(R u110 Z2380 110),Z3382⟩,⟨(R u12 Z551 12),Z1553,Z2646,Z3614⟩,⟨Z788,Z1865,Z2786,Z3787⟩,⟨(R Z1075 u69 69),(R (R Z2142 u46 46) u58 58),Z2999,Z4149⟩⟩,⟨⟨Z360,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),(R (R Z2458 u46 46) u64 64),Z3434⟩,⟨Z628,Z1614,Z2679,Z3654⟩,⟨Z895,(R u37 Z1909 37),(R u63 Z2808 63),Z3831⟩,⟨Z1128,Z2223,(R u121 Z3136 121),Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1184,(R Z2299 u46 46),(R (R u63 Z3234 63) u64 64)⟩,⟨Z447,(R Z1472 u30 30),(R u121 Z2532 121),Z3510⟩,⟨(R u7 Z716 7),Z1750,(R u101 Z2738 101),Z3716⟩,⟨(R u91 Z961 91),Z2048,Z2888,Z3885⟩⟩,⟨⟨(R u12 Z159 12),Z1212,(R u110 Z2366 110),Z3327⟩,⟨Z486,Z1535,Z2616,Z3557⟩,⟨Z768,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2767,Z3763⟩,⟨Z1034,(R u121 Z2096 121),(R u57 Z2928 57),Z4029⟩⟩,⟨⟨(R u71 Z330 71),(R Z1256 u27 27),(R u63 Z2388 63),Z3388⟩,⟨(R (R u12 Z567 12) u28 28),(R u63 Z1563 63),Z2651,Z3618⟩,⟨Z800,Z1869,Z2792,Z3805⟩,⟨(R (R Z1098 u18 18) u30 30),Z2170,(R u121 Z3039 121),(R (R Z4155 u60 60) u124 124)⟩⟩,⟨⟨Z386,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R u110 Z2463 110),Z3443⟩,⟨Z644,(R (R Z1631 u28 28) u64 64),Z2686,Z3661⟩,⟨Z903,(R u110 (R u101 Z1936 101) 110),(R u63 Z2817 63),Z3837⟩,⟨(R u7 Z1139 7),Z2228,(R u121 Z3150 121),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1193,(R u110 (R u101 Z2311 101) 110),Z3304⟩,⟨(R u12 Z453 12),Z1495,(R Z2562 u58 58),Z3519⟩,⟨(R u7 Z723 7),Z1754,(R u101 Z2746 101),Z3733⟩,⟨Z980,Z2054,Z2909,Z3980⟩⟩,⟨⟨Z180,Z1221,(R u110 Z2370 110),Z3335⟩,⟨(R u12 Z497 12),Z1541,Z2625,Z3568⟩,⟨Z772,Z1819,Z2771,Z3775⟩,⟨Z1051,(R u121 Z2109 121),(R u121 Z2937 121),Z4073⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z1271 121),(R u63 Z2401 63),Z3408⟩,⟨(R (R u12 Z572 12) u28 28),(R u91 Z1580 91),Z2659,Z3635⟩,⟨(R u1 Z825 1),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2796,Z3823⟩,⟨Z1107,Z2193,(R u63 (R u57 Z3106 57) 63),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z410,(R u92 (R u91 Z1375 91) 92),Z2488,Z3452⟩,⟨Z657,Z1656,(R Z2698 u124 124),Z3668⟩,⟨Z908,(R u110 (R u101 Z1940 101) 110),Z2833,Z3868⟩,⟨(R u7 Z1148 7),(R u12 Z2236 12),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1197,(R u101 Z2320 101),(R (R Z3315 u124 124) u127 127)⟩,⟨Z457,Z1499,(R (R Z2567 u18 18) u58 58),Z3528⟩,⟨(R u71 Z746 71),(R Z1760 u97 97),Z2755,Z3754⟩,⟨(R (R Z994 u18 18) u28 28),(R Z2059 u103 103),(R u57 Z2920 57),Z3993⟩⟩,⟨⟨Z267,Z1226,(R u110 Z2374 110),Z3359⟩,⟨(R u91 Z535 91),Z1545,Z2642,Z3591⟩,⟨(R u12 Z776 12),Z1842,Z2780,Z3782⟩,⟨Z1064,Z2126,(R u121 Z2942 121),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1279 121),(R (R Z2432 u103 103) u127 127),Z3427⟩,⟨Z609,(R u91 Z1585 91),(R Z2668 u60 60),Z3645⟩,⟨(R u65 Z843 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2803,Z3827⟩,⟨Z1123,Z2219,(R u63 (R u57 Z3116 57) 63),Z1123⟩⟩,⟨⟨(R u65 Z428 65),(R u92 (R u91 Z1422 91) 92),(R u57 Z2499 57),Z3469⟩,⟨(R (R Z677 u30 30) u46 46),Z1726,(R u37 Z2710 37),Z3694⟩,⟨Z917,Z2025,(R (R Z2858 u103 103) u127 127),Z3876⟩,⟨(R u71 Z1165 71),Z2251,(R u110 Z3198 110),(R u71 Z1165 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
