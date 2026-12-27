import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2474353 : Store4 := (node (node (node (node (node (lf 1204357) (lf 140200551833775) (lf 68727664902236) (lf 1204357)) (node (lf 262169) (lf 5839167571) (lf 116558433779736) (lf 262169)) (node (lf 7084274890716363292816) (lf 1576312652513886294) (lf 139654889193596) (lf 7084274890716363292816)) (node (lf 20401496108) (lf 7449976939) (lf 20401496108) (lf 20401496108))) (node (node (lf 110511187370117) (lf 1153027620231053472) (lf 17249067233) (lf 110511187370117)) (node (lf 120407060603027) (lf 118761685827734) (lf 102266124582956) (lf 120407060603027)) (node (lf 12282355879) (lf 123710025212121) (lf 12282355879) (lf 12282355879)) (node (lf 450611) (lf 16980484301) (lf 450611) (lf 450611))) (node (node (lf 11678236816) (lf 6979919940) (lf 3162443) (lf 11678236816)) (node (lf 990878240020267148) (lf 14967087323) (lf 105565599039546) (lf 990878240020267148)) (node (lf 1044931881714614408) (lf 1876069) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 104465954168982) (lf 15906709681) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 117108257235091) (lf 15906513101) (lf 1523770) (lf 117108257235091)) (node (lf 88521357631641) (lf 123709890977949) (lf 117661166649416) (lf 88521357631641)) (node (lf 130303739076749) (lf 130857454854342) (lf 130303739076749) (lf 130303739076749)) (node (lf 69823350956091) (lf 679987) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 10000343173) (lf 9371806279240076607646) (lf 69826438225983) (lf 10000343173)) (node (lf 119307817394325) (lf 50583239802900) (lf 94568469331996) (lf 119307817394325)) (node (lf 93469629776035) (lf 140202833862871) (lf 93469629776035) (lf 93469629776035)) (node (lf 1450159) (lf 1941613) (lf 1450159) (lf 1450159))) (node (node (lf 13490135177) (lf 55531042054213) (lf 17249050817) (lf 13490135177)) (node (lf 981886983952629915) (lf 123709622509769) (lf 123156845821996) (lf 981886983952629915)) (node (lf 1035927981531652258) (lf 123710025113761) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 409636) (lf 201218077835366) (lf 409636) (lf 409636))) (node (node (lf 14027071633) (lf 8560262138234951729288) (lf 3342667) (lf 14027071633)) (node (lf 12819112095) (lf 1810525) (lf 125356808634426) (lf 12819112095)) (node (lf 1400875) (lf 486445941139456068) (lf 1400875) (lf 1400875)) (node (lf 12953526455) (lf 17248886993) (lf 12953526455) (lf 12953526455))) (node (node (lf 954846693886673028) (lf 15906611405) (lf 1753174) (lf 954846693886673028)) (node (lf 123705863954585) (lf 139103322218701) (lf 139651399532616) (lf 123705863954585)) (node (lf 1062946280693907596) (lf 1908841) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 106115691405471) (lf 1876181) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 11074117765) (lf 4362469408) (lf 69826371108926) (lf 11074117765)) (node (lf 7969822186296669536392) (lf 1761367) (lf 109961632350236) (lf 7969822186296669536392)) (node (lf 15369281699) (lf 1144037465621479582) (lf 15369281699) (lf 15369281699)) (node (lf 1450157) (lf 68726792429613) (lf 1450157) (lf 1450157))) (node (node (lf 95118293049477) (lf 125907571875973) (lf 3285391) (lf 95118293049477)) (node (lf 86322065875085) (lf 119311307448473) (lf 105565330604086) (lf 86322065875085)) (node (lf 11879637129) (lf 141302345441489) (lf 11879637129) (lf 11879637129)) (node (lf 294932) (lf 17114718439) (lf 294932) (lf 294932))) (node (node (lf 84672462880915) (lf 1794253) (lf 3211631) (lf 84672462880915)) (node (lf 14966579355) (lf 53332555767837) (lf 116561118134336) (lf 14966579355)) (node (lf 129204227498147) (lf 15369543845) (lf 129204227498147) (lf 129204227498147)) (node (lf 549473243359494186) (lf 1153052362329948336) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 118209782161559) (lf 1712209) (lf 2064508) (lf 118209782161559)) (node (lf 123705863938201) (lf 139103053652125) (lf 138552693194836) (lf 123705863938201)) (node (lf 16040468655) (lf 7047258185) (lf 16040468655) (lf 16040468655)) (node (lf 140200686117047) (lf 8389615707) (lf 140200686117047) (lf 140200686117047)))) (node (node (node (lf 13221798021) (lf 141300197630113) (lf 140754602934462) (lf 13221798021)) (node (lf 87421711769747) (lf 770135) (lf 126454307012636) (lf 87421711769747)) (node (lf 15369281669) (lf 53332622934096) (lf 15369281669) (lf 15369281669)) (node (lf 12953460881) (lf 130307900350637) (lf 12953460881) (lf 12953460881))) (node (node (lf 918828892453707908) (lf 14362935495) (lf 3260721) (lf 918828892453707908)) (node (lf 121506572181645) (lf 977398781112287384) (lf 123157516910646) (lf 121506572181645)) (node (lf 15637815461) (lf 9445746397716005126304) (lf 15637815461) (lf 15637815461)) (node (lf 507959) (lf 16040960209) (lf 507959) (lf 507959))) (node (node (lf 5704458261) (lf 6241787981) (lf 1245208) (lf 5704458261)) (node (lf 53328528777241) (lf 68725718556701) (lf 126456722931776) (lf 53328528777241)) (node (lf 1053937981860438178) (lf 60480119693410) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12752216218) (lf 1007699) (lf 12752216218) (lf 12752216218))) (node (node (lf 819742003801809042) (lf 14027432081) (lf 100065759117336) (lf 819742003801809042)) (node (lf 106113677861009) (lf 9298154428528259072156) (lf 139652339056726) (lf 106113677861009)) (node (lf 12819226791) (lf 15638241481) (lf 12819226791) (lf 12819226791)) (node (lf 105015911309471) (lf 2072701) (lf 105015911309471) (lf 105015911309471))))) (node (node (node (node (lf 1335429) (lf 140200551833759) (lf 8389492828) (lf 1335429)) (node (lf 88520954929289) (lf 1744981) (lf 125354526933016) (lf 88520954929289)) (node (lf 11208532131) (lf 123710025195735) (lf 11208532131) (lf 11208532131)) (node (lf 106114751783085) (lf 16040960235) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 10268844169) (lf 9445602264933327044768) (lf 17249067201) (lf 10268844169)) (node (lf 120409073885339) (lf 122060220711062) (lf 105564659515436) (lf 120409073885339)) (node (lf 15503581351) (lf 123710025212113) (lf 15503581351) (lf 15503581351)) (node (lf 483379) (lf 16980484269) (lf 483379) (lf 483379))) (node (node (lf 10805715085) (lf 114912455614601) (lf 3195211) (lf 10805715085)) (node (lf 990879889489035404) (lf 14832853147) (lf 109963645616186) (lf 990879889489035404)) (node (lf 1044936279761125512) (lf 59930162520101) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 101167352037526) (lf 17248919761) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 86321931657349) (lf 14832738501) (lf 1572928) (lf 86321931657349)) (node (lf 106113677910173) (lf 139103053766813) (lf 125357748158536) (lf 106113677910173)) (node (lf 792728653582860428) (lf 130857454854310) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 69823350956087) (lf 67076786634802) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 11074084997) (lf 1581121) (lf 69827176546398) (lf 11074084997)) (node (lf 119309428072601) (lf 46734747664404) (lf 100066027552796) (lf 119309428072601)) (node (lf 1351717) (lf 140202833862815) (lf 1351717) (lf 1351717)) (node (lf 12953460911) (lf 68726792478821) (lf 12953460911) (lf 12953460911))) (node (node (lf 95117487743109) (lf 1459212463857270853) (lf 17248821441) (lf 95117487743109)) (node (lf 981886983952621714) (lf 123709622509721) (lf 125355869110316) (lf 981886983952621714)) (node (lf 11879637157) (lf 123709890961617) (lf 11879637157) (lf 11879637157)) (node (lf 409620) (lf 16040943847) (lf 409620) (lf 409620))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769480) (lf 3178833) (lf 7674638256168252833928)) (node (lf 14966595743) (lf 68725987057755) (lf 138550948364346) (lf 14966595743)) (node (lf 102816082665643) (lf 486445941139456036) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115288719513) (lf 1153052362330144976) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 100615582834835) (lf 14832738445) (lf 1835104) (lf 100615582834835)) (node (lf 123708011454623) (lf 123709890863261) (lf 117661971955796) (lf 123708011454623)) (node (lf 1062944631225090188) (lf 7047274597) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 140200686117051) (lf 16913301716) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 13221601413) (lf 141300197744817) (lf 140203773386943) (lf 13221601413)) (node (lf 7969822190145161576584) (lf 6308946002) (lf 116558702215196) (lf 7969822190145161576584)) (node (lf 125905692565667) (lf 1144036915530088606) (lf 125905692565667) (lf 125905692565667)) (node (lf 106114751766673) (lf 15906726117) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 112711552966797) (lf 1026937276964864197) (lf 3227925) (lf 112711552966797)) (node (lf 121506572230797) (lf 123709622395033) (lf 109963377180726) (lf 121506572230797)) (node (lf 12416508041) (lf 123709622460577) (lf 12416508041) (lf 12416508041)) (node (lf 4161200178) (lf 16040911023) (lf 4161200178) (lf 4161200178))) (node (node (lf 1220629) (lf 1925325) (lf 3285391) (lf 1220629)) (node (lf 12819095703) (lf 68725987057741) (lf 117660629778496) (lf 12819095703)) (node (lf 129205167038635) (lf 1062977070777794724) (lf 129205167038635) (lf 129205167038635)) (node (lf 549473243359494170) (lf 1153052362061512880) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 100615985488019) (lf 184723389907016) (lf 2080894) (lf 100615985488019)) (node (lf 106113677893777) (lf 9298167940976811344076) (lf 139652204838996) (lf 106113677893777)) (node (lf 11745452199) (lf 15638257865) (lf 11745452199) (lf 11745452199)) (node (lf 140200686117039) (lf 8389615675) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 7231862348606289805445) (lf 869299194036617376) (lf 1153061708313116862) (lf 7231862348606289805445)) (node (lf 102815008792731) (lf 122060287959238) (lf 138548935098396) (lf 102815008792731)) (node (lf 125905692565637) (lf 53332622934048) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581233) (lf 16980484325) (lf 1581233) (lf 1581233))) (node (node (lf 1302673) (lf 15436677319) (lf 3326257) (lf 1302673)) (node (lf 720662262378037388) (lf 1794139) (lf 125356540198966) (lf 720662262378037388)) (node (lf 15637880997) (lf 9445746397715736690848) (lf 15637880997) (lf 15637880997)) (node (lf 105015642742935) (lf 16040960177) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 5704491029) (lf 6241755205) (lf 1277980) (lf 5704491029)) (node (lf 53330676293661) (lf 105180088500219139439820828) (lf 138551351017536) (lf 53330676293661)) (node (lf 1053944579064422562) (lf 6980165730) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 104466155389082) (lf 1007667) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 1253401) (lf 15101206729) (lf 102264782405656) (lf 1253401)) (node (lf 123705863905425) (lf 9298167940976408625308) (lf 126459138850916) (lf 123705863905425)) (node (lf 16040583343) (lf 1908965) (lf 16040583343) (lf 16040583343)) (node (lf 140200551866551) (lf 68727664902236) (lf 140200551866551) (lf 140200551866551))))) (node (node (node (node (lf 1335443) (lf 7084410014100092207262) (lf 140754468831452) (lf 1335443)) (node (lf 119307817394327) (lf 46734814781461) (lf 138548666662936) (lf 119307817394327)) (node (lf 11476967587) (lf 140202833862875) (lf 11476967587) (lf 11476967587)) (node (lf 11879702701) (lf 15906726059) (lf 11879702701) (lf 11879702701))) (node (node (lf 110511187435657) (lf 1153027619828400288) (lf 141304358772929) (lf 110511187435657)) (node (lf 120409073868947) (lf 123709622509781) (lf 109962706092076) (lf 120409073868947)) (node (lf 15503646887) (lf 123710025212065) (lf 15503646887) (lf 15503646887)) (node (lf 3959873587) (lf 15906480301) (lf 3959873587) (lf 3959873587))) (node (node (lf 10805715081) (lf 8560262142083443769540) (lf 3244363) (lf 10805715081)) (node (lf 10805829787) (lf 14967070875) (lf 116560715481146) (lf 10805829787)) (node (lf 1044936280432230536) (lf 59930430971941) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 855785096552431766) (lf 17248919729) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 117108525703317) (lf 15906480325) (lf 1638472) (lf 117108525703317)) (node (lf 123705863954589) (lf 139103322218709) (lf 126457259802696) (lf 123705863954589)) (node (lf 1062946280693907620) (lf 127558852591782) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 106115691405495) (lf 2072805) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 13221568645) (lf 4362584112) (lf 69827176546366) (lf 13221568645)) (node (lf 6789122479188201341064) (lf 50583239688212) (lf 102265050841116) (lf 6789122479188201341064)) (node (lf 6778363941) (lf 140202699612375) (lf 6778363941) (lf 6778363941)) (node (lf 12953460909) (lf 68726792478765) (lf 12953460909) (lf 12953460909))) (node (node (lf 95118293082253) (lf 112713432342661) (lf 1157564759124213952) (lf 95118293082253)) (node (lf 1286173) (lf 119311441666201) (lf 139649520484396) (lf 1286173)) (node (lf 11208532105) (lf 123709890896033) (lf 11208532105) (lf 11208532105)) (node (lf 3355738132) (lf 17114718443) (lf 3355738132) (lf 3355738132))) (node (node (lf 10403094675) (lf 8560262142083443753096) (lf 3277149) (lf 10403094675)) (node (lf 10671579287) (lf 68725718605909) (lf 139650460008506) (lf 10671579287)) (node (lf 129204361732267) (lf 468429893160960036) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416639129) (lf 1153052362330144944) (lf 12416639129) (lf 12416639129))) (node (node (lf 118207768879251) (lf 15906480269) (lf 1867876) (lf 118207768879251)) (node (lf 88521223381137) (lf 139103322218653) (lf 125358553464916) (lf 88521223381137)) (node (lf 1062946280693858444) (lf 57731273498697) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 106115691372719) (lf 8523849851) (lf 106115691372719) (lf 106115691372719)))) (node (node (node (lf 11074183301) (lf 141300197744801) (lf 140754603065566) (lf 11074183301)) (node (lf 7969822190145161560200) (lf 6308946002) (lf 117658213859356) (lf 7969822190145161560200)) (node (lf 11611185285) (lf 1843297) (lf 11611185285) (lf 11611185285)) (node (lf 12953460909) (lf 16980484331) (lf 12953460909) (lf 12953460909))) (node (node (lf 918820095555379332) (lf 1026937276964839556) (lf 3211553) (lf 918820095555379332)) (node (lf 121506840682645) (lf 1008925627905638600) (lf 116560447045686) (lf 121506840682645)) (node (lf 15637880999) (lf 9445746397716005191888) (lf 15637880999) (lf 15637880999)) (node (lf 4161200178) (lf 17114718383) (lf 4161200178) (lf 4161200178))) (node (node (lf 1946361877) (lf 1925339) (lf 3252619) (lf 1946361877)) (node (lf 14966841503) (lf 68725987057693) (lf 123158187999296) (lf 14966841503)) (node (lf 129205167055019) (lf 1892455) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015911211163) (lf 1153051262549885104) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 118208171532435) (lf 14027432137) (lf 85772107743256) (lf 118208171532435)) (node (lf 123705863938193) (lf 8265136760400524181660) (lf 125358687682646) (lf 123705863938193)) (node (lf 12819226795) (lf 1908967) (lf 12819226795) (lf 12819226795)) (node (lf 140200686117023) (lf 8523833451) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 9731907717) (lf 1153027620231119024) (lf 17249067261) (lf 9731907717)) (node (lf 120407194837147) (lf 999917878962077846) (lf 139648446742556) (lf 120407194837147)) (node (lf 1026915284114751620) (lf 53332622835744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1450129) (lf 15906676941) (lf 1450129) (lf 1450129))) (node (node (lf 1433745) (lf 15436792007) (lf 3350935) (lf 1433745)) (node (lf 990879889489084564) (lf 6376104027) (lf 138550679928886) (lf 990879889489084564)) (node (lf 828759099600830600) (lf 9445746396616225063072) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 855785096552431766) (lf 17248936169) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 1243039678521868309) (lf 7315628109) (lf 1409068) (lf 1243039678521868309)) (node (lf 53330676293657) (lf 123709890978005) (lf 139650862661696) (lf 53330676293657)) (node (lf 1417261) (lf 7382827111) (lf 1417261) (lf 1417261)) (node (lf 12550750362) (lf 811091) (lf 12550750362) (lf 12550750362))) (node (node (lf 2147688468) (lf 14027399313) (lf 105563317338136) (lf 2147688468)) (node (lf 123708011454617) (lf 1826911) (lf 138553766936676) (lf 123708011454617)) (node (lf 8781505959783715651750) (lf 15638241481) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 140200551866543) (lf 8389607532) (lf 140200551866543) (lf 140200551866543))))) (node (node (node (node (lf 10872832132) (lf 9371810785588483047582) (lf 2089087) (lf 10872832132)) (node (lf 119307280507017) (lf 50583239802948) (lf 139648178307096) (lf 119307280507017)) (node (lf 11476983971) (lf 123710025195679) (lf 11476983971) (lf 11476983971)) (node (lf 12953460911) (lf 130857723322538) (lf 12953460911) (lf 12953460911))) (node (node (lf 13490069641) (lf 1613893) (lf 17249050849) (lf 13490069641)) (node (lf 837756402579759250) (lf 119311441764505) (lf 117659287601196) (lf 837756402579759250)) (node (lf 127005875364007) (lf 123710025179297) (lf 127005875364007) (lf 127005875364007)) (node (lf 3422855189) (lf 1957999) (lf 3422855189) (lf 3422855189))) (node (node (lf 11879587985) (lf 8560226109437932765320) (lf 3260747) (lf 11879587985)) (node (lf 10805829783) (lf 122060556427418) (lf 117660227125306) (lf 10805829783)) (node (lf 1044936280432214152) (lf 59930162274341) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 104465886920854) (lf 15906513073) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 117108257235077) (lf 13758931085) (lf 1736788) (lf 117108257235077)) (node (lf 106113677910169) (lf 123709890928797) (lf 138551887888456) (lf 106113677910169)) (node (lf 8707655931444491223180) (lf 130857387475110) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 106115691405487) (lf 2072789) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 10000375941) (lf 4362584096) (lf 69827176415294) (lf 10000375941)) (node (lf 7969822190145161576596) (lf 990910679573102740) (lf 105563585773596) (lf 7969822190145161576596)) (node (lf 11611185315) (lf 122610245099679) (lf 11611185315) (lf 11611185315)) (node (lf 11879686289) (lf 68726792429645) (lf 11879686289) (lf 11879686289))) (node (node (lf 112711552868493) (lf 117111478853765) (lf 3187075) (lf 112711552868493)) (node (lf 121506840682651) (lf 123709622493337) (lf 102266795671606) (lf 121506840682651)) (node (lf 15637733541) (lf 141302345474209) (lf 15637733541) (lf 15637733541)) (node (lf 3355738132) (lf 16040943791) (lf 3355738132) (lf 3355738132))) (node (node (lf 10403111059) (lf 181426532859980) (lf 3211615) (lf 10403111059)) (node (lf 12819095707) (lf 68725987057749) (lf 109964048269376) (lf 12819095707)) (node (lf 102815948431523) (lf 486445941139210276) (lf 102815948431523) (lf 102815948431523)) (node (lf 12953526425) (lf 1071986469257216176) (lf 12953526425) (lf 12953526425))) (node (node (lf 100615985504407) (lf 8707854109071898083468) (lf 1884262) (lf 100615985504407)) (node (lf 106113677893785) (lf 139103053717661) (lf 126458065109076) (lf 106113677893785)) (node (lf 12819243183) (lf 7047274569) (lf 12819243183) (lf 12819243183)) (node (lf 106115691372703) (lf 8389615723) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 13221666949) (lf 141300197695665) (lf 140754603065534) (lf 13221666949)) (node (lf 1269787) (lf 712786) (lf 125354795368476) (lf 1269787)) (node (lf 15369347237) (lf 53332690051105) (lf 15369347237) (lf 15369347237)) (node (lf 11879686289) (lf 15906726061) (lf 11879686289) (lf 11879686289))) (node (node (lf 918828891648401540) (lf 127008023060679) (lf 3277089) (lf 918828891648401540)) (node (lf 121506840682637) (lf 1008925627905638552) (lf 117659958689846) (lf 121506840682637)) (node (lf 11879620745) (lf 9445746397716005191840) (lf 11879620745) (lf 11879620745)) (node (lf 450610) (lf 1144045712696983726) (lf 450610) (lf 450610))) (node (node (lf 46731190542357) (lf 15705260236) (lf 3219847) (lf 46731190542357)) (node (lf 1318945) (lf 68725718556749) (lf 125357211287616) (lf 1318945)) (node (lf 837765199746654370) (lf 60480119693410) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12752216234) (lf 1007715) (lf 12752216234) (lf 12752216234))) (node (node (lf 118209782145171) (lf 15101206733) (lf 94568200896536) (lf 118209782145171)) (node (lf 123708011454621) (lf 9298167940976811344028) (lf 138552827412566) (lf 123708011454621)) (node (lf 16040452267) (lf 15638257865) (lf 16040452267) (lf 16040452267)) (node (lf 105015911309487) (lf 8523833403) (lf 105015911309487) (lf 105015911309487)))) (node (node (node (lf 10268778629) (lf 1153027620231119008) (lf 141304359002305) (lf 10268778629)) (node (lf 102814874558611) (lf 122060287959190) (lf 100067101294636) (lf 102814874558611)) (node (lf 12282290339) (lf 53332488618016) (lf 12282290339) (lf 12282290339)) (node (lf 12953460881) (lf 15906676909) (lf 12953460881) (lf 12953460881))) (node (node (lf 1433759) (lf 1646665) (lf 3227973) (lf 1433759)) (node (lf 990879889489084556) (lf 6241869907) (lf 139650191573046) (lf 990879889489084556)) (node (lf 1044936280432230564) (lf 6913040483) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 104465954168998) (lf 15906709713) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 86321931657363) (lf 14832771277) (lf 1490998) (lf 86321931657363)) (node (lf 1297089471455658008) (lf 139103322218715) (lf 116561655005256) (lf 1297089471455658008)) (node (lf 130303739125901) (lf 131407143297191) (lf 130303739125901) (lf 130303739125901)) (node (lf 1564735) (lf 811059) (lf 1564735) (lf 1564735))) (node (node (lf 204820) (lf 15101206673) (lf 109961363914776) (lf 204820)) (node (lf 123708011454609) (lf 69825498701911) (lf 139653278580836) (lf 123708011454609)) (node (lf 1450033) (lf 1908937) (lf 1450033) (lf 1450033)) (node (lf 140200551866527) (lf 8389607516) (lf 140200551866527) (lf 140200551866527))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13242628229050d 0x4940a245038986 0xed420b450586ea 0x142607b82208a0f) (w 0x142e07a80e50081 0xf32286c1d502d1 0xfcc1fe450f8322 0x144e07c82248a23)) (q (w 0x6aa28ac1a10359 0x68c0d445178342 0x146e0d081b48a33 0x4140ad451d83be) (w 0x6aa28fc16d02d2 0xe2420045218346 0x3ac07f80408a47 0x149e0ca82208a4b))) (q (q (w 0x6a20d9c1df0365 0xb40254529821a 0x14b616484028a57 0x26c0ec452f8712) (w 0x14ce07d80408a63 0x14d60d4810b028d 0x95a29bc2d907fd 0xd9229cc2eb05c2)) (q (w 0x13c03c453b824a 0x36c18d40cd819a 0xdac1a6453d85a2 0x9ec125453f867e) (w 0xac403080908a83 0x6440cd84a28a87 0x9ec21583d48a8b 0x4722a3c39f032a)))) (q (q (q (w 0x15260a381450206 0x5122a5c1870081 0x6f22a6c1870242 0x324020454f83da) (w 0x47c0de455182de 0x153a2aac0070aa7 0x7a4020454f8242 0x155e0f8841683d3)) (q (w 0x8722acc11f0385 0xffa2adc2250192 0xfcc1ff455d87b2 0x158608f80068abf) (w 0x158e1f6839107f9 0xf522b2c2030381 0x1022b3c1910746 0x6240a2456982ea))) (q (q (w 0x15b609080408ad7 0x15be0a28103028d 0x15c60f981f50081 0x15ce13d82b30679) (w 0x15d609081f70379 0x15a22bbc1fb0381 0x7640ee85698192 0x15ee17f840e8af3)) (q (w 0x7020f4c1e703d1 0x53c0ee457d83f2 0x160604d80408aff 0x160e0fe81ff0081) (w 0x93a2c2c1f703ad 0x52c02045878886 0x162e0bc81448b13 0x16022c6c1870436))))) (q (q (q (q (w 0x52c2c245818296 0x26c0fc81d88b0b 0xffa2c2c5850082 0x6241e9458f87b6) (w 0xf6c2074591876a 0x6ac1f0828a8b27 0x165e14082948b2b 0x166606882c50621)) (q (w 0xff22cdc1a3035d 0xddc11c459d87da 0xcfc1a5459f847a 0x10bc220824e8b43) (w 0x11c0b88040885f 0x168e0e782228883 0x9222a5c19f0a95 0x102010c021045e))) (q (q (w 0x35c107422f8312 0x16961ca83ca8493 0x44e08d8113000d 0x32c08dc0470081) (w 0x3e40cc85a28b4f 0x9a41c282568b47 0x16ae0f281d88b53 0x16b61a583d707f9)) (q (w 0x14ca2d7c0710385 0x41c0ad453381d2 0xcc0b645b182e6 0x93c21884468b67) (w 0x47c0df4431889a 0x1136041813c888f 0x8422dac19b07a9 0x7340e045b781ae)))) (q (q (q (w 0x16c29045b980e2 0x16f60ef81be8b77 0xa322dfc0710381 0xf7414545c18452) (w 0xb442e045c3869a 0x37403e45c580b6 0x172603882a08b8f 0x93a2e5c281050d)) (q (w 0x1dc0e14445888a 0x173e0ef81c08b9b 0x8422e8c2810511 0x4940df421181b6) (w 0x175606880aa8ba7 0x14a22ebc33f06ad 0xe9c1e845d98346 0x64c0c180408bb7))) (q (q (w 0x177e17e82a28bbb 0x6b41f0c3e10511 0x17860d081a8835b 0xa222f1c3d90511) (w 0x17c00345e5859e 0x7022f4c0630bcf 0x70a2f5c0410192 0x71a2f5c5eb0242)) (q (w 0x6aa0e3c1c10266 0x6840db45ed80aa 0x17c61c484028bdf 0xffa224c449049d) (w 0x17d61f985f385aa 0x16c1f0c3e10355 0x17e60c6821c8bef 0x5122a7c1c90a9d)))))) (q (q (q (q (q (w 0x115421f45fb8052 0xb407680c2887f 0x17fe1f6840e8bfb 0x512300c1bb0289) (w 0xd8a301c19d004e 0x2f2302c1230766 0x14540038053013e 0x181e085810f022a)) (q (w 0x1826087814f02c5 0xf82305c58f0355 0xffa306c2c900b2 0x94417b460f87da) (w 0x163c0d442f785f6 0x1846140829685f7 0x184e1ff83d9050d 0x135c30ac10d05f5))) (q (q (w 0x66c0f582228c2f 0x100c1c884c9039e 0xa0c17b80ef0abe 0x186621182c907f2) (w 0x185c30c86150905 0xd4a30ac2c90c1a 0x184c08582270be2 0xb2430a837b05f6)) (q (w 0xf2c191841485f7 0x14a426b837b0726 0x95c1d681a10842 0x17c617d82eb05c2) (w 0x123c30ac05b0355 0x17c625881a10be2 0x174230bc1cf0449 0x15c420c461980b6)))) (q (q (q (w 0x186e210827f0646 0x10841da85250441 0x1876210841b0336 0xf4409a85a902f9) (w 0x88c02083b50b22 0x187419282c10616 0x120a09ac19b0842 0x16461bd81a9021a)) (q (w 0x108409a80ff0441 0x148c1ea41358336 0x7ac23d83f30b22 0xb2423c81a1026a) (w 0x4d630d819b0842 0x185a2c8c0230095 0x17c40cd813501fa 0x4d617d860d0842))) (q (q (w 0x17c619d830b0081 0x24a30dc1990449 0x1744269461d80e2 0x254049805300e2) (w 0x80410180408ba3 0x6fc03585608403 0x8c00f82010382 0x80420c4203839a)) (q (w 0x2340dd813c8c3f 0xb8401c800f0022 0x106420a83ad04ae 0x187c0ce859104d6) (w 0xb242e8832b0642 0x187a101c203039a 0x574101832501f6 0xc8c19085f08407))))) (q (q (q (q (w 0x168c11181870832 0x73410180fd03e2 0xc2c2a582228407 0x7c40e48419064a) (w 0x4d4210820308fa 0x106a09ac2fb0c1a 0x80e2a585710616 0xc8c185854b07a1)) (q (w 0x7b402042fb884a 0x3f417b432383de 0xe0c12b45d181de 0xe0e1e983d504d2) (w 0x14d22f8c121037d 0xde40e780290336 0xfb41c8848709fe 0xb242c783ff0806))) (q (q (w 0x18861bd83528a6b 0x100c0d483890216 0x184c113822909fe 0x1bc2b646238342) (w 0x86a312c1c1037e 0x66c2af84cd03ca 0xfe414185d10592 0x13a431184bf0396)) (q (w 0x121e29a82c9090e 0x121c25fc2c90c1d 0x121c30784dc890f 0x4d6164860d026a) (w 0xa7a243c11706a5 0x53c156800700da 0xa1c14081dd09a6 0x45c1a982270462)))) (q (q (q (w 0xf74142834c80db 0xb0c160806c8463 0x45c1a9826305e6 0x6a2036c2830592) (w 0x6842018613068e 0x11f402c828c84c7 0x45c1a9806d044e 0x128c1fc826309ae)) (q (w 0x157c260852f026a 0x77c0eb406d8592 0xb8412b8153036a 0x45e0d0805b091e) (w 0x45a142c0b303b9 0x145c02d848f05d6 0x130409a84a300da 0x142036c2c90abe))) (q (q (w 0x1b4258411781a6 0xed420d406d86fe 0xc9407f85250ae2 0xc9602d851685d7) (w 0x14961d6839707a1 0x12a29ac37f0705 0x67c101460d804e 0xb8429c83ad0a6a)) (q (w 0x17dc245420384f6 0x65429282c90a72 0xf4a170c42b04f6 0x123229ac3730762) (w 0x7ac11046138a72 0x16c17586130c47 0x10ac13d81950a4a 0x684164855f0356))))))) (q (q (q (q (q (q (w 0x17dc24442e185c2 0x10ac16482e10406 0x80c25f84ac8407 0xdfc2a383ea8407) (w 0xbe2170c3f90506 0xbae025826b005a 0x80a17cc3a507a1 0xb405d420385c2)) (q (w 0x34c02782e18082 0x454003805f011a 0x13c28d849e809f 0x15bc2c6821b03be) (w 0x66c1bf81cf028e 0x13e1fc85d105ee 0x762292c27d0a55 0x16040b4452b8586))) (q (q (w 0x14ac179826b0176 0x9a4179454785ee 0x13a2a3c52b0a8e 0x13e01482830406) (w 0x146e2af851b095d 0x14922c6c1df03d2 0x5b2313c19501e6 0xa2408583d90a46)) (q (w 0xb2402980b9035a 0x1040a581da8a47 0xbdc2a380af01c6 0xd1c1a984c88c53) (w 0xf6411383fb0712 0x1454144828d0216 0x18a423d84af00b2 0xbdc164855f0a46)))) (q (q (q (w 0x6b2315c3f90506 0xdfc315462d8216 0xbdc313862b832a 0x189c2c683f90506) (w 0xfe414182f70592 0xd4a2c6c203009e 0xe241a384ab06f2 0xa341ec822707f6)) (q (w 0x16428a810b0512 0x16321bcc49f08ee 0xb240278379004e 0x7a42af84608c4f) (w 0x18aa313c2c90c4e 0xde42c68627004e 0x13e1648203009e 0x147a101c1cf0435))) (q (q (w 0xbcc12982690a1a 0xb429180bb0586 0xbdc01e80f30326 0x13321bcc3f90506) (w 0x1336164855f0c1e 0x8222c6c15303ad 0x182a313c03d0076 0x54c29c462b80b2)) (q (w 0x1040f4809b03b6 0x1b20c1c1930306 0x135a027c135009e 0xf32036c37b04c6) (w 0x1374216840d074e 0x18c628680ba8c5f 0x7fc0fe8041005a 0xbaa317c1df0c5e))))) (q (q (q (q (w 0x14ac01182f304be 0x151e17b862f0a8e 0x3b4070858902d1 0xe242a38589816e) (w 0xfe417b82c907f6 0x135c1cf84868a8f 0xf6414382270452 0x1304291806d0a8e)) (q (w 0xa0c17b82c90abe 0x1b609a854507f2 0x1c020807500a1 0xc40a5814f00eb) (w 0x5b40b2802d0166 0xfe414182f70a46 0xfec26983890a8a 0x179408583d90502))) (q (q (w 0x1b423e80590a2a 0x133c26a855f0982 0x13c09a82c90962 0xe7e1bc81e880db) (w 0x9a42d98115000d 0x2ec179809f0c12 0x18a4079802d0a56 0xa0c17b8523073e)) (q (w 0x1b40c6806d07f2 0x73c0d9821a873f 0xa0c243c5d10342 0xb242af84af07f2) (w 0x188226ac06d073e 0xf641fd85478712 0x6b408582890c43 0x11ec02c828d044e)))) (q (q (q (w 0x98c26484d50abe 0xe7c164855f095e 0x18a2036c06d031a 0x128a05ac0f3016a) (w 0x4d41fc8283090e 0xe7e09a84a30336 0x121e0f585310a95 0x98c25586210bc9)) (q (w 0xa3411385150216 0x12a424f847700b2 0xb24036849f073e 0x8c4143406d826a) (w 0x44c26b83710452 0x6b402980bb013e 0xe5c0b540bb8216 0x13040a982850176))) (q (q (w 0x123c29c80f10abe 0x13c16484cf0bee 0x10ac30b411380da 0xb40f4416b832a) (w 0x8c60ca82210c62 0xfe414185d102d5 0x14e41cc84fe82d7 0xf641f682870452)) (q (w 0x98e164838907f6 0x14e40a9828502d1 0x44c0b5806c850f 0xb24315847c8227) (w 0x7ac131416b8226 0x3dc21582310a12 0x58a118c18d0a46 0x14e40a982850c5a)))))) (q (q (q (q (q (w 0x8c423f80590306 0xc403a41838592 0x5340a8802d0166 0x634291816502da) (w 0xa041fd84c70712 0x6b4144810b07b2 0x157c23d861300b2 0x1d60c180ad0592)) (q (w 0x8a41fd8547092d 0xa3408583d9044e 0x124402c81ad0512 0x5ac03a85f708ea) (w 0xb24089804f00da 0xf641f9850280eb 0x121c31141138802 0x103413f85da82d7))) (q (q (w 0x10ac11081df03d2 0xfb41fd83890a8a 0x3dc164816b095a 0x1d4251806d0856) (w 0xe4c089416b826a 0x9fc1e841138712 0xbec20d8571033e 0x183c25683ad0226)) (q (w 0xb24141842b02d6 0x1d429c804f0946 0x1222027c06d026a 0x127c0d0804f0c2a) (w 0xbaa027c13500ea 0x5b4003825f0016 0x16a4057809f05e6 0x14ac0cb802d029e)))) (q (q (q (w 0x7ec2c281d703b2 0x1b62af84c08017 0xa0c02782c90016 0x124318400b87f2) (w 0x1041d3802d07a2 0x77c0fb81f9081a 0x162402c847c80eb 0x16cc08580bb035a)) (q (w 0x1d429582f304d6 0xfe421682830a46 0xfb41fd8389009e 0x1514164800b09ba) (w 0x5dc1db40af826a 0xe0c1e8816906e6 0xbcc129825f04d6 0xa0c29180750a56))) (q (q (w 0x133c2a283ed07f2 0xb241fd8389015e 0xfb41fc842d026a 0x1b4027800b09ba) (w 0x72410d400b8592 0xa0c0f280b500eb 0xc8a057c18d07f2 0x16403e40b586f2)) (q (w 0x35c2e8855f08f6 0xa0c1fc81c90436 0x9a41e840bb8592 0x2d405d411384be) (w 0x634027800b015e 0xa1c036400b8016 0x2c29c83970592 0x1b409a854480db))))) (q (q (q (q (w 0x724215822480db 0x1c414e40af81ee 0x1b40c680ae816b 0x157a005c04f0016) (w 0x17dc247406d8592 0xf42057c00b0592 0x7c426640bb876a 0xcbc10e416b83ca)) (q (w 0xa0c17b81c90436 0x5a20b5c16b07f2 0x5aa0c1c26904d6 0x13c00580af031a) (w 0x7942af84a08017 0x23409881bc815f 0x6640c3804100de 0x72410e416b8396))) (q (q (w 0x102113c2c9015e 0x6640c3821f01c6 0x2bc11381c90463 0x72c10d42278592) (w 0xfe414185d104bf 0x1f2131c2c9015e 0x72410d826981ae 0x2bc131847700b2)) (q (w 0x1bc2aa42638592 0x5ac020805f00c6 0xb240578199030e 0x89c13182170432) (w 0x2bc3158476815f 0xb241f040af8592 0x2bc244816b80b6 0x9ac0078038815f)))) (q (q (q (w 0x85e0118591012a 0x13c00580af0945 0x114c21b400b826a 0x7540b1404f8872) (w 0x115c22840af817e 0x4d612783a90886 0x157a0c7c18f0081 0x9429241d5859e)) (q (w 0x2fc2c081628433 0x57e0af81d6844f 0x102127c14f03ad 0x7620c2c197030a) (w 0xc40038263813e 0xa060b2816d029e 0x95c00482610095 0x28c04f838500d2))) (q (q (w 0x89c06180bf02c6 0xa1616c85f6844f 0x2fc00a809f00d1 0x2be01680af0186) (w 0x57e140815f044d 0xd2a113c0770381 0x11c2a8428187be 0x16441e18224808f)) (q (w 0x6b214ec1cf050f 0xa7428642eb859e 0xa760f4802d017e 0xbce0ef82cf0a35) (w 0xbcc17bc42b08d5 0x2c14e81cf044a 0x42c175429d88c6 0x5460a8816485d7)))))))) (q (q (q (q (q (q (q (w 0xa76231829d0405 0x2ac12a82870a3d 0x2fc0f785fd00be 0xb40f681e50016) (w 0xa740e5821b0646 0x2bc0f4428788c6 0xa0c303815e815f 0x57c02c82ea853b)) (q (w 0xa7414184790972 0x58a0afc283015e 0x754257415b82b6 0x2c0af85ef0972) (w 0x8820afc28708c6 0x2c14180af0856 0x2be0af828708c6 0x954001811502b5))) (q (q (w 0x30c02680ab00d2 0x1482055c02d017e 0x17bc23c84af00b2 0x1d2057c287015e) (w 0x56e057846303ca 0x7b40f780ab0645 0x2c141815b00ea 0x2e057828708c6)) (q (w 0x2e005828508b5 0x1532055c3750c09 0xdac2d040af8392 0x86158802082b7) (w 0x18920afc37f0c05 0x115c2c34163839a 0xa1622a843283ab 0x95a143c43d0875)))) (q (q (q (w 0x294003429d82a6 0x7600e804a85d7 0x12a175c2eb03b1 0x95a012c02504fa) (w 0x63410142f38b1a 0xbee02c81aa8407 0x1012197c3a104ad 0x8a42e143798746)) (q (w 0xe6619f835a8707 0x112a1cfc3f70af5 0x1772139c273085e 0xea6112821f03de) (w 0xc02001c00300d1 0x68c0e94301889e 0xf0e17e840e83a7 0x117a137c03304dd))) (q (q (w 0x7c40e041b7836e 0xb6e21882da8803 0xd6a215c3ad0829 0xfcc29b442d87ba) (w 0xebe1d783d0885f 0x183a218c1df0835 0x9e417c42d985b2 0x9c41e74197832e)) (q (w 0x6840f181b484f3 0x8be0ce822e836b 0x186a17cc0d900f9 0x68417d443381e6) (w 0xf2c0b883b6886f 0x31c0e0417187aa 0x10e614081a8876f 0xff412e82cb0889))))) (q (q (q (q (w 0xfc41ff443b87fe 0x15742f2443d8596 0xe341fe4443859e 0x9c123438d87de) (w 0x113e1bf83d28897 0x1102149c42d0525 0x7c410f821d076e 0x10b61d58362876f)) (q (w 0x11060d483df0699 0x1652228c4270acd 0x7340df44538452 0x7342824455824a) (w 0x11f616885f688af 0xff2243c2c90809 0x4341c881a907b6 0xb5402a860a8943))) (q (q (w 0x1c415382a08953 0x12ae03585428543 0x1040e2c06f0389 0x12e60cc81870646) (w 0x4940e144cd839e 0x140e0d0852889ab 0xf7614583dd0691 0xe4421cc10d0871)) (q (w 0xfbc1c583fc8a13 0x5461cb81508a1b 0x4260ba81790211 0x17ca08dc0c50235) (w 0x5bc0c7451b87da 0x16c02a8480831f 0x3600682348a47 0x2604780090125)))) (q (q (q (w 0x51a292c027028d 0x7cc28345378052 0x151e0f2821c8a73 0x11222a6c17502b1) (w 0x99411a4287850e 0x154608c81468893 0xa8a2aac3ed0815 0x34c0df455d81aa)) (q (w 0x158c24245678386 0x10ee286843a8b03 0x3022c3c36d0731 0x1dc1514589813e) (w 0x8c6118821c8b2b 0x168609081f7037d 0xc8a2d4c2c90b81 0x6fa118c2310866))) (q (q (w 0x15340ee443383ca 0x14000825505d6 0xdb41a540a5814a 0x54c0ee42eb867e) (w 0xdb4114834c8697 0xb04189434d867e 0x1536214837886db 0x17b229cc4230a71)) (q (w 0x72411845b38346 0x1706167860e8463 0x170e1d2839704ad 0xe4e1ce839304ad) (w 0xe761c782d30805 0x174627f81e30975 0xf322edc0a303b1 0x66c11245e58276)))))) (q (q (q (q (q (w 0x5560aa81d68be7 0x89410f819f0ae1 0x5560f381548bfb 0x10120f3c03102d9) (w 0x66c1104603872a 0x74e1fb81d28c0b 0x6c2303c19b0435 0x8a41ee460b821a)) (q (w 0x28c2bf43dd86e2 0x30402180368c27 0x5841c34615817a 0x1614103810902f6) (w 0x7a42c181dd019e 0x184c019802d04ae 0x63c3044109829e 0x93c084857f019e))) (q (q (w 0x13b402c84828213 0xbc41718256829f 0x63e114834e82c3 0x171a0f3c11503cd) (w 0xbb4202420780b2 0x171e03581c28aff 0x182601880630185 0x2a309c2ff0b2d)) (q (w 0x16c144400b831a 0x18860f0820e831b 0x96618d82590639 0xf2a1dbc3b70aad) (w 0xcba1e5c3a104ea 0x107c1db4557872a 0xd9c2cf8362876f 0xe061c0813486cf)))) (q (q (q (w 0x24402380150279 0x1352004c01f0012 0x8040b1441f839a 0x866076821889ab) (w 0x1022cfc22f0a09 0x77c107462381da 0x143e1ba850e8c4b 0x18a607c80e70081)) (q (w 0x13320cfc19f07a9 0x4940de44cd824a 0x16642ca462b839a 0x17aa2ccc07700a2) (w 0x22e045862d81da 0x102a316c0850c59 0xdd41b24135826a 0x14f424d462f824a))) (q (q (w 0x11f42e0849a8a7b 0x18ce30884688c63 0x5140bf85bd0419 0x734092802906ee) (w 0x159c043859e8c6b 0x18de09281cd0386 0x15ee09285bd0af5 0x15ee2bd83d90529)) (q (w 0x15ea2dec5bd041d 0x18e6269857b85fe 0xb8230cc2d10c31 0x146c27842e1813e) (w 0xb4424d463b8926 0x8c2ae80408c7b 0x70c3168179011a 0x5e603881cd0382))))) (q (q (q (q (w 0x35c046801f000d 0x18940de455d8636 0x3b407080410242 0x73400f808d01ae) (w 0x8ec0bc462d800e 0x70a31fc283056a 0x17c2b0c0630ac2 0x1c40e6863f0c83)) (q (w 0x126231fc283056a 0x11f4248449988fa 0x7c124808c8c87 0x18dc11d8599000e) (w 0x7040e1811f03be 0x73414182b500e2 0xf641e182a28493 0x8a41f284968787))) (q (q (w 0xf0c144828b05a2 0x7040ef823b0c86 0x92402982b500e2 0xa0c31b863f039a) (w 0xa262b681bc8493 0x92612482ad0c65 0x18c2145c5ff0a79 0x47c011808d0bd2)) (q (w 0x16e40e181f90082 0x70e03881cd0aea 0x784265851b0919 0x1c40e686410516) (w 0x17fc31e831a8517 0x70c0ef80d70116 0x126a045c0710b72 0x157416782d10c5a)))) (q (q (q (w 0x8ec045828b0b32 0x1c42ac82490c6e 0x22e0e68283056a 0x22a0e1c06302f1) (w 0x8ec15a80710bbe 0x188a045c2830c6e 0x13da145c08d01c2 0xab4309831b8b82)) (q (w 0x5e2045c2490116 0x5e60e685590bd2 0x92601180ed0119 0x5e424dc3e70569) (w 0x16e229ec6370476 0x124c06d820f03be 0x14f424d855d854e 0x1574234453d8116))) (q (q (w 0xac4233459985fe 0x14f6045853d0bbf 0xf641fb8295098d 0x78414c84c68bd3) (w 0x11a22f4c5e9081e 0x17a62f4862385fe 0x92316c29908d1 0x15bc00381630022)) (q (w 0x77c1bf822f028e 0xbfc14a83d9081e 0x21c24d82b109d6 0x1c4035806f010a) (w 0x9604581cd0a7a 0xa22043c1790ab9 0x77c0e682490afa 0xc5c310820f098e))))))) (q (q (q (q (q (q (w 0x166427b80650c1e 0x21c15a862d05fe 0x9404586370476 0x21e311862c804b) (w 0x22c2ef802500e2 0x9240e185e6804b 0x16e40fc80410ab2 0x632045c1cd0aea)) (q (w 0x1304045848f05a2 0x8ec20783c307ee 0xa2a045c637055a 0x22a0b1c01f00c6) (w 0xf3a045c1cd0b9e 0x8642a4827d0736 0x58c2be822f0082 0xe9c26d857506fe))) (q (q (w 0xe7c20885ff0982 0xa2a0bcc029039a 0x4840b1800700be 0x5e40ef8553037a) (w 0x22c26982b50052 0x63601281cd0506 0x133c0e1c36f0525 0xa9c15884d30433)) (q (w 0x18dc26c818d09a2 0x22c268418d804a 0x1864269408b854e 0x134415882188517) (w 0x123c04584d30516 0x9431b84d9031a 0x1c414c84d28117 0xa8a045c0250116)))) (q (q (q (w 0x134c03882ad0476 0x9404582fd05fe 0x10241ae40258c6e 0x57e0af80408117) (w 0x96239802508d5 0x24404780450bd5 0x1264277404580e2 0x86613e824a831b)) (q (w 0x112145c2ff0385 0xa4e0e680710ac2 0xa5619f836b06b5 0x35c312418d831a) (w 0x15bc00341c18382 0x8661bf821886bb 0xdfc117802106b9 0x17c14940218052))) (q (q (w 0x11b2149c1cd008a 0xbfc14c435d87ca 0x9414980868737 0x13b423e8496810f) (w 0xf941f38087031a 0x15640048006810f 0x73403885cd0c56 0x8c2cf418d824a)) (q (w 0x159c0df817b0082 0x7340c6812506ce 0x135a043c025010e 0x77c0bc41bf852a) (w 0x24c07680e10512 0xbfc0e184cf0052 0x19c0034179839a 0x63431c42898a86))))) (q (q (q (q (w 0xa24318863a8787 0xa4c2ac823b0052 0x9403880450b92 0xc6c2754289839a) (w 0x9242f5431b8736 0xf3e03281cd011e 0xfde02085a10bd1 0x1940e6809501da)) (q (w 0xfda24bc3cf00de 0xf3c03784970046 0xa240e680250636 0x146c24a431b810e) (w 0xa2418d839b09ee 0xe9c1b34289810e 0x183c2de83170aaa 0x7342bd812509ee))) (q (q (w 0x21c0128289031a 0x170401084d0831b 0x70c035806f099e 0x8f426982ff02f2) (w 0x13640e680250526 0x8428d848e8043 0x21c0c683c309b6 0x8623581cd004a)) (q (w 0x11ca012c10b0a31 0xd3427f40218042 0x5e60868440810f 0x6360f181e1095d) (w 0xa2604f834b04ad 0x862f7802108bd 0x10e2149c36b0bad 0x17bc22f431786e2)))) (q (q (q (w 0x119c10384588637 0x81e231846b0042 0x147a1a5c3a10809 0x60c135811302ee) (w 0x5de1c783fa8227 0x81a03bc077053d 0x60e203820b0506 0x22e0e1836f0115)) (q (w 0x252103c37f0a81 0x8f4103434d8046 0x244038823c86cf 0x81e1598029040e) (w 0xdfc11785250081 0x1cc04c80508737 0x52c28580be80e7 0xcc144409983b6))) (q (q (w 0xb5c0bb41db8b12 0xb7c179848882ef 0x1a144c2ed05d2 0x93e131824f0c12) (w 0x63a10cc0270431 0x1c4242418f86e2 0x176c12b42f389ee 0xe8c2bf43c38b1a)) (q (w 0xfde2048356879f 0xa42dc85d306cd 0x1a1b3c2b3039a 0x180404944098032) (w 0x8bc29980410046 0x7e60e681f903ee 0x9be13b83a504dd 0x183c12e82bd0701)))))) (q (q (q (q (q (w 0xe140ee42bd8b3a 0xe162b184f08703 0xdac1b8845509c9 0x139c1148178874b) (w 0xe9425941798ac6 0xe142c0817906e2 0xe620bcc1e303be 0xc0409a4385874a)) (q (w 0xfb418a838503aa 0x183c0bb82cd0c22 0x4d60ef83ed0a1a 0x4d42dc861109ed) (w 0x70a09ac45903be 0x13ac277833f07ee 0xe940e685b90ba6 0x77c09a848109be))) (q (q (w 0x122c078824e826b 0x12f40bbc49f05b2 0x4d423c84b5031a 0x4d60f181df02f2) (w 0x174c27a808b09f5 0x120c0ef81cd0b72 0x78c09a84e30976 0x1c04f8098826b)) (q (w 0x424019826f045a 0x11dc16c84750786 0x78423d81df0ac6 0xd9a019c481090a) (w 0x158c0bb409983be 0x77c04c818d097a 0xd9c25a409983c6 0xcc0f181df0132)))) (q (q (q (w 0xd9c25d4033826a 0x77c09a80330906 0x60c240403383c6 0x266203820b0042) (w 0x26401984bf0909 0x172c2dc84f6813f 0x77c30784e70452 0x27c04c80330592)) (q (w 0x27c04c81df06ce 0x27c30784fc813f 0x27e04c80330592 0x78c04f84bf0979) (w 0x13c204fc0990066 0xcc164809f0c1e 0xbb430140338132 0x15fc2ed83a104ae))) (q (q (w 0x11da09ac427013f 0x6c4086837f08a2 0x148c229847f04f6 0x120c23d813508ea) (w 0xcc0f081df0132 0x16c2298464826b 0xe242bf849082ef 0x176c24441798452)) (q (w 0x180c20283a3065e 0x11040bc82808307 0xa240c141798352 0x2642138179021a) (w 0xd9c0ef8177074a 0x2640ef8033026a 0x16e430884f482ef 0x118409a817703be))))) (q (q (q (q (w 0x114424f413583c2 0x9ec0d8810d06fe 0x5de02d84530966 0x109c0bb809f0915) (w 0x101c09a85d1031a 0xcc0f181df0132 0xdfc0fc403388ce 0xb6427382b306ce)) (q (w 0x118204fc05b08a6 0x13f204fc09f0b76 0x116404c809f05b2 0x60402780de813f) (w 0x158c027c20d041e 0xcc04c831508e2 0xf4204fc46d013e 0xbf420883a70aae))) (q (q (w 0x35c2b9833b05be 0x109c106820f02fe 0x129209ac27b0566 0x5de2138491079e) (w 0x16c229813508c9 0x1104086845c82f3 0x60c1e7845a8307 0x60e1b88229084e)) (q (w 0x11940e68635040d 0x63608681b100a6 0x60c0c6813502ed 0x27c019809902f2) (w 0x27e22f846d08b2 0x119c04f80330371 0x11ba04fc3e50067 0x174c23484650116)))) (q (q (q (w 0x117c0e685b906ce 0x26422c81e303be 0x37c0ea84348117 0xb3416b820f071a) (w 0x26418a82d90c1e 0x13a06fc4710116 0x22c04c831505b2 0x127a027c47101be)) (q (w 0x27c027408b8212 0x26602c807e809f 0x165a06fc2870301 0x8bc306413585fa) (w 0x5e621b84bc82ef 0x95a0c0c41d06f1 0x1642294183858e 0x6e60648204831b))) (q (q (w 0x70e0d081a3095d 0x75602085830a0d 0x1020f1c1fb08c1 0x10c05e41f98a62) (w 0x43417540c18182 0x44409f42058722 0x8b602a8516840f 0x82040c0dd0101)) (q (w 0x132206ec0fb0c52 0xaf4206424f8a7e 0x784137c3ed0bfe 0xa0613e83d283c3) (w 0x75420c80d103b1 0x3e40f440d18b06 0x8d20eac225043a 0x1752009c01304ce))))))))) (q (q (q (q (q (q (q (q (w 0xafc1f14235858a 0xff412e82db0686 0x68c2af850d04bb 0x99e0d182fb07e6) (w 0x50e01483770285 0x89410f81ef0a95 0xa260c3821c850f 0xaf61f882cb07f5)) (q (w 0x1542103c11f040d 0x168c26a42bf803e 0x14c0d742cd8846 0xbae0e781d485af) (w 0x7a20fcc1e903f1 0x64e112821f0326 0x153a17dc2ad0c39 0x1f2042c629010a))) (q (q (w 0x4340c7430180aa 0x5ae0b58404831f 0x27a026c04d0469 0x264027409f8132) (w 0x1640868514809f 0xd9e282846e846b 0x8f211dc3550475 0xec4237423d86aa)) (q (w 0xd861b0846e86ef 0x11ba1b2c36508dd 0xd54094436386c6 0xdce1b9846e8253) (w 0x11ba1bac37508dd 0xeac2374125824a 0xe361d9846e870b 0x11ba11bc23708dd)))) (q (q (q (w 0x48c237435f86be 0x49e093846e8247 0x11ba1ccc53b08dd 0x2ac23743a58a6a) (w 0xeae216846e8157 0x11ba0b8c35502e1 0x143c2374355883e 0xece266846e8763)) (q (w 0x11ba1e1c62f08dd 0x115c23743cf8ba6 0x50e0a1846e87c7 0xfde1da81f30835) (w 0xfee1bf827d0895 0x122a206c05505f1 0x100a045c4af0116 0x6642c8441185aa))) (q (q (w 0x75407385dc8333 0x1bc02041d58326 0x7340928142883f 0x10b60e683ce8287) (w 0x73c10981c50a95 0x72e0e582868427 0x88a166c1f10599 0x8c19144358646)) (q (w 0x7b43144437879e 0x73c0cd81cb043a 0x7b60f481d88397 0x1e406980c70441) (w 0x34e24381ac818f 0xf320d6c6290125 0x10a40cd8395070a 0xe141c3444186ea))))) (q (q (q (q (w 0x87c0c3811a8897 0x7242a381e50b56 0x61e1bb84148237 0x17ea073c0e70a95) (w 0x14e40204451839e 0x4341b585ac88a7 0x3e41a644558722 0x99e1338518869b)) (q (w 0x14da0b3c5b102cd 0x1ac2bb445786fe 0x2f223ac1cd08df 0xd9a060c0c10af2) (w 0x11342a74367886e 0x118a21bc6290242 0x8422c846b0102 0x11360cd84508043))) (q (q (w 0xbae214819b05d5 0x8620e84270041 0x11aa20ec3850b49 0x109423540f781ee) (w 0x109e213846a884b 0x11aa172c2e508d5 0xc8423542af855e 0xbb6176846a8643)) (q (w 0x11aa07ac0f508d5 0xb9c23540f181e2 0x1086210846a85cf 0x11aa174c2e908d5) (w 0xc24235427784ee 0xc16182846a8613 0x11aa183c30708d5 0x9ec235430b8616)))) (q (q (q (w 0xcc6198846a84f7 0x11aa194c32908d5 0xccc235427f84fe 0xcae195846a8667) (w 0x11aa196c32d08d5 0xaa423542b38566 0xaae155846a8553 0x11aa152c2a508d5)) (q (w 0x3f42354327864e 0xb7616e846a81fb 0x11aa16fc2df08d5 0x3ac23543038606) (w 0x3a6074846a81d7 0x11aa072c0e508d5 0x3ec23540ff81fe 0xcf619e846a81f7))) (q (q (w 0x11aa19ac33508d5 0xce42354337866e 0xcee19d846a8673 0xbd2188c3150621) (w 0xc5415b42f5862a 0xad618a82b4856f 0x372010c4290041 0x108c1fb40dd807a)) (q (w 0xa1e0e48286862b 0xd320ccc0f90331 0xdfc226434d839e 0x5de01d817687ef) (w 0x10da1b3c1cf06cd 0x82c0054437839e 0x82e1c683d28017 0xf5204fc283013d)))))) (q (q (q (q (q (w 0xba4202444d84f6 0xcdc024833488a3 0x11de13f857088d7 0x1a4052838104ad) (w 0x2c6058800f04da 0xcf2136c42908a1 0xc2c218438184ee 0x10840bf8185041a)) (q (w 0x8ac21f8444841b 0xc4616283108457 0xb7c218c2e904ad 0x30605180c0887f) (w 0x64c10e80ff03d1 0x9e01381408327 0xf420a0c37f0899 0xccc21a444d84fe))) (q (q (w 0x9fc19d443584fe 0xbd40aa81f888a3 0xe440ad41558c06 0x7e61bf83cc82b7) (w 0xbd607580ff0081 0xcd223dc18507a1 0x3fc14344898552 0xc8c10e448b8646)) (q (w 0x12661828186892f 0xd5a07ac0f50081 0x1cc020435786de 0x1ce035805f0492) (w 0x932091c1230ad5 0x10d2124c37f04f6 0xacc19e443585ee 0x882078c27b01e2)))) (q (q (q (w 0x494219449b83d2 0xbdc245449f8392 0x12fc17b821c897f 0x87225fc1c90336) (w 0xa1c24580eb0a96 0x88a245c1c90852 0x135a263c2f701fa 0x3c05f44cd87ca)) (q (w 0x6840db44d9817a 0x13be0e7860689cb 0xc4a278c2f70c09 0x94413b833901aa) (w 0xcdc13d82b889f7 0x3b417044fd8672 0x98c2c181fd03fe 0x5ec0dc426380be))) (q (q (w 0x105420c82010b06 0x3ec074804082f7 0x6e61d9836681d3 0x3c1f58061000d) (w 0xdec1e4808d0b22 0x4f40a3811f0376 0x13bc21483230046 0x21604281cd0336)) (q (w 0x8c170c3230435 0x84c21b813d06cf 0x107c047413d839a 0x23e31481cd069a) (w 0x24c011813105c1 0x48431481cd010a 0x6ec10d4085827a 0x1bc2a586290427))))) (q (q (q (q (w 0x4f40908085039a 0xa1c0738436810b 0xacc0494085810a 0xf5c1ac413d8052) (w 0xe413584fa85c3 0x8c19181bc86b3 0xece04281cd025a 0x7342a786290119)) (q (w 0x6b62a781ac8793 0x139a20fc015000d 0x454252856307ce 0x21416684e909c6) (w 0xe7e1cf82ae886f 0xc8c1cf82d70699 0x10dc003844703be 0x10cc26181a30b8e))) (q (q (w 0x214097810b039a 0x13a411d82a109c2 0xf2216bc1b9059a 0xb5a1a6c06b00c2) (w 0xb5a1cfc0850222 0xd341cf80070232 0x25216bc08509be 0xbca1cfc0fd055e)) (q (w 0x13d4253856307ce 0x8ec150807b0516 0x6e40428119022a 0x10a4102850085e7) (w 0x81627f84ad0396 0x464166811505e6 0xf241cf81b9010a 0xb5c04281cd002a)))) (q (q (q (w 0x10ce14581b885e7 0xc8c13f82170679 0x73408784c705ee 0x85e07e80850272) (w 0x131c17b84510645 0x85c003443781fa 0x10cc157839f00ca 0xb5c234834d039a)) (q (w 0xbcc0dc823b0542 0x4441668204842f 0x1c0dc8085021e 0xb5c1a682f3042e) (w 0x13cc14584be840b 0x1ac2e6840109d6 0x66210bc1b9039a 0xc8c118827f06b2))) (q (q (w 0xa2c07e84c705ee 0x16bc27582cd09e6 0x6e40e68007021e 0x43e042812f0272) (w 0x25419184350b21 0x13ac14580fd098e 0xf24166807109e6 0x85c08780150022)) (q (w 0x6e40e682d7040a 0x43e042812f0272 0x6b2097c59b049d 0xdfc0874139839a) (w 0x6661a68006821f 0x15ba0d6c1ef0389 0x2140e681030972 0x152c10981448207))))))) (q (q (q (q (q (q (w 0x66400a83c900de 0x2bc3148085039a 0xfec15a41998206 0x740dd85a30662) (w 0x152c020823d028a 0xf24047806f00e2 0x73400c80150022 0x2bc31480850372)) (q (w 0x97a00cc10f0332 0x23e042801d8256 0x42c0f2859b0989 0x23c0de41c5810a) (w 0x1ac1e48053038a 0x40c0cc8019000e 0x73408780af0c52 0x183c30c84f68033))) (q (q (w 0x18a400e408f85a2 0x132a00ec0850242 0x7c423940af8b36 0x21408580ae8207) (w 0x79408184bf0b82 0x14c00e82870852 0x48431480190792 0x484314821a803b)) (q (w 0x214095801d0376 0xad425f401d839a 0x7400c828307ee 0xc8c13f833c815f) (w 0x131c17b83130582 0x152c07e82cd086e 0x2bc00e81cd035a 0x4ae30984e8821f)))) (q (q (q (w 0x21e095828b010d 0x4ae314821502f9 0x184427a838309c1 0xef4095809500a6) (w 0x5141b4810b0396 0x740e681ad0a96 0x4440828019015e 0x152c0a2837f010a)) (q (w 0x41600e81cd035a 0x23c11482eb025d 0x125427a84e100b6 0xfdc166808709f2) (w 0x740dc80850216 0x2540778019021e 0x1a00cc0af039a 0x1ac04280190232))) (q (q (w 0x107c08280af0272 0x2bc09c806b020a 0x73400e85af010a 0xecc04183668033) (w 0x21400c8137039a 0x81c2b3822e8033 0x159a00ec1cd023e 0x20e0e6822f0262)) (q (w 0x4fa042c04f09bd 0x73404180cf0ada 0x18402881c70046 0x64267808500d6) (w 0x7400384d509d2 0x130a041c023003e 0x33c02081f703a6 0x2140308051012e))))) (q (q (q (q (w 0x20c09681bd03be 0x1c03584d509d2 0x133c0e6801f0046 0x372041c01d0032) (w 0x146402084c308ea 0x51c0a2810b0242 0x14404680c5045e 0xda404181cd00c2)) (q (w 0xdbc1b584e300d6 0x8bc0128146810f 0x13a423785650986 0x133c0358087010a) (w 0x7341b480830032 0x961b7836b09c6 0xe4c1e283070c3d 0x2141a9847d09d2))) (q (q (w 0x5e033801709be 0x124400b85b70119 0x8bc0c4806f02c6 0x46415f817f033a) (w 0x740418025000e 0xdbc1b584cf09c6 0x5e00c81cd06d2 0x1ac0e681c10119)) (q (w 0x6ac1ef835a803b 0x5c011801d00a6 0x5c26a8472802f 0x9940178166802f) (w 0x15dc054401d84a6 0x165406782c50622 0xaac038807300a2 0x8ca012c1cd008a)))) (q (q (q (w 0x43400d84a3003a 0x68c26b81af0216 0xdec15f401b8982 0x37402185770036) (w 0x16bc2df85eb008e 0x134402d82ad011a 0x73400f8091054e 0x58c247801900e2)) (q (w 0x6e00c81cd00e2 0x23400d803d0bd5 0x6e03881cd003e 0x494156823b0049) (w 0x173411380450242 0x1c42ac801b000e 0x1714266401b839a 0x1724155844309b6))) (q (q (w 0x49402984cf0476 0x17c24781cd0b9a 0x11a400d806109a2 0xd44126401d8032) (w 0x1240df837d028e 0xbec15685eb008e 0x89c092801d0052 0x6403881cd0b9a)) (q (w 0x11c22b401d88d2 0x6c00a85bf039a 0x560e6801f05f6 0x24092823b0b91) (w 0x7400380150b72 0x11a40e680710ab2 0x8040ce804a8013 0x103c18c84dd04e2)))))) (q (q (q (q (q (w 0x8ec15182fd0bc6 0x54007801f00a6 0x2415582d10112 0x18c247806709a2) (w 0x1c42ac801d000e 0x64234801b039a 0x1c41aa85bf03be 0x11a2004c469039a)) (q (w 0x3ec049400f8b72 0x8ec05a40158046 0x10409e801b81aa 0x48409280150bd6) (w 0x1c40e682ab0b5e 0x10200ac00f08d2 0x16bc09081250036 0x73404980290046))) (q (q (w 0x6e007846900e2 0x35c0ef820f0011 0x3a00dc01b001e 0x16ba00ec0090c4a) (w 0x8e23481cd0242 0x15dc0d581a30919 0x124c029804f093a 0x7406b80db011a)) (q (w 0x73400f802302c6 0x6c15380150012 0x1564003846900e2 0x562348071039a) (w 0x2400b85930355 0xa8c17e82ad03be 0x94029812500e2 0x3c0e685cd0242)))) (q (q (q (w 0x26234801b002a 0xab4004823b06a9 0x2623480710036 0x3e18282df0671) (w 0xce200ac19108ad 0x10841d24017860e 0xc5417a83388037 0xbdc0a0401d8846)) (q (w 0x8e1ba83d2803f 0x961f783f10889 0x7e2017c0990065 0x1641ee403d8a8a) (w 0x1162d484048087 0x3d2023c10d069d 0x10a408d404981ca 0x17e02a860a80a3))) (q (q (w 0x1860e483b708e5 0xa22031c5b308c1 0x73c2fe862903e6 0x1ae0b7841680cf) (w 0x1172037c19508b9 0x3a419d40738752 0x2162b781288107 0x1172043c0990905)) (q (w 0x9ec041408986f2 0x108418481868107 0x23e0cb845c811b 0xc2c020822f0899) (w 0xe1c215841702ea 0x1012048c395075a 0x3ac0534093884e 0xc0c03b82c7066e))))) (q (q (q (q (w 0x25600484b080ef 0x117204bc14b08b9 0xb8c060400b8016 0x2a60c8845c814f) (w 0x1172057c11508b9 0xe5c22e40b58746 0x3560b6845c8183 0x47206ec16508b9)) (q (w 0x5a422e40e582ba 0x3d628f845c81d7 0x562082c15d02ad 0x57401b410f82ba) (w 0xc6018845c806f 0xe2088c15308b9 0x53422e403982ba 0xae015845c822b))) (q (q (w 0x1172016c02d08b9 0x61422e41198b0a 0x4762a6845c8237 0x117208fc5dd08b9) (w 0xa7422e41218406 0x4ae293845c8253 0x1172097c5f908b9 0x574052413182a2)) (q (w 0x4de2e1845c814b 0x1172084c10908b9 0x60422e413983ce 0x4fe0ae8614827b) (w 0x2c20a3c3b108b9 0x75422e40b182ba 0x536106845c8297 0x11720a8c1db08b9)))) (q (q (q (w 0x98c22e41538326 0x56623d845c82af 0x1172089c11308b9 0x184c2694015802a) (w 0x21c276415d846e 0x12d404c8478810f 0x117c00c846282c7 0x216042814482cb)) (q (w 0x51623f809909bd 0x9621d839d0049 0x1a0b3c1a108bd 0x8ec05541398272) (w 0xce418182b882d3 0x1844004416d867a 0x506054814082df 0xdac13f837707a5))) (q (q (w 0xdac1bb417586d2 0x5fe07b845a82fb 0x116a0c0c05508b5 0x19422d418585ce) (w 0xb2416a828f00cb 0xcf41b6833a830f 0x64603782248313 0x11c20c9c05b0c15)) (q (w 0x65e01081958942 0xa0c017856309b5 0xe2420241998682 0x133c1148371008e) (w 0xbc0cc82ed01e2 0x11e22d83410506 0xa0c01786130129 0x65c02385030682)))))))) (q (q (q (q (q (q (q (w 0x11ca023c19308e6 0x9ec00d40f18932 0xe0403585a68037 0x109c1d082e907a2) (w 0x2462138090832f 0x24421f817b0671 0xf9c2334199884e 0x3ec21f8338833b)) (q (w 0x2440ce809908b2 0xd5a07dc199084e 0x33c0c14199867e 0x106420a83b50082) (w 0x3ec13b827f0656 0x1012067c091084e 0x155c21380cf0642 0x5ea067c0cf060a))) (q (q (w 0xb7c07dc33708d6 0x2442138257060a 0x60e1d0817b819e 0x3ee067842701f5) (w 0x1ae1da806b07a1 0x86404381990289 0xddc0748041047a 0x1ac0658309074e)) (q (w 0x9dc1c080fb032e 0xf9c0bd82e907ca 0x1ae21380cf0306 0xae2043c18b0175) (w 0x2ee00e833d0612 0x109c20c830b08a5 0x33e035827f0ae2 0xbd400780910861)))) (q (q (q (w 0x33c213806b010e 0xc2c2a5801e801f 0xbd4007801d0176 0xf9c21380cf010e) (w 0x109c033400f80d6 0xf82007c06b001e 0x24421f405780ae 0x7423b841880cf)) (q (w 0x76033806b084e 0x3c00e8305065d 0x3f430b400f8122 0xcbc1368256803b) (w 0x1ae02c80d280cf 0x21e21382ed0c05 0x24617a832d075d 0xb24043805708b5))) (q (q (w 0xe54202801d08b2 0x12d200ec19b084e 0x244110801d0a3a 0x10141f3819b0916) (w 0x760338427072a 0x15e26b802f09d9 0x11c086806b08b1 0x109c176808880cf)) (q (w 0x1014164828c80d7 0x19c035845b00b6 0x133c0078229084e 0xf9c02b8467005e) (w 0x16e0078473072a 0x16c12b843f0695 0x15a02dc01d084e 0xca033c47300ce))))) (q (q (q (q (w 0x1ae03384d100be 0x95c1d0837f02e1 0x16c13d800f084e 0x109c0a0805a810f) (w 0x116c0358087072a 0xf9c02b840505da 0x742138087072a 0x16e1f2800f08e6)) (q (w 0x119c1c28067028d 0x7421383e500b6 0x10fc049401d801e 0xb94202401d803a) (w 0x762138557003a 0xce019804709a1 0x17bc0b1405b80ae 0x10e41b58363024a))) (q (q (w 0x2d41c4805700f6 0xf9c20283c10776 0xb7c007847307ca 0x1162033c427003a) (w 0x2d402b80670066 0xb7c1f2840507ce 0x3c2398427003a 0xcdc23581008067)) (q (w 0xbc0c684ce80cf 0xaa4239805708ce 0x3c1f283e700d7 0xcdc0628066810f) (w 0xc0c1638427010e 0x19e03d801d05be 0x49c20283bf06c5 0x12413d823b071a)))) (q (q (q (w 0x109c19b83350536 0x1ee00e82df0606 0x19c03d82a500d5 0xa7a033c00f07ca) (w 0x19c22c80710556 0x1012033c01d0606 0x1ae213801d05be 0x2d41f3805b08e5)) (q (w 0x116400783e500d6 0xbc02184ce80b7 0xc5c26f404380ae 0x82a038c0570086) (w 0x10e403dc36906d6 0x1c413d81890092 0x15c02d80670066 0x3c239842707ca))) (q (q (w 0x15a043c01d060e 0x21c22d84670326 0xe24038827b066a 0x7416f83e500d6) (w 0x16c0078473084e 0x109c00e82df0112 0x64c22d405b87ce 0x9ec03d84fd0092)) (q (w 0x10e4019805b0572 0x11c033806b0712 0xf941f3805709a2 0x11cc213801d05be) (w 0x1a409f4049801e 0x440728039000a 0xc9c0208177004e 0x4940248307058a)))))) (q (q (q (q (q (w 0x10e41b4807b06d6 0xae4035827b0712 0x16c0198251008e 0x7416f83e500ae) (w 0x13440078473084e 0x1aa002c06707ce 0x119a002c005016a 0xf9c0028027805e)) (q (w 0x161f2800f08e6 0x116403582350169 0x9c25884d100ae 0x14007847307ca) (w 0x140238088800b 0x11cc02b802709a2 0x7416f83e5001e 0xda002c3e7084e))) (q (q (w 0x5a017c0bf09b2 0x1014112854b078e 0x1400e82df084e 0x5e00280fd039e) (w 0x82403c81690545 0x274050832309fa 0xbc11082c50146 0x3c0b6827f078e)) (q (w 0x5c1f3811d04a2 0xb7c00280f7080a 0x189a019c427003a 0x2fc11080b1097e) (w 0xb142a5802f017a 0xcc13d8339060e 0x47412880f7080a 0x109c16f800507ce)))) (q (q (q (w 0xbe0078017003a 0xf9425b850309e9 0x1400e82df023a 0x35c09a83388067) (w 0x116c02a803300fa 0xb7c00b8459005e 0xce13d801d084e 0x15401985170969)) (q (w 0x5c22c802f08b6 0x12fc002403387ce 0xc0c24440338066 0xb7c213827b0066) (w 0xc0422c4033803a 0x5b406b802f08b6 0x7416f83e7002e 0x10d201bc4270066))) (q (q (w 0xbc21380770392 0x1ac1e3801d05be 0x140288037000a 0xccc24d80628073) (w 0xf1c01c80cd053e 0xb1c01b827f00d6 0x109c16f80050606 0x116c00b8459003a)) (q (w 0x18c22d4037805e 0xe600b8459005e 0xec13f80ff0311 0xae4002800f084e) (w 0xf9c0198017006e 0xb1413484fc801f 0x3c01c81e903b2 0xbc22d8055006e))))) (q (q (q (q (w 0x109c16f800507ce 0x1600b8459003a 0x67a007c2e308b5 0x30c22d401784fa) (w 0x143412e83fe803b 0x23414b8468805f 0x12ca019c34506b6 0x5d42f784c30232)) (q (w 0x5f40a684210036 0x96c1a4837106d6 0x11cc019840305b6 0xf5c1ec83ed07e2) (w 0x99c04c81a9005e 0x6e28684a1015a 0x4e2017c1a700fd 0x1184054810902a2))) (q (q (w 0x116c02983890942 0xaec1fe81b100aa 0xbc0d8805505b6 0x163c1fe82c9071e) (w 0x143404c83db0346 0x6ac00d8180805f 0x11ca00dc081005e 0x4441c3402f8842)) (q (w 0x11640b781b68067 0xb3c04c83ff07b6 0x2bc06a403788ce 0xae01d811b0056) (w 0xe620a83ad02c1 0x14a41ae403b827a 0x11f422d80210076 0x13c23984710346)))) (q (q (q (w 0x11ca01dc2fd08ce 0xac0034047813e 0x2d4045815701a2 0x841f284bb021a) (w 0x1012015c45b095e 0x14c05385570072 0x12bc0b1802b0362 0x11f4272802108b6)) (q (w 0x119c023803b05fa 0x78c20c402b806e 0x119c023802b0042 0x11c401b803b05fa) (w 0xdc238402b806e 0x116414c8008806f 0xc6c01584670132 0xe604c84588057))) (q (q (w 0x6c238403b88ce 0x264233846d07ce 0x11e18284728037 0x26423383e90035) (w 0x12600284da8037 0x48a027c3950895 0x66c00f405186ea 0x15e1598082803f)) (q (w 0x1202dc2530225 0x108c239406782aa 0x1ae0fd847280d3 0x11ca038c41308e5) (w 0xeb4239407786ee 0x1ee1da847280f3 0x11ca03ec1eb08e5 0x7cc2394081861a))))))) (q (q (q (q (q (q (w 0x21e0fa84728107 0x11ca044c1ff08e5 0x1094239408b83fa 0x2461858472811b) (w 0x11ca049c41b08e5 0x10642394099882e 0x27e20a8472813b 0x116a050c4070411)) (q (w 0x2cc22d409b8136 0x28e051845a814f 0x116a057c2f108b5 0x3bc22d40b185de) (w 0x2ee076845a8167 0x116a061c0f308b5 0x2e422d40318062 0x2de05b845a8173))) (q (q (w 0x116a016c02d08b5 0x38422d40c581c6 0x2f605e845a819b 0xd205fc0bf08b5) (w 0xa4c03b4035815a 0x1ec04c40ad874e 0x3460608158819f 0xd82069c22f089d)) (q (w 0x3c12b40e186ea 0x1ac04c40e3815e 0x396016801c80d7 0xf3a05fc02d017d) (w 0xdcc14040e98392 0x17dc057840481db 0x10a42ab8257090e 0xdd42da40af88ce)))) (q (q (q (w 0x2be22080ae81df 0x3ce0e780b30449 0x119a07bc00f0809 0x2bc21480f702d6) (w 0x43c00180bc81f7 0x2940f681dd0186 0x1322001c2550146 0x3cc001814f0a42)) (q (w 0x3c0c7819b0156 0xe002842908fa 0x2d4001831709d9 0x2bc23280fb0712) (w 0x3ba001c3e707ca 0x95c13a800f8742 0x107400782568147 0x1ba007c3730852))) (q (q (w 0x19c1e68173020a 0x95c1c28395009e 0x10a4007827d04ea 0xeac051400f86e6) (w 0x10a41b9800f00cf 0x28a007c3e70006 0xd840018429070a 0x95a051c00306e6)) (q (w 0x41c1af804f0796 0xdcc051806706e6 0x3e00780030852 0x13e18f80d908b1) (w 0x36122800d0495 0x3bc1648271009d 0x10a400280f7080a 0xfd4139404f801e))))) (q (q (q (q (w 0x35c205831d04b2 0xbf418780410096 0x4c00080c70546 0xaec11f82470892) (w 0xf0c0cd838d074e 0x13c1dc800d056e 0xf94007825106c2 0x1400183730852)) (q (w 0x156c1cd400187ce 0x66c0008133025a 0xd841c683650852 0x17ca000c00306e6) (w 0xe3400086290852 0x73c001837306c2 0x156c02040018002 0x57a006c27d078e))) (q (q (w 0x32009c38d06be 0x4c1e9824300a2 0x89410e80c906e6 0x400184290336) (w 0x32419180a08003 0xf34112821d071a 0x101416181ed0336 0xdcc2148001002e)) (q (w 0xc6c0e48003001e 0x12ec0c684788003 0x382001c4b3096a 0x27c00780810472) (w 0x152c041804101da 0x403b8099010e 0x20c020400d8852 0x14238400f810e)))) (q (q (q (w 0x9a00bc52f0027 0x12f2025c47107ce 0x68c0d084cb093e 0x14604b81d6809f) (w 0x19e03b80690131 0x4401a4081801e 0x1182008c0eb01ba 0xe142b1803303c2)) (q (w 0x12c236859d0712 0xb4020403388c6 0x9bc0ef842c806b 0x26604d81d8812f) (w 0x262028c08b00a1 0x3fc30d40898112 0x26e06180408133 0x314061811f092d))) (q (q (w 0x9fc040407380e6 0xf4204fc07707a6 0xf42050c2210652 0x144a051c339002e) (w 0x45c00340a58a96 0xb401880410442 0x45405b80b9014e 0x1bc09880dd01aa)) (q (w 0xae1f3802a800f 0x102018c06f00e9 0x1d605d80cd00a2 0x66c1ba808d013d) (w 0x15e0488056813f 0x40c0e485f105e9 0x3b40404091850e 0x22c067408180d2)))))) (q (q (q (q (w 0x14401a801c8117 0xfc02b40358112 0x14603b8146807f 0x95a01fc03f01a5) (w 0x1dc011405781e2 0x119413d803e8047 0x140c236403f80ee 0x98406080568113)) (q (w 0x2a414a80510046 0xfa011c46d005e 0x434284815b06e2 0x1764230403f805e) (w 0xfc25e80ad00d6 0x11b42f78023005e 0x14231801b08b2 0x28c02382568047))) (q (q (w 0x3c13f808f01a2 0x1bc0468221010e 0xfe0bf8220805f 0x3fc23c8503005d) (w 0x73c0818071001e 0x2fc026801c805f 0x6141f5401d805a 0x140c22f401d803a)) (q (w 0x3c07f807d003a 0x7623680230206 0xbc00e81c30bd9 0x8c081807d08da) (w 0x8c007808d0132 0xb740d28002803b 0x3740a4825703a2 0x118409d805b07e6)))) (q (q (q (w 0x5c00f81df039e 0x1e400b83d50132 0x23413f80a30672 0x21c2a5810300fa) (w 0x74011800f01fe 0x9fc29683388007 0x3fc00e80030722 0x11b4011808d001e)) (q (w 0x8c046812a8007 0x2840238136802f 0x5c17a807b0126 0x1154011819b011a) (w 0x11b4011809f0006 0x5e2ec84ca8007 0x8b40cd808d007d 0x8c0e784850a3a))) (q (q (w 0x121200ec003097a 0x264007401f80c6 0xbe00e8023011a 0x54c11180fd003d) (w 0xc046806f007e 0x140c017801d0046 0x2442368003097a 0xe0028023011a)) (q (w 0x19400ec0750069 0x8e2b78408803f 0xdfc22b84ab030e 0x9e2017c2b10052) (w 0x17201ac31f0712 0xb4c15e8445050a 0x14341fe83db0356 0xfe20882830806)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139101173964902),(1,15301853280),(2,2072672),(3,633896635408437080144675700764),(4,12282175574),(5,869282697402032172),(6,16980123750),(7,106115691053182),(8,71334150421572197374328861),(9,1015904),(10,905324691178332204),(11,1135009369001074733),(12,12953510041),(13,532505),(14,66497819850220287285362716),(15,66498779234037256291713052),(16,2105597),(17,70124966383572633229869192),(18,217711691735137),(19,125358553686081),(21,16979337281),(22,79724055724060),(23,4320650953090938526492849150369885),(24,869299193969377324),(25,1058471269643575398),(26,71939646349014101438201888),(27,16913170529),(28,1245269),(29,1736856),(30,9445804952206466089004),(31,7858875984734096990232),(33,564564738362135371138772672537),(34,77380587570742607315804180),(36,105561438552128),(37,125352849408065),(39,1135013217291780147),(45,77379960313947288163975212),(47,55528357339161),(48,139101174423678),(49,12482486297),(50,117108257234972),(51,106115623796838),(52,17248559230),(54,14832083003),(55,12953460780),(57,9445602261634723971100),(59,16040050790),(60,16040943742),(62,106115691405438),(64,8781555508725532311654),(65,106115691307134),(66,70124486759219518130684007),(67,106115691176062),(68,15301271597),(69,140750039146622),(74,864775246866546742),(75,824242852972175462),(77,869290396399943708),(78,140752388079742),(82,9445602261633047142545),(84,1450028),(88,139103053717532),(89,106113677860892),(90,16980484140),(91,121506840551452),(97,106113677795356),(98,106113677910044),(103,140750240473214),(106,1062946280089681964),(111,477431043625197612),(113,139103926198300),(114,8117288049746173591580),(115,106114751668377),(116,106115624263782),(121,1153027619291340828),(122,71335257271255916770066476),(126,106113677860960),(142,139102986444844),(144,869299192425816108),(148,981896881503559724),(149,1153027620230922284),(151,1153027620231118892),(161,905324141422518374),(165,9445602263284059414572),(174,497712046936370435849636716608),(178,10268180534),(179,1490995),(183,12282175573),(188,1135007169977688089),(191,106113677393948),(198,55531042054169),(200,1153027619828269100),(202,16912261165),(217,12818243634),(218,8523358263),(264,53330676416541),(277,3911115113777477517381),(292,972888033585070176),(322,3252501),(330,843877),(343,119311307055200),(364,69827377668125),(368,67627347935335),(373,139101174456473),(379,17248559200),(380,53328260309012),(397,182),(401,106115691372688),(402,5704704029),(442,1908838),(460,127556637876326),(481,13289054310),(496,6174711828),(497,824255499100815462),(518,6509797401),(520,68726725287965),(535,68725181472797),(542,8389402715),(591,106115422937190),(596,68725986533401),(597,64382716314359581811826824),(607,12953509984),(632,106115624075360),(644,68726456885293),(648,8389492795),(650,3691282452),(652,483364),(653,69827377766429),(657,116558433329173),(660,6778404909),(661,121510733267131),(674,11878793260),(677,12953460894),(689,69827377799213),(692,105014837387408),(707,6913040457),(709,8560149538896942063752),(711,8389361715),(718,8523849836),(720,102816686727343),(736,69827377766485),(738,454916894383218717),(752,450596),(754,9445804952205393264805),(759,55),(762,68725986779165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2474353,get4 s2474353 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2474353 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x90402e83470361 0xa0c023c025050a 0x10f406f404d807e 0xe3c02680518422) (w 0xd2201fc03f0716 0xb2c1eb83ef0456 0xa0c20183fd05a6 0x130c0e68014809b)) (q (w 0x1740d84057895e 0x11941ad814280bb 0x17408583430636 0xa0c012c025050a) (w 0xe3c1c58051009a 0xdc22c803f009a 0x42c00e8056807f 0xff416483db0352))) (q (q (w 0x1942f785110806 0x7e00f84ae803b 0x7c0e6802f08c9 0x6a428c858f0592) (w 0x2a400e83450bc2 0xd4208401d86e2 0x36c16a80770152 0x11641b58369003a)) (q (w 0xc2368037007e 0x118c00d847108c6 0x740158462803b 0x7623681950006) (w 0x118c00e802b0005 0x7e2c58084803b 0xae04380a5001d 0xac10e80e7043d)))) (q (q (q (w 0x10a404180ce8057 0x274065809a805f 0x1a403e808b0442 0xde14a846c806b) (w 0x87411280c3001d 0xdc006801c807f 0x152c0408464801b 0xdc403b8067010e)) (q (w 0x142402781a8809b 0xdc00e810d009a 0x26a006c00d08da 0x1e42f2404d818a) (w 0x1e037803f000e 0xb405b800f0255 0xbc01a800701ea 0x1bc21480b5023a))) (q (q (w 0x3ca003c01d001a 0x33c020402d80de 0x6cc09580c50186 0xfc0e484bd0342) (w 0x74003806900de 0x3e40074007801a 0x73c2148191025e 0xf82007c00d003a)) (q (w 0xbe00182d10a46 0x354295826b0251 0x18c085807d03ae 0x12d405a811d0a2a) (w 0x1204291806f00c2 0x3c006801d005e 0xaa007c471000e 0xf9c0348485039e))))) (q (q (q (q (w 0xc206801d001e 0x1bc01f4007800e 0x73c00e400f80d2 0x74007802b88b2) (w 0x17d4230402f801a 0x7400680690296 0xac22c80070006 0x72418d402b805e)) (q (w 0x3400e800f003a 0xac2548002801b 0x118a001c007001a 0x11b2003c0030096) (w 0x1c00c81670a52 0x360d984f0800f 0x10a007c4bf08bd 0xe24233839902ba))) (q (q (w 0xdd4071840507ce 0xcc22c84b10042 0x76001804b09b6 0x422f849f002d) (w 0xc2368089003a 0x3200bc037000e 0x12c26d804f02fe 0x12f2006c0050006)) (q (w 0x1426d800d097e 0xc0258037002e 0x342b1846c801b 0x1684026400d8006) (w 0xc2b18006802f 0x17c236400788da 0x1e003800d08b2 0x64407c85690021)))) (q (q (q (w 0xbac02d802d025e 0x102a006c11d0852 0xf8c1d3836b05c2 0x8401482ff007a) (w 0x133c2588095016a 0xc236800709b6 0xa41bf801e8023 0x12cc2148001025e)) (q (w 0x440e78019097a 0x151401c80070006 0x17bc0038003004e 0x8402c80448003) (w 0x11b426d8459016a 0x6342424011800e 0x117c0e480730042 0x42e281650022))) (q (q (w 0x11b401380070bde 0x2d400640018006 0x119a006c06f039e 0x170400140018002) (w 0x17bc00740118002 0x116400d8462801f 0x161c232401d801e 0xa4411c83c308da)) (q (w 0x922004c01d0012 0xa400a84ab0046 0x2a40e6800906fe 0x2600e82af000e) (w 0x117a007c00f08c5 0x240078003036a 0x3e21481908013 0x9c23382d90091)))))) (q (q (q (q (w 0x3a00ac0030012 0xc9407e84bd039e 0x3e00380150032 0xbdc0a5842f08c1) (w 0x3c00a8007039e 0x116425f8178801f 0x1600a8005001e 0x1600282d90005)) (q (w 0x14007c00908cd 0x5fc003800a800b 0x9c2318013000a 0x1600780030012) (w 0x482004c2830022 0x2cc22f81a10366 0x472005c459000e 0x64005400f8162))) (q (q (w 0x1674001400b88b2 0x79400b80308023 0x14c07240138392 0x3a403f8323042a) (w 0x5600381c900e6 0x4c00a806d08c1 0xdc005831b000e 0x3c000400b88e2)) (q (w 0x2c1fc8005000e 0xc02584da8017 0x118a008c011001f 0x25c00140138016) (w 0x11640238024802b 0x11b400280090036 0x5c1b58014802f 0x11b4009801b08b2)))) (q (q (w 0x44005800f0636 0x2423383e70016 0x15417c80048017 0x146c242400f8016) (w 0x14001800b001e 0x146c238400f87ce 0x460058003000a 0x1400584a90001)) (q (w 0x6004800f0902 0x4003800d0021 0x146c025400188c6 0x400280030016) (w 0xe233800187d2 0xc0b780010075 0x636 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h44 h56 h58 h59 h60 h64 h84 h94 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u120 := (R (R u3 Z3931 3) u56 56)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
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
  have good : Claims4 f s2474353 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1597,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u65 Z21 65)⟩,⟨(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140),(R u57 Z2067 57),Z3951,(R (R (R (R (R Z571 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z805,(R (R Z2404 u15 15) u39 39),Z4167,Z805⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R u37 Z2703 37),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩⟩,⟨⟨Z182,(R Z1656 u94 94),(R u120 Z3298 120),Z182⟩,⟨Z632,(R (R Z2220 u105 105) u123 123),Z4001,Z632⟩,⟨(R u84 Z948 84),Z2462,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u120 Z2793 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R (R Z1842 u4 4) u35 35) u44 44) u164 164),Z3661,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z703 u94 94),(R u101 Z2304 101),Z4050,(R Z703 u94 94)⟩,⟨(R u84 Z1019 84),Z2541,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1390 u89 89) u123 123),(R u120 Z2898 120),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z470,(R u101 Z1934 101),(R u3 Z3907 3),Z470⟩,⟨Z785,Z2359,Z4106,Z785⟩,⟨Z1121,(R (R Z2641 u113 113) u123 123),Z1121,Z1121⟩,⟨Z1557,(R u57 Z2928 57),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1605,Z3231,(R u65 Z63 65)⟩,⟨Z585,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3961,Z585⟩,⟨(R (R Z859 u89 89) u113 113),Z2414,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2753,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R u84 Z187 84),Z1726,(R u120 Z3305 120),(R u84 Z187 84)⟩,⟨(R Z649 u69 69),Z2254,Z4010,(R Z649 u69 69)⟩,⟨(R Z969 u67 67),Z2470,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R Z2829 u23 23) u39 39) u56 56),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z369 71),Z1868,Z3670,(R u71 Z369 71)⟩,⟨(R u71 Z739 71),Z2329,Z4059,(R u71 Z739 71)⟩,⟨Z1023,(R (R Z2562 u58 58) u178 178),Z1023,Z1023⟩,⟨(R u84 Z1425 84),(R u120 Z2902 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R Z490 u90 90),(R u101 Z1939 101),(R u3 Z3923 3),(R Z490 u90 90)⟩,⟨Z791,Z2369,Z4113,Z791⟩,⟨(R Z1126 u94 94),Z2647,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1582,(R u122 (R u121 Z2980 121) 122),Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z67 65)⟩,⟨Z596,Z2170,Z3968,Z596⟩,⟨(R u84 Z894 84),(R Z2432 u103 103),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2771,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩,⟨⟨Z290,Z1754,Z3324,Z290⟩,⟨Z683,Z2264,Z4035,Z683⟩,⟨(R u84 Z1002 84),Z2478,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u120 Z2837 120),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u101 Z1891 101),Z3820,(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z746 71),Z2342,Z4070,(R u71 Z746 71)⟩,⟨Z1056,(R u122 Z2587 122),Z1056,Z1056⟩,⟨(R (R Z1469 u30 30) u157 157),(R u120 Z2909 120),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨Z529,Z2011,(R u3 Z3935 3),Z529⟩,⟨Z797,Z2375,Z4138,Z797⟩,⟨(R u71 Z1165 71),(R u60 Z2661 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1586,(R u57 Z3111 57),Z1586,Z1586⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1652,(R (R Z3260 u123 123) u125 125),(R u65 Z71 65)⟩,⟨Z626,(R (R (R (R (R Z2195 u11 11) u35 35) u44 44) u59 59) u171 171),Z3975,Z626⟩,⟨(R u84 Z906 84),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u84 Z1225 84),Z2786,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3548,(R Z298 u69 69)⟩,⟨Z696,(R Z2273 u124 124),Z4043,Z696⟩,⟨(R u84 Z1009 84),Z2485,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),(R u120 Z2888 120),(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1366 u11 11) u19 19) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u26 Z456 26),(R u37 Z1907 37),(R u3 Z3895 3),(R u26 Z456 26)⟩,⟨Z771,Z2348,Z4074,Z771⟩,⟨(R Z1072 u69 69),(R (R (R Z2616 u19 19) u59 59) u179 179),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z2924 57),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R Z540 u67 67),(R u120 Z2053 120),Z3943,(R Z540 u67 67)⟩,⟨Z801,Z2380,Z4146,Z801⟩,⟨(R u71 Z1172 71),(R u120 Z2685 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1591,Z3158,Z1591,Z1591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1598,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u65 Z22 65)⟩,⟨Z577,Z2117,Z3954,Z577⟩,⟨(R u65 Z840 65),Z2409,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1210,(R u101 Z2729 101),Z1210,Z1210⟩⟩,⟨⟨(R u84 Z184 84),Z1657,(R u120 Z3299 120),(R u84 Z184 84)⟩,⟨Z635,(R (R Z2222 u105 105) u123 123),Z4002,Z635⟩,⟨(R u84 Z950 84),Z2463,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u120 Z2794 120),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u71 Z362 71),Z1851,Z3663,(R u71 Z362 71)⟩,⟨(R Z704 u94 94),(R u101 Z2311 101),Z4053,(R Z704 u94 94)⟩,⟨(R u84 Z1020 84),Z2548,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u120 Z2899 120),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z477,(R u101 Z1936 101),(R u3 Z3909 3),Z477⟩,⟨Z787,Z2365,Z4108,Z787⟩,⟨(R Z1123 u94 94),(R (R Z2642 u113 113) u123 123),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1560,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1606,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z64 65)⟩,⟨Z591,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3963,Z591⟩,⟨Z864,Z2418,Z864,Z864⟩,⟨(R u120 Z1217 120),Z2758,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z285,(R (R Z1734 u2 2) u33 33),(R u120 Z3310 120),Z285⟩,⟨(R Z651 u69 69),Z2256,Z4011,(R Z651 u69 69)⟩,⟨(R u84 Z997 84),Z2472,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u120 Z2833 120),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨Z386,Z1869,Z3689,Z386⟩,⟨(R u71 Z740 71),Z2332,Z4063,(R u71 Z740 71)⟩,⟨Z1051,(R (R Z2563 u58 58) u178 178),Z1051,Z1051⟩,⟨Z1426,(R u120 Z2906 120),Z1426,Z1426⟩⟩,⟨⟨Z522,(R u101 Z1940 101),(R u3 Z3925 3),Z522⟩,⟨Z794,Z2370,Z4132,Z794⟩,⟨(R Z1127 u94 94),(R u60 Z2649 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1583,(R (R u122 (R Z2998 u90 90) 122) u124 124),Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1641,Z3257,(R u65 Z68 65)⟩,⟨Z597,(R (R (R (R Z2191 u35 35) u44 44) u59 59) u171 171),Z3971,Z597⟩,⟨Z897,(R Z2434 u103 103),Z897,Z897⟩,⟨Z1222,(R u120 Z2780 120),Z1222,Z1222⟩⟩,⟨⟨Z293,(R Z1759 u97 97),Z3415,Z293⟩,⟨Z687,Z2267,Z4038,Z687⟩,⟨(R u84 Z1004 84),Z2479,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R u120 Z2839 120),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u19 19) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z440,(R u101 Z1892 101),Z3823,Z440⟩,⟨(R u71 Z748 71),Z2343,Z4071,(R u71 Z748 71)⟩,⟨Z1058,(R Z2590 u113 113),Z1058,Z1058⟩,⟨(R (R Z1470 u30 30) u157 157),(R u120 Z2910 120),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z531,(R (R (R Z2034 u8 8) u39 39) u56 56),(R u3 Z3937 3),Z531⟩,⟨Z798,Z2376,Z4139,Z798⟩,⟨(R u71 Z1167 71),(R u120 Z2679 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1588,(R u57 Z3112 57),Z1588,Z1588⟩⟩⟩,⟨⟨⟨Z87,(R Z1653 u94 94),(R Z3262 u123 123),Z87⟩,⟨Z628,(R (R Z2217 u105 105) u123 123),Z3978,Z628⟩,⟨Z909,(R (R (R Z2458 u44 44) u64 64) u176 176),Z909,Z909⟩,⟨(R u120 (R u84 Z1226 84) 120),(R u120 Z2790 120),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3551,(R u71 Z320 71)⟩,⟨(R Z699 u94 94),Z2276,Z4044,(R Z699 u94 94)⟩,⟨(R u84 Z1011 84),Z2486,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1384,(R u120 Z2889 120),Z1384,Z1384⟩⟩,⟨⟨(R u26 Z459 26),(R u37 Z1910 37),(R u3 Z3897 3),(R u26 Z459 26)⟩,⟨Z774,Z2351,Z4077,Z774⟩,⟨(R Z1075 u69 69),(R (R (R (R Z2618 u19 19) u35 35) u59 59) u179 179),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),(R u57 Z2925 57),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩⟩,⟨⟨Z546,(R u120 Z2054 120),Z3944,Z546⟩,⟨Z802,Z2381,Z4153,Z802⟩,⟨(R u71 Z1175 71),(R u120 (R u84 Z2686 84) 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1592,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1592,Z1592⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1600,(R (R Z3208 u94 94) u125 125),(R u65 Z31 65)⟩,⟨Z579,Z2126,Z3958,Z579⟩,⟨(R u65 Z843 65),Z2411,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z1212 120),(R u101 Z2736 101),(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z185,(R Z1658 u94 94),Z3300,Z185⟩,⟨Z644,Z2250,Z4005,Z644⟩,⟨(R u84 Z952 84),Z2465,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z1248 57),(R u120 Z2795 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z365 71),Z1865,Z3665,(R u71 Z365 71)⟩,⟨(R u71 Z733 71),(R u101 Z2317 101),Z4056,(R u71 Z733 71)⟩,⟨(R u84 Z1021 84),Z2554,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1392 u123 123),(R u120 Z2900 120),(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨Z479,(R u101 Z1937 101),(R u3 Z3915 3),Z479⟩,⟨Z788,Z2367,Z4109,Z788⟩,⟨(R Z1124 u94 94),(R (R Z2644 u113 113) u123 123),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1580,(R u122 (R u121 Z2977 121) 122),Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z65 65)⟩,⟨Z593,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3964,Z593⟩,⟨(R u26 Z882 26),Z2420,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u84 Z1219 84),Z2762,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨Z287,Z1751,(R Z3313 u124 124),Z287⟩,⟨Z652,Z2258,Z4016,Z652⟩,⟨(R u84 Z999 84),Z2476,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u120 Z2834 120),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z418 65),Z1870,Z3746,(R u65 Z418 65)⟩,⟨(R u71 Z742 71),Z2335,Z4064,(R u71 Z742 71)⟩,⟨Z1053,(R (R Z2565 u58 58) u178 178),Z1053,Z1053⟩,⟨(R u84 Z1428 84),(R u120 Z2907 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨Z523,(R u101 Z1941 101),(R u3 Z3927 3),Z523⟩,⟨Z795,Z2371,Z4134,Z795⟩,⟨(R Z1128 u94 94),Z2650,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1584,(R u57 Z3106 57),Z1584,Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1642,(R (R Z3258 u123 123) u125 125),(R u65 Z69 65)⟩,⟨Z598,(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3972,Z598⟩,⟨(R u84 Z902 84),Z2435,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u120 Z1223 120),(R u120 Z2781 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1763 u97 97),Z3470,(R Z295 u69 69)⟩,⟨Z691,(R Z2270 u124 124),Z4041,Z691⟩,⟨(R u84 Z1005 84),Z2482,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u120 Z2841 120),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u26 Z452 26),(R u101 Z1901 101),Z3854,(R u26 Z452 26)⟩,⟨(R u71 Z751 71),Z2345,Z4072,(R u71 Z751 71)⟩,⟨Z1064,Z2594,Z1064,Z1064⟩,⟨Z1487,(R u120 Z2911 120),Z1487,Z1487⟩⟩,⟨⟨Z532,(R u120 Z2049 120),Z3939,Z532⟩,⟨Z799,Z2377,Z4141,Z799⟩,⟨(R u71 Z1169 71),(R u120 (R u84 Z2680 84) 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1589,(R u57 Z3116 57),Z1589,Z1589⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z1654 u94 94),(R u120 Z3292 120),(R u84 Z179 84)⟩,⟨Z629,(R Z2218 u105 105),Z3979,Z629⟩,⟨(R Z915 u90 90),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2791 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3613,(R u71 Z321 71)⟩,⟨(R Z701 u94 94),(R u37 Z2278 37),Z4048,(R Z701 u94 94)⟩,⟨(R u84 Z1017 84),Z2487,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1388 u89 89),(R u120 Z2890 120),(R Z1388 u89 89),(R Z1388 u89 89)⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),(R u37 Z1913 37),(R u3 Z3901 3),(R (R Z462 u2 2) u9 9)⟩,⟨Z777,Z2356,Z4078,Z777⟩,⟨Z1076,(R (R (R (R Z2619 u19 19) u35 35) u59 59) u179 179),Z1076,Z1076⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2926 57),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u120 Z2056 120),Z3945,(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140)⟩,⟨Z803,Z2382,Z4156,Z803⟩,⟨Z1177,(R u84 Z2689 84),Z1177,Z1177⟩,⟨Z1594,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1594,Z1594⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1604,Z3211,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z581,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3959,Z581⟩,⟨(R u65 Z849 65),Z2412,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u84 Z1213 84),(R (R Z2748 u113 113) u125 125),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1712,(R u120 Z3304 120),(R u84 Z186 84)⟩,⟨(R Z646 u69 69),Z2253,Z4009,(R Z646 u69 69)⟩,⟨Z961,Z2468,Z961,Z961⟩,⟨(R u26 Z1296 26),Z2806,(R u26 Z1296 26),(R u26 Z1296 26)⟩⟩,⟨⟨(R u71 Z368 71),Z1867,Z3666,(R u71 Z368 71)⟩,⟨(R u71 Z736 71),(R (R Z2325 u105 105) u125 125),Z4057,(R u71 Z736 71)⟩,⟨(R u84 Z1022 84),Z2560,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u120 Z2901 120),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z481,(R u101 Z1938 101),(R u3 Z3921 3),Z481⟩,⟨Z790,Z2368,Z4112,Z790⟩,⟨Z1125,(R (R Z2646 u113 113) u123 123),Z1125,Z1125⟩,⟨Z1581,(R u122 (R u121 Z2978 121) 122),Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z66 65)⟩,⟨Z595,(R Z2165 u105 105),Z3965,Z595⟩,⟨(R u84 Z891 84),Z2421,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u84 Z1220 84),Z2770,(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨Z289,Z1753,Z3318,Z289⟩,⟨Z682,Z2262,Z4034,Z682⟩,⟨(R u84 Z1000 84),Z2477,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u120 Z2836 120),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z424 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3752,(R u65 Z424 65)⟩,⟨(R u71 Z745 71),Z2341,Z4067,(R u71 Z745 71)⟩,⟨Z1054,(R (R Z2567 u58 58) u178 178),Z1054,Z1054⟩,⟨(R u84 Z1437 84),(R u120 Z2908 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨Z525,Z1957,(R u3 Z3929 3),Z525⟩,⟨Z796,Z2374,Z4135,Z796⟩,⟨(R u71 Z1163 71),(R u60 Z2655 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1585,(R u57 Z3110 57),Z1585,Z1585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1650,(R (R Z3259 u123 123) u125 125),(R u65 Z70 65)⟩,⟨Z599,(R (R (R (R (R Z2194 u11 11) u35 35) u44 44) u59 59) u171 171),Z3974,Z599⟩,⟨(R u84 Z903 84),Z2439,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u120 Z1224 120),(R u120 Z2783 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R Z296 u69 69),Z1799,Z3472,(R Z296 u69 69)⟩,⟨Z693,(R Z2272 u124 124),Z4042,Z693⟩,⟨(R u84 Z1008 84),Z2484,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R Z2858 u103 103),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155),(R (R (R (R (R Z1365 u11 11) u19 19) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z453,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3868,Z453⟩,⟨Z758,Z2346,Z4073,Z758⟩,⟨(R Z1070 u69 69),(R (R (R Z2615 u35 35) u59 59) u179 179),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 Z2923 57),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨Z535,(R u120 Z2051 120),Z3941,Z535⟩,⟨Z800,Z2378,Z4145,Z800⟩,⟨(R u71 Z1171 71),(R u84 Z2683 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1590,(R u57 Z3118 57),Z1590,Z1590⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z1655 u94 94),Z3294,(R u84 Z181 84)⟩,⟨Z631,(R (R Z2219 u105 105) u123 123),Z4000,Z631⟩,⟨(R u84 Z945 84),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u120 Z1228 120),(R u120 Z2792 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z330 71),Z1818,Z3635,(R u71 Z330 71)⟩,⟨(R Z702 u94 94),(R u37 Z2281 37),Z4049,(R Z702 u94 94)⟩,⟨(R u84 Z1018 84),(R u57 Z2490 57),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1389 u89 89) u123 123),(R u120 Z2897 120),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z467,(R u101 Z1933 101),(R u3 Z3905 3),Z467⟩,⟨(R (R Z780 u8 8) u15 15),Z2358,Z4105,(R (R Z780 u8 8) u15 15)⟩,⟨Z1112,Z2639,Z1112,Z1112⟩,⟨Z1553,(R u57 Z2927 57),Z1553,Z1553⟩⟩,⟨⟨(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140),(R u120 Z2057 120),Z3948,(R (R (R (R (R Z570 u4 4) u11 11) u28 28) u44 44) u140 140)⟩,⟨Z804,Z2388,Z4157,Z804⟩,⟨Z1182,(R u120 (R u84 Z2692 84) 120),Z1182,Z1182⟩,⟨Z1595,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1595,Z1595⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
