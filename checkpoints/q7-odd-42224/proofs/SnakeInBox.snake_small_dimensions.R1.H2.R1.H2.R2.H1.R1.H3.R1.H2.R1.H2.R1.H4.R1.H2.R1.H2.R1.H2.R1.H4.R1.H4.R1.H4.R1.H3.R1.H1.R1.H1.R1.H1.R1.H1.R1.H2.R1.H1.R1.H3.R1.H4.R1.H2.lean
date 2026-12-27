import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2446896 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277119) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 15436734566) (lf 15235063971) (lf 15235063971)) (lf 745551) (lf 61029942616103)) (node (node (lf 1433745) (lf 3441003) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 14430150867) (lf 139104396091627)) (node (node (lf 117110136283269) (lf 14362402902) (lf 117110136283269) (lf 117110136283269)) (lf 12148170899) (lf 14967087323) (lf 1007667)) (node (node (lf 18143888187405) (lf 13087703092) (lf 18143888187405) (lf 18143888187405)) (lf 69823216672799) (lf 8265145767599913156766) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 126458199326806) (lf 12148056227) (lf 12148056227)) (lf 7315529805) (lf 7584161895)) (node (node (lf 14026940553) (lf 3391859) (lf 14026940553) (lf 14026940553)) (lf 8707655931444491223180) (lf 121510599237843) (lf 8855504637150434525356)) (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (lf 4228309015) (lf 68725987057741) (lf 8389615707)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 140200551833775) (lf 123709890961569) (lf 3162383))) (node (node (node (lf 188423) (lf 3408215) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 138554572243056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 778319) (lf 7449960491)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 1540282755446358086) (lf 140203907735787)) (node (node (lf 119307280507029) (lf 100066027552796) (lf 119307280507029) (lf 119307280507029)) (lf 171527438237720) (lf 139103322218701) (lf 9372081034554964132026)) (node (node (lf 8191210140627843104918) (lf 126456320278586) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5704884293) (lf 15504023779) (lf 3178785))) (node (node (node (lf 684626317392527492) (lf 3514795) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879620745) (lf 62128917192721) (lf 68726792478821)) (node (node (lf 46732801187861) (lf 11543085063) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833297) (lf 119311441764505) (lf 13577312604388730732592)) (node (node (lf 10404368998033204142098) (lf 102266124582956) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482909) (lf 53332690001951) (lf 1720444884831944766)) (node (node (lf 10805813401) (lf 15436636262) (lf 10805813401) (lf 10805813401)) (lf 8412670172895966150788) (lf 13134568224772871192612) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 16913129596) (lf 12013887651) (lf 12013887651)) (lf 1679555) (lf 13208364209916567142438)) (node (node (lf 1695903) (lf 3211631) (lf 1695903) (lf 1695903)) (lf 59926403964965) (lf 14430134419) (lf 139104127639725)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 16846151899) (lf 1666398938913718322)) (node (node (lf 10478164980977407000588) (lf 117659824472116) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12819325103) (lf 53332689952801) (lf 3350935))) (node (node (node (lf 78582687194285503361908741) (lf 3178833) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11611185285) (lf 125359358771296) (lf 11611185285) (lf 11611185285)) (lf 100344827939109294114897932) (lf 860261)) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449485359) (lf 121510330785941) (lf 1957999)) (node (node (lf 118209782210711) (lf 10201194520) (lf 118209782210711) (lf 118209782210711)) (lf 105015642841255) (lf 51132995575837) (lf 8523833403)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (lf 1564833) (lf 8302034753247350751392) (lf 3293455))) (node (node (node (lf 1237127) (lf 3539287) (lf 1237127) (lf 1237127)) (lf 12282355879) (lf 1827023) (lf 15906726115)) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1450033) (lf 119311441748167) (lf 140203907735727)) (node (node (lf 88520954912905) (lf 10469629980) (lf 88520954912905) (lf 88520954912905)) (lf 11585104751532957909018) (lf 121510330736797) (lf 208915598884956)) (node (node (lf 53328528777241) (lf 647235) (lf 53328528777241) (lf 53328528777241)) (lf 5704818693) (lf 15504007331) (lf 3522851))) (node (node (node (lf 42334217805837) (lf 3391845) (lf 42334217805837) (lf 42334217805837)) (lf 127555161342116) (lf 132505178579089) (lf 62129722662989)) (node (node (lf 117108257235091) (lf 12214255623) (lf 117108257235091) (lf 117108257235091)) (lf 16174686353) (lf 119311374647448) (lf 132507191877809)) (node (node (lf 102815008776339) (lf 13892943916) (lf 102815008776339) (lf 102815008776339)) (lf 2072733) (lf 105784551419033653416149022) (lf 140204578693311)) (node (node (lf 10805780625) (lf 16913031292) (lf 10805780625) (lf 10805780625)) (lf 963883583311200390) (lf 130307766132933) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 123159530176596) (lf 55528357404707) (lf 55528357404707)) (lf 1925327) (lf 1044962122311188646)) (node (node (lf 3288473609) (lf 3309935) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786292748) (lf 51132995625029) (lf 139104396091597)) (node (node (lf 47832447049751) (lf 16107233392) (lf 47832447049751) (lf 47832447049751)) (lf 3557187621) (lf 68725987057755) (lf 1859795)) (node (node (lf 10537312397) (lf 131953475846196) (lf 10537312397) (lf 10537312397)) (lf 12819292319) (lf 1585320401323032608) (lf 3490053))) (node (node (node (lf 10000375941) (lf 3277139) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 139653010145376) (lf 15369281669) (lf 15369281669)) (lf 14832738501) (lf 16175145191)) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 119311307415701) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 123155503644696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855784546461073558) (lf 123709890978005) (lf 16980599019)) (node (node (lf 10805829783) (lf 12482797626) (lf 10805829783) (lf 10805829783)) (lf 581699) (lf 1013430876934635680) (lf 3326231))) (node (node (node (lf 1140924421) (lf 3277151) (lf 1140924421) (lf 1140924421)) (lf 127005875364007) (lf 7583965261) (lf 16846282987)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 1369155862660497424) (lf 122609976631447) (lf 9372026984762365821102)) (node (node (lf 972865490711134356) (lf 123155772080156) (lf 972865490711134356) (lf 972865490711134356)) (lf 1532085) (lf 9298167940976811344028) (lf 16980599021)) (node (node (lf 10625756950164884619280) (lf 14228676692) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 55531042021381) (lf 57731139264581) (lf 3227943))) (node (node (node (lf 918828891648401540) (lf 3539301) (lf 918828891648401540) (lf 918828891648401540)) (lf 1400875) (lf 1080978823360118928) (lf 62129722466349)) (node (node (lf 99516339658901) (lf 1105987) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 6376104027) (lf 1085498367919587536)) (node (node (lf 837756402579759250) (lf 125355869110316) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135009372759752860) (lf 123710025195679) (lf 140204511576254)) (node (node (lf 8264866511433774596240) (lf 14228774996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7047094341) (lf 1062977070778040516) (lf 3227961)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404677) (lf 138552693194836) (lf 55528357404677) (lf 55528357404677)) (lf 1053962173398220994) (lf 62129454243941)) (node (node (lf 9731940489) (lf 3441009) (lf 9731940489) (lf 9731940489)) (lf 15906250925) (lf 1531274456545771540) (lf 139104127590573)) (node (node (lf 87421443301523) (lf 17046757502) (lf 87421443301523) (lf 87421443301523)) (lf 12148170901) (lf 68725718605853) (lf 3080296)) (node (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015911309487) (lf 123710025179345) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3473749) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (lf 14832738445) (lf 7449976939)) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 972894631594852500) (lf 110620845065368920025317422)) (node (node (lf 2214797321) (lf 138548666662936) (lf 2214797321) (lf 2214797321)) (lf 104465886920854) (lf 121510733455517) (lf 17114816731)) (node (node (lf 12819095707) (lf 116560715481146) (lf 12819095707) (lf 12819095707)) (lf 1630403) (lf 6778806307) (lf 3326235))) (node (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (lf 15637733541) (lf 62127843418129) (lf 1941613)) (node (node (lf 29139004497941) (lf 10200743943) (lf 29139004497941) (lf 29139004497941)) (lf 16174686383) (lf 972895731106496662) (lf 13577312605488510992464)) (node (node (lf 1269787) (lf 138548935098396) (lf 1269787) (lf 1269787)) (lf 12550840493) (lf 1826911) (lf 2089087)) (node (node (lf 10805829785) (lf 15033983072) (lf 10805829785) (lf 10805829785)) (lf 125907840311429) (lf 59930162274341) (lf 3522861))) (node (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (lf 10994736874783114616866) (lf 5704933395) (lf 68726792233005)) (node (node (lf 117110136316053) (lf 1695879) (lf 117110136316053) (lf 117110136316053)) (lf 3959840787) (lf 8255168603) (lf 1085498367650955440)) (node (node (lf 51129505521691) (lf 139649520484396) (lf 51129505521691) (lf 51129505521691)) (lf 69823216705591) (lf 140202699612375) (lf 3162371)) (node (node (lf 6644129827) (lf 15034081376) (lf 6644129827) (lf 6644129827)) (lf 1477237857080344584) (lf 1062977070777794724) (lf 3440955))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 16107044943) (lf 11476983971) (lf 11476983971)) (lf 876623) (lf 13208364209916567371846)) (node (node (lf 1302663) (lf 3457387) (lf 1302663) (lf 1302663)) (lf 1053944578930204834) (lf 14698586323) (lf 132507057873069)) (node (node (lf 6641530511650192507012) (lf 15033171975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550856883) (lf 14832853203) (lf 811091)) (node (node (lf 51129237020685) (lf 12080242740) (lf 51129237020685) (lf 51129237020685)) (lf 11732412989545260630046) (lf 9371954918371161129118) (lf 3285391))) (node (node (node (lf 2483200005) (lf 3440973) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 131955757547606) (lf 15369281699) (lf 15369281699)) (lf 6241755205) (lf 860263)) (node (node (lf 11879587985) (lf 3424627) (lf 11879587985) (lf 11879587985)) (lf 1433647) (lf 119311307530437) (lf 9298240007368015970476)) (node (node (lf 118209782161559) (lf 102264782405656) (lf 118209782161559) (lf 118209782161559)) (lf 3691307031) (lf 53332555702301) (lf 8389615675)) (node (node (lf 2080595991) (lf 117659958689846) (lf 2080595991) (lf 2080595991)) (lf 140200551833759) (lf 123709890896033) (lf 3211535))) (node (node (node (lf 319495) (lf 3424599) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 139654083887216) (lf 11745419427) (lf 11745419427)) (lf 909391) (lf 7181459499)) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (lf 16040452263) (lf 1540282755446358038) (lf 132507192090799)) (node (node (lf 88520954929289) (lf 102265050841116) (lf 88520954929289) (lf 88520954929289)) (lf 1531963) (lf 123709890863261) (lf 2072701)) (node (node (lf 1318945) (lf 131953878499386) (lf 1318945) (lf 1318945)) (lf 6778626117) (lf 15772459235) (lf 3277089))) (node (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (lf 15637815461) (lf 101553901350691461298487312) (lf 59930565189677)) (node (node (lf 46732801122309) (lf 11543830572) (lf 46732801122309) (lf 46732801122309)) (lf 1450129) (lf 123709622509721) (lf 132507192107241)) (node (node (lf 10404369013426501148690) (lf 11543273516) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 2072757) (lf 69825498701855) (lf 1720444884026638398)) (node (node (lf 10805813393) (lf 16107044931) (lf 10805813393) (lf 10805813393)) (lf 1630279) (lf 13134568226422339960868) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 17046683727) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1794253) (lf 131407277777063)) (node (node (lf 1695919) (lf 3244399) (lf 1695919) (lf 1695919)) (lf 59926672416805) (lf 14698569875) (lf 139104396091621)) (node (node (lf 47830433718291) (lf 15435874311) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 9224371956933029675162) (lf 2056419)) (node (node (lf 10478164982626875768844) (lf 123157382692916) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12819325087) (lf 1585320401457348688) (lf 3416479))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 126458870415456) (lf 15369347237) (lf 15369347237)) (lf 14027432133) (lf 925801)) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 117112149942421) (lf 62129856929895)) (node (node (lf 6715326495144419672198) (lf 13892780056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642841239) (lf 68725718556701) (lf 8255266875)) (node (node (lf 6375596055) (lf 131953610063926) (lf 6375596055) (lf 6375596055)) (lf 1450145) (lf 1013431976714764448) (lf 3326223))) (node (node (node (lf 1368199) (lf 3359067) (lf 1368199) (lf 1368199)) (lf 15503581351) (lf 1958095) (lf 16846266603)) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (lf 62125695688749) (lf 122610110881991) (lf 140203773485287)) (node (node (lf 119307817394325) (lf 13892812828) (lf 119307817394325) (lf 119307817394325)) (lf 11585104751532957843482) (lf 139103053717661) (lf 1711436586065690716)) (node (node (lf 53328528777233) (lf 1597519) (lf 53328528777233) (lf 53328528777233)) (lf 6778560517) (lf 15772442787) (lf 3309861))) (node (node (node (lf 112710479126669) (lf 3424613) (lf 112710479126669) (lf 112710479126669)) (lf 127554490237064) (lf 132506252353681) (lf 62129722662957)) (node (node (lf 99516339626131) (lf 12214919222) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 123159866687640) (lf 132507057856721)) (node (node (lf 120407194820755) (lf 116559775957036) (lf 120407194820755) (lf 120407194820755)) (lf 12148121757) (lf 105785658223678075989245982) (lf 140203773386943)) (node (node (lf 123705863905425) (lf 17046683715) (lf 123705863905425) (lf 123705863905425)) (lf 1035941177349128326) (lf 130307766132901) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3457353) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 125358553464916) (lf 55528894275619) (lf 55528894275619)) (lf 1794243) (lf 1071984270166769830)) (node (node (lf 5435957257) (lf 3342703) (lf 5435957257) (lf 5435957257)) (lf 11068532857727317475340) (lf 46734814781461) (lf 139104396091565)) (node (node (lf 84022336846697872777953286) (lf 16912449543) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3557187605) (lf 53332555816989) (lf 1859763)) (node (node (lf 121506572181645) (lf 138550545711156) (lf 121506572181645) (lf 121506572181645)) (lf 17114325175) (lf 123710025212121) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (lf 15906480325) (lf 16175145189)) (node (node (lf 3422740499) (lf 3473785) (lf 3422740499) (lf 3422740499)) (lf 11879702699) (lf 121510330671253) (lf 69826572574767)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 104465887019174) (lf 139103322218715) (lf 16980599003)) (node (node (lf 12819112095) (lf 13087752250) (lf 12819112095) (lf 12819112095)) (lf 680003) (lf 1859683) (lf 3522841))) (node (node (node (lf 1677795333) (lf 3293535) (lf 1677795333) (lf 1677795333)) (lf 8486322024707295297670) (lf 5436448785) (lf 16040943787)) (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849709) (lf 122609976533143) (lf 9372022478413690945710)) (node (node (lf 972861642219094152) (lf 125354795368476) (lf 972861642219094152) (lf 972861642219094152)) (lf 1532077) (lf 9298167940976811278492) (lf 16980599005)) (node (node (lf 88521357631641) (lf 14362001475) (lf 88521357631641) (lf 88521357631641)) (lf 97926681115943859833552900) (lf 57731139264549) (lf 3326247))) (node (node (node (lf 918828892453707908) (lf 3359079) (lf 918828892453707908) (lf 918828892453707908)) (lf 32438747504683) (lf 1728595) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 1597575) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 6241869907) (lf 1085498367919587504)) (node (node (lf 981886983952629915) (lf 126455380754476) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 140202833862871) (lf 1148555359906676926)) (node (node (lf 1335331) (lf 14362001487) (lf 1335331) (lf 1335331)) (lf 7047094281) (lf 1062977070778040484) (lf 3309881)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 55528894275589) (lf 139652204838996) (lf 55528894275589) (lf 55528894275589)) (lf 1679437) (lf 7047274597)) (node (node (lf 14026940557) (lf 3457393) (lf 14026940557) (lf 14026940557)) (lf 11611185293) (lf 1531270608053633044) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 85772107743256) (lf 100615582834835) (lf 100615582834835)) (lf 12148056213) (lf 53332555767885) (lf 2056315)) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (lf 140200551866551) (lf 123710025179297) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3490133) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 131956831289446) (lf 56628540137507) (lf 56628540137507)) (lf 15906480269) (lf 7315742819)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 990909030104334484) (lf 110621361578709332567638062)) (node (node (lf 10330320810210796666888) (lf 139648178307096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 450613) (lf 123709890928845) (lf 17114816699)) (node (node (lf 12819095703) (lf 117660227125306) (lf 12819095703) (lf 12819095703)) (lf 1728707) (lf 7181492323) (lf 3440925))) (node (node (node (lf 9731907717) (lf 3408225) (lf 9731907717) (lf 9731907717)) (lf 11879637129) (lf 7584096337) (lf 62129722712165)) (node (node (lf 46731190542357) (lf 10201653272) (lf 46731190542357) (lf 46731190542357)) (lf 1450157) (lf 999917878962077846) (lf 13577312605488510992432)) (node (node (lf 32437673631771) (lf 139648446742556) (lf 32437673631771) (lf 32437673631771)) (lf 12550840477) (lf 53332690034775) (lf 69826438225983)) (node (node (lf 123705863954585) (lf 15301640259) (lf 123705863954585) (lf 123705863954585)) (lf 125908377182341) (lf 13134568226422340206660) (lf 3178801))) (node (node (node (lf 9961593105864873607174) (lf 3506535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361715875) (lf 6107619411) (lf 110016382146554406048989228)) (node (node (lf 99516339626117) (lf 14227767303) (lf 99516339626117) (lf 99516339626117)) (lf 12282405043) (lf 6376087579) (lf 1085497268139327664)) (node (node (lf 15944730714125) (lf 100067638165556) (lf 15944730714125) (lf 15944730714125)) (lf 69823216705583) (lf 122610245099679) (lf 3187075)) (node (node (lf 87650737709102135901454371) (lf 15301640271) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1477237857751449608) (lf 1892455) (lf 3473723))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013854883) (lf 16107823216) (lf 12013854883) (lf 12013854883)) (lf 12175328519692063703106) (lf 13208364209916567371814)) (node (node (lf 1433735) (lf 3195245) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 14295916691) (lf 139104127639781)) (node (node (lf 7822122132367603810436) (lf 15033491552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12282388643) (lf 16846135515) (lf 811059)) (node (node (lf 10477894764999764770828) (lf 13893009460) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 11732696719070564040734) (lf 9371950412022486253726) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3457357) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436579) (lf 138552827412566) (lf 125906229436579) (lf 125906229436579)) (lf 7315497029) (lf 7584161893)) (node (node (lf 14027071633) (lf 3473779) (lf 14027071633) (lf 14027071633)) (lf 3288719399) (lf 119311307530389) (lf 9298226494919463764140)) (node (node (lf 100615985488019) (lf 10201096216) (lf 100615985488019) (lf 100615985488019)) (lf 34638307581975) (lf 68725987057693) (lf 8523833451)) (node (node (lf 4228112411) (lf 123157516910646) (lf 4228112411) (lf 4228112411)) (lf 9371806279240076607646) (lf 123709622460577) (lf 3244303))) (node (node (node (lf 581639) (lf 3473751) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 139654889193596) (lf 12282290339) (lf 12282290339)) (lf 1712335) (lf 109412288176133265261609002)) (node (node (lf 14161207443) (lf 3473789) (lf 14161207443) (lf 14161207443)) (lf 16040583343) (lf 1540278906820018198) (lf 140203907735783)) (node (node (lf 119307817394327) (lf 10469531676) (lf 119307817394327) (lf 119307817394327)) (lf 11584834533905444192282) (lf 139103322218653) (lf 1711436586065690716)) (node (node (lf 53328528793629) (lf 138550948364346) (lf 53328528793629) (lf 53328528793629)) (lf 5167947781) (lf 15369789603) (lf 3326241))) (node (node (node (lf 24740957921293) (lf 3228003) (lf 24740957921293) (lf 24740957921293)) (lf 15637717129) (lf 132506252353741) (lf 68726792478765)) (node (node (lf 86321931657363) (lf 12080021511) (lf 86321931657363) (lf 86321931657363)) (lf 1974449) (lf 123709622493337) (lf 132507192107217)) (node (node (lf 87421711769747) (lf 13087637548) (lf 87421711769747) (lf 87421711769747)) (lf 1417373) (lf 69825364451415) (lf 14093884496544365527102)) (node (node (lf 123705863938193) (lf 16107724912) (lf 123705863938193) (lf 123705863938193)) (lf 6912925767) (lf 130307497681093) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 17047347326) (lf 1351717) (lf 1351717)) (lf 1925325) (lf 1071984270166999238)) (node (node (lf 927837191354318982) (lf 3260783) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403915789) (lf 8043744303020015894674) (lf 132507057823949)) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 1810525) (lf 2056403)) (node (node (lf 14832345243) (lf 125356405981236) (lf 14832345243) (lf 14832345243)) (lf 17114325179) (lf 1585320401457348640) (lf 3449251))) (node (node (node (lf 11074084997) (lf 3195219) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 131956428636256) (lf 12148056197) (lf 12148056197)) (lf 14832771277) (lf 132506789404901)) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 121510599237829) (lf 69826572574827)) (node (node (lf 7895918115861830975622) (lf 116558433779736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 68725718491165) (lf 8255135803)) (node (node (lf 6375858207) (lf 138550679928886) (lf 6375858207) (lf 6375858207)) (lf 12752126112) (lf 1013431976714698912) (lf 3522835))) (node (node (node (lf 1630343) (lf 3178845) (lf 1630343) (lf 1630343)) (lf 15503646887) (lf 1712209) (lf 15906726059)) (node (node (lf 15944596496403) (lf 3383707) (lf 15944596496403) (lf 15944596496403)) (lf 62125695672337) (lf 122610110881943) (lf 140203773452463)) (node (node (lf 119307280490633) (lf 116558702215196) (lf 119307280490633) (lf 119307280490633)) (lf 11585104749883086422042) (lf 9298167940976811344076) (lf 208915598770268)) (node (node (lf 53328528744465) (lf 1695939) (lf 53328528744465) (lf 53328528744465)) (lf 55531042086981) (lf 8634112179769926238370) (lf 3162407))) (node (node (node (lf 112711552868493) (lf 3457381) (lf 112711552868493) (lf 112711552868493)) (lf 127555161342088) (lf 1080987069898670284) (lf 68727060930637)) (node (node (lf 117110136283283) (lf 12482723847) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 123159866671256) (lf 132507057856689)) (node (node (lf 120409073901723) (lf 117659287601196) (lf 120409073901723) (lf 120409073901723)) (lf 16980025517) (lf 123710025195735) (lf 140204511707358)) (node (node (lf 15100813465) (lf 17047249022) (lf 15100813465) (lf 15100813465)) (lf 5436399685) (lf 128108474179749) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3490121) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 126458065109076) (lf 29140078338053) (lf 29140078338053)) (lf 1925315) (lf 1071983720075411622)) (node (node (lf 5436088337) (lf 3375473) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786243596) (lf 51132995510293) (lf 132507057627309)) (node (node (lf 84023517438318590189256710) (lf 16912539772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557072917) (lf 68725718605909) (lf 1728691)) (node (node (lf 14832345237) (lf 139650057355316) (lf 14832345237) (lf 14832345237)) (lf 17114325167) (lf 123710025212113) (lf 3522821))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 131956697071716) (lf 125906229436549) (lf 125906229436549)) (lf 13758931085) (lf 131957033582820)) (node (node (lf 5570256915) (lf 3506553) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 990910679573217476) (lf 69826438324327)) (node (node (lf 2214797335) (lf 126454038577176) (lf 2214797335) (lf 2214797335)) (lf 104465887019158) (lf 123709890977949) (lf 16980598971)) (node (node (lf 14966595743) (lf 12482895930) (lf 14966595743) (lf 14966595743)) (lf 811075) (lf 6913040483) (lf 3195163))) (node (node (node (lf 1677860873) (lf 3318163) (lf 1677860873) (lf 1677860873)) (lf 11879637157) (lf 62128917192781) (lf 16846250155)) (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (lf 1450159) (lf 999917878962176198) (lf 1974385)) (node (node (lf 972865490711134344) (lf 126454307012636) (lf 972865490711134344) (lf 972865490711134344)) (lf 1532061) (lf 9298154428528259072156) (lf 16980484317)) (node (node (lf 10805829789) (lf 14362894422) (lf 10805829789) (lf 10805829789)) (lf 125908377247941) (lf 55531981545509) (lf 3195179))) (node (node (node (lf 647185) (lf 3408231) (lf 647185) (lf 647185)) (lf 32438613270563) (lf 5839167571) (lf 68726792429613)) (node (node (lf 99516071190661) (lf 647175) (lf 99516071190661) (lf 99516071190661)) (lf 3959873587) (lf 8255152219) (lf 8892402629997261095088)) (node (node (lf 981886983952621714) (lf 131952938975276) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638576148527) (lf 123710025162911) (lf 140203706269886)) (node (node (lf 6644080675) (lf 14362992726) (lf 6644080675) (lf 6644080675)) (lf 1477237857751449668) (lf 1044961022799544484) (lf 3359035)))) (node (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 123159664394326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5436448837) (lf 7047274597)) (node (node (lf 10805715081) (lf 3482023) (lf 10805715081) (lf 10805715081)) (lf 15906218149) (lf 12544200348022960848916) (lf 139104127393965)) (node (node (lf 118207768879251) (lf 94568200896536) (lf 118207768879251) (lf 118207768879251)) (lf 99517749035156) (lf 68725987057749) (lf 8523849851)) (node (node (lf 2214846491) (lf 12214460470) (lf 2214846491) (lf 2214846491)) (lf 140200551866543) (lf 123710025113761) (lf 3227913))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 138553901154406) (lf 56628540203047) (lf 56628540203047)) (lf 663631) (lf 7315742763)) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 990910679573102740) (lf 110621361574202983892762670)) (node (node (lf 88520954929301) (lf 94568469331996) (lf 88520954929301) (lf 88520954929301)) (lf 450585) (lf 139103322218709) (lf 16846250171)) (node (node (lf 14966579351) (lf 123157785346106) (lf 14966579351) (lf 14966579351)) (lf 1859779) (lf 6913024035) (lf 3522845))) (node (node (node (lf 10268778629) (lf 3440993) (lf 10268778629) (lf 10268778629)) (lf 15637815463) (lf 6510223377) (lf 68727060930667)) (node (node (lf 29139004465157) (lf 10469212167) (lf 29139004465157) (lf 29139004465157)) (lf 16174686381) (lf 999917328870719638) (lf 111225344864161882050265136)) (node (node (lf 32437539397651) (lf 98967589650476) (lf 32437539397651) (lf 32437539397651)) (lf 12550774941) (lf 69825498701915) (lf 1720444884832075870)) (node (node (lf 15100813471) (lf 15302418532) (lf 15100813471) (lf 15100813471)) (lf 954875284410613892) (lf 13134568226422340206628) (lf 3309873))) (node (node (node (lf 1187975) (lf 3539303) (lf 1187975) (lf 1187975)) (lf 837765199746654370) (lf 5839151123) (lf 110016824868412175078228012)) (node (node (lf 117108525670533) (lf 14228185172) (lf 117108525670533) (lf 117108525670533)) (lf 12550840499) (lf 6107586587) (lf 1007715)) (node (node (lf 51129237069845) (lf 102266661453876) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705567) (lf 140202699612319) (lf 3195139)) (node (node (lf 11208532131) (lf 15302516836) (lf 11208532131) (lf 11208532131)) (lf 1477237857751433224) (lf 61029942616163) (lf 3522875))))) (node (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 16912449615) (lf 15235080355) (lf 15235080355)) (lf 1695949) (lf 13208337187768711561254)) (node (node (lf 1433759) (lf 3309933) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 14698602707) (lf 130307900350637)) (node (node (lf 7822230220957683957892) (lf 15301640199) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282388627) (lf 14967070931) (lf 679987)) (node (node (lf 10478164982626875818004) (lf 116560312827956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12819325111) (lf 1843297) (lf 3326211))) (node (node (node (lf 4630814725) (lf 3490125) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 139652339056726) (lf 12148121765) (lf 12148121765)) (lf 7315628109) (lf 7584161893)) (node (node (lf 14027202705) (lf 3506547) (lf 14027202705) (lf 14027202705)) (lf 4228259887) (lf 121510330785989) (lf 9298240007367613317292)) (node (node (lf 118209782145171) (lf 13087473688) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 68725718556749) (lf 8523833435)) (node (node (lf 6375596059) (lf 125356540198966) (lf 6375596059) (lf 6375596059)) (lf 1564849) (lf 1013431976714764496) (lf 3260687))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (lf 15503515811) (lf 1695943) (lf 16040960235)) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715651750) (lf 1540282755446259734) (lf 132507192058031)) (node (node (lf 119307280507017) (lf 13087506460) (lf 119307280507017) (lf 119307280507017)) (lf 11585104751532957909034) (lf 139103053717709) (lf 208915598884972)) (node (node (lf 53328528793625) (lf 139650460008506) (lf 53328528793625) (lf 53328528793625)) (lf 6778691653) (lf 15772475619) (lf 3391779))) (node (node (node (lf 24740957888517) (lf 3375461) (lf 24740957888517) (lf 24740957888517)) (lf 96768164659336) (lf 123709085556881) (lf 68727060930661)) (node (node (lf 99516071190675) (lf 12080701492) (lf 99516071190675) (lf 99516071190675)) (lf 16174686353) (lf 123159866687700) (lf 132507192107185)) (node (node (lf 120407060603027) (lf 11543371820) (lf 120407060603027) (lf 120407060603027)) (lf 2072749) (lf 69825364418591) (lf 140204578824383)) (node (node (lf 15100813469) (lf 16912449603) (lf 15100813469) (lf 15100813469)) (lf 98531217821735768159698950) (lf 130307497681061) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 117661971955796) (lf 29140078338083) (lf 29140078338083)) (lf 1794255) (lf 1071984270166999206)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (lf 11068532859376786292772) (lf 1744981) (lf 132507057823917)) (node (node (lf 47832446984211) (lf 16107044871) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 53332555817045) (lf 2056371)) (node (node (lf 14832378013) (lf 126455917625396) (lf 14832378013) (lf 14832378013)) (lf 12819292335) (lf 1585320401457250336) (lf 3482023))) (node (node (node (lf 13221568645) (lf 3227987) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 138553498501216) (lf 15369412773) (lf 15369412773)) (lf 15906513101) (lf 15638257893)) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 121510599237781) (lf 69826572574823)) (node (node (lf 7896026205551489900678) (lf 117657945423896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642742935) (lf 105181121517887267174711324) (lf 17114833147)) (node (node (lf 86441664369572614550798358) (lf 139650191573046) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 565315) (lf 1013431976446263456) (lf 3211543))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 6510223437) (lf 16040943843)) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (lf 1369121227842879504) (lf 119311441649815) (lf 8855513644349823500462)) (node (node (lf 720660063086346376) (lf 117658213859356) (lf 720660063086346376) (lf 720660063086346376)) (lf 9224227823600260169882) (lf 8265136760400524181660) (lf 139105067180253)) (node (node (lf 10625473221738958618640) (lf 14227767363) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 46734412128261) (lf 1876069) (lf 3211559))) (node (node (node (lf 918820095555379332) (lf 3506533) (lf 918820095555379332) (lf 918820095555379332)) (lf 127555161325704) (lf 1008921229322190992) (lf 68727060930605)) (node (node (lf 86321931657349) (lf 12483354682) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 1794139) (lf 132507057660081)) (node (node (lf 120409073868947) (lf 123156845821996) (lf 120409073868947) (lf 120409073868947)) (lf 16980025501) (lf 140202833862875) (lf 140204511707326)) (node (node (lf 15100813457) (lf 14227767375) (lf 15100813457) (lf 15100813457)) (lf 7047094343) (lf 130307497435301) (lf 3522871)))) (node (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 131955623329876) (lf 55528894341157) (lf 55528894341157)) (lf 1925339) (lf 1908841)) (node (node (lf 5436219409) (lf 3408241) (lf 5436219409) (lf 5436219409)) (lf 11611234469) (lf 1531274456545771588) (lf 139104127590605)) (node (node (lf 84023517546408279781031942) (lf 17046683655) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387137825643986964) (lf 51133398294557) (lf 137454121795762)) (node (node (lf 14832345229) (lf 102266795671606) (lf 14832345229) (lf 14832345229)) (lf 17114325151) (lf 123710025212065) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 138553766936676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15906611405) (lf 1925227)) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 990910679573217428) (lf 69826438291503)) (node (node (lf 1677910025) (lf 131951596797976) (lf 1677910025) (lf 1677910025)) (lf 100617260679318) (lf 139103053766869) (lf 17114816747)) (node (node (lf 10671579287) (lf 13893058618) (lf 10671579287) (lf 10671579287)) (lf 1614019) (lf 7181475939) (lf 3244315))) (node (node (node (lf 9739988966106397196292) (lf 3342687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11208532105) (lf 53331750395921) (lf 9224444023324234498218)) (node (node (lf 15944596496389) (lf 3539327) (lf 15944596496389) (lf 15944596496389)) (lf 16174686383) (lf 999917878962176150) (lf 62129856946257)) (node (node (lf 972865490711117960) (lf 131951865233436) (lf 972865490711117960) (lf 972865490711117960)) (lf 2072763) (lf 9298167940976408625308) (lf 139105000063196)) (node (node (lf 123705863954589) (lf 15033172035) (lf 123705863954589) (lf 123705863954589)) (lf 117111747289221) (lf 57731139018789) (lf 3326251))) (node (node (node (lf 647199) (lf 3424615) (lf 647199) (lf 647199)) (lf 58827831877675) (lf 6107603027) (lf 59930162339885)) (node (node (lf 117108257235077) (lf 1105999) (lf 117108257235077) (lf 117108257235077)) (lf 3959840803) (lf 6241869851) (lf 1085498367919390896)) (node (node (lf 1286173) (lf 138550008840236) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 140202833862815) (lf 1148555359906676926)) (node (node (lf 2886000675) (lf 15033172047) (lf 2886000675) (lf 2886000675)) (lf 1477224662940811272) (lf 1062975421309026468) (lf 3391803)))) (node (node (node (node (lf 2483101701) (lf 3293515) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 125358687682646) (lf 11611185315) (lf 11611185315)) (lf 6241787981) (lf 7584161895)) (node (node (lf 11879456905) (lf 3359091) (lf 11879456905) (lf 11879456905)) (lf 15906218125) (lf 1531274456545656852) (lf 9298240007368016167084)) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 53332555767837) (lf 8389615723)) (node (node (lf 4228128799) (lf 13893025846) (lf 4228128799) (lf 4228128799)) (lf 140200551866527) (lf 123709890961617) (lf 3326217))) (node (node (node (lf 73735) (lf 3359063) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 139653412798566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 647239) (lf 7449960547)) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (lf 16040452267) (lf 1761367) (lf 132507192090855)) (node (node (lf 84122774184073) (lf 98966515908636) (lf 84122774184073) (lf 84122774184073)) (lf 434201) (lf 123709890928797) (lf 16846119099)) (node (node (lf 14966841503) (lf 125356808634426) (lf 14966841503) (lf 14966841503)) (lf 1613893) (lf 106993846205060452603936802) (lf 3440927))) (node (node (node (lf 10268844169) (lf 3490145) (lf 10268844169) (lf 10268844169)) (lf 15637733513) (lf 7583965201) (lf 62129722712109)) (node (node (lf 46731190509573) (lf 10470088732) (lf 46731190509573) (lf 46731190509573)) (lf 16174686381) (lf 123709622509781) (lf 13577312605488242360368)) (node (node (lf 50031738724379) (lf 100067101294636) (lf 50031738724379) (lf 50031738724379)) (lf 1482925) (lf 69825498701911) (lf 1720444884832075838)) (node (node (lf 88521223381137) (lf 15435874371) (lf 88521223381137) (lf 88521223381137)) (lf 1026932878448541828) (lf 13134550210374361710628) (lf 3375413))) (node (node (node (lf 1302673) (lf 3359083) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 102157552558725185994768402) (lf 132507057873125)) (node (node (lf 117110136348821) (lf 14362001415) (lf 117110136348821) (lf 117110136348821)) (lf 12148170915) (lf 104576584825608357357961242) (lf 1007699)) (node (node (lf 51129237069837) (lf 12080144436) (lf 51129237069837) (lf 51129237069837)) (lf 69823216672815) (lf 140202699579551) (lf 3227907)) (node (node (lf 12013838499) (lf 15435874383) (lf 12013838499) (lf 12013838499)) (lf 647245) (lf 61029942616135) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p2446896 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bea5ecc51f17af0f1c24f4bcf845617ca2e9c72f132a174c5e78a2697ab00645e9c127066d2f460918334979f1cbc506891913da1ccc387870d06760cfc4d7893b02462c6c19b8335049a0e4404681e900be0554271858307d613722e9c72f0ba603841b4895a8ba71cbc39a89c713da28345b582ef0ba61a4434b869d148628e44bc86250fc3085c3ccc3170f172c443f045d38e5e174c51c86290f151e4e17286fa8ba71cbc4f6833f12760cec4d7847512321e641df85d309351e2e3978735138e0bbc23a878b093620ec3c987e7062e2f3610b836712f12f2e0a182668f171cbc39a89c705de11d43c587188f331c3c38585f70be2088c12c8231066e046c00c478b877e1c6c38588ab115a1e643c5889f0fc21c2418b820d0baa17dc51c45d38e6a1cbc4e382ef13da28345b5871b0e1620cc41a883b0f321e2c3c9889f115a1f9c3848719062e185c2e9820d14721a5c2f9481d848a0cca3c1c4050f062072142c2bb04060a120bac1b702e929ce38585c314e61d5a5d1c5c10c5e2e8a5e4cbad046209ac2f985f5086600bc1ee4bc780562ada5e2c123066d2da6391837916d21d1a5e1c62f04d12f0638e855f0a3a2efe3b08b670e9121a643488bf177b177437e8746976314dc5d84bbb919a20fa5dcc1e905c60eb2400c7a7111e20025dbc6250cce2ed638c8a630e8d2ece1ea84b49763120c25d4baf845e254a5d6c23107b617d25d5c6bf0b8e18325d4c11f01192e9e0f685b0955b2ab43fa4ba5890612d25d1c2230be52e8633f85c30be12e7e07b84b8973b1b14126860e97370ba416c808c902f11ac2d7477b8ef6205c2024b998b6a17725cbc4610dc12e5638e8746951b0bbc18b8a8d0e8d2e4e45888c2972306e40b8463f8c7218fc2ed4b8f88ea130a5c6c3f901260fd25c5c5b50c092e263948346970f1c043b04b858d920b5c37c478d8a3a1e3418b87010e0e1d2424e8b3791861f8e45888368f1b1f8c3f3878d0f26230c41d8b3696e30b6c5b84b8385ca09ba5c0c2c104d92dfe35786d896fb17142f94b7b86e60cd25bcc81908092dde177831696eb185c38c439f8676268a1cec39d073e02325b9cab1062d2ade1828ab696e3087c1334b1f8e6a1cec52247898f1220821c4c389163d2dbe2af876096db1e644658760873309241cc833096d71cc4399841896d31d845b3cac911792d961ca839701192b6e13681fd04dd21ce56d887296c70e1c19a4b61848a0cda5afc24901192d7616e822b04dd2aae555831696b717042f846998d3217ca5acc6590de92d5e2e085f496ab1a2c2f94b538a1a1d5a5a8c899169f1e344578718969b10cc2188756969709341354b498e5e1d5a5a3c2fb066d2d16073831c96871c745a0c6750e8d2cfe5418606967b14ac59dc7230e912ce654185de966f127459ac6ff0e912cce19d8920966322744624b2f848a099a596c5b50c36177a595c5df0f1f1e3c4364b2987261dba593c33b134d2c9619d89a096470cec4d24b2190761c643c988b4963f0e2c0464b1d90da227441c4b1b84922c661c78338962f21844634b158b6a177c589c86916231e2c4568718961f0adc586c1b301192c2e1228305066d1f9616a824904d91e3e18b878f0fc91ef63cb87bc961329844344b0785aa0232582c8c110d12c0e137826d03fa08da580c78b10b6164257fc483096d2bf63c6885c95d31c442e28ae909712bee23a849a8f5f1ebc57cc8bb0f692b9e0768ae695ef1c0c24d4af585b60b944ba4af38a3e127a578c8bb0fa92bbe53a88ac95db089c4b849d193a20062575c8fd13e20232574c0e900312b9e24280c895cb22c443549b3936623bc00c4ae38f1a20dc24f4ae185ca1bca56fc2e50df12b763ae8ac910b12b6e466889495b30de43b04ad780f610143d188bb10312b561998337037604b242fc86110bd2b4e2c688bf1182216a568c48109b12b3e5448896959b2b2444a4877916221da565c11b06691fbe3cb87ee959323344654ac791622342562c7350e2d2b0e45888ae95831704317860e957f181455eca8111552aee0db80c102552ae60ff8ab7860e006255ac8d1156722c44214ab18f2e1fa2557c48109a92ab646688bc95572a2c3f34aa981d2121425b4aa7841a09ba552c39314d52a8e44f8708954311d42958498953f0b940ec83ac953b14343a2480b90161eae03d87890f552a6e0ec81e901192a66292858c952f08e41334a9583ba07bc0464a9385ca09a2535c39705ca023402f8a6a95230efc24d42338d1e08cc2f94a8f88ea1c22546ca6911852a2e3c9883a9513230445f4a87845e0c72542c46b0b592a0e4338a81919a21ca3f5c8cd0fd529fe11782e78c660b9c13780a10df529f610085cc830f062c0c3806702ba056c53dc00500f61df445d87a28f0300143bfc7810efd29e644e886c94ef14dc2a3841894eb230441a4a738a66150420c4a71800a10143bf88a9103529be29e875694db105c2aa4a6b84da09bc0fe825294d31e343f14a6788d60b9c37c4787800a1e243c34a658e461d1a531c8bf14c323044564a5f915a297646087e094b70b743794a59860a0cd252bc7370e72106252ac631049a09b2529c3c7092d105620a801894a308f43588604949f11542918590949b144c2ad858c949726a430f89aa94932924519861f14692926312861b1475291e4d386251355) (ReplayFast.packedGroup 6 0x150c1b84c498b2e15dc1d68b0785c62c1a621c1ed07262ee41d682e505aa31142ca8593188531163ba877108961c3c3288333049a1b3a435c3a107460232434c869031e0cfc4358b33050e1d0c187859f0b46292c02f8bb902ae0e340ca8370949710b4238c44508e121ae19f8b3310d2063c14381ed10d60b8c16a8c430b26138c6228a6d050e14343a1830f16ca023462485430a6a06346268a4b02120702525c33b1352268c52583e508ea1c642628bbb115531363ba86cb083231844f24c4986e21cec3b84c45867623aa621c5af089215dc0468049008e0552435c743061e07b41d6838d06e2065c593886b14db0cec4cf49cd94c62cea434c18f067e0a1c3a1830f05ca29b459981ed075a0e341b88543032e2c9c435844b0822273437b88690d492c9e02f80a8962f085c4994a6d85ca1d0c187844508d6168c599886b875a0e341ca839706e202340ca886a94d7103453645d18c66155e33f854d8b8617ca0c7c33f0aae063c3a1848f18ce15442a685d110d30654434886b8092011c0a7486985ca18cc3b983ad072e0e4c1ca808d14d631342e083e915f91dce22584450df1174617283ad07262cca2a6cc670aa2078c0ea81e111b624ac172808d18920e54364868d0a9a295c2808772831f155c3a1848f0aa20cfc2e882e5067624841c9818f075917462868743091e15440f085d1115e22c44618b3b0e9a19d44df82e5071a0eb22e8c743091e15440f0850d050e0c3c2e8890913fa311459345d1842e19d43a6833b117a230c46688b1113e20dc4358719162e21a438185d1092d21a643485e0962f0b941d6838d0726265a434c2ef0e462a3424987088aaf143419f855718c224da41dc61f0e31155e3a1848f050e3144633850d0aa2155c106886910760e4c58b85f9077e10c42a68417081e1ce42808777188619bc3a688c3116220dc18a849e9887244462186cf05720b0c1344b178c2e315459d874d0cde0d544e1483b90760cec629483b90d208342fc83bf06760c544d5849f0cde20ec58b874c98b322bc45688b11182230c41a87490dfe125a434c217148e1d3462a862b1469155e286855710d20e4c523874d117a22fc46688c1107e22b438c8617149218ac625c24d06660ce438981090246184451183e3162311d42624a478cea19bc51a4869867626ac52389a70cde1e3658888688aaf143419d8c630aae1d0c247855103c20a1c6288c670726312c3c687130b8a0cd419980490246046c00c80ef18b217e412f81e101de319262cc02f18c9312e3a1848f18ce154462c83350666012408d81fd1895319e20484130a99316662c804904622ada62cc33900962adc077802d029d1e363a1848f050e31443c684310bed314e30b8c588f1b143419d8743091e15440f0828718a2153420b8413081e1ce428085f7077e1e3406585f30c2e31641c9877718a6319c367808505720b0c55b8c69805e099a633c60b07ba0ce4017812318cb139c0ab4c6393563186337874d18bf22fc4608c5d915a316e315871898b326ac3378c578e9a315658888be98a70e4c19987770586182c3674c51886e1a8c20b854c989f116c3704c4d85c6017c0a7826f15b60474625c2310031155e19f85571261312604686c90dee10b42374c478b8218322abc74313f22414143830f188a2c8a2a8c55708161542622c39317723114124808d023e076419a83ad0606096c1b88195029d311619983390e1e048c08f87710a021602621c62f049a170419c861102460fa2620c5c115f930fe17283ac987b23bc0464b9397261d2261dc5c10b861b4a61cc65304fd30de11885f2986b11ec2ad84c098671c743b0477991721de400248079152201a618c6250e3130be45788b111311e76454879c95fb1b14306484395fa210a616c6910ead2c0658088be82930274015814900c130ae3918c298a4a1d22410c8210809309e29b850a961b0cdc19a82c116193096124833290db21b4286889d118a1d2a611c33104ae0c72610c7110c29307e17d831c983b18cc51c4c1b863a1c5425c4c199662177260bc475078e126c58e85da982b18841e48c130c0e180c11d86ab14e1304e2dd85bd14e1304628e8498981f1bfc24c4c0d845e17d25f1c3c717c5302e22d83fc98130efc32c85f6980f11d4602c49910762184463874898071d2c600cb3709312ffe3a38acf0dc12ff61f2860697ef091456a4bf383921642598cb3110d91ece33387468f2f1e5c3d94bf18f4601ea5b5c42b0df529de3978bf70e5e29dc5b0c33f127529de3978a0d0e6227b42e98a1b14ee2dac1b1899517e228e41ea8b61067626ba5f8c72f13da28345b585d314360d9c4bc873114ee2fc41b18995042e0cec4d78b61077e10cc2158bf297f70f945fcc5b50c052d8638684b516c212ea5fbc36313292d8648c89ed01ee03a400c870f02822d825f9cb1317e52fd61b983ac97e7178c596866b147e290c318879297e31cbc2e98a1b13da28345b5862917e20f5451c4bf18e5e27b45068b6b0e16185c3158629148628e434885f097df047406442b385660a025f6c24d06652fae38c8b0917312fa621a85f68ba70d8c2e94be78c5a17ca5f2c45b0b21206e40d840497c716d42ed4a8f8b6a11d424d8a8f1066233444f4be1824613625efc3c70c4e178a0bac0c102e92f760708bd895ef2bdc2ef4bdb878e)) (q (ReplayFast.packedGroup 6 0x1f2e6498496843b252c1b98c431782017c643894e83eb2cec45f88c1115a1c6430b88c3116220dc46488050fd22ddc24f820d0bae0efc31d89530bf21a3c4ab40e38e460bbc4a58949128a23744a382870a3a145429389511982256c40c8957176e254c1158cb5043a253c23a863b1156233444f870903ea038c06a8c1312aa09345e141f5916e20143f4872305de07d45bb463b8e3220ec30b8955049a09a20fac475115622bc45688cd1162230444f88c3106a1c245ca81f50c761f2c4008855103d0876271812302aa05445e3833483eb11d457d8709004e07d410e4cb592960dcc621805f04ce09bc126861712aa2b1e5638718903333041d68391188632d42358417103133061c983ac954f1c6463c8617154e0c5a3d3c7a700f5200628a8cc0870720041c14b578c5e2d5a663c271171133162e085f28efb1df40024cc380b6099a660c52708092b1e35788af158e1d7a5b8c05f16e11ff640287fc8feb23343fa4b0f81462c3a530c8bf14c220ea65cc5c5041532ae38285dc993f049c19a4c878246053a635cc590e31318e31187188dd31ba43ba4aa3919a2a8a40cc5b10b5a138c2c242d385c20b4c04647b78232122c064477f800a1dfc3db47d7880a1ae440c88bb11111e266198555959222aa0c6c279080a1e243eb4003831a155419f800312391e8e02e81548007063464f855500061d0c18783710606063464f85550f46318c4b488e305c62d7a5c9c8af0e3a2e4a631c96911c60b8c62147d580be2c9c0ab8439006201ca3d1c003091e1d0c18787a318c61ed663583ac8007000c3d1c33f1239000e28681770006123c3a18c63075a06544b288e312d21d0c2478c6305c60b54046811f029e017412d8ab70661000e4b488e312ce23841b98393070e310c4bc8961011e1c741778b3b117a23343fa88cb17120d243af8c330c820aac0d384fb00f61e8c45d87b50faa058400182788aab327c1b282db0aa931ce094833494cf1c3c3b845058a0a14043b845559972299c3a1848f0aaa1544639875906a6321c19f88c91236236c491880501c20bbc3f48317041a0eb454a8249195609a2639ccb914ce1d0c247855118e62d841d68597197f31143b88249197b1c3c1994c739972299c3a1848f0aaa15441d6859716c231cc3b880490e1e0cd2533c38707260dcc3a1848f0aaa154464388bd117e233446088cb115a2d8438e875f0d5232f4533833f18b624da65ecc4316eb0cfc46d4a6796ea299a65cc743091e318c1d6830f091e1d0c6318cbb0aaa32e46214cbb801e01240038047020e053a65cc38707261d0c2478c630aaa29ac2a88cb5190e22f445f88cd118220fc46588ad196e1c74625c7190c56312a65bcc5f148532d602f838f072611ac52a8b270da60a7c37b4cb38d921bda658c12309b530f64db8c3c995f1c443868656995b31543a24cab8c2e3152654c68f0bf1327e0c68c9f18f5329e10382050e2d329602f814e994718cc37d4ca18c66255a64fc50d06760d4c4cb82ef16762324461880511621fa441b83651282038418b8c99893e083462a85d7077e185c3158c99134d32762b3856515ad326e2498496993317e434789aa992f1b143794c958d521b62647cc8f00f5324e2c583ed0981324603d81cf191f1e8445c87c0991b1a3c11585f899171b2c3b74c89889211142d74a6394c61d22643c50d167631b44e34555880e103c2aa4801900201ea3d3c88f0f4d32162af8c32990726f44e3855f1375320634a86f698ff0cec19f892098fb08a413743e1876e0f8263dc33b12bd31d60bb855498e7165c0f78a9516ca1b243ba4c7182320542636c71d0e91124e38184930bbd314608e84d6831f08ac5ab418d867e063c628818d18e52f5623a8498957300bc2fa418d8a1a1c743a488c3116220dc63c88bf118222b438c861706760b9446488050fd2123c3a186230c522ae44cd88eb133e24844d389a918c606341368adb04de092c1068231062e006406580e102ae053c4a08119023a0234273846b0a6a31b20c6c05d0b821d0c2478c631336143438e8749119220143f488bd119a232c0c682570be617d421b83dc831b017402f85c1133e23ac4cd82e504d21844307820d04460fa435486c7062e006408e875d0ebe0234070855906e606344a04ab985ca31c449388db125624d4499824d14aa17041348611005a2ae41118bd507d131c6172848f0e86318c63a8c7098f31c1c189849898eb123c63182e5008e017c63a824d18ee310c1d64c778896111c3094c7580ba017c02389e1140231d2638ca5515b609bc48689e11466083411883170032032c6384c7392760cec4d7850d05ca31dc52a8a3f0c461c6445788ad1162230446188350e922cec37f89c7093203846394c77923227b4506805f00ba31d655b8c4316bf0cd4199811f16bd31ce1aa895a98e3046c0a7418d831a0702637cc43066531b637c86fb086e191c20c4c6b870e0dc2633c11b01ca053a631c1e103da1542629c037020d31460c7833f0a1a314c49b8a430e3a1d2445e88bf119a230441f88cb115a312e38c833b0c2e188c31489ab147628d41268c4b0b823142629c50d18c131463078c4d86e61aa43af4c498a06140426a4c4387220e3c0464a5786aa2502434c70d0ed9063e0c7833f050e1d0c18788691886249c46d892b072631243b8873b14ae) (ReplayFast.packedGroup 6 0x339621e84410b1d338e212849e88ab115428d858a99c31264211849a89ff11dc0af851719b613fa66fccdb0ad133761d983af0935336e23b84f10931336623b850f0aba13fa66bc19f03421d8266ac44308821d72669c3b3076a2a8a64cc7290ac6326255dc6e10db6115455d4cd18e520dec359875e999f32dc2f183cd108d3336334881a99971564664c6af0eb932de32d85b70bb932d623b850f093132661be8760990f05642ac850a915300344544c7982ba0d324e5c00d1395312e1fc85df18772c144074c3990e2177a613c6970d0a27b64c289ec9843191c3674c15817204b2609c99f002e003400a88829793036c28f8498818b031438b4bc78e522dba5ccc013001604125c5c729154d2ad63ae8ab509812de615c86ce96bb0f1c2ef4ae988ba113c5464abb8d5a211a409c5c1102620bc37086df0cb21aa42f8860d077e2ade1f183f4954f1abc3af49d1801a2742552c1b9037e142a546c55d0ac62b5a53ecc2109b91ebe00687ae94f700544314a7388f212624f6c017002a003444049e98cd62f7a4f2c64100f6224435c49e185fe22324eec45515ad276626d84d7009a121c244801707751ebe00a801710a9045605881610f5e04524eac017002a22124e8c017002a26ca4e5c017002a2192454c0171151266e2ac858c930321442b4496584e629ea405c43f10160f9a4a3c6470da1249e2fa85f308660f7247ec6cb0c1923ce23585b0873303a408d8169029e0e6402f808c91c7170c38b48df86160c2420942f381d22fba178c2f105e61e02466c437086612ea460c05b015122ee2ae855f10421e0c3df87870b722a8a0b4c30b090a04640b480c89173055c0a784e1026122c638a84ba9153005444d48a78e2a0c24452c3b70975228e01a806e91430e54552489d8e462a3200cc9110031223e482888e911b2454446488591b62212441c8eb110522064738880913723f44e8487f920221fa43cc90d10f1219646f886490c7242443148619232218242ac8e310a920fe399883e883323e420c480391ee200a1dcc04d07710fa622383e887d7111c1f543e7887e0ec41f3441991e6106200bc017083100360068418802b005420c401993ca0062447c9d9003122364f48018910b249c00c488393360062440c981003121fe4ea801890f3278400c4865928e0062431c9dd003121864f6801890ab259400c480393960062209c41300310ee61dc801887770eec00c4409881200621dbc3b700310ef61de80188fa7200c3e947c590061f123dcc8030f711ec640187b08f3f200c3cf440590aa101203dc85500f5001642a800490a72154429484b911e22322dfc8a90b7d11fe454847e8fe322a43f847d191521f423e3c8bb0f8d1eb645d87ac908f22ec5bc477d91761df2402c8bb11091e5645c87948f9b22e43e641fb900a07ea05bc805016d00a640280288fb320143ec482591622092408c8b11021208e46088228f4323043d047f791821fda3d2c8610f491e16430878490632184423481590c220523e4c89d0f911ea644e87a8905f227444d482d913a21e2409c89d1025207e466881e89ff233427f4709914a1c22413c8a70e11209645187089047228438446459102191240fc87f0c891f2644186448b7f21942df47c790c616fa27fc84b09fd11fe417847e8f7f20c423f47ad905a11fa214c82308511ea641284288f4b209c2144405903e10120fdc7c903f51e863e381fa835f1efc0d740b78f5a02da03dc7a900f51e563d0807a8f231e9403d40298f2a00a23c2c791005100163c28004928b0f0460a48cb801a2f223ebc4430fad22fe1da8c12915f0ef4574489f877a29ca41fc483184d20de30d8b9887330c0c1cc423f8c662d72089c043047d010602081128483010c120447f876611fa2dfc3b50b7d1aee22186ba8d73110c35c46bd88861af22b5c4410ad515a6220856887a70ebc1e94057807e015a1f3c04507cd118e21e8462822f010408b41158082045241ac44b18750f761db83dc80c3011c030446f888a11ba236c44508d904b6024812c82630124098412b809204aa097c049025d1b3e22586ce84a7012c12945838892160a246c3bb09190f7e1db83de8da3112c3684819877a29f22e6c3bd0b99161622485848b0311242c043e987720fa2369c44b0da50fae1dc83ea8fd30afc61c4149808e05222ebc0491575087622686de81c7000c1b2835301c507d63578b8a81c70cfc071852b01c2200438c861703ea248c59d88c91186201445887e9106e2ddc24f820d0bae0efc4998c5b195224da0fac1f51982200438c861703ea087438e8749117a232446188cd100a22c441f88cb0fd220dc63c849f062e0efc10688191952312a40cc8c3116220dc24f8719119220143f48c79062e175c4fe820d093211d42398617154e09a402f805d049220640468a1f13ba2adc639481998860cbc224844709ba27d2400c8af115a22c446088c3106a18ee6078748843b271c59d88c91186201445887e9106e2ddc24f820d18aa175c1df8617147217e43478cb683eb0cec4cb8b3b1192230c40288b10fd220dc64c8b7681c70cfc19d89431236250439180e3167622f445f88c3119a2304458883f10b622b441b8cc112b607d4065821d12ae2edc31d822b12a508764a589471032254410e8801129e048c19a814f00ba2ada400c4750abe))) (q (q (ReplayFast.packedGroup 6 0x16dc68b4a9b8e3222b458285dd0bbe19641df87570e1a12ea54cc2e305aa310c04688ef823e0ce23bfc12309c22b420b1c63504d1018e314833b132e0cfc49189b711de1c6445588b7115a22d45dd8ac915621ef453a885f00c6058c0918b1b14b20cd418389b300ba2a6c54c4163817a26f438c88ab17762b2445b8ab10f7a22b453a88b510be018c54289c502c6070c2c6855919061cbc3b84163817a26f438c88ab17762b2445b8ab10f7a22b453a88b510be018c459882f075a0b2417282db138625843358c4e80c702f44de833b132e0cfc49189b711de23b44d8837318860e4c17181e900be271c54c89bb19062dbc2c68b870b161bfc39381c5089a130c593810900c6053c06583170312084c10d80b10efe058a54cc123029e055406584e117ae26e2542c0bd137a14943148a8505ca270c3338c56950b02f44de86290a4a1c6445688b51512217c3a4871b0e3a271c19d899719820e4c0e187710ab22a62198c33f124502f619d833f132e248c19889c50c5207b46eb80bd1509306660c8b42950b33044e3871d136e23bc5db8719138622ac4568ac915120eb46c38a849baf13944dc8629078e14ac6354331867e248c19d899702ee0c3c2e7836712c20cc43148dd6866307b44db88ef017a33041d68c4307220cc26ebc217067e248c27184e5137626e41e380e11ba220f441c8ab114f2375c18b433180be055c0aa832f0172048c1338037020e14f42d885ab08ce16141ef8ba4817b26dc47782e305aa310c046811f1bbe29640a8805d04b626cc05e83309b6714646d94de58a2615742c54de38d822ca26f0c66b12c1377e08f81549bbb055c0d88152854b0aa415286049bb70f1c24d4dd98c622bf26ebc7050bbd375610987809ba718b45ad4dd181c22f6a6e6c1e31b99373e35f85c70c1d37360ea808c979f17043478bce8127024404986e09b9700841e94c418c5a31026d4cda90e8d3726362876d037e1dba6e3cabd0c112c06580874c9b8b2d9c3af4dc38e3e19943a34dc183860eb26dfc667172930464b08675137d2cd65448a750a3a2cd46084dbd87ca131a6ddc3e5162136e607984bc9877176c61d83f49b6f17042e282529b6b14446d9c7210e9136c6290866d0e9936be0de81309087210c2c54dad8ac2156c56b4dab905a20e26d4c6fd0bb5299e0d881b514cd369e337874c9b4b1aa46784da388f6159435783e5156936861df84ba9b3f197438f87469b3b1acc3568ad695a72b4c3a44d9b805600dc1354d99805e00ec1354d9788b618845bf4d9583922a626c9ca890e99364611c86089b1f199c3138bfe9b1b0f041fa4d618c420f943588d60815b02b40204d8b8c420f941fd47cb90be1f2a421c8430981362630c86af17f107d630c81f497f71abc5fd4d878a1a1d226c2c6fd1959360e07c8c1a94cf299c19a4d818b8a17d42f9869707b90f8621883e09aff2a9c37e8602968f09345a34d7d88b6163a6bdc40b07bd35ce24080f9096d1c963928d729af30fd43018ccd9502203232dc65b199935de24084b49aeb1abc55387630e4a2a326b9c72715ad35c62af8a8d101635be1e183f49adb1c0c3014d6b8b8e1c5a6b4c537096d359e393875c93bb11844ee45e18e0617826b2c8670b6a2a043014d619ac21b7a6b1c55f0b15358643986029abf180c43d88771062234426086ff1a6d35761b1897c9ab7147c23a8499098229d44204d598bb6355e58e84969aab03b408089b29aa7120438b4d5184d209ac04f80609a9f20c443d4d4b863a306c18082ff1a9535362e0861096ab18cc5aa4d4b87b60eda600c9970e4626b215dc825118509fe06d852b18022cf2101c2bb040609fa6a4c2fb06652d8e1818b629a8f12d46a2c4b71a8700e41ef4d41818604c25d4cc4306660cd41288ba89a7f11ec23e8a7099030c1418383b685c30b842348c809a7b15cc5574d3b86c2250a69cc75d159a1b62567cacf0db534de2af875c9a6b1d1c56786d89a67127c65a83c115ad2b8e06d852b15c62cf23dcc5db0e06125a31ec34901620d1c1a4863d02c21ee44104add95ba162a698c36512a134be49f836512b934b611a88549a4b255407d8d249a57122c694c3010e2d33660af8cd895c72b8c4614d2791861f8c24b4d1193ee3442692c95501d621e2691c4790935212e2b486b910962142690c2f908f2208a0cec19d0691347e2db85da9a3b1c0c3034d1b8d821cdc3b64d19888610fc2d985c10c0627fa68bc81b0b721e02443c5c9049e183a33dc3790ebd101633d8405110d345648b89eb15ad344e48789e315ad344648189d715ad343e1b0835f1279068e0d183489a1b10f4220858a9a170c044414d0987660ebc24b4d07887a110c36c4d0593f6276c4838ad69a07121c38b4a8586e6310c3b085591509333e2e285f68cd332dc6678669108d340644486bc99ff0e4c19a4cfd9412005c0068015111933ee2ac8760915327c445449d58e661cc4495800d13a933e61df85f694f71a2c3ab469d99ee29ea349c6930d3a33d267bc68b0d2e33d65028017001a005400c4a7b946a27f43488017001a29ea679c9910d162632678c2390c090e06398873313d90dfe1c0837f17e1275649587310e662752677c1cb0b212aee3708abb08c22fc2676ccd305ea2662675c50f0b1933a621e84430dbd107620f841d093d339e1dd83bd0e2d) (ReplayFast.packedGroup 6 0x3a6636087749a170bfc6854e978ec20ac43ae4e9580f62242749c22d110538ce33a8e329d2329d45448a9a9d1f31fc4bd4e498d02304a628c48918a1301e2958c069ba71a3433f8cfc9b5b20541fa46958d2a1a0c67e4d338a6e1d5a45dccd311750e66007839899271cec39b873913a11a9e28e871d0e9222f45dd84750abe230c3f18497118e217c649469f8d3e103435348bb888222ea24ec49d1a6525161d789449b470ebc7244ae988822ba26cec4431b39277621e89dc9b0f11046d64c9d8882327227fc72d09fd2a362208a8c824b003c0924bcf8c5a2f3a6c0c00b1b0134fe3938da287670ecc69f4d1594163452689ca031a252c367138b0c97f718bc6c34bf780222fda533c61917f50e8e1d18a6699b31cb466c48a78616229a14cc6e705312f8e30e8be297cf17045f3480b808a202a179c48905e534be3458dd28d27343c69746898d121a4a67bc68519ed23f62e388fc8f5f25a43d749d1936e27420b4c0e902d1228e21a88a287d701341f54d71941a00346b84e1f8a56387a746c5010b0936ae2da847507ca0f1c3038dab09353a2e1f284750b6a18741e385df10ce21bc5dd8815151613141fc849b0212013c06581529d1309bc15a82529d0f03d4742c22d06393a0e6ee81309d03116c31083f4960319bc5804e7f80fe017c09881549cfb14c429d80169cf70f2c10d85de9ae3283400b801510c135b62158470998718841f28b7f97762a046b684c4826b0cfc09a4423849a35321f4c2e3198507361c383030665071e33582cb0db504d673481330846071c0e48139039a04d449f83e916fe0da44c9866f1a5d2dfe315845b16fe31be44c8947958620ea1f4c8e512fe260c36a8759131e09341aa897d18de263431785c107d239d44a3860e98df1ca4315845b0e3222ac45a8bbb1592205466883fd07f60f0c405855f1a6e130c23d8d9c884718ac472897f130639ec6b8898d0e3239c463783e3084539c6333866b1ce2264a6b8c98f07d219646b843e9849a239c31785c11a9a2e8c46583e917a622026b8c62b11ca25fc4c18c6f07c61c64211c45b116a22cc40a885f105e0fec1fa85910b1e1b6402a84230aba158c6ce4c6f931e0934315845b130a239c472897f130635344c68719116a22cc40a885f105e163c36c85630d521ab435986151ae21c4c0478c6e9cf718ac22d883b0d5e22ac45a88b31592217c41785910b1e2dfc36f84270aba158c73d89930cde14946974e7b91ca25fc4c1835706ce25f44ae8cd1059a197c56b4d4d8c5e3532548c5b30e062a442fa432d8e2a0cb426e4e758fca092416a8e75005a09a273cca3d06d2255273bc36712e52b567138ad49ceb020403087e49ce7310c639808c9ccb39944c94cf199e20cca738c36712b939be1998e6d8e2a13526fec2170cd637f2735c2e300b609ba734c33f1ccf0cf44bd4e6586d224fa731c6210d5e2ad214cc2990c8e1a8a730c0db17b1397e58e8bde9cbb1724123860e97ef004c5fb481f84ee207a72dc3df097539661df85f49caf33ec26e4e558e3a1d7a729c489024e13725aec61d0b6a2d72728c45d0b1d2ff630e85b517f9393e1168101183d393622e83fc9c970c8c3034e4987860f2c5384e4780720f72722c71d0eb938ce1e38e329c871cec1cd876e8f430bd42da823b04ea084430387a110e939062628e3f9062209a71ec6ab0c8b09dc3224e3b88ea14ac06d8c029c1f10347074137826e131a71cc48d0e2d38de418886e8f1f19ac10b878f1bf938d6024804b067138ce3a588c30fc62b943dc4e3192820d944af4e2f842e0c5a57ecafd0d8a0fa4265876c9c5b12147158715063938ae110822d077538a625c84b708620f7a713c04900960cda580c45b0392149458043a184920e841994d4f8dfa1bfc3038d4f09893896134802d04d9388e327871697ef0c145fb481d860a2072710c485017212ea68ecd1d0989387e3918c0290e721cc36d4e1d8cb217c270dc24d066d29a65348c049c3319bc5ca41b7818206da70bc23104dd385632c8b949c27088411688609c230de45e34e0f882e153a706c0db1c1714ac6024df79bee233a534c70714d20c5a704c707062d381e1bc8b8a9c0b12dc25a80ed076d380e226858a9c031c742af8df89b9b0e4c19983ad049237326ffc3950d921dba6fec5b50c3217726fdc50d03861632092c307188604940464df98a4a07245694df795122d0a6fac2f506f20c9a6f9c5b50c321812092c125066937c65448b3c893b0ecc1d7849c836f06dc0964def860a093c19b4cab99560c5a534c7e714d22a2c461863a9bdb0c141dc409f84d2027c1354deb8cde22726f4c0e101b224b26f3c04d07d1375e38e852515a530a638e8c2897a70c1c5e94d878b8208c411183b90c21357e51c8a1b17ba26524e5c94b13952ad61f2855f1abe1bf43818ab49a071ce46814869888e1124225886909b92fa621d8be89a2f005c68b40bb891602ec2854d17802a003420c830d19cd2a6e60787448e3f1c7c3308746950b126c38185da91db144c2ae858c817b116c2c54063950a271405e89bd00c6148c28986290e3222dc4568ab1160a2a6c6c383170e0a17742ef8d1711da26c44da866310360f2c1784d87950a271410b8d1786ce258254dc0bd137a147c4dc85230a26143454289c511da26c44da80cb01a2037418a8a9b1907)) (q (ReplayFast.packedGroup 6 0x3102776c73919113bae12786109dd3389c43589f09dcf238c644405980b2055a567cacf0e8d27e602e824d06720cdc75d8d9b13f2053a772c62f11953b8601b82669dbf1cc43998c889a4f349c6364edb849a0e4c65e87709daf379c30a4ecd8c621b143094ec7819612f275fc6850bed3aee389824d0c2238946774eb98e6e238a759c62f0b822eb46f687169cfb151c6494e738c5618a451a4ded849a33bc6a64dcd849202326a1cc890be9345e244871699df0c1c6f64cb1801a005400b887e992700540068017111d32261ed83d50832005400b83b69887005400b800d10f12ea62e2871697371b240464b6594522f8c5154b5f84722c3e1b98338961b031c2854b078d8a183a54cc5e90ead195632a820a811302245834a95811239f253ec089153129b60448d16824b02240924a0d811239ca504c0891b9928060448ba8801b02240064015811200521ccc0890731276604489d8802f022400b49fd8112310a4fcc089161d21ae044886a873b02241ce49f581122d924f8c08916bd0b4e04482d2939b022458649b781122e6a44fc089113d267e0448a94871302241c448a181122282046c089011926161eb84bc92d32fec5e147098c5e1c224a5c4b5007212da495c4b5096e2d346a147c994f2176a384c5c117f6232c6a846898142029c13644618a121c5a225c58d083e163a224c54b0a6e151c4e5444786060cda044c6890112316a222cb051bf9103e1f28e80880f1ab43e44089881e0224506839312d1022e2308cee8113103c1b988ab15921a2404580890eb2101c4fa89cd130a11144db83a5171628041268a7d02463afa222ca6d081d101e344840f06e622ac5648407141227e4225899f070e26dc5c58a011dc227f42238407141211242228eb3129622b453a833f1ba224ac38489f0972711d4070849893f3103c1b988ab159227e45e389b714db0e1c4b449cd880e0d8c504440f881e25a64cf844b880e282419d844786c62612207c689080e28247668a0d081e2804357861f11562a0422582390c12111c49583631725111e2078a01088e0f944fa4447888e1124091832d0669112e3448ecd141a103c50086af11560ce419981090e2a0bec4c2833f12563224649440f888e112c12683330e261852203ca6d080e22b4544868912d2101c1aa89b6880f22b454489cd13f2103c506894b1856101a4b4c7230e8e19bc1b2896897270cfc4c24b3f8e462eda536cc5b0d1127364e689f114da24ac384c4e50e1129b62078a0d167e0cf44cf49cd881e283420389cd11862b0c3448ed7081e28343448407139a230c5618ee1186227f24e6c723167a252c3a484450892143428e8eb913f123e662a8b3c90d32e4c38c4773951231b2208c2db01c5103e38e8689081e10444c288f910d227f44e689f90e121dcc271850d13ea11d4763486986a226dc1b0894b167a230c56188690e3123e6208898506c223e24e6c71d0cce189475248f9881e24ac2088985091e1c7434484470892252c295833d133e0bec5db8c6d1c1a27f44618475045e2b0c4fa831d0e32394c76d81048823103c20889f500060cfc49587730d4e27e23b9c445089207b42d64411881e0cec19f899f125632c40918c8909c62d8c38a89f9136e0cdc28e89cd0ee5103e4f88edf13ea3b944fe840f130a29b476f89f51dca27f420784810d12322475d892b026a27e2207c4810eb21d0c47c8447081e1044224822f06a21d04773899f1ca60bec38b831d0b8a04041de4ee791f208bc623833d1255311e2708c469dcb1a24771c71d176d3b7e38e86891dbe28047708bb713f93b86223844b0b8218bc3064edf8d121abc30f871d07ca20ec4558a811592330c3048aa7021208e419283730672267a434c689088e112c30b861f10d13b765a788d09db7185c3448d9b049a18845004ed980c2099a76bc83b14013b561068c1e9da70f942604c93998627d2203c411081e101c4e884490896324c1c687769da319bc3a34a7d888e11242258a7c9913111c2248c889d9f157c5c74cb1888e11246584ecd8892112c3ba43cf879e2a32765c50d18d93b2624283ba9d8f0f1c3338497166e1d12762c109098d3b0e08d83369d77111c22484df155d281625d85ed00760f7a344c689140a11142258eb185ca1bda644c12309b931de2708aae967f11242258c768e1307b464446958b6a0f9459f8be28d132814384840f0d121a5416e8659088a112c37c8617176a1c6c38e8eb098ef0e4c3ba4c4781f2352a434cc4714011dce631833b140209344cf470998ee08e44b48659140a111c20884450892101c22582e50ee61be44fe86a50c2e18c450085b506ae26dc1b18985042e0bbc41b886714f22a0430383e506760cfc4fa899f1256048c43484dd141a11cc394870898ef25a45028411080e31dc75d4ec18c6608bc5494ebf867e24aa63bca05081e104463b869c97d7186c5f54c7798ee28042da8659088a112c56f861706c6261410b8ebd9626177275dc6a50ee718cc17287729d73079c2d64eb78c363ad65a788c3172931de3188c769d67079c2a285ac9d63112c224876d14193abe61786da9d5b2644553898e9d5711cc24c4dff8e1e37fa754c3db11613a9e37c842f0de53a9628e8cac9d4715641b98c329d4318a4542c3c715093a7e28e849e9c5f0bbc7174e9d98aa2d0a74dc2750f01) (q (ReplayFast.packedGroup 6 0x2d6638e88c911ae2e545ac875e9f433e843ae435d801e001c442435b85f62f421acc359127e0d744ae435986b60d6449e4b878e52056c2b18b8706913f8638687310e663f82800c30b07713ffe28886658cf219944104ffd8e7a238a7fdc51508ee30127fcc10106393fde10b8c189feb1a342f84ff3820203b44474ff18c723fbe2dd86029fdb02842384045890a38a201fc045007e0fea702c94b1c093fae08080ed0031306633a8c189fd3076c6ef4fe787b603dc25e4fe58d5e18843014fe380760eda7f0cc8909693f7e5648e969c931a447244fdd81ee006202cc0f700b13f6e08080ed11093f6607a823506393ede1168fb69faf011402186069fab19cc2ed4ced944a048c49c49b193621ca46764f87875e0ed44ed86250bbd339e006801719cd1a66317869881af0934385870f178a3b5a014c0d70051355e30e8d569c7b197c71e4f7f9f0e3dfa014c3cb0051115e221845699070ed46414e858e263a124fcc62f13f11a5630e86949c7b1cac71e41d3800e074a0c7c62f031d32960f48ca49e7703c479d4e7d8a7a39f26e9c68b1ba5342e17d8d0a8d33170434c4fd380be099a7e8c049025202327e7c52900d206227e6c0f501ce2232662c62f19893f2e0fb8b889f931a6c34389ec9f8f19242e640fb8e621ccc4e540eb92b203ac07d424183ee09027e2c3af076a176a7e1c8570ad133a63818604959b33545668ce898731be437d86810da500a6033821900a600a461c4e89848a09a26cdcd9b1aa136667448d989f8311d47254fbf8e522b1a7dec45119393eee02f81569e77039479d4fb98e1617247438ce69f6f08844464fb58a520f3424b4fb387620ed43014fb188ea3b4a44fc68b113e2d52563c61f158d36ae30e8daa9b8f2d7c31183e50eb6371c38c4abd8e322af45fe4b31968619d459888369f5f089c110822d10a92df61128b7c81f703ec4ac4035806a0f727d6c68f0df53eae244812709ad2d663548b5881f703ec4464fa9845a088400c4fa78ffa20f21f3c3f707fa188c1f34fa5844208b44424fa3855a18127d0c6a90de93e7e23f8aa297cf29ec5f38d2e82c311dc23c8160830b01940c24f9d8d023bf27cdc7270aba1d827ccc0e701ea21827cbc81507f53e56389831c9aff1abc5408ac91afd392e1f2861d0b6a208c72088751c953e4e4478b4586022d1275fc5c31d7d3e463148b4e9ad3120c6b44f718c5218fa3b9c773119d3b2607c8ec91ee212147974f8f9d923dc2797c31d045e3cba7c6c9ab1cc6268a6a2cd451aed178657287e30bc2125a7c5c62916422f627c4c47309a92fe630d8bf89a4718a438c48279516209a06ac0d51a453e1e22184410ec53e161188f849d2708847494f858446220a7c1c55f0179334e4f3871d19a52b162e483091589115e4ee86b90fae224c22b87aa9f0314dc6444f6f8d5e3dba6c6c80b1b193dfe6ce87250ebd29ce06a8a729efb03d400c4f7b8242136a5dfc71d177d39f629b8e7c8f9320e437e87c89ef30f1c4b84f779c5200ec25c4f759d1628e2764c05d008e03e418e8221045e3b247144be597ca22d27b9c8ad02ae29d40658bda9ee303e40a9831d1d0e01241108e2b076e12e27b7ca811592181437e8cc89edb185c1374b5f8c460f945af4f6b8b1a2fee7a68718969709343178bfb16953da6314898c9d8b188c7624c37986e0f742f84ec587ca157c5afc71911562eec7628b5e939b048c0a98151013a27327b3c44d0b2133ae2ae8cea9ecb1c546778be09ec7185c7b0cc550e913d7e44486ba9ab703846ad4f5d9cc600627adcf5706393d66394875e9eaf0884116888e9eab1df43e7811296bf2b245af4f538c3631527a8c221045a226a7a7c221045a21fa7a6c85f11693d2e614894c9e93188c3148a329e8f03d418e4b5f97762a0426086ff0e061d845af860683a7017407781d29dbb188c76e4ef987ca0fe2452c3bb1149077e02f81df029d38d638c861b1319074e0a781d31df1373671a8dcd0671395e23986ff1cad3aae0658eab09b93d1611a8225111d355e2da83c71aae177a7a1c69113d93a162e48e8507792e4e28f8b929e8318a45904be590be2f9279fc8ab0e313cf65618c309e7703bc4404e51839639425f3c43117cd3ce629b854709423cb438b8419001a005c00a83bc8c7b03cc31e4f378b06137264dc3c7160a29d464d8bd697cf34bc34583dd00762f9a79ace970fae1d723e5c475119e235453a88310f953cce07280ef11193cc607280ef10fd18f607280ef1135068e0d1863c9e5f0c741168e289e5b1cc46b54eeb8b923baa795c0ed0202339a794c3eb0efd3c9e133813f09b13c961fc8b8d00ad3c8e5dc8f159e2a1dc2772c21712dd37b6389824d1dca37b2790c3c718153c7e2a38efc9e3b25dc1b289589e37048c270877f0f4633ba77ec00d002e3bf278cc7370e72005a128cf0904a22c624fcc24d13f235346778336973f0f6c5cf4f17849a29f2645c73719153c562bf808c9e27093453e826c9e2301747144f0f80ba055a786c05f13f93c2e12683389e1307a40ec808c9e0f12e4782c02f1c513c0e0918b6294b718c452d4f018e7215e43b64eff823a054a34cc22b0d313bf600a88849df705440ab812100be023277cc1df0119082610486569def1af400288909deb1b3476b4db98a9636e2779c6f11de3029c3794eef9bce) (ReplayFast.packedGroup 6 0x397e5a18e0b9f22230a6fcc52b1c6534f67198a32970f0d8c51e836112aa349449a835f12e60d444e083d1135230ac463885f117a2b243fa85250daa1c8c17a89ff13be24344858f610c2e2e1451f8379170e2e2461982ab0ebe09dc2ae86b908ae224c2c881cb0f552e1617288a1153e2ee41d6808d03863d9c5c24d2587a20cf44d446e98b5e11ac4fa86e907591c9639289e8998f397c7304b418e661cc46214ad18e461c744e0838d147d2a561208df487e7147c5f943d1952a420c1f988c30fc62b0c38c861715a2348c1e88a2114662db41b080cb12aa2a8450a80ed020203e443c82451aa12b461f988c315861c641178f4887e71c8c1f98227045e25cc5a08a3287e71c8c1f9835f12e61d1c33a866f0cb228cc51d863316f90fce17d907b07e62cf450a874181da0c721f9c2fb20f621e459e8ff914290f46705893507e6285417d89ff13be24344858741063a0d841a8836306be25544e08a3d12e614ac5688373072627f451f808f18da09fc57188bd0e0e1fd4117900514660f444b24ad18e820bec18e9031207a41f23a0c741152b0d444e0474181961d04692831b06c628f439183f3142a14ac31d88cf1ec2185c5688393152a28fa568c2fb1a920cd4818824910f239ac7e84a95921a0dcc4fe8c331cd615641f58e5310f11d0670583f30026002c1b0810487e70d444e090830e82137c515836112aa1494705893503920fac240872318562b4c46488c70ab21e5c42f84dd0b2204247b0862907e628cc09d80cb16d91d06568810101da21e4585812915a20404076887906c2255424082fb06a20d8c18d89c1147a1d046bb8cc714562a542e590670e2d331e391890d2096185c122808904d11d061b18a3d06a22704391835f12e62b4418d810101da21e41b089551c1624d417d83bf0e820f541f58a33155e18a42ac8cc7147e34f46fc8a2a8e832b4408080ed10f2120417d8741147e0e4c83b8d49040e1c5a3a0c36306a22b4418d810101da21e417d83df0eb212042e2871707d62abc284874120cf091432a4cc78cea2d0c45e88c30fea2b942ed8245103a16cc382820b06e6331a568c48105f6243418e84b915a2049c1108fe295a30fac5684e0b85f6382c50a84e101f227323c4c7890e31382e70584e31456419c51f8f031382243417d8bd113fa0dcc091836112aa4204841c3631479420628e83eb185622f44618ac90fc6395c24c80cb1949382e8338a3f1e06270439482fb139a032c078895507d62f8423983631c1628f26d4c6751b5141fe32c83bf0bc541f61168878a0f70d844aa507986fa2e1a7e9c305048a3f4c7744aad86922ab43a350778e721cdc6215075809e0ff27efc71d18da3f7c45e4fff8e923ffc3a350738676263a838c6a71429189e33386270bb536166c285dc880f1ca413b8406a0df0bbc3948aa2a0db08c4735506b8c623aec5f650698912047426c506787260d6a832c5251b4d418e1c98aca9f2b0f6c11a8f950bed259639483491712056c0ae89649bef37dc6425061960a208c73d8fd4a09f38a425c8009209d417e64288cf151230a27eac47d08f60ecc6d18fd495072ff45418836a0bb0c040768f2e9c471cdc711876ea0b707f476b50599cd2415e63f891ea0ab172c326820a8833106400b800d002a0edc1dd84b48cf71ca433d4e438a561d1446380db1516127a264c4c91bcd15863628e42835f15840ad84c7156606ba265c4cb1bcd414e106821715ea09ba828c5c5124d0aee15d874aa09f00bc741463b94ea2a2431d504d8abe131a7f8c7470e92109c7f88404834f0df41a481a70ec13fbe14586de9e3f14dc78f46ab8d563fba737c88506020c725b6c2fb150d2c761b98b6c954f2c4c6fe42ab86f60d1c155875e8ec7102c20b86a48e4b2c745ed43e395022b240fa8d89154e332411c83e306e6156473742a78eba1d8c1538724a09714947b04fad8c663eb2824ccbd0edd2e763188b9ca08f002401881311949327e17d8c9e9b3300bc6cc4bbd8cea2ef2822c4b70e2a3b22741ce8302a53bd6023805d11493bb61258ef49d7312ec75c8eed0e2d30463a4874d0e4630426c9cf610e461c644b089bf115a19d46c95043836204b2820cb2d137d35ae39b8d6aa07f03e42728156933f08bc319826e90d70b9466081ef133e21ac38783a094c7298c41d503d83fa07fc199503b87ca188c303503988a2117c7bf503781b60d844ac4e9588863a5435d50358d1a1bea408c81107f51536343854ca0671c3c3bb5031860e327a7facc891fe93b361268ecca05f088c134502d903a21521d8c3b1075e3a044ef502b96fe219a814c72f14f5409e0ff830ca04b09cc1a350078cea375610b88369a7b137c69e421b8436375224ac51b0a1e12548035023890e15e426b50218a1216125cdc0db15412d1e5158b47131521ae4358b9aa03f0fac26e501d92de28a410b8bdea0370bb41778996a033324c3408a2c99ef33dc34e868114690e6e1cd8332a02f0994054501584de028437c50138b8a33e2329cb4d0d2e2d6a302c61f0c090afe32982bf0d9d339e20c8ce6a023004c10387170a0e123271cc207002638e2807c4770931339e00a8ce6a01b25642a18a2ea01727cc8054b9b8ee21dbc2bb8b9aa017274c47f8ad6a013335438e8a06a00f320c2ef500585ee09d45c45003841a2cb201ac4350069))))) (q (q (q (ReplayFast.packedGroup 6 0x29240b18a33166a28f45b48a210e3222cc41788b510be22ac56489ff13be242c22d833b13520a9c51f872f18ca325459442a788b637947c1855f0a46163c72881c51b3a0a9c36f4c658cd639da59ac1a91476199c49ac52518ad11660d48a3b126a28f459a895518ca2704391845898cb24d451e8b3512aa3194680c35312e5319629281a918c228ea59ac935147a06a451d89ff13be18ac22d8719115a22cc544882f165e0d944b9402787a600940138316965f19bc37086d905962ab65568d9f172a1d3429088471a0124d659a8a15035228ec1e2898f02c6243419f833b126a26a4315845b0e3222d440a8b2f009e017c1fe89fd077e22c44f84b2f921a31940a2814f023e046c0448b2f10f20f6c118803d17623afc25d8c430e222fa2597c223165d051678481451635319648684bd1fce055c64081e9075227c259ac163091e2cd44aa8587078a263c486833f067624d44d481e11576319402e805f09ce27f40a8811b19f3207443c4c65957607846324b35835228ec1e2898f02c6147c070833f067624d44d48abb144237fc5ea4abb921a048c6528b0b16363c24092814f00ba21e20b1c1a9147618ac0b18abb0e3233e450a80cb166a22b267cc3671479303e19d89a8957725cc0b18a15035228ec06583c5131e2aec4e08357147a1474337874d067e0cec461893513521f8c7818bd514412aee0b18a15035228ec1e280cb131e27fc4ef890b05de0cfc19d893513521f8467c8f15147a2d043ab86590d0a0da4621895509de147c7b38719115622dc45688b30fea2b245588a75105e0c5c6078a731726083c10a8a210f02048c58d8c211e6a0aac0d38791059a2aea7b3c1a90c5628ea78ac1a91e2a28ea67cc1a91476058c50a8cf9147a3c5628e87230c563d8267cc1a9147633e46ffc62b16411f861e2898f05de28cc52487e099f30f144c780cb035228ec1778163142a18ac38c88b715620c5c106821714661a5c1b4875712aa1c2c67c8af287333c0c51042bf8e423fea0b1c3c5131e37fc4e082ef035228ec1cc893501e603a407b895510f20cec4d48f29048a0c145108163044632e413882bf0c561c644568f1515123cd46158a3c9e6b28fc53b8b289e2b116c45a885f11561fd4394855f1f062b9c0bc858e82c70f144c780cb147628cc61888b715620c5c106821712e60b6c0b14dff878a263c7fc80f701d221e470b89a9048a0732565c9f51e2906a60d48e17135106a60d489e5926a0e661e2833f131d06a60d48393147e0e1c4e08729078a263c177890d13fa023c1b986d513fe242c1cc86170e3222ac3fa8ac9068e0aac0d389e50ebd0e665658955078a263c0d4838713820bbc48689fd00be0e3c78482e507321b54829826f15b609b4197814f019600dc18b88790fce03a45458bdd142906a6486844b035228fa526c037029d112e1728cc117723c246ff8ee883530e643148acb12aa0c7c1e2898f0daa27fc4ef890b0e3222ac45b88ad116a1fd45dd8ac90fb229d45828a8910be2f7450a8f291442157c7288f67138206a438e8357147906a62af8e5116de34dc74b8383038a06a42c78a4d0896413479a83ed0c7d3d9e1e2898f07321b544ff890b05de30ac3948c99055628f469b87ab00f60d9c44987dd12e61ae416882170c7209dc1474acb85ca07846608a3f07320da41b28a3d1cbe25ca1ccc3c5131e243451982e50c66385c4d48d2507320cfc49a81e11596319e692826f0462319c43c4399946618cc70b89a905ca34946b98a3d078a263c4868f6713820e1c19f89351e062884817826f0fca08c4784887919820e648388a3ea05f0c0c02e805f10f23ba408d8a3f1b9a1a9c0b48a149ff30cfc49a4acb80ba017c43c89fd060e2b2a7b3ca331ae60f142c383431e9318cc17283710d1e32347d6822b08560b9c2374e17878a41ca6b9c3c5131e243419d833f135224d41728633170e349443c8d3d80ba385a692c245205d2e1e172868b0c661bcc08d8b1b1e1233041d686d3106a27f42068ca501d230da5b4c48109c212da573c2ef0699294e23a8a5295b30c045734aad8e4214443a248f38e522b62450c7231da225ca1e2c35f12e60d8c51e83c5147619bc1a889c10f4b1c8c62f87468dd32b0c62d44598c56412a1e8c3790cde1c8c17a8b9516d22ab445e88c9118e056c0ae815f0fea2b243ec856917124014155884f10a2215c13b8787108e1e9c033852d059a11643d2802705290f161a889c106c628f439183d113520bd41af897306c2255448686d51a4a24d45c38a2b03da0f1451084e30dd228fc1bc884b117a2cf43a48a150a1a35ca425c7230fea2b245c481a705560d24619875f04ee057c42546e98ae61ba21e2cb871456349449a835113820d8c51e835f12e60d844aa83c5147e23cc2728a1505ca14ac0f68723075a228430b86331a79228648688a091e724341b0835f1a4a24d45c38a2b03da1ba42bb89b7075a27d423587d511e50f161e889a906a227041b0895506c628f41af8973170e28ac72f8a330c660de469289350e460bd448683c5119e2a243a38b3d0e92196450a850d16fa03e42728e2d1c090f1636a872313fe277c4858c330ebe15942b386a9078a1fd445e87470cb22b821e2c7230ebe2e248028349055609dc0ae87d70d7214b403486791116224c63687810f5623141e284530f51) (ReplayFast.packedGroup 6 0x11c00881f903da40fa003c011000e003c025835106c60d8445689b3122a37c4432404b80961c620d4cf4117b5038e18988c30351012e024833b11ce012c023861704da09ac172822f01c50c4e025804715861c6430b8c5b062609b20d4c011000e003c4478049067606a4473431385ca24420fcc33d06b906a60088007001e0d441b18361136624546158864831b0b9473941638676239a071c9090c4a2442026c52b1ec101260b1804d11d6038c024804b06720cdc38788e7008e0044003833f11b60ea40a78155095e1d5c1b383a704da099c2f5823681c7058c4738011035223ac024804b02c60ce40268369075232ea026c0e3122a058c473831311d6012c02483990e260ce41b9839312322404391804d0096011c00880070092003c5ba83c5029e05540658447120a139444d8475057e3014293818d0e32185c311861112190636177872311e223dc45588b7115a1fd4564906f15622a241a382ab03f2190c5bb874705120632223c011000e003c353905f0c7a21921e2c011000e003c0f681e1111e417c43243999c4e23aa189c9150022003c00383131136038c475804d009601241cc88db066e0ce438a8f6506e60e4c26e84e3123215644478c3316ce11621ccc163067e239a189c16311ce23ac02680110efe06a619f835c82c723ac0038d0b1c4d038e4758085010601f40258049088e30f2053c89f014e058c51580e3062627940f683c5131e243419d89a906d206a404483a7023e242c7f441a9875a27f402f815501720cbc7708106814f058c51580e3062627940f683c5131e243429e85b11552029c19d815713523bd40508398814f032c071836712e60c4c0b18a2b13ca07b429e85b1014e12d438684830eae10bc1ab8c4313821a0434287e0814f058c5158e171352279418980e30a7a2aa407b887903da16c421581a916820f7c53d8471014e34920d4c42b16822a641ef40e3835228ec4f281631456038c1898ba708d60b944ef40e382c628ac0718a150a6206a451d83c5131e0c4c6078163145627940f682e5075a243443583911e5227f42c288168353038c50a8a3d13ca0f144c781a90f6a0cec4d4889f019603a407b887912aa09144f283c5131e24341c389fd1382017c5b8826712e608346f5495593ca038c50a80f701d233e244fc163145627940f683c5131e0cec4d48313121a05440ab811b00be017443c839993fa20720d4c163145627940f6831300fe038c50a890d1c2e26a44fe8fe9023e01740a88a5901d221e2071ca3d113e27044aa8a3b1a02058c51589e503da0c4c1e2898f0006038c3da8399147e19bc0d48b94873315dc2d540e382c628ac4f281ed078a263c48680e312e619bc4ff81a991861f8c0d489e5078a263c070833b15420e644d449ff82c628ac4f281ed0e8e2b441d64955913e27041e2898f00060c4c0b18a2b13ca07b44868ba708d60e2461f489f878a263c001831302c628ac4f2889f12aa2e9c23589df82c628ac4f281ed078a263c48683ad13fa303a4aac9e502c628ac0f683c5131e24340718973147622863918c5f1da1227e1e2898f00060c4c0b18a2b13ca07b444f897305ca28ec450844d0b61242e12d833891430b24391866f0c562ffa44fc3c5131e058c51589e503da243420847b5921a0222189c9e502c628ac2728a1509c628841e2898f113e28f43da890b0e020c4c1778c07035227023dac3c5131e058c51589e509ca285448681ed113e28f42088973067626a418a82171466228451d82e513be1ed2450c163145627942728a15113e28f42718a210c561c644568a7515122a8445089549217242c1e2898f02c628ac4f284e5142a24340f6889f147a10444b9833b13520c5c070895516b222b45828a8913fe2ef451989df114228ea4efc163145627940f6890d05ca18cc4ef49ff82c628ac4f283c5131e0cec4d481ed121a185c315862913fd2d660b18a2b13ca0f144c7833b135207b448687191a46185c31589ff946628ec17289df875a3c34633490b913e28f40b18a2b13ca0f144c7833b135207b44868a5d156222b438c86170c5628ec172886b075a28fc1b989fd08d62d6244fc163145627941e2898f09ca28542718a2106ae2704177836912aa038444f83170fce297454588ad1ba21c64519862b1ae628ea44fc16314560f144c7836712e6083410b8a33113e242c51d86e90ff1242e1e2898f02c628ac4f2833b135224340f6836712e6083c10684e5142a0da44aa80e106ae27042718a2108ea35cc51d862b0e3222ac4568a7515f60efc1e48ebf12160eb40448b79023e3cd419c906f04ba2a42485c3c5131e0bbc4ff89df121a242c1b9839313fa28fc0478964930b03dc4c2481783d6205a450c35506ca22844e04b2f8e463b4255dc2c50da5058e1e2898f1ff20f144c78163181d06a61aa895482c7058c28681a9147627fc4ef8abb147a18ac22d8719115a22cc544882f16762cbc68089c0957706a451d81630a1a116c31583eb0e3222b445a8a7510be162c2ac8c65147e157c510877f02462aec7558a1498cb1cbc1c98770966b12b4259815688b3147459d4163878a263c0d4845914921c644568a89160a058c4aa8a33166a0d944b9821717792cd673c8163835211645248a33078a263c0b18a150e3222b453a8bdc82c70f144c78ff9078a263c0d48a3b08b2)) (q (ReplayFast.packedGroup 6 0x242e66284af000e25cc1d68089023e242c0a74973895e2a9c2a589511cfa240c4eb89f706e60e4c1c389fd146226f40478ca505de046c19589730e2e188c2e5888f003625945a787f892cb40144b24cc5954e39f425c80e901ee223c2e58c3c954f1c5425084a90992055c02f89f193fa27c2264c715174607a41c789f0829732ec26489850676269436a8141090a11b455384bd1b7203dc447814b027a2c2a553c4810daa11b42428715094a001c553836902952a9e3158a1d00ba053c08f80890b02319451887191156311c363824d118200cc1f4414b80e6223c5e789fd1039050625a84bb029603a407b80f3028211b4039888f14b22f3c4fe4985a0321d5a264c96f197610346168cc50e221c542428481154e10244c280f700ba13245918a2d0c562874003814f023e16046328a310e3222ac62386c7049a020436885cc954f28b42068cf91452189419d89a5048a20741c9838f0da22a9c4354d1d848a207453e838f13fa2b6c5d1809901422c9a680cba302a9331618784b509760504074814d01ee102467c8cc516060cec04489a50722296267cc6970446333a662c08512322c8a65dc70d0e6239f464984b50976050407480f708122c2c5914ca386ce28ba64ac6250b6a2c4c2ed4c438b9230f618287168f33020c3bf4143867e050a196c2ef06ae26f20a1ca2f126230f4516814305aa0cec4d2836912221e64518832d10751e663978b290bd628ec7078b4882872c8c1ab89bd05de0da44a88a1101c230f45168143075a0dcc1c98a311f7e310a0a1cba3163609240a1826d04ce185c1068798987b2844172833b134a325461e8bb9153e0eb452d8dcd011a001c0918143049228743f282670c6608347458a28987b0b941b38357137a0bbc1b4895101c20c3c4fe805f00fa325c3198a290b6a0f1c61e4c9785ca27f402f807d04de09b456d832f194a00dc5818afd111d325617286170c46221c645ca5b00be27f2640c9fd0759319e1c9844a989b0cfc498432d91562b241968c4714392a4638288ad14ea22dc5588317041a2a42623ca810d5e187c1f28d91161d0cb67818123137a020c3948b8b19920dcc2ac8bd1065a0ce2621ca11188e2c8c4848305060e0934488888f1ce6017413382290e322c246214c4794220cec4d286c7049a07a402f8337110e048c3068a1d09ce28a47b98d22988728a44b7866b20393106047808c987b0d9c7728b2a95672acc43b8b1106461822222c44510e91afe12786bf187331341994c2181f22da2607c3e5162238dc5f14bff948e2fb61b18a4097cf2eec5408d1c8147028c0464bcf85c62c9a34fc2870d3d05162a3853719e9001e00381449597001c565444b800e112a57ec00715f9158600385609787001c7f14411800e10425d5c0071c0927e600389f8974f001c71648a5800e22924b4c00712d1244600389109747001c7844b9d800e3bea128c00704a12e1e0038f22910f001c4434879800e21e25c2c0071e552de60038c4694fb001c53e4b75800e38aa3f0c0070fc128360038a0c9413001c5044b71800e3202363c0070d8d2d9e0038d4a91bf001c46f48a7800e229a1dbc007076d0ef600383bc8827001c2094415800e10521ddc00707751026003840893fb001c4fe439d800e0e724fac00713e927c600389f085a7001c16949b7800e26da1c4c007071122be00388ae811b001c0464b6586762642044c00701112d6e19e893696b30cec4d54b57867e24da5a5cf6502461e8a2b1c56319ae16325a0cbe10246138c79b4b0f87ca188c3578cc302122c3c6bf4b078c1e09342234abb8d920e543ba45fb8bf62aea57ec5fb170d2bae2fd8b788ac317ec5c240a78ac2029a568cdd9014d2b1677680a69583416c0534a99998a029a52dd06b014d29565ce80a6949335ac0534a3f960e029a51ec5fb1b3128ee2fd8c20946717ec80f43b18bf60ec2515cecd014d194e32980a694432eac0534a158bf630e2500ce5d014d035e06b80a693ff17ec7e349f99f72029a4f2ce1b014d277e5f680a68847108c05346998d32029a4e0cb57014d26a656280a6931f2f9c05349739e72029a4b4ce85014d25565a580a6923337bc05349159e5a029a488cf17014d243656080a6921337b405349058bf62d92480cebb014d23f652d80a691ef3c2c053425184a2029a478cc8b014d23ae76d80a691cf3acc05348db9dde029a0c7c18f014d227e77580a6910f3c4c053487993f2029a435ced7014d20664b480a68e131c2405348178bf63ab2409cd4d014d1f8657e80a68f932f3c05347b596b6029a369cdcf014d1b3e69780a68d9b372405346cb9882029a363ca01014d1b1664b80a68d7f221c053464391fa029a31ac813014d18c65d180a68c5f2f0c053424b8496029a123c247014d093e12780a68c5b1b1c053460b8c16029a30ac6cd014d184e36580a68c231afc05345c98b92029a126c24d014d183e31880a68c1b18bc05345eb8bf61b3a129c5fb04a5173630a80a68b8f184c05345c18c1e029a223c611014d0fae30680a6878b17ec52443998d8a029a1aec5fb10310c4e2fd85cc83f3171c05341638b82029a071c5fb0da502162fd8634810717ec1f5407d94aa029a025c62d014d01263e48496808f2a8c455401185ca328a003c049000e058a007c515201d001e03e80850106001c57580e30092) (ReplayFast.packedGroup 6 0x99c0a48cc10285239e17f82210639223e2698001131608bc319888f0e26239a1adc00113163fcc1ad8a29008224c4000898b067a2db44d2435b8002262c020893106b6230c5728a3d041a212e425831c947b00044c58ba7028228f41df84bb0a1a18a46c24a3d8c52178a517c6fd1d79279630b861f123309344ef809f13f9223e7f9831c90970bec0a144d3945a00044c5862b028225bc3378351137a02c63918bb480830504000898b12de02c407880f912a22844295804109a628b43378a610e99134e000898b016203d4073888f09a628a42e28f4501f218cc49340418002262c05880f501ce223c2698a290082212c5168247147d212e000898b0162050407c8a1101e225442958c6112dd134e0a0896f0cea00044c580b101f2284407889510a56032c1e3849f166e0f42058c96f028202c45148675109502c6000898b008202c44b78141045e0c74389870f05fa0bfc26989bd00ba24642fa826f147a228451686cd136d24660a0872312de18343198a2d14c23b42425ce0b00020d6c4c547a583d23eea2b2c05d152d0f463a6814086b705041ad8746808300044c58a2f0002262c05889a5028228c438e896f07a2010472f8a29045e0d445a2831d137a1c4c269837900ba3a0c2738bad0c1a18cc5638a2c808328740a0871d00810f460a08001131628c438e80b1134a12fc2b28749117a230c56187a512320f44743884b0e3218a4514822f02c6249a425c4e11d910f464b781410002262c4fb89d712060bac17e89bd06f20f444254919828200044c58a310e3a15947b147a5828200044c58a310e3a15943cfc7490acf230c5618c628acb0504286852b184228421cdc435045e3e4a058c00113160504058835b8e460d444de40b18002262c058811b05f63d6c0a0835b12a202c40918a1d000201044c5435b80020d844c540b18002262c17d8cff146202c41b0843512a20d6c1b9838713fa26f40478515028200044c5871d026625bc4fb89d71206032c07380f9111e28440f989190a562cf445e88c915921ef43af86b7030e335c64781d086b700044c5814105f633fc518836112a21c741ad8a1d0736010606580f900810e6e0008515131502c65148001131602c41cd851585f62c6c6528ba313fa308c0a7439b8002262c30d814112de19d407880f912a22844059c52b18ad02c60008b46815b0bec4f2400192de050419d89a5189a0e6c51887a5000228a45a18ca3119223dc5588b6313fa26f465280cb1c5d00064b7833b189a0e6c0004041980e2842000c5cf134a28c43d280ad0002010443c4001934a0c1c3d281410e3a04cc4fb89d7120601fc0ec839118e61b1c50e862316be3d842ac8001038214ac0b28950815b173c4d28a310f4a21e402083910f4a21e431181410e3222b45448b950cde28b452c863305ca34f44474041934a28c43d281410e3a020c31180411e061dfc4de8a110e323d8417785270a2a22ac45687f515922a240d382ab1b86344458d8c408083188c4d281410e3a04cc4fb89d7120628741f287191ec22d7c45588b7115a15942b387f517762ac45448b950cca1ec40008b110a5602b40208951016602c41aa8317137a0a241a640018aca188c38c88ad1512370c5ca86791036201c33287b10f3e22d440a88b71562159c45583e51a06010400083d31e49340e5dd83e516fe131435b87071a0632723d2c14113ee275c4818109024628743d28ca30c460f945af87190aca22ac45b88ad116a2eec5bf8ab1151220542628b110d6a1adc5ca87070cf2206c64e88071a07009c5c64ca38c3616d47fb47a5824605046f38e5f084628a21cdcc4d067626941cd87a51a06328c5144d0382821e946628a2d049a073459f89bc998b379c51547a582460e4c47b439b989a0cec4d2814112de188c6338a2d0cde1e9450e8719115622b45408a890e8e299437e89bd073640ea3d2c1411e061e944de439b84720c0c1cd4ca39bce108a64bc1e1075932566818c8898d317141de4a3f8096058c51f4c3d87321dba591c1630e2d2c561e38a8e945f0d844a849858eea1cdc57548e7975a134a258c4b10639134e17f8301111d0506517814106c6262a21ac2fb1fb10cb61cc876c8297183c2e34143867a26920a0ca2f0286328c4b7814b08161ccc29b848306760cfc4d28931086a28a410b832d0daa18943358141077e128e58985e2865b25bc10b85370e660c3c48189d713ee28b41728c670eae0da41968357146219644a889bd094620dc43388710fea2ac418b80cb01ba35a400383ad06e627f4047896489470b943078c9714b510d621a8a7b145910d647387990c461b540a083db16e232ec5188b29074228ec3ab414b989a328c517814b02850f5e2698154829725bc0a584a3192632241eb8435085628a410b8b230c520efc5b88b1512221b1c0f48b268947052c1df896f0e6226140fc8973145a0cec4d28911049a07344de82ef192a28a473982170cd6178c4388ab1062e032c2518c3d122a0c1c5b88bc318d1128e38a84a309923eec3634c95849a239c2428818930b052c4b78b23077e32544c24cbb9216287264ac6230e62325425384ad0b862e7c5b88716992b0efc514821716292616398840d130a32ec32c8685192a28a265dc7310ead242e38c8c471155052e0a5896f1976242c59149738c1e0b9434086110de5))) (q (q (ReplayFast.packedGroup 6 0x153e2c3854e89d7161c275446f8b0e11ba236c58708d9160e2c385828b03161c2c045518b0e1542000c5af000116a62d480008b5716b400045a78b5600022d2c5a70001168e2d8800083d707ac00041ef83de00020ebc1d70001076e0ed800083bb0774000456d8ada000229ac535000114ce29980008a6314c400045a18b4200020f6c1ed0001166e2cd800089bf137c00044e389c600022ccc5990001167e2d180008b3b167c00045978b4a0002233c467000111ae23580008b2b167400045938b2e00022bbc595000115d62ba80008ae715dc00045718ae200022b7c56f000115162b9800088cb1194000453b8a7600022a1c543000115062a080008a7f14fc00041e583ca000229ec545000113962c9800089a7139400043d18a7a00020f3c1e700010b7600b8015001a200a109c213140e0d9c4b382dd0c56050c21f843d09a61c6432c866b116a27ec40a860d07ea0efc3da42138426000419f892903da0f444f782dd09a61044337896687a30f4432c84d389a60b721e8c2dd0c56084c000814307a217644fd860d05e21ed44b3866f140e3b7c53745d98cd6199c4b38367140d0bc61158a9885bb280c0a182f08427050c16e821314060bc6172833f12520cec188899c842718ac38c88ab159240241098cd485bb10fc21e82dd077e0bc4501862b06310bc650581430bb218a417889fa8bb30b741df843f087a0c62178c16314aa0cec4ce42dd9416050c16e89ef05e227ec3068163175a17d43da82230cb2200c2698a030d960e645d0868d1bce3c0400a44d38c560f465a88d0685e3282c2208443087a18a41788a030e3222d4459885f105e162c36c850d0cb2199c5a48a0685e3282c19f833b05e2267216ec43f087a0b744fd839b8c520f1c18cc3f5102a22d438c42f198ce24a216ec1430c1a058c16e8a070d9e0bc450186e911310b760a182dd10ba2b0c62d833b140629544ce42f182c6110c21e86cf0be2280c32c862b0db10b7628e8d0c859f110c21f843d0b6a18741e38d78851716d430e817c83bf2eec54084c10e0605f20a1c1431416077c381833f067624a44ce8c670726280c30f8441088610fc41d88ab17762a04769860913e608e409183388287077c2da89fb0b7a1bf4187833f067624a44ce828b140e402446788d3151220b41678a030c660b9469e8d251006046c3a38b1b0cb22e8c37d83ad070e0e444fe846b02863d22167c07900ea1104221843f087a187c69c8acd0c1219bc08982cf0f9a1f6a145c33b133a0cfc49481df0b6a27ec2de86fd0e0a16cc4e4840307fe01e447a8441088610fc21e874306d2252416e8a030c3e34e466a8acd11ae234c558882d0c12044c3e788050cfa0a2c18b80dd01a23d5216ecb550c662bf43458223178617c20efc4410886077c4fd861b02fa21dc46882dd14060cfc19d8929133a319c50590090eba084e1ab821283bf077c50182dd8c3e05f45408285915620ea109c7291369077e319833f067624a44ce82e518ce34945058d3d10062bf480488d3105a188c0bec43f0886180a013c44f0a421642000c0271a6200020a1c11b01ca077c046838f1b99009e16e831900020b6c0be8a29045607dc01382670283017c64040278282009c51882dd0632000416d817d145208ac0fb835302ee0914126839b1316104450887990c4632ec516868f0285009e18c82dd00020b6c0be8a29045607dc0a089f713ae319c7e98a2d0736262c1a989bd0e460bbc2088a110c561c647b088ab116e22b445a852d0a322a045588a89102a1d1c6cf865910362a644038799004e287414283e5009e0fd413386d71b2107de5d1824917962c6a0bec141000218a40be8a2d0e3222b454487b30e46134a0bec2dd063218a400082db028227dc4eb890318ce28c438e8719115622dc45687f515022ac45828a8907a228441af898b0e922e546d9871f0a5a206c18885b50f32084c73d8a1d0bb20bc481d831720c205f40fb8ae709a70d4c4de4311991601f2109c31905ba18a40a08719115a2a2400089f707a228441af898b0e3e2c1438e89030b6a2cb43cc83110426418450e43d18e3a013216ec001134a0cec16e435b9642127a18cc93100020cfc16ec35f13150a163118ef91439050e16e823f0c66155c02f8ca904d2228c14282a080830c1c76140018bc20d6c02083190002262c17d83370172134c3078f5715250106020814312610d6e18c8041126209340a143198002262c1ad8a11111e0f444618ae5120a05041ad8a110002262c1b089510a56010449885e10196223c1e888c30fc6127c1df8351137a1c8c71d8a1d1096233c3a1855106320c6c26982e50c66267c2fa85570bf200ac385868d020a324c05c80bb0ab215e4518876111e60dcc19a89a4911f00044c5836112a20d444de85e10636134c020893106b628444b781410cb219d451486330bf20efc571484b951229d42958a9a87a305041b089510a560f422f0c041126200044c5836112a2212c0a0800113160d6c508852b12de08341178a290cea0f4446183c70bc10d6e1ad814112de19d4514865909a600044c5863316fa223a1adc4d3008224c41ad8a3d05ca18cc6928142947b0d6c2698001131628a451e8a3114c22cde11082470c1e2a4a530ceb7028128f61ad800113160104498822111ce28f41228142947b134c17280411262) (ReplayFast.packedGroup 6 0x1c3438784bb07fe2204201891e87ff185c19f83fe880702e419b8e6887ff1834398873319121c2c1ff85f70462088c12c80fb8c66183407d81770e621ccc644870d0e1e0c3c3a984bb0802040c05c833b066e2482200c7310e66322453b870d1fc212ec26984e101d23d7443f43ff94ee1ccc39885cf0d2e1a743a789d50d5e3f8426984e1156a32c207dc7310e663224386844909761c2c1b480fb0d2e33e42fb803710ca03a41fbc33f12350c66283846084ff032c00585c5045e123c493860d107622b4544830f0c7614ac3498b2f06a2250a092c52b14ea212c24f8659202503fe11789f5072a0e4c836809f04a60bfc47385c516fa17d4493843309563c6438b40eb8e46412a03cc51d0e8601e41c9838d18021e7a03cc0eb08ea14741af836106a203fc03c883b14c622b4391831912c101e64d5895713860bec6a4824504fe1c8c49b8f611dd2418c30b861b00f103fe1a8836106be03ac23a84bf05ca03fc1d6899f038602741fb82fb19fe0e84225812520850fde1a8874318020fda07fc51d182203fc46188c70c2e186c3f1885f12a62f242b0893287ef3b0428e8c0515a6032c2ac88e71576094a1cdc22f15d90c66544851d1b4d0b7603a81cb038a162416787ab0f22215c2b584f9196a13ec1a680df01a63a6a167c6b105961b7a09cc2e301120b542bf8985159503ae075813902870d8c4d641398c460d844a08719115a2a2459e8351132d03ae17d8cff027203ac04481bd197d03ae09c86231a92091417d8cff02860d8c5b680cb042633b452080eb0392147c5f28718842714744008718828704e431182fb07420d7c62283ad141215640e1836306a203fc4ac851f1ed504e631182fb074233fc1728cc106be28241b1835103860e8c046809d133e03fc6768a3712ee256481b851f1cc220f441c87bd14f2062c5f1828d16b903fe28e8d9280f328d4836801880ef07740464075880601d403c83ff080201dc07f89ef04260b3c68286230286260c221843f087a08bc09c8a031d820b9411c899f0c12013c145cf9710f5084e10989fb01fe0e6c4f742338ae61dd2109c213130603fc0b18233133a0cf4494860d045e249c09c8d3d05ca280a119c2131306077e17d860d045e24620bec22f168904e631582dc81ff10fc21e813913f6084c31489830e3203fc45a83bf1b5904e60be813901fe185c311813782c6303207fc5d9140e04dc220843f087a1c6445588b51776217c2c5850d0a4a252407f84bb08e6120426089f2827310fc21e83bf07b604e45058233063218ac3118a0303be236a119c301046504e609b83db077e17645038441088610fc21e871d1c8a2b7446a8525102a217c4a483f719ca03fc09c8929045e2d1418e823385fe200a0efc4811492058c64a4137826e05f61098982826f08cc4fd862903be08cc4fd85d9140e04dc2a28a0b2012233c544835f1686259a09bc5a51406077c11989fb0bb2110421f89f302fa134c2658137125105f64f9823313f605f4145461d83da05422d2c5d9140e08cc4fd8443087a199c1cecb510db108ce1198a030c56084c4c1822f05bb110c21f843d0e3222ac45a88b3150220544178d1907ea302436c42b78a02141c25a423383be0adc3198232856f137c26984cb13e619f449442338426260c1178443087e10f45b3810101f203b46cd88030472081c12385f50c4618241df8ccd07e9077e30e81df0f9a1ed4109898304660b7424185310b4e16945d584b7029218cc4cf86ef16f908ce3da861d0426260c2ec8233141640244688ac30e32185c13ec22f0aad08ce2e1867f0426260c36087370eea195c31986f316fa3bcc11982b7073a09f23dac9fb0f6a05f630d85b502fa201654088ab1a451ed64fd81df0c3a1f34201840107fe01e403b80750f6a402c402888f89023512402c61d03be1f342ec8a070a1a14c416e8d1b14161dcc80447cd88ca14ec2d247b583be18a4145c28b1a451ba623589f48517084c4c185d9088210fc21e88ab116a2eec5648815098240241fa84730f6a282a0efc61d0bb2110421f84df09a627cc4948de70cfa27ec09bc1371a4622ac5dd8ac9098e40240868a0b1456267209bc629088210fc21e81df0516203443d83fb106204da33ec213130610fc21e867d0c46077c40683fb0c6608bc0278b828cfb1764220843f02c61b2c505900911aa20c4263810d160e267230ec441087e280c37489f30c561f3430e84d30e3224a46f388ab1776077c263810d0846267230eca030c56084c4c1861d0cfa282a30eca030dd227cc31582131306110421f843d0c3a1c6445588b51776205426083f508e61ed61df87b48c3b280c37489f30c56084c4c1861d03be225230eca030bb2281c221843d0c3a1b623e6c9fb0bb2281c50186670c56110c21e86d91e7a2262374c4df155e020c501862b0426260c33e86e914151ed625c84b5020203b429d853110060b7417f8a488dd3084c4c184df0dd224a419e88eb13391ba60f680f90b4e00040ab853b1fd919f62ec8a070882110c21e871d1a721876337835f12cd17862d380a50b49077e220843f03bd1766109836313050e6e21f843d073516c630c8b12835f07140d742ab8e520aaa0d3c729034d010e0218f548b5f102c7fa45ad83d22f3a2c3c6331919139e2c384e689db161c27641f18b0e07c22a9c5870aa5)) (q (ReplayFast.packedGroup 6 0x3d841b5852b12b503c63198a43045e0bfc18e80f104fe27261b18a44931705f411780f9063a1c4c17f8bad10c11456073811b0a2921ee43d89f092ab03bc072886092630f443ab487b860a0c1c43043d790f2046c4aa42b5936e1bda119caeb0466022204ec09d142e18ac1af896b06c6286438c88ad15122cbc4c240a382c6183411785f5005e00e469e88cb02ae377415a80a2813b0f5c43d898b143602741d1c63305ca03fc1d6409d87ae02744d086331d820b94498822f1a7a2e8c5a28243113502761eb898b14360e4c17283ad074602744cf43a39316286c1728393075a0e8c17d83a1011926f638e87191ec2412c455850d08d62b2467d85aa936b14342d5498b87ae0d8c50c887b0eb208bc3198ec105ca20d432c896e906b17cc37982c3106925be2b38b94865b15bc196487b90f624b41eb804b045e232c5a2824711360b9469e487b87ae0cf40ef89a08c8b0cb4366858087af0d7c4b58a1312de191448c887b125a1d0c30782e51cbe286c1cc86c51d4e1a94324864b1a36190c47889f50752017c3f083d71bcd21ee19e89a105f6277c1c98e5f14351e260ee8575000119164b7835f0c8a283c172887b12320d444c584e303da0eb41b98a130c361e242d3850d1b251e262ac85450f12286a4c5c91906a226e43918a130c36412c4c5487b90f6263e49889a0928b169c216800089db14cc28084871892137409184ec90f719145078a130c3625bc43d8a1b1232284c30d835f1d3a25aa43dc2fb19fe04a44db8cc106a20d8c1b089b914322534391904b0a8a07bc55d8a0c8c8b284c30d85b506be25ac47d83e5128a0bec4c78a1b19fe0e4c0848d49047240ec6a7887510f621dc58288311b7a13142ac847b08fa31943b8877514321cec354867513722a0c2ed82110c8a1e524d2c5410ead263e509835f131e25aa4a2ca1306be25ac4a28a1b131f397c48c494587ca25144c7499d84320f2c2ef49458472268425f8a130c3625bc1af896b067a0c8c49682e512320d4433a836113722534391904b03da0eb44fa839708d6017c2d68267208e083403988370876219c4a286f6931f284c30d8abc93170d844a648018b6a20046c38ed292df25bc4c2c3511371260e1b983a9074e05540ab810906362a5c1934187863a032c0c3496f942e284c1b18b3f1431259e18d826e92cb07440c3495182ba057c3da49499bce0faa120c7d1048125163548b7e914717742d988a292630cf449642d385a61bda494c1dd03de0232426c5550eb91dee07d8a7a8a5f14bc3bd884c92330d8c50c48cb82c608bc30688cb124d241619f8986920711ac00048f588d6165c64048eb81f6263a46dc0f902a11b0e04686c30de5234e07c8f7702ae3c1460d45578aae350a45fc723138d228e17d87169097201c27d48478a7614c4609482196d22aa4741481b8d520faa03ac07512c9205e03a8ffe854f01d4153480380ea2ab2400c0751fa9196e03a865a8f9b01d47f8449580ea1252332c0750cc91ed603a8a708f5701d4641438380ea0e0a3d3c07519211e5603a8da28f2301d46ba41a380ea068a1d9c0750765127603a849c86ff01d41bf478380ea2b5a202c075080919a603a86688ef701d43bd474f80ea1e0a39ac075108d1a7603a88208cfb01d43d545d980ea1e9a2d2c07517e101ee03a807a8ac301d43ca44fb80ea206a225c0750f21112603a88be888701d44a2418780ea061a0a2c4650b4503ee221844914ee112c0a28231044610241b3841b0e6a1c6c07d897d12ba26443158719115622cc3fa8ac90ac225ec1bc84fb102e18322b0cac91322126c40b8c4706e640c44c444fb93223344472897f05ea0de4479867b034e205c1a484fb1b3a40e4166863488971d44385863305ca2dac2f840fb86d2051410680fb0e6a112c2b0862b16b1158680d8719067622dc2018b7288970514118822308120da410680fb0e6a112c50b89c312ae0bbc070831714ba22b4631849b884609345e98de6889729dc39787310e361c3c2258373071e1b445638461849a2432225c9df20620cd430f86af0212046c38c833f1156330c49744498ea2051453b87330e621c6c387870b002a005c4f68bc30be21834319825919ea2b1c19d837306663e12221c22f028910fe7578718828b0d8c0a287330e16309c2f9860d06c60514399873113da1c2c61385f714ee17cc30b871911560f6439a897d0e361c3c3198ac91322205c1b9837912f6207419a8c470812049c4c441458e661cc4385843f002a005c00683b70289110619d8c12887f03ec385869717d217dc215833f0882110c21f8de906d2246a221c33b06d2100a220c7350886406c22044438e162fa434b85f708560cfc1ec8a770e361c3c21f8b55153224dc41d8ac711560dcc623881d066a24bc093840888831c2c34b85f706760d9c2f98617077e03ec53b87350e36265c4cc89a112be2d5454c89ab10762b1c35788ab116e22b41bd8a81156229d418b80d509360854107804319d110fe2d6843d8e1e27c2201c94101c22682200cb25130d0ffe1bc8ac687031ccc398870d006e00342a384ba81f71cc43998c890e1603ec3a885f0820705dc08140fb8e621ccc644870b01f605163a885f681f718cc3068231044609641178145026610042a380fb0701051653b873107fe0f440a281351e3d0ffe39887331912) (q (ReplayFast.packedGroup 6 0x118443c890913be379c02f82c51fa11086212842107e9076e0f581db01190eee24283ba953b14342d44a9b8a8214cc67a4a97a0fe1d5a4eac4710b55180611c86170d5218044ea4a9581d23f72538c4e90b4d29be23583889453102c23285ab037e16120d4c1a904ff0cf448d41a9867624fc1b1833b127e0c844ac8a2914de03d407388650196253413f81a912a509fe110894d04fe1714650892694df0d7c49e8a6f00ba292472f88a112a6255c172899e94df0d7c49e88e710ca05f472f8952945307b426980f9174e055c473905d00ba21924c2c47d021e130a3e5c2d90c1e092c134458d812a1e9c2c6432186760636190818d0d4e26120c6c7cb031a0de4514498594de1f2c0c68379130a0d444e2871d0a4a272482587ef0dae185c4e1833d137e2cdc491816302fa2eb44d94a6f831a0de45244a61867a24e2524c3511a750c863e58993031a0de44be83210e3a157c1aa893f0a4a30a482588bd118e2eec42f84c707de162a51ec2d5174528c619e891e9457091c2094095812a163250ec1630be51f2e19d818d06f20d5c6ae418d831a0cec50e871d0c461c644558ac914561f2c4c94a1d831a3b745b747cb831a0cec6318a1d1155063619d818d091e1f2c5e08993146222ac38c8d230c562634475899094630cec3e5818d1782264c50ecac91c220d5c4be47cb8f960d8c0d147cb831a0cec2af8b6f0f960d8c28e851f143a25620d1c71d0e5228a20c6c33b031a261c0d18a310e32348c30b862b131a26440b18bad05ca220412382230c5d28c619d88ab1592384464288a592fa0d5c4c941a38676068c4c9835712fa38444688ac30e322294691862b12d326343bd8990914b14342a385370fde00544b989908fdf18ac5fd8f8283470cec2af8c3311ae233c3f787fd15121c744bf8c29172a31b4349893f084e144440b83550fa625f417a8b89034609cc54a418d831a0cf4452830101da0c74117833b0abe0d841a8836312d228dc4e28e11145b3e4446849699866233c5448c29172a1a4c33a8952914b24b41af891902fa25ac6fb8a12831b0cf451588cf11a22a24561871906c6063450c83611e9506360c6893906a2248c61583611235063630b80f912d22294116805d175a063413748a5945a0c7417f888d1d962292516c22f1f5e3edc11088630e3a229433a8a9c94573844642836314530d444e24a1d86c2264a508c27704e61e0a04ac0950b1528360f683ac941703b4080840893031d3c4c048518e9e2142504c97b06c22502503c6eb0ead280e73d805693f709340e649f788ca0f724f9c1ef03ba02344f8c62d049624324f7c3011a2d27560b185c090db170c3dcc633186d1b5e3148f608c9f0cec01e89948ba700240768e5a807b0d841b18a4506a2256c4e387b90e46174c17d89d514860b941af89790dae289c01e883503de29fc23583ad14721bec37b86290c1e17ec6fc864f0ca2354c50d483593fa3094506403d8ba60bec01e883508d61bac73a8a0c906b0b942e9803d106a18cc13e81df1cea038c37c48358ba625e43a182fb147218a46fc8a1b0902137c82e8f2f1c260404430881d048a0ea42d1853b20aa1a9236bc9c713aa290c3dc89790dae1c8c17287430ba600f449d84bf1c76286c41a820d045e08b4709831b14721214714862911ea27bc3b188cd1ae20f7c32584bb10da228a4f7c6fb0dee183c35483e51aca20da41ac5d3007a307c08080ed17ee218236bc2e50dad1ee641a87b906be25e241aca430e46174c61588c3158620d451389c9049a183c5e98e1315252726311904a906b12fc38c8d231bce188c2118a388f7300f4580893a8daf196433a8a39045e18fe76086331069174e4d7803d067a24ea1b6c3e50b6a0f1c45588ad116a2eec5408b05102a3ec45888bfd0c062f8c5c683f503560abc31f86d71d290dae23c87b481e319dc33187b8807b00f450d80f1147227ac48b83c70c5227244568a75160a0dac52285d306da0dbc4bc895b0046196433b866316a6124a011c629078e176c54285e31a3e1c0c2dc802301a6125c3c385170a521a721b5c8ad15122c1401e8a1b01e228e431483c718b214ac4ad836b1b5225e24ebc52b093d27260788d231471262e307824d0da5124e53a8b05092e127c23b847901be124c3dcc2110f691eae53a8b050f7110d62ed80df01a61eaa01ec03d01f22e9c0788a3906c60d441b08a45138e256c39182d78c523ddc82584d2807b03e40788a39168a0c7417e82ff138e218402e803d04de0b241b1808905ca29146ee8a430e46363c22d84d2807b272407c831d05fa271c0788a390e4600f43078bb7148500f60788a3901f20c7417e89c70e46185c5d38b4505fe218402e8c1f0b6a020c01e83bf05ae412c38c895b115a0dac58289790cea176a16bc4d3096e413c0ab85931cd900f607c831d05fa271c3918b4505fe21844588c1b007a134c0cb904b12b503c6117817d01e2286c07c8b6713160c74269861705fa0bfc4e388611f2a0f6c02e88b1007a1d540cb8a4501d6256a078c363148a03c44eb8a4281e303c424789ef02fa08bc135905110c109ae117800b00ba34f421a826b05ae094a4f7c9c9045e18344c58163124e34f44eb82e51485275e4ea8351138d27561af88a112f103c60be822f0c2e18cc52180f110c23d1c17e89c706c62914450872312f2) (ReplayFast.packedGroup 6 0x19440778335074e09bc13c8ca112a509e63948047084a08e421f81f701ae03bc0a781f5066a0e9c13786170c7a2d3c46887bb0ff2032c6d5865113fa023c1b981330cb61c141da85bd0b7621cc5c4834902be056c155890f0b4a15846898af10f8214a44b2827890e7035c0fb80ef065610fc0a7815503ea0cd41d3826f0c2e27f41b984bf11ea18cc4de8b27146e00c41b386c780e61ac621c8a288cb736ac23a903b10ea29d44118bd515420bbc2868969132518f632880d703ee011c077832b084a10fc0a7815503ea134c19a83a704de185c4fe808f070e0dcc12282391436285c04e89cf11f618f44dc8633130e253450982ef137a16d45fe8a1910fa21d41b387fd160a25ac73d80748ca3035c0fb804701de0cac212843f02aa07d42698335074e09bc30b83730472194431d8a1a8ca307dc21f80d7008e03bc1958425029e0cd41d3826f0c2e27f4047838706e6032c12282390c7625544e3895b07ca11d438c8311115622b45dd8a8114ea3b4c355860909fe33840d586b11a2918ee3578ac70e321bf455f46198c3e242a2aac7190aaa2f1a21fc425049210fa212ca7d084910fe08f832f177202320fac4bf03ea10fc222cec5008d10fe0fb832b008e290c1728425075a09144fe832f00be32940aa821b09cd0f5e1b48f3284b7398c43041f583ee0cac023825b084a0eb411c824513fa0cbc0fa8ca484b707dc195804701120e9c08f8a59067208e412d814f03eb086c30f8719115622b453a83d71f32255450d81f513290f5e2af8f6e83ef28f40fb432b81de3ba41c98bb886230f943118be71e7d09464aa80e50e3a2b1c00c421b81ee051e041877f028d07d65c9895a828f03a40a0c87f1d8a2182077c0d701de099c0fb8329075904f6295863a81df035c182830705f61c3c1758713008e022453e81d90722047c12e8ddf029e03bc09f85f5027904fe01c8b70827b032c16d82e5027a03dc54a888110aa1e3c431413d85aa02245c3877109ce15ca077c08903b2035c08f814f0196377c53e825d05b60b9417d82eb0e26011c09e801b01ee03bc01c85f5027e290c4ca8a390f1e25e209fc2fb14fa08e416d82e50592011c09f8991131a2574357861903ea19ac439413f94fa08e416d82e505920c0c1758047027e270c57a8a1712ae28d439482170b6a0c5c3ef87e715462a2c23a8a2317b2138a09fc047027e254c0a088ad1075050618189bf12e21ca448389db008e1abc1758a5d0fee0c5c1078621087e19c432f828912a22b9a09fc0470d5e0c0c1758df30b6a21f443a8ab1160a37f4470896312c225ac3948d2110460c5c23b821b0cb62f8a09eca7d04ba08e417182db05ca0c1418382fb0e26011c5b888810032215443d85f50d5e218c2228df281af050412d8a7c808f09344888311008e099c31781f700ba017c36389fd0e261c54183830511ee218c20a84130812042408f8123027e051c6588471011a3c446918ac5113622ac456887b0b0a0f1c23a8bbb14ea125c7678a9c808f2444023805f04ca2404363404792220c44126813d0102011c17d89df0a2a08841168bc507262ad2023c13d010208344888311049a0cac4ef8bc5066e0dcc1c9811b008e087c2e48ac10d521b4420b86470ca227a448a88870c2e0f5c488831113f6094406b8c551559035e62a80d71b7e22fc3d940d781ae291248ac915154e1d5a4f4c48d188505d638c8b0913d1035e38c88ab15921d7c51787291bc1011e126832b178a277c1c9833702360dcc09e81e90102023c443861707ae0834488831113f62f0c55a801b006e00cc11488c102ae113402386a90da2103420b846d02ea134c2ce819901ae1c6445588b3159220bc36c8acd14723d644df4acd959a19ac3af872912c12b364ad8995144e286c4bc8abd81c21c9206bc90f13c6270c51a89911446290c50b897512ae0bbc6e88fa700e9011e0f4815707ae2444188824d01ae21ac2d981f9157a1a8423684d30b3a1d5c443861707ae27ec0998251008e28dc4df88a112e1011e02386671d79011e5228ced1432264c4e28c310e5211d41778046957b1c4421684670976139a55ac415077a1b44435432b827a07a403f8715060e0c14195812311ee053c1c9803719de104c5a0432b860a0c1c389813d03d202044888311049a21ac55a839306561b440a7803708292ad65dc813d841a1b1c4fe87130e2a0bec183830511ee2f0c08f8123011a2b1409e4aad946e26fc4b88a4714c921e610680cb006e0c5c440425192220c44128413d91ee048c08488870c2e0f5c4888311075a325c0f6813d000e12e41288719115622b445a88b317762b2453a8b0510be20bc7c388791abe256a43cc87911f625341538a0e90f33b3c4c4894f17ba287a212c267028307dc0a04251884a1c644568a7511562b2412689fb1222270c1288a2310f2277c363833706e60e4c02f811b1486099c3948bc71f521d7c4c886a905de21ac2d9820115460ef423a8037142e134c3d24879884a1c644568a7504a2379c2118a35144624441268a89160a1c5417d8307060a264400c805d04ce083401b822912ea2ef45208879142e3ddc00383ad0656053a43cca751ba20da44ab4251849a2f140918bd310f20bec18289091636094450b8991003228d45a581d309c62f744ab4879978a048c1288f1a884b39cc311842307ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20ea10dc21b01de270a10dc2ef0e520c5c56387df0fce243c4f1895712ea1fd45648a8b00ea2e24155876115e609dc1e741fd81ae0c6c1c3839306e600dc06582491746091410680470e8610441b8895504a2051c28e8310827f0b7419a80d704aa0c6c01b80cb04b2091408f848f041a1c4c1838303027e314c44089b306ca0f5c44e8e1d1605069628f8147144a157c5c98d5b106620f453a8ac9156222b418b87190e0217fc69b41478e3a29a208fc1a50fca2e8c0fe8147023e226c0558515060e046c4c382dd02aa33fc06580e5129a109410d8338884b286c47d804701ae08341b989fd070e023c4dc82ef16ee1ca43ef8a5d158e1fd456488ad142e0d240af815b06222f1c3af82ab0e3217f47cf844a8623138c0fb421b8436035a08fc1a50fca047c06b414783fa1f9406b8147023f00dc16e811f01120234136832f177107f606b81fd14fa2b6a12dc39111dd051e26484d3084a011c3cc841510fe051c17282e315d6006421e8b2904b5051e02384250c46132426987e501ae08341368239062201fc08f82dd0636032c44081470e323ba445b82eb16e50c4621280470f3221fc20984150b020c4408482dd028e319c1c98cff0bd640ca264c425008e1e643f28ba30656377c084808915b609b443f82390621111652f8b76850b0bbc3c74263916e22b45588b05165a41045bb898c845316c46fe41a581ae09641318047034a08a41428231006e00cc04282dd18ce048c50d8a0f1d8a07b4506815713fa23d4593428581ae3d444c3825904c6011c44d81ff043e088c5e2896b142602145078c6714363b1465181ed141a28644fe836908d61b1c2d64229808e0c1c08d8bd316360ce467f8a0f17460dcc1c38a1b02aa26e4762872903ee2b1c50b41a5808e020c06b825904c61dfc2128229050a0694209886107260ce408f83858726319c65f83ad0b0207b20d2c04701061dfc21284450c2e035c18f81f3043e088c11080850daa319c48b89eb12f228e44ca84c9138e06941c2886712b6401c1b48a448993035c12c81cc870b011c2da83e501ae083418f82ef034a1f7c4338317165a20dc73d80cb01a20f0c33182dd0f6a042431d41a585de16d41f287f515022ff430182af02261f443ff888b0d761cac13b834715ce06941c2444581ae011c43f8a270446319c04242858452109402380830efe185c06b820d050a23fc4e9887f1e9e26240f9821f044625b450f8ca30b6a28941ab83691376253c1778729088a1c6445588b7115a22d43fa8ac915622c1442f82ab20f20c5c59688371cf603441e1866311761e04728844a888b134c26442858eb2109402380830efe035c12c8263088a07b4269843f1bbe03cc26484130b0a194400c8b0f050919460f68a0d120627f2264c1ed01ae098c023821f0446021450689fd08d60e063ea85a28453011c041877f01ae08b41188037010a0b74633843f0452262476289948453011c041810901ae08c40428c67006e1dfc1c08a27045213240038f768453011c63380d7046228e42da83e5045225e44f586d50066006c131861702660eb41b989fd070e023c46089c7089a0bbc31d863d0ca21cac13b8663068e375453c87fa8ca30f9427d87350f3a222402b83fb101a2f9c5bf82af0d7518f61e18677187518ee396847b1c810e0602380d7046208a401b803b0036020c3bf82630c2e08340998ec50e3223fc50f896d115622dc45685b519462b245588b0519da2cb441b835707020f0c32c866313761d5c177872920de2a9c18b80af1eee22ec0038bf50ec110fe0f684d302ad109608d80e905b90ed63c58b7686572c6c68042dd96362e8c0a74279865e0eb210dc255075907de4fe82e301ae2c6c5d181d3029e00dc47a8b270536064436341d381ae095c02f89fd067103be30f863a81af0b74023821b03a610fc212823901de188c06b8a2316f618ea06bc0470c460b7410d81f7087e035c0a780cb02aa1094122823901de1e642718bd106e60cac10983d704f10cae31d8a1684f3020c31187190c7622ac456827912ad0b76023821b03a607dc21f80d7029e032c0aa8425048a0cac513803d122e27ac4ca8a4312aa256c3cc8f0309c6187c50d89c708b620ec109851f05de22ac45688b5116629143fa8a7510be20bc1b3858b0b220b744bc421b83a607dc21f80d7029e032c0aa832b008e0b941d6826f070e185c319821b144e00f44ca89c714721e6427182ef0b6a286c10983c7148a2f34595421b808e0cac0fb8425048a10fc06b8155029e0b941d6838704de185c319837303ea0cac0fb8425048a10fc06b8155029e074c17283ad13fa09bc30b837309c623d47988b27129e00c435889bd00e60d9c51241f58106032c10d84e703ea284c109871907ae22ac456895304f32b2453a851f1cae12620fac5b50e3222ac4568ac914ea395c6ed809d137241bc4c341d383ee10fc06b814f0196109411c832b01de011c19a83a704de194431e81d3148636ac60e41d383a6194407781f7084a10fc06b814f066a0e1c12281f5138609e428a8f7c83eb18f406b81f7008e109421f814f019608e46d580d701de10fc19a83a704de18cc0e9887312a5074e32881f701de109421f80d7029e05540fa8335074e27f4122824903a6064407285ad11ea006213cc425047218f402381f7087e035c0a780cb1b56) (ReplayFast.packedGroup 6 0x11d45c481a7093e19042b4884f07821cd224ac265092a257a21ec26512be10f424ac1ed088b0cf448e443d85ca10f44b68475058e09944af833b075a0e343498e1f12c110f62a2826512be0b9455d8929067a0eb448e89f509c611ac0c94425867625721f6c35106c2258459e893c858f0b1c33389710cb209944af833b12ba0fb41b0883b127a04f445642c785ba247432c826512be25d4163866112e20cec4ae83ed0c662df4135840582fa2152163c4250e3a09944af8963067625741a889611a1e0afc59e852b11863d843f18629058e1012212c26512be109421e87e311860cec4ae835108b2258221ec42512c6003c1638e9f078e1012212c97912ea0b7448e865904ca257c19d895d15ea0d440f683ad12c227d417a872308d629fc37d819312e23de430784e3151e25b21f6c39b15310b76132833d12bd0b1e2938ce284cb099416e83ed058e2574349835106c625844bb8ae3045e3de2211c0fb16450b761f682dd06e60e4c1c389fd12f2258439483a7058e257434982fb06c625dc59e852b1ec222f4564875f0d52108c4f289748847185c80a42dd85ba0bec21189de80f30bec18f80790849108e1b1897706a2258439183ed061e1a4c295879e87db0fb44b582c712ba0d8c1a8897712c21c8c21188ad151210f42228af4887b108c4568a89058e25744b5836312ee0d444b0872307da10f44ba84458f6625c45b6810101da40b221ec2c712ba25ac1b1897706a225843918423115a2a243a4850d06c224f46158b0505f60fb44ef800700ee02040438e75163620d4319812d182a25c47108c1f077e400a212c3a100ed108e163842312b90fb64b582c712ba0d8449e8393070e27f44bc896107da108e38c86290c46077c4b843ed86e61ca44558ac90ec215643af88ad1512023c4b188e106c60ea44bb8b950e9230ac31c850d084e16ac2f0846b09be25d44b68cd119390f5e30786f8879f09344848332876b0c145d44385811201da1c0cabb125216aa1b6c70b14a90d1639b8de2866f16d43578d890bb60fb436c432b8c06181c157811286531c34188c481090a0bec5ba831d01f22fdc5c24303844a34b216ec2c712b902562ae872719d63a5c04a85630f4d0b1e19f8264852f14dc399848312550a0e29b8ba484f30b245fa4265800e24720bfc4d30c39019e39185dd10ce21c457287f50fb2230c1a6829302fe1d2a032c06700ca098e17a807484c309841a484f709fa0aea130c7f90fea209445e84f30e95096e3bd8a150a8e11ba12ac715090a1204821833484a3147c10b8b770fce2a2c5eb42018b6a0f1c1094077840201dc1d6421b86d20eb40d8904303e205c42b6850a8427085c595420183de0eb20ffc5a1075907f619c83ad208607bc0048013046e3b620fbc3ad03ce0dc20fac5cb0caa1c5a0f5c8cd0ba5074e19b8e2115a907363548ace834b15bc29985aa832707ac02f80a902ae0e040c985a282830934435413f8c32108a08fc36d1a45046e0af815b0f0503be38286fd0691035e1a28701069503560e18d7c8083035424a403380ba31f2003c00701ae00cc1328d1c8067035c003826103a6017c4fe81230236042412b825b011a00b4023887f082a188c1f2871911562dfc35482c7052e0734141400781ae011c077825b000e048c5e28bd301060b74195833916161c5426e803709c60e4c2098582800f03bc12d808904da185c08f80d7000e0cac084811b0066010409f8037082621fc38c88ab17763b3c1c28860827f010408f8033000e0cac08d80ef04b60224136861701ae055c0f0813f045e08c4440887f10ca1c645778b92827f001c0ab81e10082047c019832b023603bc12d808904da185c02380d7041a04fc6338141045a0692020c0ef04b6022413680d70446011c0428c670442047c01980070656046c30b820d0082055c0f081a583ea2624513894f143e03840d283c70e320d5c13141f59d8a3dd2020c2210446123c10680cb18a6084c1b48a371d162892019c00701de096c044826d01ae011c0f68033044602146338651141a161428089fd08d6168a019c0d7000e07b40ab80370656046c023811f041a21fc0198e8b10c500ce08f80d7006e046c084848f008e08bc4408c5306aa0f944d98b1105de21245588878800f03bc00380410065001e00380ef04b6022408f848f01ae002c0ff821f040207d463384e7141a23d44fe8b270d6201cc0cb85ab063216120fac0d7044604fe077825b011209b404280468067001c077825b011209b408f848f008e035c0fa803313fa04fa019c2310066139c235808483eb21fc077825b011209b430b811f008e1c644558bbb159207d40848dba83eb21fc023833906e60e4c1c3886113662f1c5c581f7003103be06b825504922e8c13c80ee806700cc460413f89ce2832077c13f070e0e4c1c8837304922e8c0aa80d705ba00dc122811f091e011c18d80ef132a220479d897d017e24fc3948ac713220c4404184e71ca62d0431189c90a1214040fa8a7b132503be09f838704922e8c0aa82dd0196047c02380d7041a07f4077822b06ce28dc4e2861b076903be16e80d70636047c247824504922e8c0aa813f03fa0f5c62980bf13fa023c194838707260dcc01b80cb04aa096411c8047041a2c0c1b880fb15fa1c5c2f385c30eae094410d80ef1535094652189c7088a)) (q (ReplayFast.packedGroup 6 0x246c1b1891f1bd224b4053842d0d22188c1ab83671246007c17782e50df618cc1008932865f31942b989b707260cbc824824900ed0cbe3648076814f0db405389230d7624e43918c3d092a19643a388c31586348c4998a3f00961b2c0b1868d0cfe0cbc3f08de720463bf235dc6bb19891b1e2a08efc8d770e6478086c70d021aea363c72f09291aee3488efc85c30b8400f468f8d1e007a2ecc3d11cb50aa637082a90db1151e2a38b488b7f213438c41d18bb21f0c0e841618a560d844a940b589c607b424088d2804f0c841bc82f50e4631b47b088bd118e188c31587f51592217c80283470692069c7cd875f055609dc3eb86b9004e222c44488930b7e2be433e8aa30396058405a87ac8d630fec6e583f48ce71b3c3bd8f8111d517263fb88cf0ec9005e00b800d002a0ee21dec5c9077908ae115801e8cc31be4753865b88de1a2404080a10cab2b6c12946518ca21504806465199fa14f44e546458cde1b6a321c9dd0db118ee2dd8e3c8bd301dc2f4877088c311841268909187118e67a98b4286a7007c1a9897c801f003c4288cde8c4f0bd41bc8b888c3b126c12687088c0f14743a243858ae60e12301c73b071a1dba16fc2df003d17fe3408f428bfb151c61645ed86a6007a2f4c5730111179e2a388b08bcb0edc2fa436586ca007a2efc367003d174e1fb89590e462edc4a945b1867e0cec48d800712810fde1fb8941067616c21fbc3f70b630d8c49f43f7800e0fda293c33f125d13e619f899087a70ebc42583d288f72eec23d8aa309f23b4a28ac4df155d142649684df125d13f633186770e6913de314899c89eb13e427a858a899315746b342b185623e8a156c2ad0225124e33b866314ea18a41e38d090925125636683990c1e022437944458e520d248028950887b11dc28b849683130f1c24f883d10721ef453c8b5d17c608641088677051a25440c444259de211ba20fc8b7115a2ac45828caa880b0b345cb42658c4a09921f6c33b13190d6633886d885fb283c19089a085bb0cec4c342bf92f606360c6898882ff12ec0bf84bc84fb092c1334265842e178a0bfc48109d5007e132895f084a007c4b58363057e25da049c2f506f21ca41a48c8711e5007e1f6895d003e0d8c4bb401f81260fb44ae817f04fa258439182dd123a0d6407c801f127a143482586d70c2e25c44738af51a7a101213ec3ed06a225720bfc0930c561c641f6895d115a2a240bf41ab8a4a2fca0bfc359127a30ac17e409387da257404989750c560d8c4bb81ab0a1a3d8439182fc812710f4132895f012605fc235841f12ee14342bb827d12f227d474c427d87da257438e8f610c2e18a413e897082ff0fb44ae826512be05fc222443d887a06aa20fc3d1035505fe13280f9003e134c0f6817f0a7614c400087af037a26dc20f84b911a62d9c33f85ed0df5107e242848102610fe624084df096d0d66132895f067605dc349430380be0e2217ec35112c106ae132895f0127111400fc26512be007c4ba862b05fa25dc38c88ad15122c14264809312e2199c5db874d0dfa1c8c3138961077e12f4269852506760d62049c2fd12ee007c4ba826512be18ac38c88ad151222d440a84c9092a25b404983bf07b606ac644848315fe134c190845b12f20fd41f281631d72229c4b08c2b06761a4a0d5c093003e25d417e8977099212546f3896d04ca257c0d583f9060612dc269832112f218343214303890a0c0c54c43f9892a25b400f897501260efc132862b0e3222d440a84c907ca3a041fc84d3009e20820d5c3bf04ca257c3158719115a2a246cf88b5102a22ac5408bbb12c6238432c85e9172a1d343a389790dfa1bfc390864314a20f9476983f5171a13140d5841f0f05024e17e8977003e25d43158719115a2a246cf88b3105e22d440a88ab1776132424a896d12c6238425e84bb09a61c44239848508b60c0c2fb86590e9a313c36c85210552200c7698d8b0126361a181c26512be0c0c212439b8cb217a42f2881b0db10bf6132895f06c6109200fc3ed12ba0d8c132895f067612544b6826512be257407c801f09fa25e200fc95d01f20bf44b8862912ee12544b6826512be258c470839b0e3222ac45688b517762a04582881509ee16d45fe83e5047a08ec3018ba709760efc2ef85db07f22e347b88673003e200227bc95d01f2379c568870b0e221c4c32284bb1d0e35ea1cdc0f909ed0bf64bb86d5092a379c4b683ed12ba03e428489790d960bf44b087230736134c554830316cd0e6e1f286230b9e258c38c88ab115a2eec5408a89186a1f3217ec0f90b9e0bf41cd831c8a1303e4132895f09fb0c8427bc4d320891256132895f092a2da2279c1e905d202a2264c26512be125607c8424887b14ec29887ae857f0afc4ae83ed84ca31ea15fc2bf1a1d0b1e3148719193622b215fc3510a560afc21e8d92857f0c3c15f80cb045e0d4418e88e70d262584180885501b614ac391891d1ec2185c3158af51a790afe132895f058e0afc28e8e91115a1c6419e833b0c2e24744ae843d045e05f41f688c30fc6127c1df85f50e2617147a38854887b18a44b842bf84ca257c21282bf12ea10f409e8c5c887b0d8449e42bf887a25e438e82c704ca257c4b182e5092a0cec1d6895d06e60d443498b95057e04f44b0852b117a230c46782f50cf623cc60187f50fc6) (ReplayFast.packedGroup 6 0xe4c1d08385188901360268a4086331c4c4fc4315862a0d844c8431596ae001c4d5836116c90c4e208801e819b001c5ac40b785f20574066847d016e212426242e780020b1e52585a684f704740a842438b96090c13d820a84b7021c0ec8b9c84a313842408d771552252c1db421b810a09a2109c55d0e3222d442f80bc841f1abc30f85be8403055405c815683e30d7c00f41b5813a261a0d8c53b19f904fe00d8212814f113c31e40419c7e130200dc05b11b2249409f892d014e24dc1ab8923036207c43158719115622b45648b05036a24ec3948cd119321184499801b06e627f47cd808f0cd2169200dc71911562b242308933115a2c1453a824d11b220744ef8d49060e247c44283c7058e006c0208af6836b04fc49680a7126e18ac38c88b7156206c41ab81b5124507c60d883571246029c49b813f125a20ec45b8ab103e224ec0dac39304020da40da891e83e3029c49b805b107622cc41788ab15922b0c30f835712462364492872919a232643578cc90992177c31d89dd0c861b7c33882cd151906d648d80e116ed06c61ab892300b6029c49b813f125a236449281b1107622ac4598ac3159220bc0da8cd119321abc26485df0c3e18ec4ee8fef0c8506d602d892d036220ec45a885f115a29d4561835712460d8c48f88d9124a24ec632836706d2156400f891b08aa0c5410a820f0c76147c65a8a730f6906c61b1891f06ae248c02d81b112760e4c1b383cf043506c63158729049a083438c88ab116a2b2440a84611266085c00f82db04ce013c79040a786d2246c1ab8923014e24cc09f892d00b60d8c1b3891f003e038412840a7827e016c345877b06d223ac053808305ca18cc49d8ec50df624bc21684ed0a9d04fe02d81b101f6187409f893705ca18cc3bd80a71cea096c0da8f1f20da129c5b888e2827f016c0d88c5b116620bc45a885f11562a04561862b01f60d5c49181f112761ca4357813f158e365c24083730cb20ed4818888507b608c42fb85b30e2633c20f8c05b08b603ec46c8925165231941b483670d52156448d801f0db235f4728858b059e18ec33881c50a261e0a0dac77b17423c7a0d8c35712460b9c49d872900b624cc18f86290e3222ac45688b50fea2b24582881510be0c4c49b82e506d2246c0d8808f036a093430789011c4a09a435f836706c608da0dac05b19321ca446c89250b6a06d41b98f9b0ec21d7c35b86b515d2112c3c1879d0fe20f0c1a08a0307f906d602d8c9911b224941b383ad003e0d8c0e1891f11da0bbc6ea84fd055616920d8c2e513fa0eb452d825503e2020c76281b1036a1374497431385ce24ec02d8357124624cc314871911562b2464c88b3105e22d442f881519a2177c02d845b11b2249433583691b2e1b64370891b0d5a0b341538de5101619f46b7869c85cf24cc02d872f16521aa41b3801f014e18a449b866b08b60e7210dcb17003d080617d89df066a0e84397805b0ede1dc41b781bd04021b0410d8c150b020c745b6835d0631086e397876f00b60bec1d089df06de0cd43b881bd04021b04046881d0af240c42688efd1f4a1c5c34882e70625080639787710ede17ac51d840d082e388c3ab854f0902160202dc36300b505d6312817480b7016c48f41418ada169a02dc05b126e080463f836906ae0d9c48d801f04361d5c0a089330d2e1a1477e835b127612540658de907f204fa24ac9230e5213bc177891b124a04fc25f856d090e0d14285850902b218ac38c88ab116e22b43fa8ac90f7a29d41a68461034e33247e78cdf04ee214209fc92f1bce04fa1adc56f18c90d162b684871f56142c2d381dd02e1050602d89370c4a173c100821b0eae0d9c00f8c7f06d2246c1ad80cb1bd20fe41a286a10c8e192438c88ad160a37f40a0434586ce007c10b820104361d5c63f836912362d341a2435b86ce007c10b805b126e1894100821b0eae196420f8718868b19640658de907f223342f3892f090a2b5411c8a830499086e1b3801f06d2246c100805b126e1c3407d89330c4a19ac10b8719115a107c58280cb1bd2368413242018eaa14f448d820106ce007c1e88de9125a14341ab892305de016c49b862b0f160c5c10682171266170c2fb83bf06b5016e1a2877b06c6247c63f805b05ca0d5c1a2836306ce07740f783a90a0a37343878715060e1d5c616821b1f39016e197893b068a0d9c1b1877b123e31fc24a82e5003e24cc10b835712460da448d88d9124a16ac2d183ad06e627f41c8808f0a0e151c265807d049a183c44f805b046e09a22a3c32f068a0d8c48f8367003e1dec499821716ba3754496865909be4084498450785de219c43887f5156201d406e83168a0b0b940f783a9125220d412481fc892b0b9423588f513fa0eb403b8a5b0b2a092404181fd06db39b441a434584021a0431b83d1125a14f448d85410a1a2364492835706ce0d8c491801f123e37a41b68189068a170c499436d92e608021a2c363123e37a449688d9124a06243dc8932865f029c109c36320ad080629986c6814f1cbc0538623072631941a28b290d520cbc1008efd0a0e15e4282892f09d60d8c814836707ca24ac48f8933003e2fe449685b5078e085c59c4201814e188c348836906c6151c48d891f125a37a4100902906ce24cc00f83570b6a0f1c49182ef04250806348854706d2))) (q (q (ReplayFast.packedGroup 6 0x18cc473826b10c911561d185b1127e0fdc4ac81f10cea254c1808a86874716c449f83f712b207c433a89530cde255c32c80790eb20c6c172863e80f316c449f83f712b2256c03c851d14921c8c3cf427f8b621a4a03cc5b1127e07c403c89570b6224fc1fb895906a222844a140798b6224fc1fb895900f20e344fa8393128607bc4a0872303e20bd431183a312a6115438c40798b6224fc1fb895904fe01e44a0427f85ca283413f407987260b9403c4455915a2a2458288ab0c3616d433a85db154612443a544118b4616ac2b684e887cf119481a43e185ca18cc73a807687b30bb452b901a879f12c42fa43b585820eb21d0c00713450e7632a826c8683236400388e8815f02bc3df400581c2036c06f80d3068200143f94039896600e41f0431185f60c4462188a3170a3b521c2c47901a612621b8c0f91fb500ce21984370969007e019801e850f3f2400f41f7850e07da0c9c287032507f614381fc85a70b4c00f42f185e2007a0c7c18f003d0dbe47e801e86cf0a1c3b1435f850e30421aecfad003d0d6e2a6801e862b161c00f42db8d32007a16bc7c9003d080e143820285770a1c3f442b3850e0aca11fc23f003d0a861438b0280e70a1c039429f850e1a8a14ec29f003d0a6e343801e85330a1c3524281850e1a8211bc2db003d01c61438070844f0a1c140421f8542007a036c06d003d072e34d801e82770a1c11b4137850e0dc2092c683003d045e14e801e820b087c00f40eb8536007a066c227003d013631483c718d500660268937003203344c840538e3a32b200cc3510031013600c833f06a2264200cc0191322013409289aa809b2d9400cc01900a601344e1831512ae0d8c52087230a4a03ac49b80f9063a08bc36b8a3481d7270c18a895700a60d8c5208c2b11862b0c19e89ab0e320d9c739401986de26ac5ad8117018603ac029836f13561c3c00c8089024206f40dd8a2306421dc452140eb86de3ea481340198032045c061805306de270c18a895704ce09bc1028617061a0d8c0758a408033045c061836f135601740828018822f0dbc4d5810500a60dbc02689c3062a255c54a811700320c34116805d06c6053c52083ab0e463db4825411786de26ac1808b64820b0bfc5b24053820a26ac1b78053020a26ac1ad8a43024a26441b1835f16da290400f8e5f1469014e08289ab000e24dc02689c3062a255c4f1890f01960dbc1ad8a430e5204944c8836306be3fac18d8a41003e07cc1228d9b0c2e1c647b088ab116e22b428c852d0fea2b243cb8a89172a370c523866503be32e43d887d304e2014c0d382ab17120d343c181131b8e05740bc8055022e04ea029c04d020a26ac1b7835b024a26447f5831b06c6290452189c3000e24dc1228d9b0c2e1c644568a89172a19641af801f148e333c1df831512ae1ca47b0852d13c614646e187351056202433287d303be22d440a88ab150207cc487870505f20cac3c383e500a6288c1f38835011e118a092c00716ad0416026833b1322041419d8991009a0d8c5208125146a270c391831512ae2e9c09b831d05ae2d6a09bc04d06762644473830100322d6c02e843e824b0cec4c8804d024a02fc2698b5a824b0cec4c8804d020b03e45ad40ff974e234a05fc22f16cd013602681251321028e27185a6809b0d745ad80bf009a270c1b18a410e460d8c5208a1706be007c07f822f153218340b189270bea028c69e83d909c60a644a440ff862a255c51a8e731bf102fe02689c306ba285c18a8957017e290c1b18a410e462cf4461833d126e285c18a89570a3e3d843f180ff0196185c73988e7045e05f4465831d0032092c38780a31cd62b2c27340ff8c2e0c544ab8af3077e04dc73940bf86ba270c50b831512ae01344f1890f017e30ac5f640bf8a3e0bd445e88c70fea2b2466c885f0c4e0aac0d3867b0c821ae422b88930b22072c33e404d86ba2d9405f86231386290c394804d142d02fe1ae831f017e1c3c07f833b13220c0417f8fa900320aec2f482d502090aee4fa83950273094c1f440ff86ba270c09c80ff148108ce16285ea82730c544ab8723139102fe1ae8a1713860c544ab80bf024a26441b18a410e46412c615833d0c2e0f144618937045e05f43f18e87063a006406585c51cb22bca092c33b06b902fe05f835d01ff0d8c5b240bf8c460d745b283151482270c391835d05ea03fc05f833d126e07b45068bb9011208cc2b9840d14d62752082ca0d16b502fe1af801f142e0c544ab89f5074e049451185451bf228d4117831d07d2099c02f8105017202fc5194125862a255c2958475024a28d45ff85b505750496117826700be2d6a07fc35f003e285c18a89570a56270c391875906ba0bd418f89e3121e08e41c28a35045e0c74065813906e627d41ca80ff011e094c12f8b99024a1fb443a83271306138c5118bd507ca40ec08888330c1216ec3fa90251d2904e6117831d01960c544ab852b0272288c23a833d180624dc32c817d1d0e283400c825d16f904e62a281390eea0b0c03b43858a5619d43a588c30fc62b94011404d86c60c54026895686bb270c50b89ab000e24dc1ae833f132228d41e38363062a255c5718a4086df001c49b82fb09f10d7650b89ab13860c544ab8007126e0d7452087230a560cfc7b0899106cf188c0ef435d800e24dc1b184f886b7) (ReplayFast.packedGroup 6 0x15b4243850b02e211ac16e86ef0dd609d42eb84d70b2e0d5c1d681b917220e94160800900c209b213ac35702e20b7437780510a661ccc1b488f5068905c613a80510a66001424387330ada142c1b4805b06c6183c0418e6906ae05c213ac0510a6606dc00284111252016c1b18e751cd107f6542898c828309240fe40d981b603644c3400586d201e40db80510a66177c3bd80050676001c4d3834b1341001616e80510a66177c399836306ae25f43bd898d0c5205042718989036e06d4472897f09de069432c8183041a084400282e5000e1f2c3078a0d04d209bc1d2824700ba15c40dc827511010d2e070845682830d5c02885330ef6177c1b181b703da05042d38571136e168c2358369011a379c0d2803d141a0e3c16282c1069626340da897d131225ec394847505ea392c0a5434b80f20cec4d089a70806115a0dbc0510a661dec0db84d3052d06de02d80510a661dec3998363034a00f41ab89310cb2120c2ef829709be06dc1a588ab115a1fd45648b05067e26344be862911ca024c077897b06e60b9458d807686970cfc691898c82b31c1417c82f700521e02077c72909de40143b08559107e05641a480ef06960be42ed832384ee1e520dbc4d30906102c0db83230ae220fa191c4d3182a04b400485d885bb014429987330ead05c626e8e53025205c213ac48b0a1500162da8c0f0d2a305c1918004830711d41e385e310e221bc3ec8a8b15f63ed424b80df01a6060c149826384ea09dc3da41db94ea2c141f840f1843203c2091c1db09c62e72028c3810c6e1a04398893106d201e41ab85df00a2016c4b984b5067e24c41b181b512fe23944be898d01b62d4c0c44051870225cc0f6838106d2177c34087311262069401e82dd09c601e41b1808302461314028897b08060d8c260897a80a30d8c19d88e512fe18dc3a188a5096a0bd41bc898d078e0dac433887110de2b943fa87d90c4e019426580510432098c222845309a1014617a83790c4e019426583c70e520a540288263088a025c268c529085101461e380df0f0a062402885290235132e1e38729051219dc222811b01be01443c2436b878e16d417a872916ba13dc5f18211051219dc31387f90fc6209421e836a898b0d8c2004123824641a40a887a3020d0b761c080070bbe0da403c86810e6224c41b182dd12f6268407084c1896a115c4d342dd834a00f4340873112620d8c3a182dd067622944c4872905ea11d425a8e4b13190b76340873106c624c416e44b58d02103443644b18b6e198c2ee444181b613fa08dc347069209cc08d4419859237021c0c3630702069420c854108ca0b9437d86f70c1e17ec07182c3141a016c22083331cd111063878756883327b419f833b00b6001c60943818702016c34884b087031a44220833b000e3922197c3d109a610620d2c1a506c60cbc2b9856f136e17fc19f805b03da330419d8e48865f0cbc1c086e9096912c619f844186c627b2197c755034b12c41b181a508ca2d242bb853318ca0b6622089ec834b0cbc0f684b1034a0b642a0836313da001c22042d985b20cbc1c08573136e023437b876b17710cbe3978931065e131416c892909820cbc26282d9125206941b184b10a820cfc4f644c5896211945a485770a66319419e8c1289830e042d1854509d10b6616c8cb2896b1dd43728b4889631b04397876d0d021b045a486810ae615dc15a449f80ba12560ab814f099a36ba016c713005a2ae2249c3e517cd124644588910f02214c06f8bd50ad111864db8a0c87e3124c011413d8a3e04f442d88ad0b221c641f8849e865b0cb401e4457842e001c19d862908ae1c0480d8df906ae26b222bc3c7062e2cac3f387031516376a22ac00713590fde02f82011cfd0e6e7318a2486cb168c746800081e703cc03c435586ca01e20a0c533028100f6327803c84ff0d5403c4241800e187201ec03d132a09045b0427b8a7e01e2120c007135d08d622886de83cf079c03c4225877e22cc41788b5102a2adc1cd41df89be3eaa0d4c2ff175101e613f85b1127e29241b18959044a077c4ab82e50b6224fc03c894d0352246c07c88e70c6605f469e886483bf16c449f836312b22924450827e835316c449f836312b2292413f833d128206a44ab8b2f0ba6230c4a381de83530cf44a085b1127e0d8c4ac8a4904fe06a4112c9530cea382c53241a985ca01e44a685b1127e2db431980ed0202349443240958cea186c058407980f2250c2d88351127d01e62d8893f00f20fdc4ac807d914207c203cc07912ae183c1fb895905ca01f44ad83990d8a180c75386f90cb2250c112872313ea02842358ea50b6218a411a826e80fb255c03c807d128206a44a78455123602540f684e304820cec49f4241966e045443280e704f5045607a8f0e812b16c449f8a4900f20fdc4ac851d08aa01f44a081a90e3a237417a837908b222f446387eb0fea2b2442f86270692025433d8c990556190408a86b91bea0904445445580fa0cf44a043a38e3a1aa4316875f06e601da03ec3f712b21c744ab82e500f2183c4fd8007049a250c712807d14b601841b986890df61be432c86a91b8a299211acbaf127d089661e88f10e72272a03cc22507ee25644b78078844b16c449f83f712b207c4337867512ae254c1d1845508ae246c19e8941183e089411a886488af)) (q (ReplayFast.packedGroup 6 0x315a018c2f3000e10dc286800505ca126c0ff89fd07220e1c1d4846b0062184404186030a0213942c28305024e122426c46118c1e09341344603800e0bcc0ff83a913fa11ac0008005070e00c4172849b086e143404183051ca613a4298827b095e005460f813702490c1618282450c0500c617288c1032e0a740188c1f026d180e446836d8c4621a2182c2e507d209a430b863310d224e4446833f060a264c0f89055053107fe172853903fe0eb403b81ef03ba164c1248b1904ce020c030800906da04b2179c2e505e6126e1c983ad00ee164c1dcc56f0b610bce08b82e5086e001417982990772093424d8818877318cc2ff810a85e7045c1068007086e001420b867f13160bcc19f83b918ea0d8415d863913250ee60028007041a045c33f898b05e60cfc324864b0cb214343018c6d11862b9441b83b91319180e002899307730bec194871685e724e45988932849f16d460c405983da00141c989fd072211ac00085010b0a2d2c4e6819518ea12a426981ed072627f41c8838708d601640b980010b0a3c6c5f08bc505e6020c12783b88bff27f41c783a708d6038c37c45fb8726171224ac29903e1104619e893285431c2c2a285410097005c1f5403b8c1e024c53b83990b760ea41b183690bbe0e5c4db8395011a012c1c9838d0b8e1bcc75386f90cb21a040508a6d09de15e4150826f0012083401d8037092a2ec4747833b036a25f4472897f131a3da40c18988880700540b587b6857710444c6420384060aec2e0413f86762622049c603027e012c1ab836312fa3da438c88ab01262b242ff84028a4719dc291806907861ea2201c7290c1e0b9437986a90cf61d7c2fd897a827f177c301813f0c29012e00280fb0ce61a2c02586530c22100a30ac9730ce6104209fc3690c52348c10b833b116e22b45588b0506ae018c19f8b77019625cc09f85fd0c2a304c0038efc827f25cc38687330ea604fc3a884bb000e184c2158c128c2b14dc54b8bb08c0723ac30a8603000a0da40708f8b0821187610b80e115562f6230ac1b511d618541b18f688c2b0da4002851f0e3222b453a8d0906c623944c681db0bbd184e30787928c070cec19f89a1000e006a077c51f06d1024e4558ac90a6e1ccc1ab897d09061fd4049897b0bbe1d5c32c877b131a22b458288e51ed203bc2fdc3730a730b9452d402589a603cc13d84b6803b009400e85388bef03cc5b445f38cb219bc11585f28bd306dc57f45e7890200cc44745839ad2160a2ecc6a90ab2171a2ebc4d9037a160a2a9c1770ead08ce2e382330b89075e2d385e103ae02320f2c1e50a6a16aa169c12505a5153e2b7808c82ef05dc2a7455182ee154a09bc177026d041e0bb8106833305dc2a8407382ee01ca037c17700dd05ce0bb817280f3066403c41d783ae01e20f2c1e500f1150e2a180788a6b14d403c41d583aa01e20cbc19700f103f607e80788323064403c4195832a01e20f1c1e300f107860f080788a97152c03c436186c201e2072c0e500f101ae03580788a93152403c416582ca01e20b3c16700f10e963ac83a48b071d642c140e38eb2038a2e9c7590da116163ac8584807b1ddc01e45c78eda00f22e2c771007916ee3b7803c8b631dd401e45738ae600f22d7c613007915f62be803c872f0e5c01e4395872a00f22bcc579007915fe2bf803c8b0f185401e438d871a00f21c9c393007915c63b4803c8adf1b2401e455d8d8200f21ccc399007915363b5803c8a8f1d9c01e45458e7200f22a0c73700790f8639d803c801f337400742618e420982033c67500cd042e00383e0816f042c05b453f800e411a102c2051c7114f610290108317147c0c543818e560e020d2c0fb034914e63158c0a84cb19ac132426b8c6609aa242c48520b9101e32f84068a2704047ca435d85be0d72287c0071ce90d162e783448a130bec4ef45078bbe3c72282c80514cd13fe50588cc818b04c46a080c489f3001400c44ed88b61b7a265c56f007904a6094857509ad062e06d81c90315131620685ae8123024472644c1920a24b225ac33f1259007e16f860f003d115e2a2803c88a7317c5ca44258e323d341f9436986d201e2109c50f042504f638e851d0e92230c3f180db039204f204fc2fb14261c7436a890713b60d840f8835100f226fc2958b3d1c1a3d8445e88c90e0e11dc23a86170fea2b243ec81a70556287c41a808f0ac219f43ed866505a20a3c106809f0c460932208c4110676001c4d34411867e24ca1f6c9a7142611d41b98a1307da0d7e0028a370e3a241c4ed835103e20d840b089bf00f20d7c6938c0505ea037c45e83c10fea2b241a384450c821d7a17cc44b0f061e0413b82f918f1100e21286f087e3120c2698531096d0eae31682c10b8d0e06331881e86df27f41d3846b0df50dae29b877a86cb049c275428f852a0a3c0348a10868b33dc6e98a40865f03e42698b6685bb289419089ac84eb17d418e83bf01963a7a0dbc53900f1069649886970d0a0cba05dc56d017505c629d8bb2828318441b740a38a622bfa028c56d0145001602881b7000a05c427481a500fe11ac0f7836480a305c4028800500b60d8c0a089fd1cd1014600281b700a214cc4db83ab0ae229c20a0c171000a014429983630bbe1dec1d689290282001402d826d86c639a20b8c369034a001402887330a66) (q (ReplayFast.packedGroup 6 0x22b45448b2f172a28d433287d302260dcc1d489bd13f9044e172871911561fd44d382fb0a120eb403b81ef05462c6c41a8109143e124c1f28b5f02262dfc3ad9004827b03fc1a889bf0e4607c41c98d490a12092449483bd059202241728573146a291c1e281cd0b6103fe1a889bf0e460d8419e89a701fe0e4c4e4850881ff0d8419e89a705f614947008869143e185c41a82e3027a03fc5098e4f10c6049c31180ac83c7078c046441182661042086c0051326188c1f2871911562a045648b7f17f23954086898d06e6042c4bd459f870e0e4c235897b0b46134c51843fb86e630cc2ac85a70b56134c235891f13fa399a02ac623123e01541fd844d1d61164e70a8ae08b1307b402f8387075a0b9416ac08905aa15cc2d885eb0a8217122bbc44d0b123e8229ac3930b75129e25383db16e23b9a291c399070e0a841ee450789c615cc7bd44dd8602278226bc44f0a4512ce3da89510e5a0d22250c57301111256006869e88c3115c2e241b18a6206c2184c30b0612220221bc163143a0a7c2d7854107d6093c6f343dd873216ea1dec39307590ed64c984d9000e0a7619f89388443137c2f340ff84423a22022c009008901662598e46807307b4006800505ca001c1d68039002218cc235859d15c234f41c38389058a0e940dd8151032a01644fb85f9062a08bc09b4059896622bc2f84039853a01640028a3710ea0ed440787ed0c52001c4d681ed05ca0eb426c81f106a202d401c89c5143203fc17a83c7089a0ee683a898280b3001451b8875076a001c02c43b5800a0034172859d09c61bdc3098a250d520f945fc429d800a28dc2868a75053a134c2718a1914a6289214ec005146e001c14e805980b200e41c5c1f109b10a760028a3703da0b941d6829d037e06ec01c825b0f46135c28381f109021224083429d800a28dc00389ad03da0b941d6800d01fe15dc235808d070e0e2416289c50de60bd4394860f0b6a020c7c4882281ff11844db81ed001a000437b8457058a02341d281930bd901660f689b7075a00140a5846501fe01644d6414b801a000437b85010b0a153207fc9b7001a07b41d6846b011a0b143798387000a0e244e2872905ea0b04232831f144a379c319814b02020f7c51b833b13260cb47e08a18807307b417283ad000a001c4d685cf037e0e5c1c581bb000227140a887a308ca0bd439480cb032a00e409b80ff065a039c28184131432135c59b8b15144904ae5068137071211ac0c940cd826e01cc1c4846b0b59005638685450a82005200bc929072a033200ac015002e115c26a84dd09c616c40dd83930255093e22b85c6832f115c28a40cd8b260ee44944031819a09a2006c437000a00c400686e30c8e1b9c14e80cd04d20b0c24a826f04d2093c0cb8db70bea00bc493429d801a1b9c32386e30d5200c4286800520b228341b98243073213643b98e5484870b14071839d0097017c1c3400d8062090c82c8005086e012c1728a0d001a143426c82d90a6a0db412fc005071a0e1c09b846b053a16b2121c005086e012c066824304be07c414c8633049f0cbc69e817d049d097e002843700960334121800d05be1bb414c826b02fa31a42fa832f07b9093e6348926819b08bc14c80cc8487012c0068031086e001417282430b3e1be4319849484870b9400283ad03e20a64319822f1d820bcc160800b04a5065e2988847067a3bf2025c031086e001420b864b0c92012c0cb905906c231d412184af0942239c6948414848700c40cb82e520b2012c3268649024a10dc13d848500e6105417f822105e6082c12186eb04be01dc49480a9000206fc0464197886e105c33f8125049e185c37686eb01fe065a196c0f9174e3ddc6c140ff800a07b41b080ff09a631d20cbc031086e19642868005141a07b419684d318ea065c593838700a613621c3c397072a0232196c37303da00040c98559037e02341ca8bbf09b1093e018867f024a105c0068437000a0b9450681ed0df211ac2ce838901fe04dc0ca8151037602341ca82c104d2083431184d9049e0aea07fc36118ea021e07c80fe8097003402586ed0c2e192c01886590a1a0014043859303da0cb42e34087801600c41d6808704a60e1c02e810104ce06ec5264387801600c412986590a1a001482c822d07d202341968396810f00c432c850d000a021c1ca82c102020cb6029830592720cf44d6410180120174133803702ae053c27181308097002c006803105ca1be4712859f076a094a006c00d024a105c182860f006210dc002804b0dde167c235859d14020eb41c48101082a0cb482c813b026e1f2c0728c7101190cb61b0848518e90406712824b011a06ec3d1905906c208b463a826f02022e9c783404b8c1e2b7a006c60f086e0e1c150832d0096003400a83bc870f0c14002843705320b7c3078031022e09a412585ed125201dc37c83a503e216740dd905902a2032c21b865909b20e1c2988847067627b226cc9ad09370cec4c943878a1a31b446181fd0676000c4d041fd95ca1f8c7b481fd03690c163078437000a1a3c33f8305045e08c411182e513e60eb437c846b071204dc29a827b0ca200544f6800311350c1621b867f05ca183c134824b02c61be42bb859f08d616741d6808d03760fac00b8de70a06135a025c2a1065a012a179c6f904de11ac03041ff8a1a) (ReplayFast.packedGroup 6 0x289426c8351138a0bd42d886a90cd6189409989e712260b9c2698a1908ea10d41e388970dba1714226845f08a21c3c38d85ab0a1a125c6ac8833107a20e42db85b90fea1ef453c811b17be0dd410681d1030d012600a838a802f01ec00a89ad071a0e1c4e282f50066012400b845714c207c40f789ad13ce244c03d805f09c631444c185a702621fb428681db1431005e1c381f100660e5c0448017135a0e344e281ef067a0d7c02f83f705a6379c50c806b01d6119c036846b003101b651289e7122619ac08f806d0b5e33f42778183041a099c305826e81d707bc2d685ab0a7e10e4039406d8b8e1c2c387886b07d63a1c1238259168a2232035ca25143211d40f883970112005c1c381ef12261564265854d0ae216642d6843b0a7e1bdc26e80190cd610d408f88410986042465280e7091a0c6438b4049802a1362019c9ad06c2126a00bc62501fe006200ac01505a20ef411b82e501d6006200ac01500f601ac00c82e501fe01b403b8a0d075a15bc0f380170b62166c2ca86f7016607dc024809d027200cc6a341398e1a16ea059c1f120b101b6172835100d901ae00a807b00d602cc07581ed176e1c8c600812f867a248a075c07b0c4a0054062c3ad059202242b985b10d522d4432240b3846e07c4036406b86a201ac036c3ad03da4162035c3e1008302242b985c4802b01ec1cb8387011207bc020806d0cea005400c80ff08d607fc2d5401580d601b403d867500820e1c0f78393071a189409b80c5002a137c059809c818b0b8403d406d80d601041c381ef072e02241ca8393071a03140e1846b044200042d585470aba07c4075812f00d9018e031897c80db0224036825e81d714c429d8a6c80db07bc02f8b2700da03ac53682670a06329c12940c580d601041c381ef07260e3403d80190c4a199c06281f1002a04be2719058802b17844a280010a1a11343a688c5105e1b6435480150b8d03160f781f1018a0b4c82c406b80820e1c0f7839701120e4c1c6807b06aa180c00c80ff08d608842d581e50aba14342a1827b115227443918e3280cf138c091819503ad01061c381ef011e0e5c044839507260e341b9807b0ab2115c265854d0ae201ac0b98191026e0b8400c81c301fe11ac37b85b5029610ec09784e915b201040338261067a3a4c1f28029016e04e418e81f3094a1c5a0f9c99911d201ec2da89ff0b96081c0f98c1304ce1de43be841b009e20a43e7846305160caa09cc2ff0272342a130c33d132d019e19e89a2808316d433a808f124a23644908923125e1c8c17a83e51f4a09843d0804108e611f430982ff0e2e172c1038efd04ce106c027806704321ed43be827710560d1c23188110ff1019e03383231895184e12983e9110910ee0448b270a7e10ec03942e1826e0b845db833d18010b8633a82e1013a0b4c2cfc8a112450b4e0f782d285c31894059419180d615342658457072607c4734819084bf07bc04480c509d211ac0a54191870e07c40f78393071a01ec0c88019018a097c48f82d389a60fda12fcb3f00c506461cb8089070e11ac37b82e105a6097c77e40c59ce603144be88f9036903161898b2480d70e4c1b08e69070e0e5c04483610ae2153422b81ef07260e34301801908d61bdc0a5800d00d6134c599859e80d70d5404484e9164e01ac0c88299194a1924062460386aa0d842f388a112f9179e19d88a1132d04fe497813f07410b1e0f683ad05ca2ee427182c70f1103fe30b861b01fd06c60d885a6892b15042d785ba892314ec0a2413183da134c46d807f016a04c209ec3e1027910d61e3847514ea2c145ed843d1f6a10d21ebc39907ad047e312811e8823085c55e40498a5637e437f804887db22b453a8b050045012633a83c7009238ca1afc05b12710ba616883bd046e022409b857307c217ea168c393000e0774494824916360ccc65e83070bf6115c09642bb83ce0e4c147c3ad05ca02242b985c50b621c3c2a08aeb13bd070e172860f01fd064e1c685ba82c314cc0f68050827b0e342e2407b80f60aea04fc7331a6501ee03d8363146d01ee03d8a3503e20d4409e407b86c2027c49981c3032601ec0038161143e0fb407c84d3174e413a0b0c09f1266070c1a889bf000e269c17a81f103260dcc03d871d0daa276c48380b51426058459e835f1ec222f4461847708f2188c3fa8ac90fc6189c80282ab0ec239540d3827709221ae20a5c14b0b45070e1b081f10a4a01ec04f8933000e269c4ed8907004e0d444df419380f6027c49989db120e0b9450681f106a20d844df8525000e009c4d3407b85ca01ec04f893303260d444df83611856231c42f8525075a070c5d1856f133616c203dc09f1266064c1a889bf06c230ac4618ac311921f6445e87f50e461b544ed890706e60e4c1c389a7011e0ba417a81f1068e0d2402f827704e6057c0ad8719023601ec30b86790fba09bc168820d051d064e208819306c110461728a0c832707b40f88387072e0ba42358b270326138c29f8073087610e437b83c58a9a16aa110c5ab001a1bda0e6c61f0d5e20ec6178644827b22844df41138726142204fc411013d03fe1cc86f91d4e11ac291409f934e04f407f8113013e188c284409f8c2e39cc1c889fd075207c43a1809f06de11ac24a83670b5608842c24113934e0d444df836103e2276c43487190a32))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa41648091063a2d1438784dd00ba09f45d188b9093e0e5c01e409193ce244c1068fb70bc612c42ee80ab0796024209dc9e71226147c38c80a583b622b2042c03300d20e6430782e51d4e1be429180a50142259c04240b186c200ca035c3630067002c09d8033132601ec0588069030e39cc0984033816204ec034800b00f629dc01d89911ce619ac035891f20b20e4c12689df103a17ec01983390e2a0c1c44081bd011a04b41f484cd041a00dc7bb8cc7036901ae01d89910cd629dc472800706ae25ec031871905ea22ac45a88b30fea217c417840508b601ac36c82a9038a1aa433e85bb0b8e224c1b985590d7a162c3958179069106060c08718831707540f14181915a2a2459780d2816304ec1b4899300f619d413f897d1ed202c209dc181027601a4005807b067e061c7398131030624e20c3c399026e0f840c94181827601ec10b806903020cfc82c8939072619d429c8e730f19060609d807b042e060473980190cd628bc5db8183800e13620c0c1e1042e0b941d683930c52136433a878c8277029c1b48069007629dc0998e7300f6085c00580190cd60cec38c8341116e22b445a88b3083e1f64582885f105e03740688f870bba10142dc877d00d607140c085a505960a52087c0071341029e19f801b20b102462dc8ef6810b01a4005860f07320b941eb8ea70de60eb423782a106ce0e5c65287a50b8e13342c04009801203dc45c4069801601ec03480850122186c1b080a7026204ec08789ac8277186c0988393103a04e404e8e4f111a121464f84ea821f0cf405340f185ca2a4c6d28660814f0d8430d81311271025631d88770d5502461b1808580d2002c03d861b010a025414e821701e1021653b807b0c3601a40058369010a247c0e48091003219ac71a88b51166217c417806a8123002c0348085123e29dc1728e69072614d42fd83ad0aba02444c385fd04aa27b4280857901510246034807b00160da4042891f0c3604e2042c33f00362cca034c07b0c3602440428083001601a400c866b18b6116c5f588ab115a22cc1068a81160a20bc5f186e10592086c11c8bfd06c204c450c8183144901a6003807b0c36024404280830b6a002c36a836106a20b94098891313ce26b44e2806905ea027407c88e7030628941f280a70f4204ec331818710ce13dc1d98e4b0e5a1ed4055810f1f6e22342b28d4e830f198c1f285b5150211ec81d8bf909fa08f47af413b80f6186c098813a8307002c2708c2118ee15e419684310aa104ee03d861b0b6a348c5f588ab115a08345408b05168a176c44683bf00ba0cb413384e104722ff4512409186c60216005807b010a0242078c67517d5024630d8091012b264c098809501a709fc4be4091800e186c048833b026226b2048c00704fe0cec4cb80951359021603d861b001629dc04886d50cd608a40428d2308b622ac4598beb150220bc10686e1059209a4137823900be2ff41c38183131102463a1807b001600641b4818711ca25fc452800712f601a44c38091027629dc2fe80f700e6062c172800714ee0e1c1ca83a900be0fdc279839d095e281a048ca770bfa020c2708c77111e062c09d82970a9a1d540ca89ec80d30bd430d85b50a3e0f1c0ed809110ea203c03486770cc6062406980df01e21ed41318b5d047607ec438418780f6002c00c8369030e0cec53b8007134217f40c88659013e1d5c609855d0276065607480f7095210542e582090e2d0646003801906ae406c03d800b0c360da40c3833b1342085c2da85dd10e22ac418b80cb02770b94003818b072e0e1c1ca83a900be22e400480130276094c133418b94ee2a7c5dc854f0b75061e10b851f0c3a1c1c6ab40eb821203aa0c1c01900f616d42dd85c50d5215fc30280890472086a0bdc00703d20fda091ca7705c602241c38122827f27bc20a41398b6a39841e3883d10721ef453c8b5d0bb60a340c5409188ee10f4396882680d30f1c28f85b517c63564433887110de2b9437f847708f21fd43ec8a8b17b2037c0348263069a0d1c09c817b02b60ac4108829101220be2034c069089e10a209cc29302f60d32098c6751269048e2bf85c4823f06ec0d9814e81ff2e041ce40eb84720c9a054c4eb1a8d01b61e687aa80d7116c6be805b8bb21b6200ac711090221aa005c01506c6002c02d82d11cd1016e00a8a77008209b400540418bf612841de400b802a001453b805b000e07b400584d312620f442d1842f0b4e115c1fb84708017005402d81ed14ee002c00bc0410759002e00a807b00b607b4003836906c629dc1cb8395074e005c035816108ae138c6288123049e251408389ed0016040412985ae80d701ec00a80051ce6005c0da836311ca0e9c1c3839706e6016c1ab836900c600642ef8a77027e047c024806b01d6171c23385af05021d5a035c07b036a19ac47284351082001c0f683f712f60bd44bf805f0ab216644c28b8f0152042429f8ca500e6032c20d81fd0e4a305c3fc8211043216dc2594049800e07b41fb859d09ca03aa00bc39500b60d5c1b1836900c607b42ef8007000a006453b804902c2115c2718123049e2514065801714d90126003813f067610444d040338b0e16ea00bc2850b5d005600a839305a20a3a00ac07b002a26b400b804914c200cc4d681ed17720eb416482e5011200640cd8573058e) (ReplayFast.packedGroup 6 0x25ec003824d13f600544be8c990122106c26b83c30a960fd405484bf101502463c18de506d101b6005831f0642262482c88e512fe00c44c3848100f600a4335800b1a4622cc4178d9708b61b5473986d9080a22d442f88ab15921fd404880f3007a379426b89a91b3a41e44be40318052002c36a8e7308b601ec3358d23116620bc36c86ad080a22d440a88ad160a29d4018821300da0f1c7508211043213ec3da83fd0f3a033c02b40d181a204c400380d1067601ec014821702ea043c26981ed0daa39cc33589ad07a2168c06b82d31a4635b4763841e81af35dc215888e81a301ec014800b042e1b54739866b1a46116c51788ab115a22d44598ac9160a217c4178fc504ca32dc20282a907860cec19f845b06822a346be8cd70f4e37943c140af8052002c03d85b7080d029619f801a812714a4228842880eb1ca43fc834704ee09cc1a4815b02be234444c90390dc20b34268811a80c70c5c0708368805301ec01480458cea002c7058b9480630f1c251402980320114002806305ca00a404e80310c1e2cdc03a89ad05f6393c19489df0c2222341b7800d063607aa03ac33d012500c6022800500c600a404e809305ca04cc03d861b01060cf44d68e4f065200c451283e500ea077449481ef04922c6c2878061021204b460a8267090a08342d08597140a388446683bf056a2cb4354902a80eb018c727804505ca0d84002800b075a27f41c8838f08d6052c03a85850b56003429d84af06de01cc80b8c1e80eb002c20b836701c60ad2018c3291c9e0bec00284df0a2a20d4242856d03de3edc4468491048a07d467e4029808a018c00282e5012604cc24780290c1e0cf44d682fb13be09344c580ad0c220ea41b780311f6e00340a2812709d100a6022800b00c60b941b0809301b600141a889c50e52279c489807b0b6a186c19e89ad05f600a403a883513fa289403b83e5162a36ac15180b705ee010a03ac07b078e186c2da808f010201fc0f7846b00ee0dcc03a85db014a198c2ac89b5031101d6005807b10ce21bc3fa8a8b00ea1c1c6ed40a580f6186c2da800b0e52176c59686590cee198c1088289056a254435485c901ad024e022806306be07b4049809d010f134c0434093808a018c1af800b000a0d444e2872903da01ec01c82e5000e0d8450680930c1e2cdc0528de707560e940df85ab08ca3f3408f805d09ba22345108402814b138c02885a7022a15d426e888d02e6039c2448bee812700141a889c5000e26b417a80931f822892049c039010600141e3862906a2271400389ad05ea0b9450681ed09c601442d181450b4e0454226846b19fa15d426e808d0126219c43787eb102a0ee2049c2c1057a0b141e38be3165a19641068caf1e4e0c72022c01901a2011403d80dd0015011609c813300c60294068800b067a02bc0498b37143226b472780ad111a03b41b28044815f0cf40e4800b00f616d430d8719115622dc45a88b315022b243de885f1fae23b41b189e7135a0d444e28c99015d04e603180a50016034448c8363127204e4003813b81f226b45d383210122289209cc00b1272001c07c89ad174e0c845128c2109c212e4788843102a6154408e85011f1e020c736412b85ea0de4313813f0cf50296068851f001601ec052871d0dad0296068806300f60d8c48989e70a3e029469140d186c2018e005807b00c603444c880050276264a075c00505ca04aa068c0eb00f6002c06881390e86328c82c89fb026d04e6068806302610346075807b00c6002c068874319462d0c45e801915920b943078113826e0e8c5068a6f0df103460318019000a060a031c0eb001601ec06e80d1132225fc472800b01d601ec4c9803b0b6a186c0aa891f20b2072438c8357115622dc45a88b300c62b243de885f193223b409c80af9d8a135c089800b0e522b243fa807b09f61d3c0ac8aa3055611fc057878302ba06120aac07b01a2002c4c88993007616d44bf88e501d6001c452897b06f20bd469188ab115a22cc3fa8ac9160a135c313867b09ee04fe320844482271ad41c040d1801603ac03d80d101bb1c7408940d181d60cfc00c80d120b2006c14e40d18676002c068809308a90346003807b042e002c09f8719115a2c1459683af077e2fac33b85b5096222d442f88b7156222ac3fa833b067e0d0426c835705ca018c80d872916ee41bc1a580cb01ba0344239810f088a22ec1b984bb1bf60eb209fc62900f504ee33a813e81d7002c09d807b0cea03ac09fcf691d6904ee0758e6480db146c33b806c81d7002c0758e5f00f504c619f835e81d703ac1b4829c81ef11d438c906f115503ae003833b06d226b2034c73506fd00ce2a285790b89002e01981f1001500f607480f71101002e0348033001601ec075803c8227149436b40eb8a4a17b403187230dad02c61d68373070e017c13380eb02a901a601981f100d102ae1c9881c80d301a41da408583f216bc2e0406b8a0208ca034c0330bbd00f61aa803380f601ac0428e73016201a4019800b007a04c40898304810b00cc0348b370732183c17286f31d4e1be414c85230542028451081f904de379c116813e807b02c4034803300f601ac0058085003239cc01e8c5520c902462708f771e22096c0ab808904fa2e8a01ec66b022604ec48c80f908b61c6445688b3160a20bc15486d90dc2)) (q (ReplayFast.packedGroup 6 0x2a094c5f50015049e111800a824b08c4005411f8d1a002a08dc1cb0015045e34b800a821b0f5400541058bde002a080c3db001503ae2f8800a81cf17e400540dd8b86002a06bc68f001502ce319800a81471a2c0054085845e002a036c06d00df0904005406d80de01b44c98087127101b6036806f010a021e00580f902c618345d6822f02fa239c2f240858016058c3068bad045e354412383711cdd01b6037891f010e01b406b800b09a6058c3068bad038602cc111803d0776028c21f817113da095c04240d781ae14940c38c611321035e005860d02c602bc6f383eb07322644068c62b030101b6043897b00da134c06780eb01522642067c00b02c618345d68025015e0eec6f38247102501b6018800b0c1a1c7447281630642262424080af0a4a412c013862b12fa0064262806c815f002c27080f303c2096c0a88b9d011204741258818810f02bc04381ed0097002c306822b046e09bc02583ac816b15142a089ec810f002c16b8991010e316a057c97b0016058c3068bad04560bc411b818f050e18bc137824b048e017c5d1808d007a0edc08c815107e213840c6406f80de264c09980ae8167002c0b180b4815f002c0b1860d175a08bc2fa84dd1aa20f5418e83cf048e12ac02c8baa80f7002c75484dc80df01ec36a806f015e02cc73481f10016058c306822f016b17d41ea84368167399c58081f0815f39a40f880a98cde114a043c00b05e2063c315845b044901ee005860d003204cc0b19059067a2eb41178b371a161d04441406f867a2822036c00b175a0d441848ffd0e2e1cfc4f6404d85ae002a018c5cf0015007e564885f105e0a9a00ac33b12fd002e0058007003d002e00a833b001600c44d6404589c200f477f8880803f0054037833f009a002e00f800b008a037403d4015802a177c00f8015008a002c036852503e23da4434406f802a02ca036c01500d9013600d893880870cec1a0401f802a007c1aa40298bbe136200fc029003e010c4c3833f0676043c4964043803e0274014c01503e200a429580a8805300a41af804d067e010a026c02906be036c03d8c31115a29d45828ea1067e39c2014c029002a07c2021c4f9132500a603d8029009a01ba014c0150a560152011c37b0d6e395200fc01f008601ec2698029004601be00a80558bbe060a021c043002a04c40434043803e008c03d401f803201bc021801503e2134c0f68491000e015405a801f07be0cec00a80af0922211c16c82b70b4d02d603d861b002a002c16f81ed075a0dcc269871d1a463d84455850d159233ec2d34055801600540f881ed05be0eb47b48054815f04940a040558e3a1c647b088ab0a1a2b241fd404380de006400a804303e2247c00a81f11ed225fc472800b05be1c7403d8719115622b445a8a811512205473485ed015e25f41aa8b3b14ca1c7c2968659016a26241f28bfd021a2d7c35482af00aa327205ac08300161c644558ac909be120426a81290ab216fc3b086a906e602d2021c06f0016006403d8015061e0cfc4928629067641642f6892305de02bc2da80cf125e348c1f28b5f115622b43fa8a81159241bc58282ab17fa2fe423e8e7b0eb63f2c02140cf802a01ec31480af010617b449182df09be120426a81290e321564005871d115622b45648a890eba1d8453286a906e6196405ac2b50b2a0eb2057c2df0c1e14e4308811706dd01be00c8005002a0b7c05784d303da001c01c83550922169c1d685a3037e11ac04682c1057a040403783df097a03a4446810504d21bac10f40af800a00540f8829d132502b68188ea31ca502a6026807a812331242eb84d4810f177c036c1f11325011600a8354806300542ef4029800e3b2405a80f90e2a413a00ac015008a01ea011cee30015005600a802900161b54739807b0cd600c4011891313ce1c6445588ad01522b24582806d012228641a889c50e5229844d682fb0a1202b412683111c9e0ca41b9870b0ebe1d8435485590b9a21ac0ef84cf1f6e22340fa83a9036101b600580290daa39cc011871911562b244f38913002a0d444e28c9906c200a400586d51ce601ec38c88b3105e19ac22d86d90d5a101403688b510be379426b87828063005401486d51ce601ec335803103da008c48989e70122021c50c409181220d82018c0150052002c36a8e7300f619ac69188ad01522c147e28023122600c4003813b123101b6014800b0daa39cc036807a815322cc41788ad160a22ac540802900161b54739807b0cd60cda048c3ed0e3101b635981c680470d8c00ac00b01a2264c00a897f11ca00a436a8e7300f619ac011898707a20d5c4be872900da25ec00383690e3222ac45688b315922c1441780af19a202444c48505049a02a41088219019e176c2d9886b0d521b6c36c85bf059a3ef2067c3bf078617541d98aa305d6074a054c00b005201ec28286d51ce61c64459882f115a2c1433585e30bba0f0c2d9886b0d521b6c2df82cd19390246014800b00f6137c1f1848107f209344a58bd3020501b60688993063e4164472897f002a008c4c383d1001601ec0f684d306ae169c4be8559145a23ca011c0290daa39cc03d866b0e3222b453a8b0500460da200ac97f11ca00a400586d51ce601ec3358d2308b622ac45a88b31592205442f882f1b2e101415486d90d521ab4018898700da) (q (ReplayFast.packedGroup 6 0x394652803501190266441824702e100d600a816302ca01e401a80ea808f075426c8015008e0cec4d0851d18da230c3f18a5701c2051c026caf3041a0efc073404789b21c740ea801320b200540b189870a3a09fc614904b117a2324461862b15921f8c00c8385008e08245d18c3e808f0b940ee871d20961474472897f06e60e2472a8f9b00be1aa40f58adb04de1bd4440820d08d2047416c8ca50c6e1cf432b80cb04e2301457987070e060f241e081fb0f6900c600981f7023604e416c4013802a102c20b9059009a021c14f80730c1e005424384d905ca082402381dd17460474009806d067626840018137081603940b380310191004e00a830b04fe0664009404785ca011a043d059007b075411b81dd007901ce15f82fd05ba1a9c1cf406d930e25ec4bf88e512fa1474013404d881600540b181d50311004e38e81d50e7e121c20b8163009a0224023801302de09fc101850b18520d3c2ac8b1d1179013639f8487154a0764090857b02da0702023c1d503ba28ac0b8403380660d5201ec01502c607540ff8180806730a414e4015808e0052018c0c7018601e40a7809900e1007e2a585f6802b0054018801f0066134c0f6816b034900ce00f8033002a00ec02680fb0062058c04381d502820d5c1b48de7038e111c03983eb08da0b0c2d685af070e0234536857d0b8900ce00f803109c212040ba801506c600ec02680fb03aa0d5c1b481c708da01cc2d6838700661254536401f802a00ec018801f07a2134c0f681a50b46014414183f71ad9007e0368015007601340188133003200f400f8659025a026c19d88e91332268c4cb855f0e52116c3158c5b0b7e155445588b511661acc1be8ac910be20bc2c78405054e1e9a04dc1d50062021c01d80fb02c6354c04d830d024e02ba00fc03d007600640ea816303a2072c1b480eb1786026c19d88e91332268c3158c5b115622d400f88b2813700c407484e1013500f60ea8031010e00ec15f84e1007a04b40aa85370506094408280af9402091c2e982b904d100f601884e103aa021c0b181d1039603ac5e1803d0137314412d858280db0d5c00a404d83fa00560238014804b092c0e9401580da0054012830f009a00c409b80ce802b013400a811907c2058c0ea8141015e026c2d7812707761c5c46f830b02e6102414f80ea82330f841cc860f015f058c1f58141140204646f3406d815e279c4d6833b00d902be026801502fe009418780af0bce0062057c03102c60e6430783eb1bce061c057417f809a00541f0838d07ba006413f8c5f20c9013600a804c82d7132c29885a6823340046a9404d8062058c0ea814103fe08dc026826f04d2120c2a2805f0496091c38b8387011a2e8c20980c7018615f40e04047808e00c2012c031010e009200ac031008e0052012c97f00d9005600a8024820326644d88cd305da0d444bf4015933200c40438014806301bc01840fd820203f40bf4031823208c482c80fb02c607540a0808503a206cc0968173090634ac018415183aa058c10c411993320cf4492410d81660062060c5790b8d0096036830f004a136204dc1d502c607440948647021a0a7a012c02502c600640ea822f08a50136094818f02e500963078231026601b4187816306760d040a0804d0232049c1dd809b004a134c100409b80da0cec1878119030a03a40b1860f0282049c1dd804d05ca088c38e809b1852149445e88c71592217c2b180c10aa2105c28081511346417c2af8e511fbe05a609b834307050546270811d13b10306292871d04a212ec4d181050abe358c2bb8dd681370614074804d02c6183c0a0822303c20f64057827f1346265c060809b036e304c0eb86d304ae2cd204dc1e1024e0eec25d8079020a026a060c1850c1e03040b3814f1826095c369409b8abe0b9438e813300e2023c652809b02121bd4354875d0b7e235c46788d50ffa2a24418885f102e131c3e283ef0b1e073c1be819c82330b9402681630c1e050411181e3025209a413787cb048e017c5d183b700e20234074811902d205ac0a884ad026e01e2100c1ed05ca06145068201060604da118cc7f00d908660e88219025100c601883b68017129c005422f8be6002a116cc69001508ae197800a84531dec0054225886e002a111c4c5001506960d2800a84430dac005402d805a002a10fc3450015086e13a800a802300440054219844a002a10bc5d100150846543800a841327c4005420787ce002a0d4c3cf0015042e085800a806306a400540278062009a05fc0bf001507fe115800a83fb0b6c00541f980621ac20fbc2f1001507ce211800a83df00c41e941eb8c02002a07dc0fb00150796135800a83c7155c005417d82fa002a0efc8cb0015077669e800a83b72a4400541d79742002a0eac60d0015074e486800a83a32a64005416382c6002a0e5c6310015071e329800a837b349400541bb9972002a0d9c9c1001506c6289800a83372db40054195933e002a0c9c35d00150646836800a831f0d6c005418d862a002a0c4cc37001506167c2800a8303249c00541799d7e002a0bacb9f001505ce644800a82e32064005415f9d82002a0aecb790015056e5f4800a82b336040054155984e002a0a9c03119e5052e01887c6828b18d40054141975a002a09fc23f001504ee33f800a82730a6c005412d8d0a) (ReplayFast.packedGroup 6 0x19bc338865f151a14bc05e406798520ed2032c0131326247c22d8d97035619bc1aa40238026007c00380830032043417281bd0046188c7628719115622b45648a89067e24e44978c29015a31b4442850d01f9008e009810d00320b940de80831326188c7628719131222ac56480ad110206440a087131069007e011905900ca007c59240638026006408680a304520b9437d842d0cb5007e00980630d5e187c2ef801f06762664474871908b622ac45a88b31592217c41784c900d1007e00980630daa007c19d8f8c80c7004c07d8019021a028c0314065802625fc472898712f60afc311801f00ca1abc22d85df00ce216444a8de500d3365c36f82cf0ce2197c1668a8d0f0607146be40678026188c472897f159231bc00986af0992116c6cb86df059e19c432f82cd00d21e42032c01301f6054c00c810d00c70b942fe865b0021008e200802309b2016e00985671851008e82c805b00260f6404180630676188c4cc88e914ae265c7188719115622b445a88690fea2b2454488150a1a144429081a70046370c2fb84fb0f06268c403845d07ca07e2031c2dd0902138404885f680bb19bc69a405b9326004c3118719116a217c40a88ad151222ac564871d057e4164614801309c204cc240862311ca25fc07981e10bee17a425c8157173a14342a489ed077e013c15185630c6e0ff4574858c806f00dc08340018026187c39486af041e20ec2ac88b3000220bc10e403586ae25ec01a897c809b004c20b806a809710741ac402f81f6028c2fe80eb013e00ba020c2d10081003e009852b0c3e1c74563820f1076014c0d688ad0cba19b453a80db1736003a01ec2c301c500ee8328018806b381c009402f8e161c4c06e8ce6804b2864580892c802701bc0094015807609fa009c02506c6004c012802f002900c607d81171349005607d801502c607540e38357006a0e1c0188189025a29b429984cb0322104c2458b0d03e500d607d85c5092a132c5364031824e0562017c013004a0da40fe8015000a03ec0b181d50032071c82c8357031204b401789a112f6304c4cb80e10c561c640b081db01ee268a017c65906d2005419d898712fe23944be862b0e320bd41bc88ab15861fd45648065006a0f2403a402580260094017803103aa058c04281290866070c11281f0806b0de40958065078219c4049402f804a00d41b089ad13ce244c00a8a19010a058c0ea8129077e00c432c8351005e27140f8801905ea0de4315871911562b0c3fa806500e900d601280350e3a00c432c803d0a561d144618ac3005e316c00c402f810a058c0ea8129002a0b940c0802f032900f61878015036900d61b08025807a00d401284d9002a004c82c833b03da070c4d0804b0032011e2958c60807b136401a802503aa00540099059067607b44d0852b062621a401d862b003100ee1728207141a07740664035806a009400a8987132614ac00981c3003218ac62d88f9115a25f45448da70bd900d60128993002a261c295897b002607540438c6d117a230c5648ac3067a247c62d801905ca044a012c013004a09fc0e1801906aa009c2f384d8804f03444c94025802609fc82c802709b200f401280a90031009601a8003007a079c0ea82e5075a081c0ee80251bce0eac1d2807f037e06e403885a700f203940a6826f0676061201ac0151649009e0f381d5002a058c4c3897b132625f438e86931142006417283ad040e00944c48475004e22f453286590311009e1bc82f50fea2b2455183470556401433d82770d72052c444402584120e940df8066802700941b18025002600540b181d506a202140188047025219641df8361004e26844d68c011c862482013c1d502c602140948361006210cc1df80150cb22984292874d131e230c62c87e304360bfc18083b71cd6316c2918018804b0094013803b135625ec00a89a118b618ac22d88b7115a05441b48ab114ea083428f80e11c121262013c33b0026009401d80fb002a058c4c3899106d2147c0ea81c70312316c315845b0cb222d4459885f105e016c2c54025802a004c0b181d5004a009c4d089ad12f6147482c8ba30626018c4bd80151342009482c8ba3062601740ea839905ca3a9c37982a10069009e0ea80150026058c26c90590676261c28e804d004e018e6f383eb07320172026c4d9002a0cec4c3851d20b2004c013804d00bb318400c404d83aa0e641728ea70de602d401ac0c10069009e0128ba3009500962c380248027004c1b180130076005400c8027134225ec02689a301de1fba026c015134200ec00c862b18b6116c45b8151156208340c2848903e60bac0314027807600640ea81fd002a0c8419d8989130e25fc472862b18b6116c10988ab116a22cc0a88ac9102a0514093812505960b34440848903e60c244be8379193236347bf40138026009c0ea8047802a058c0ef817d010a092c123812917460edc08a80f503ba017427380890242053a013c0310cb200544c7830503aa058c0428129077e0d4438e86070a3a22f446189b10fc63a7c0f8836101b623644908027124500c604281d08027005403980130062196426c803508a6006201ac11f02760b62018c031002a416426c81d5008e01b419d89a1132e000c22c88a11192230c4d58ab10fc60b9410481dd013200d4070804d16ed00d608e8ba303aa)))) (q (q (ReplayFast.packedGroup 6 0x22ac4598a81105e3ecc1f28d3f19863f946bf86ab0c1216f41b98325055a0eb43e782c9046a1cd2002c019000a060c00c810d001e318c009400f85ca28341b988ab115a2b24544801f1ca9000e000802120b2186400940018012003c00a801b00020cec1d040018046004c271800303da001c26c833b06ae265c394800104f22b1a001c01303da04cc30f86af0e861c74337805d1c3200745678097117a000c165833b1592043c1a08e55199209ec0d681688047015400383550bbe004c38e861f0d5e1c642df8ac710d222ac45681ad0a3214b40808a890ad2367c428401b801e149c00a800f0012006c0548130803b004c357871d0cde01745ca844d117a16a45648cca80370d542ef8015001e006c14e871d0026298c29584b480370d542ef8015001e0a7400980090106004c38e848109be187c35785bf14c6156428684db07f2252c05c8102802b004c0048019000a006c01080230032001408682e5000e005400e801303da0b941d6810d000e03fc02f820709c6001401c80510b4e087c67e85750d85007600986230e3200744d888aa8047274c5128623021a0b9400e40218032002408690590216004c2ff813b06dd007638c88ad151222ac564871d1ec22e546e184270cb21bcc35485bf0ebe13c40d689808037004c00c86230e3222d440a818d03260efc22683fd009e04fa007c0130012262400d8021001e008c003801d1dba00d200ec0130c460072011c0130d5e188c4c4897f0012247c00e835712fa1ca4011898701b2318c56385bf115a22cc56181ad14ea20bc31d8cdf19b600be0258850804703ec26f83d1126212044a584b702aa02ec081401d91ca00744c9400f8026002401089890036177c4c9871d001e2b1c003897b06f20d4a007c0130012177c4c9871d0106247c107800f0ab214544c340218026262400d862311ca0da44c98355003b004c337871d039a2b1c107805305960b340d684f10cfa3f0a00dc019021a006c0098005132600746318007002a22ac456897b12fa2b24544867b003f1aa42c9401d802600144c986230e3222b45448a3112f6042c5ca865906dd006e009801905ca001408686230106035c0c681ff15c20efc35483550036001c50682170485006e4c9871d123e1c642df88ad0ab229d428a898701b2275a005c377022206ba004c009000e002400f801d00160da400d81c901f60e4c2e28559002635f44a3885c803b004c004800b000e20ec4568a89004600741da90650bda30ac198401d8046002c004800704fe0d5419f859f12710026009801f005e177c07d800b0c3e0084031813306d20d5c22d8c5b115a22d44598ac314ea217c4178043059e0cec4cb863b00660e5c1c3808f00be07a4004851f01c216440e2849c8013004c4cb801d0112316c561863b0c3e116c459882f059e04cc4558043116a217c40a8bbb0106043c004804513460f9420780571b150116270848120d206140228882803b316c45a8815116e2ac400e821516ed00ce0098c5b116a20541d8885f115a29d44558bbb0066268c5c983e500ca00fc61a884a80cb004c45a885f102a116c30f803313460f9401f81f880c7029c0174045994e099a010c013003e00bc005836920b20d5c4be813308b625ec47285df0c3e1b5462d88ab116a22cc56187eb1776205442f882f0c760b3c0318397070e0e54047805f03d201144c483f709ce103c6c583e5091e008402bcc3500ae07bc3cd8a4f038a1582022c01312f60d5c4be82f506d203ec02289870a3e162c2ac85c7046628ec20684170aa50116044897b0012138402281270161018e00988b510be20544568a7511562a045dd845b06d223940198989081e362c1f28021186a00fc0f7851f070a110a01fc013116620bc45a885f102a116c30f8421149e1064370403381f6048c2e283ad0ab20352017c00b003e008c82c8133008600bc1aa84d90676228413f8996805f004c62d88b5102a0ec442f88ad151222ac540845b0c3e0ed42928db11b3e36d4825808b0b22162c39a86fd038a213c3c1856b054a3582011c00b1326316c4568a890046228483280d280470d542928b3b06a5002e011801f01f60064114802f0bf6140411480a306d2002c008842d02ed00be03180238046001c011801f0032004c08682e5005e19842b78ba2805f004c08682e5075a19842ae82428047004c00f9059005e00640118623053a1494825871918ae1c6c45a86590bf6217c00885591c0500be82c8019003e0e4c08682e5075a143c0c540238026264c48f86230e3222b445a8a8910be30ac6ca897d0ab204f200fc0130046007c357861f107622ac45a88b315022b2440a885f105e3ecc2ef80130d5e132422d8d97007e1b7c16786710cbe0b343c88783151a067c6be401f804600cc00f8023014e00640a98369005e247c019c00700c500be0098c63116a217c1f9844d0021008e017801f000e13640118012805f004c00f802f0c460a7428e8868805f004c00f8993004714741b6401f803e0c7c011810f0982008e00f80070046007c0528032801703ec00c810d04520884005802e8067247c09a80fb003204340a98229005e027c0054023803e001c0198023098100ce009801f000e1abc30f883b115622b445a88b315022b24544881510be20bc7d984c900ca019c01984ed08b6365c16582cd007e) (ReplayFast.packedGroup 5 0x97410540058026002c041801b003e0004042836106c607b411580050b12004436a8015072a0e9c1338253004617ac20b82048047004c0008589010a00541d3826706c2020c1b181ed0456001429e85c68043000400f8085045602741b081f1008e0042005c01f0002006c0068363002600040f8801106c20d4430f891313ce271422d82f5004228941f280950016008c48c84e70a3e1c6423a817b116a22cc421838710be20bc2ad803f01160b3c3c14023800202141b0817d00221b5407c88e7174e0c74446870f00f606c402684ff0aa10086009845b010a187c25f815d1232147c38c88ab115a22d44598ac314ea217c417863b070a022c2c58591059e068424e867d0896037c42b87810ad616f423b84f51545003600f801100020d842928c610019007e00080210286007c010c0130042188c3a1801b00020c3c5048351132e300482581f11142000c4d540218042000403e8001067a0d4449140218036006401080038002021408682e5032a000c03b83ad01020524030802d0639000e1d480028043004c00c86230e3222ac5408013000202141b0810d01e21bf4825401b8042006c011800106c6004c000835103460ffc4e240238002006c0a140218022006c01081430001008600d801f80020d8c530401b8036004400ec0a90019006e00d8001003a0d4403e8996803b004c00083510e3a0ffc097401b801e000400c8085021a085c0af82e5032a005c179802b005a084200bc03d00250046009800102fa021400c810d03ca08b40948181076e03e405f82ff0351003e02d8008801b07c4000400986c20002002c45709c6169c4a28c4918e900060028007002600240008005001a003c36a81ed002e0e5c1c3839509b200a41b480fb002205ec0248757087628ec2cc85c6802f004c00786d503da0b541d6401583da005a008c013006203ec041819708ae138c5ce85e1046641a401b805902f100360048005000200340078011002a0e342f340158026187c0f680c48023004c0f68083062608dc1d6838706760044087400f83da043400c8003187d0036006897b0e86003c0138015071a04da00ac0130daa188c0f6808317720eb416480890ae6141c2d882e713121aa426983e50c8a261c5598898801f004c4bd8355046e07fc2f6897d001e318a008c19705a5003e17a81ed115622b43f58a8901622cf42698986801b26440f6810d05ca000c506400580020024002905900820aec00680fb163e04da002c00900021d0c82c82e9000900361c9823705a20eb2002d0590012000415d400385ca0e1c23580110df200341e240018012000400180050026187c35781ed1076)) (q (ReplayFast.packedGroup 4 0x1124416903a80230034002800b002a000400b819b015603b4446400d802a003c1af8011001a004c00a800f000200140f8836306a200240cd801913ce28644e280cb0d5e18843948719158e16fc45588ad11662b0c1be8c4714ea20bc31d8cdf088200ba008c013002a000400283630c460034520801112162892008c0150021005e0028e4f000100560028007002a00040018361002e0274295801918c207c200dc01308ae11842d88541058617aa00bc01500060014000835103e2066c055801911423552001c00f0005005600e800d0031003e00280070026003c00a8009000a000417d8393066a07c41b189390c46066c055801701720064446845b1c9e10940124015800a003c1c98015002f000400282e5032a066c0a483ac802b004c00081f10c461c644568a8900760022007c00f000e0012007c00f001a0064009861f001200041b189390736116c008842501390046000800505f620d4040819b06a202141b181f10902393c076888d048a07d411381ba801b00040028085042e057c17280b3032a066c00b802b0df2028403040038daa000a002c005001626b4006802080170d8c00040058002007c0be8351010a006c00581ed03e208ac1b18021000a1c2c38785410a8a3a1c67e888d0302056c00883ad070e119c2d640118566) (q (ReplayFast.packedGroup 1 0xd7c00683930006002419a833300160d4408482390036244c5208a25138a18841f28493016e20cc008809d01b611d45888afb17aa338442283c90a2e) (ReplayFast.packedGroup 0 0x140038013002a003c000800505f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446896 : (runProg 6 (evenMask 217) (s2446896,get4 s2446896 0) p2446896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h58 h59 h60 h64 h84 h92 h94 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446896 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4123,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 Z1879 37),Z2601⟩,⟨⟨(R u71 Z321 71),Z3805,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1073 u69 69),(R u121 Z2093 121),Z2781⟩,⟨⟨Z486,Z3924,Z486,Z486⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R u57 Z2925 57)⟩,⟨⟨Z663,Z4021,Z663,Z663⟩,Z1572,Z2430,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z4142,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u37 Z1908 37),(R u36 Z2653 36)⟩,⟨⟨(R u71 Z367 71),Z3835,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1125,Z2144,Z2802⟩,⟨⟨Z526,Z3943,Z526,Z526⟩,(R u28 Z1347 28),Z2343,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z714 7),Z4041,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1597,Z2474,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3718,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z4163,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u37 (R u7 Z1973 7) 37),(R u37 Z2716 37)⟩,⟨⟨(R u65 Z424 65),Z3875,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1172 71),(R (R Z2191 u44 44) u59 59),Z2834⟩,⟨⟨Z576,Z3963,Z576,Z576⟩,(R (R u28 (R Z1415 u20 20) 28) u32 32),Z2369,Z3155⟩,⟨⟨Z754,Z4060,Z754,Z754⟩,(R u36 Z1723 36),(R u121 Z2516 121),Z3469⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3763,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u84 Z1008 84),Z2031,Z2758⟩,⟨⟨Z459,Z3901,Z459,Z459⟩,Z1224,Z2253,(R Z2885 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4001,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 (R u94 Z1538 94) 96),Z2389,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u96 Z796 96),Z4094,(R u96 Z796 96),(R u96 Z796 96)⟩,Z1763,(R Z2566 u58 58),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4129,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u101 Z1890 101),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z331 71),Z3820,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1083,(R u121 Z2106 121),Z2788⟩,⟨⟨Z493,Z3928,Z493,Z493⟩,(R u121 Z1279 121),(R u101 Z2316 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z677 u30 30),Z4026,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u96 Z1581 96),Z2444,Z3328⟩⟩,⟨⟨⟨Z61,Z3689,Z61,Z61⟩,⟨(R u84 Z902 84),Z4147,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1931,(R u60 (R u36 Z2661 36) 60)⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,(R u7 Z1139 7),Z2150,Z2806⟩,⟨⟨Z538,Z3949,Z538,Z538⟩,Z1378,Z2347,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z722 7),Z4045,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u96 (R u94 Z1635 94) 96),Z2483,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3724,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z948 84),(R u101 (R u71 Z1999 71) 101),(R u101 Z2732 101)⟩,⟨⟨Z436,Z3879,Z436,Z436⟩,Z1182,Z2198,Z2841⟩,⟨⟨Z583,Z3969,Z583,Z583⟩,(R Z1470 u30 30),Z2373,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z771,Z4081,Z771,Z771⟩,(R u36 Z1727 36),(R u121 Z2529 121),Z3486⟩⟩,⟨⟨⟨Z267,Z3776,Z267,Z267⟩,(R (R u84 Z1018 84) u92 92),Z2053,Z2765⟩,⟨⟨Z470,Z3905,Z470,Z470⟩,(R u96 Z1228 96),(R (R Z2273 u100 100) u124 124),Z2895⟩,⟨⟨Z637,Z4007,Z637,Z637⟩,(R u96 (R u94 Z1542 94) 96),Z2404,Z3253⟩,⟨⟨(R u96 Z801 96),Z4100,(R u96 Z801 96),(R u96 Z801 96)⟩,(R Z1813 u100 100),Z2579,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,Z4133,Z871,Z871⟩,(R u101 Z1896 101),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z340 7),Z3824,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1100 u30 30),Z2122,Z2793⟩,⟨⟨Z512,Z3932,Z512,Z512⟩,(R u28 Z1290 28),Z2332,(R u121 Z2942 121)⟩,⟨⟨(R u94 Z695 94),Z4030,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u96 Z1585 96),(R (R Z2461 u44 44) u64 64),Z3336⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),Z4152,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u101 Z1936 101),(R u84 Z2680 84)⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1149 7),Z2158,Z2813⟩,⟨⟨Z545,Z3953,Z545,Z545⟩,(R Z1388 u92 92),Z2356,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z736 71),Z4051,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2487 u128 128),Z3430⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3754,(R u36 Z154 36),(R u36 Z154 36)⟩,Z961,(R u36 Z2023 36),(R u101 Z2740 101)⟩,⟨⟨Z446,Z3883,Z446,Z446⟩,(R (R Z1207 u20 20) u32 32),Z2209,Z2856⟩,⟨⟨(R Z595 u92 92),Z3973,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u96 (R u94 Z1527 94) 96),Z2378,(R u94 Z3193 94)⟩,⟨⟨(R Z783 u32 32),Z4086,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1732,Z2544,Z3501⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3783,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1023,(R Z2060 u100 100),Z2769⟩,⟨⟨Z478,Z3913,Z478,Z478⟩,(R u57 Z1244 57),(R u37 Z2278 37),(R Z2906 u128 128)⟩,⟨⟨(R Z646 u69 69),Z4011,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u94 Z1551 94),Z2412,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z806,Z4115,Z806,Z806⟩,(R u36 Z1830 36),(R Z2588 u122 122),Z3583⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z883,Z4138,Z883,Z883⟩,(R u101 (R Z1904 u69 69) 101),Z2648⟩,⟨⟨(R u71 Z361 71),Z3828,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u94 Z1117 94),(R (R Z2140 u44 44) u58 58),Z2797⟩,⟨⟨Z520,Z3938,Z520,Z520⟩,(R u94 Z1320 94),Z2339,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z700,Z4036,Z700,Z700⟩,Z1590,Z2466,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z4157,Z917,Z917⟩,(R u101 Z1940 101),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z415 65),Z3866,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R Z2167 u122 122),Z2829⟩,⟨⟨(R u28 Z563 28),Z3958,(R u28 Z563 28),(R u28 Z563 28)⟩,(R (R Z1392 u92 92) u123 123),Z2362,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z745 71),Z4056,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2497 57),Z3449⟩⟩,⟨⟨⟨Z178,Z3758,Z178,Z178⟩,(R u84 Z1000 84),Z2027,Z2753⟩,⟨⟨Z452,Z3895,Z452,Z452⟩,(R u96 Z1217 96),(R Z2220 u123 123),(R Z2880 u64 64)⟩,⟨⟨Z599,Z3978,Z599,Z599⟩,(R u94 Z1531 94),Z2382,Z3211⟩,⟨⟨(R u96 Z790 96),Z4090,(R u96 Z790 96),(R u96 Z790 96)⟩,Z1757,Z2560,Z3534⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3789,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1046 u5 5),(R u57 Z2074 57),Z2773⟩,⟨⟨Z482,Z3920,Z482,Z482⟩,(R u57 Z1254 57),(R u37 Z2290 37),(R Z2910 u128 128)⟩,⟨⟨Z656,Z4016,Z656,Z656⟩,Z1566,Z2420,Z3317⟩,⟨⟨(R u1 Z830 1),Z4119,(R u1 Z830 1),(R u1 Z830 1)⟩,(R (R u36 Z1842 36) u44 44),(R Z2593 u122 122),Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4124,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 Z1880 37),(R Z2615 u59 59)⟩,⟨⟨(R u71 Z327 71),Z3806,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1074 u69 69),(R u121 Z2096 121),Z2783⟩,⟨⟨Z487,Z3925,Z487,Z487⟩,(R u121 Z1274 121),(R u101 Z2307 101),(R u57 Z2926 57)⟩,⟨⟨Z670,Z4023,Z670,Z670⟩,(R Z1574 u32 32),Z2432,Z3324⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3674,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),Z4143,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u37 Z1910 37),(R u60 (R u36 Z2655 36) 60)⟩,⟨⟨(R u71 Z368 71),Z3837,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1129,Z2145,Z2803⟩,⟨⟨Z529,Z3944,Z529,Z529⟩,(R u28 Z1349 28),Z2344,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z716 7),Z4042,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1598,Z2476,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),Z4164,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u37 (R u7 Z1974 7) 37),(R u37 Z2719 37)⟩,⟨⟨(R u65 Z427 65),Z3876,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1174 71),(R (R Z2193 u44 44) u59 59),Z2836⟩,⟨⟨Z577,Z3964,Z577,Z577⟩,Z1447,Z2370,Z3158⟩,⟨⟨Z758,Z4061,Z758,Z758⟩,(R u36 Z1724 36),(R u121 Z2519 121),Z3472⟩⟩,⟨⟨⟨Z247,Z3767,Z247,Z247⟩,(R u84 Z1009 84),Z2035,Z2760⟩,⟨⟨Z460,Z3902,Z460,Z460⟩,(R u96 (R u84 Z1225 84) 96),Z2256,Z2886⟩,⟨⟨(R Z625 u5 5),Z4003,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u96 (R u94 Z1539 94) 96),Z2392,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u96 Z798 96),Z4095,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1765,(R Z2567 u58 58),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,Z4130,Z859,Z859⟩,(R u101 Z1891 101),Z2627⟩,⟨⟨(R u71 Z332 71),Z3821,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1089,(R u121 Z2109 121),Z2790⟩,⟨⟨Z497,Z3929,Z497,Z497⟩,(R u121 Z1280 121),Z2325,(R u121 Z2939 121)⟩,⟨⟨(R Z678 u30 30),Z4027,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u96 Z1582 96),(R (R Z2456 u44 44) u64 64),Z3331⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),Z4148,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 Z1932 101),(R u60 (R u36 Z2664 36) 60)⟩,⟨⟨Z387,Z3858,Z387,Z387⟩,(R u7 Z1145 7),Z2152,Z2807⟩,⟨⟨Z540,Z3950,Z540,Z540⟩,Z1379,Z2348,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z723 7),Z4046,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u96 (R u94 Z1646 94) 96),(R Z2484 u128 128),Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3733,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z950 84),(R u101 (R u71 Z2000 71) 101),(R u101 Z2734 101)⟩,⟨⟨Z440,Z3880,Z440,Z440⟩,Z1186,Z2201,Z2843⟩,⟨⟨Z585,Z3970,Z585,Z585⟩,(R Z1471 u30 30),Z2374,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z773,Z4083,Z773,Z773⟩,(R u36 Z1728 36),(R u121 Z2532 121),Z3495⟩⟩,⟨⟨⟨Z288,Z3778,Z288,Z288⟩,(R (R u84 Z1020 84) u92 92),Z2057,Z2766⟩,⟨⟨Z472,Z3906,Z472,Z472⟩,Z1235,(R (R Z2274 u100 100) u124 124),Z2897⟩,⟨⟨Z638,Z4008,Z638,Z638⟩,(R u94 Z1543 94),Z2408,Z3257⟩,⟨⟨Z802,Z4101,Z802,Z802⟩,(R Z1814 u100 100),Z2580,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3656,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z4134,Z873,Z873⟩,(R u101 Z1898 101),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z341 7),Z3825,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1101 u30 30),Z2126,Z2794⟩,⟨⟨Z514,Z3935,Z514,Z514⟩,(R u28 Z1291 28),Z2333,(R u121 Z2943 121)⟩,⟨⟨Z696,Z4032,Z696,Z696⟩,(R u96 Z1586 96),Z2462,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,Z4153,Z908,Z908⟩,(R u101 Z1937 101),(R u84 Z2686 84)⟩,⟨⟨(R u1 Z401 1),Z3862,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1158 71),Z2161,Z2815⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,(R (R Z1389 u92 92) u123 123),Z2358,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z739 71),Z4052,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2488,Z3439⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3755,(R u36 Z156 36),(R u36 Z156 36)⟩,Z969,(R u36 Z2024 36),(R u101 Z2742 101)⟩,⟨⟨Z447,Z3884,Z447,Z447⟩,Z1212,Z2214,Z2858⟩,⟨⟨(R Z596 u92 92),Z3974,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u96 (R u94 Z1528 94) 96),Z2379,(R u94 Z3194 94)⟩,⟨⟨Z785,Z4087,Z785,Z785⟩,Z1737,Z2545,Z3506⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3784,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1025,Z2064,Z2770⟩,⟨⟨Z479,Z3914,Z479,Z479⟩,(R u57 Z1245 57),(R u37 Z2281 37),(R Z2907 u128 128)⟩,⟨⟨(R Z649 u69 69),Z4012,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1553,Z2414,(R Z3261 u128 128)⟩,⟨⟨Z811,Z4116,Z811,Z811⟩,(R u36 Z1837 36),(R Z2589 u122 122),Z3586⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨Z884,Z4139,Z884,Z884⟩,Z1905,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z364 71),Z3829,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u94 Z1119 94),(R (R Z2141 u44 44) u58 58),Z2798⟩,⟨⟨Z522,Z3939,Z522,Z522⟩,(R u94 Z1331 94),Z2340,Z3105⟩,⟨⟨Z705,Z4037,Z705,Z705⟩,Z1592,Z2468,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z4158,Z932,Z932⟩,(R u101 Z1941 101),(R u37 Z2706 37)⟩,⟨⟨(R u65 Z418 65),Z3868,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),(R Z2168 u122 122),Z2830⟩,⟨⟨(R Z568 u44 44),Z3959,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u60 (R u28 Z1398 28) 60),Z2366,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z748 71),Z4057,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2499 57),Z3454⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3759,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1002 84),(R u36 Z2028 36),Z2754⟩,⟨⟨Z453,Z3896,Z453,Z453⟩,(R u96 (R u84 Z1219 84) 96),(R Z2221 u123 123),(R Z2881 u64 64)⟩,⟨⟨Z602,Z3979,Z602,Z602⟩,(R u94 Z1532 94),Z2383,Z3231⟩,⟨⟨Z791,Z4091,Z791,Z791⟩,Z1758,(R Z2562 u58 58),Z3545⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3791,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1062,(R u57 Z2076 57),Z2776⟩,⟨⟨Z483,Z3921,Z483,Z483⟩,(R u121 Z1265 121),(R u37 Z2291 37),(R Z2911 u128 128)⟩,⟨⟨Z657,Z4017,Z657,Z657⟩,Z1568,Z2421,Z3318⟩,⟨⟨Z833,Z4120,Z833,Z833⟩,(R (R u36 Z1843 36) u44 44),Z2594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3620,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z851 65),Z4125,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 (R Z1888 u5 5) 37),(R Z2616 u59 59)⟩,⟨⟨(R u71 Z328 71),Z3811,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1075 u69 69),(R u121 Z2100 121),Z2784⟩,⟨⟨Z488,Z3926,Z488,Z488⟩,(R u121 Z1276 121),(R u101 Z2310 101),(R u57 Z2927 57)⟩,⟨⟨(R Z673 u30 30),Z4024,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1578 u32 32),Z2434,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z899,Z4145,Z899,Z899⟩,(R u37 Z1911 37),(R u60 Z2658 60)⟩,⟨⟨(R u71 Z369 71),Z3839,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1135 7),Z2147,Z2804⟩,⟨⟨Z531,Z3946,Z531,Z531⟩,Z1358,Z2345,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z719 7),Z4043,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1605,Z2479,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3721,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z4167,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u101 (R u71 Z1988 71) 101),Z2722⟩,⟨⟨(R u65 Z428 65),Z3877,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1175 71),(R (R Z2194 u44 44) u59 59),Z2837⟩,⟨⟨Z579,Z3966,Z579,Z579⟩,(R Z1468 u30 30),Z2371,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z762,Z4063,Z762,Z762⟩,(R u36 Z1725 36),(R u121 Z2523 121),Z3475⟩⟩,⟨⟨⟨Z261,Z3769,Z261,Z261⟩,(R u84 Z1012 84),Z2051,Z2762⟩,⟨⟨Z467,Z3903,Z467,Z467⟩,(R u96 (R u84 Z1226 84) 96),Z2262,Z2888⟩,⟨⟨Z626,Z4004,Z626,Z626⟩,(R u96 (R u94 Z1540 94) 96),Z2394,(R Z3237 u59 59)⟩,⟨⟨Z799,Z4096,Z799,Z799⟩,(R u36 Z1773 36),Z2573,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,Z4131,Z864,Z864⟩,(R u101 Z1892 101),(R Z2641 u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3822,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1095,Z2112,Z2791⟩,⟨⟨Z503,Z3930,Z503,Z503⟩,Z1282,Z2329,(R u121 Z2940 121)⟩,⟨⟨(R u94 Z688 94),Z4028,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u96 Z1583 96),(R (R Z2458 u44 44) u64 64),Z3333⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z4149,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1933 101),Z2674⟩,⟨⟨(R u1 Z389 1),Z3859,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1146 7),Z2154,Z2808⟩,⟨⟨Z541,Z3951,Z541,Z541⟩,Z1381,Z2349,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z725 7),Z4048,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2485 u128 128),Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3742,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z952 84),Z2011,(R u101 Z2736 101)⟩,⟨⟨Z441,Z3881,Z441,Z441⟩,Z1198,Z2203,Z2850⟩,⟨⟨Z587,Z3971,Z587,Z587⟩,(R Z1472 u30 30),Z2376,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z776,Z4084,Z776,Z776⟩,Z1729,Z2537,Z3498⟩⟩,⟨⟨⟨Z289,Z3780,Z289,Z289⟩,(R (R u84 Z1021 84) u92 92),(R Z2058 u100 100),Z2767⟩,⟨⟨Z476,Z3907,Z476,Z476⟩,(R u57 Z1239 57),(R (R Z2275 u100 100) u124 124),Z2898⟩,⟨⟨Z641,Z4009,Z641,Z641⟩,(R u94 Z1544 94),Z2409,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u96 Z803 96),Z4102,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u36 Z1819 36),Z2583,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3658,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z881,Z4135,Z881,Z881⟩,(R u101 Z1899 101),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z343 7),Z3826,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1102 u30 30),Z2135,Z2795⟩,⟨⟨Z515,Z3936,Z515,Z515⟩,(R u28 Z1302 28),Z2335,(R u121 Z2944 121)⟩,⟨⟨(R u94 Z697 94),Z4033,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u96 Z1588 96),Z2463,Z3338⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z4154,Z910,Z910⟩,(R u101 Z1938 101),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨(R u1 Z405 1),Z3863,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1161 71),(R Z2164 u122 122),Z2817⟩,⟨⟨(R u28 Z552 28),Z3955,(R u28 Z552 28),(R u28 Z552 28)⟩,(R (R Z1390 u92 92) u123 123),Z2359,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z740 71),Z4054,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2490 57),Z3443⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3756,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u84 Z997 84),Z2025,(R u101 Z2746 101)⟩,⟨⟨Z450,Z3885,Z450,Z450⟩,(R u96 (R u84 Z1213 84) 96),(R Z2217 u123 123),Z2859⟩,⟨⟨(R Z597 u92 92),Z3975,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 (R u94 Z1529 94) 96),Z2380,(R u94 Z3204 94)⟩,⟨⟨(R u96 Z787 96),Z4088,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1755,Z2551,Z3519⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3786,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1028,(R u57 Z2067 57),Z2771⟩,⟨⟨Z480,Z3917,Z480,Z480⟩,(R u57 Z1248 57),(R u37 Z2284 37),Z2908⟩,⟨⟨(R Z651 u69 69),Z4013,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1564,Z2415,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u1 Z821 1),Z4117,(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R u36 Z1839 36) u44 44),(R Z2591 u122 122),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z4140,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u37 Z1906 37),(R u36 Z2650 36)⟩,⟨⟨(R u71 Z365 71),Z3830,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u94 Z1120 94),(R Z2142 u58 58),Z2799⟩,⟨⟨Z523,Z3941,Z523,Z523⟩,(R (R Z1338 u92 92) u122 122),Z2341,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z707 7),Z4039,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1594,Z2470,Z3353⟩⟩,⟨⟨⟨Z87,Z3715,Z87,Z87⟩,⟨Z935,Z4160,Z935,Z935⟩,(R u37 (R u7 Z1962 7) 37),(R u37 Z2710 37)⟩,⟨⟨(R u65 Z421 65),Z3873,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1169 71),(R Z2169 u122 122),Z2832⟩,⟨⟨Z573,Z3961,Z573,Z573⟩,(R u60 (R u28 Z1404 28) 60),Z2367,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z749 71),Z4058,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2503 57),Z3458⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3760,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1003 84),(R u36 Z2029 36),Z2755⟩,⟨⟨Z457,Z3897,Z457,Z457⟩,(R u84 Z1221 84),(R Z2222 u123 123),Z2882⟩,⟨⟨Z605,Z3999,Z605,Z605⟩,(R u94 Z1534 94),Z2385,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u96 Z794 96),Z4092,(R u96 Z794 96),(R u96 Z794 96)⟩,(R Z1760 u100 100),(R Z2563 u58 58),Z3550⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3792,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1070 u69 69),(R u57 Z2080 57),Z2778⟩,⟨⟨Z484,Z3922,Z484,Z484⟩,(R u121 Z1268 121),(R u37 Z2294 37),(R u57 Z2923 57)⟩,⟨⟨Z659,Z4018,Z659,Z659⟩,Z1569,Z2424,Z3319⟩,⟨⟨(R u65 Z840 65),Z4121,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R u36 Z1844 36) u44 44),Z2595,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4128,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 Z1889 101),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z330 71),Z3816,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,(R u121 Z2102 121),Z2786⟩,⟨⟨Z491,Z3927,Z491,Z491⟩,(R u121 Z1277 121),(R u101 Z2313 101),(R u57 Z2928 57)⟩,⟨⟨(R Z675 u30 30),Z4025,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u96 Z1580 96),Z2435,Z3327⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),Z4146,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u37 Z1913 37),(R u36 Z2659 36)⟩,⟨⟨(R u71 Z370 71),Z3840,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1137 7),Z2148,Z2805⟩,⟨⟨Z535,Z3947,Z535,Z535⟩,(R Z1367 u59 59),Z2346,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z720 7),Z4044,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u96 (R u94 Z1634 94) 96),(R Z2482 u128 128),Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z947 84),(R u101 (R u71 Z1997 71) 101),(R u101 Z2729 101)⟩,⟨⟨(R u65 Z430 65),Z3878,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1177,(R (R Z2195 u44 44) u59 59),Z2839⟩,⟨⟨Z581,Z3967,Z581,Z581⟩,(R Z1469 u30 30),Z2372,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z765,Z4064,Z765,Z765⟩,(R u36 Z1726 36),(R u121 Z2525 121),Z3479⟩⟩,⟨⟨⟨Z264,Z3775,Z264,Z264⟩,(R (R u84 Z1017 84) u92 92),Z2052,Z2764⟩,⟨⟨Z469,Z3904,Z469,Z469⟩,(R u84 Z1227 84),(R (R Z2270 u100 100) u124 124),Z2889⟩,⟨⟨Z632,Z4006,Z632,Z632⟩,(R u96 (R u94 Z1541 94) 96),Z2401,Z3252⟩,⟨⟨(R u96 Z800 96),Z4099,(R u96 Z800 96),(R u96 Z800 96)⟩,Z1791,Z2574,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z4132,Z869,Z869⟩,(R u101 Z1895 101),(R Z2642 u123 123)⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,(R Z1098 u30 30),Z2117,Z2792⟩,⟨⟨Z509,Z3931,Z509,Z509⟩,Z1288,Z2330,(R u121 Z2941 121)⟩,⟨⟨(R u94 Z694 94),Z4029,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u96 Z1584 96),(R (R Z2460 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z4151,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1934 101),(R u84 Z2677 84)⟩,⟨⟨(R u1 Z396 1),Z3860,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1148 7),Z2156,Z2811⟩,⟨⟨Z544,Z3952,Z544,Z544⟩,Z1384,Z2354,(R u121 Z3132 121)⟩,⟨⟨Z728,Z4049,Z728,Z728⟩,(R u37 (R u1 Z1666 1) 37),(R Z2486 u128 128),Z3424⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,Z958,(R u36 Z2022 36),(R u101 Z2738 101)⟩,⟨⟨Z444,Z3882,Z444,Z444⟩,(R (R Z1203 u20 20) u32 32),Z2205,Z2855⟩,⟨⟨(R Z593 u92 92),Z3972,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1499,Z2377,Z3192⟩,⟨⟨(R Z779 u32 32),Z4085,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1730,Z2541,Z3500⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3782,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R u84 Z1022 84) u92 92),(R Z2059 u100 100),Z2768⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,(R u57 Z1242 57),Z2276,Z2901⟩,⟨⟨Z644,Z4010,Z644,Z644⟩,(R u94 Z1545 94),Z2411,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u96 Z804 96),Z4114,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u36 Z1824 36),Z2586,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z4136,Z882,Z882⟩,(R u101 Z1901 101),Z2647⟩,⟨⟨(R u7 Z344 7),Z3827,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1107 94),(R (R Z2138 u44 44) u58 58),Z2796⟩,⟨⟨Z519,Z3937,Z519,Z519⟩,(R (R Z1313 u30 30) u58 58),Z2336,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u94 Z698 94),Z4034,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u96 Z1589 96),Z2465,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z4156,Z915,Z915⟩,(R u101 Z1939 101),Z2700⟩,⟨⟨Z410,Z3864,Z410,Z410⟩,(R u71 Z1163 71),(R Z2166 u122 122),Z2824⟩,⟨⟨(R u28 Z554 28),Z3956,(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1391 u92 92) u123 123),Z2361,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z742 71),Z4055,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2493 57),Z3445⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3757,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z999 84),Z2026,Z2748⟩,⟨⟨Z451,Z3886,Z451,Z451⟩,(R u84 Z1215 84),(R Z2219 u123 123),Z2862⟩,⟨⟨(R Z598 u92 92),Z3976,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 (R u94 Z1530 94) 96),Z2381,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z788,Z4089,Z788,Z788⟩,Z1756,Z2557,Z3525⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3787,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1032,(R u57 Z2070 57),Z2772⟩,⟨⟨Z481,Z3919,Z481,Z481⟩,(R u57 Z1253 57),(R u37 Z2285 37),(R Z2909 u128 128)⟩,⟨⟨Z652,Z4015,Z652,Z652⟩,Z1565,Z2418,(R Z3263 u123 123)⟩,⟨⟨(R u1 Z823 1),Z4118,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R u36 Z1840 36) u44 44),(R Z2592 u122 122),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3668,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z4141,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u37 Z1907 37),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z366 71),Z3833,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 Z1122 94),(R (R Z2143 u44 44) u58 58),Z2801⟩,⟨⟨Z525,Z3942,Z525,Z525⟩,Z1341,Z2342,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z713 7),Z4040,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1595,Z2472,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3716,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z4161,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u37 (R u7 Z1971 7) 37),(R u37 Z2712 37)⟩,⟨⟨(R u65 Z422 65),Z3874,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1171 71),Z2170,Z2833⟩,⟨⟨Z574,Z3962,Z574,Z574⟩,(R u60 (R u28 Z1410 28) 60),Z2368,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z751 71),Z4059,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1712,Z2511,Z3463⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3762,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1006 84),(R u36 Z2030 36),Z2757⟩,⟨⟨Z458,Z3898,Z458,Z458⟩,(R u96 Z1223 96),Z2250,(R Z2884 u64 64)⟩,⟨⟨Z609,Z4000,Z609,Z609⟩,(R u96 (R u94 Z1537 94) 96),Z2388,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z795,Z4093,Z795,Z795⟩,(R Z1761 u100 100),(R Z2565 u58 58),Z3563⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3801,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),Z2086,Z2780⟩,⟨⟨Z485,Z3923,Z485,Z485⟩,(R u121 Z1270 121),Z2299,(R u57 Z2924 57)⟩,⟨⟨Z661,Z4020,Z661,Z661⟩,Z1571,Z2427,Z3321⟩,⟨⟨(R u65 Z845 65),Z4122,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 Z1873 37),Z2600,Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446896 ok2446896)
