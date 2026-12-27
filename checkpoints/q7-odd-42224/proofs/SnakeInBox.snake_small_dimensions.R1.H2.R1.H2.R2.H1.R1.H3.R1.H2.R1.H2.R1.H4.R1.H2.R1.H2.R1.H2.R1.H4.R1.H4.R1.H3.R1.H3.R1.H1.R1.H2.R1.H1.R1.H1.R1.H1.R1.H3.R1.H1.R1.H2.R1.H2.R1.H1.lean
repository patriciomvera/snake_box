import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543969816) (lf 155653) (lf 155653)) (lf 6778298373) (lf 14027432077) (lf 16846282987)) (node (node (lf 918820095555379332) (lf 15436529766) (lf 918820095555379332) (lf 918820095555379332)) (lf 1433647) (lf 531476438915268630) (lf 4169459615997977296944)) (node (node (lf 1252047977422446610) (lf 138553901154406) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 1107989974220161190) (lf 69825498701855) (lf 563017030879117372)) (node (lf 10805829783) (lf 6778626117) (lf 8707908163813707907236) (lf 3326251))) (node (node (node (lf 2483200005) (lf 12215091228) (lf 2483200005) (lf 2483200005)) (lf 1324083581899038754) (lf 1712209) (lf 13429788193594314358860)) (node (node (lf 927837191354318982) (lf 1597519) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 123159866572952) (lf 811091)) (node (lf 17593863929864) (lf 1024061) (lf 9371954918371161129118) (lf 140203773386943)) (node (lf 35736342732817) (lf 8486430125394151096454) (lf 8781695141208057757862) (lf 3244363))) (node (node (node (lf 1368199) (lf 13087604776) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 123709085556881) (lf 139104127393965)) (node (node (lf 14027202705) (lf 138551887888456) (lf 14027202705) (lf 14027202705)) (lf 97318524526761) (lf 6510321755) (lf 974935)) (node (lf 6107160603) (lf 140200686117047) (lf 1013431976714764496) (lf 3350935)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 62129454227497) (lf 3195235))) (node (node (node (lf 110512261111941) (lf 1695916) (lf 110512261111941) (lf 110512261111941)) (lf 1400875) (lf 14698602707) (lf 132507192058031)) (node (node (lf 1946329107) (lf 123159664394326) (lf 1946329107) (lf 1946329107)) (lf 8855301943827497320592) (lf 139103322218715) (lf 8523833435)) (node (lf 8117288054694580748428) (lf 106115624206496) (lf 15369789603) (lf 3195163)) (node (lf 6644097059) (lf 1925325) (lf 128108474212521) (lf 1409159)))) (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 125905692565667) (lf 15906611405) (lf 1941613)) (node (node (lf 385055) (lf 13087801408) (lf 385055) (lf 385055)) (lf 7449485359) (lf 8191327264458147414166) (lf 132507057856689)) (node (node (lf 100615985504407) (lf 139654889193596) (lf 100615985504407) (lf 100615985504407)) (lf 9076653868811560468630) (lf 105785658228184424664121374) (lf 16980590828)) (node (lf 14966579355) (lf 112713432342661) (lf 1892455) (lf 3309873))) (node (node (node (lf 10000343173) (lf 10469629980) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 53331750395921) (lf 139104127639781)) (node (node (lf 5435957257) (lf 15302418532) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 8255152219) (lf 2023635)) (node (lf 88520954929289) (lf 68723839311901) (lf 53332690051105) (lf 1148555359906676926)) (node (lf 53328528744465) (lf 40136939708425) (lf 1908841) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 468400752277356552) (lf 132505178546321) (lf 69826572574827)) (node (node (lf 1812111379) (lf 15033172047) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 6241869853) (lf 17114783975)) (node (lf 86871888846994) (lf 140200551833759) (lf 1013431976446263456) (lf 3326217)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 7584161865) (lf 3309933))) (node (node (node (lf 110512261243017) (lf 15436447846) (lf 110512261243017) (lf 110512261243017)) (lf 95669055742114) (lf 6241804309) (lf 140203773452463)) (node (node (lf 1946361877) (lf 138552827412566) (lf 1946361877) (lf 1946361877)) (lf 4093943829) (lf 123709890863261) (lf 17114833147)) (node (lf 990879889489035404) (lf 106115624206496) (lf 59930162520101) (lf 3211553)) (node (lf 11476967587) (lf 1925315) (lf 1049465172316979368) (lf 13422878792)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 663631) (lf 68727060930661)) (node (node (lf 1302673) (lf 117660629778496) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 9076798001593970114710) (lf 1085498367919390896)) (node (lf 118209782145171) (lf 67074370535466) (lf 123710025195679) (lf 2089087)) (node (lf 1318945) (lf 1026932878448541828) (lf 4353927054535982596134) (lf 3227973))) (node (node (node (lf 11074117765) (lf 125354795368476) (lf 11074117765) (lf 11074117765)) (lf 127005875298467) (lf 62128917192721) (lf 132507057823949)) (node (node (lf 9731940489) (lf 17047249022) (lf 9731940489) (lf 9731940489)) (lf 62126769446959) (lf 14967087323) (lf 2056371)) (node (lf 720660063086346376) (lf 4362592287) (lf 53332622934048) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 468418346611163144) (lf 57731273498665) (lf 3178845))) (node (node (node (lf 9740061028098951421956) (lf 131952670539816) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 97318121808009) (lf 8855378520966094717072) (lf 69826438324327)) (node (node (lf 10134659219) (lf 15435874383) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 6510321693) (lf 16577781943)) (node (lf 18143888236565) (lf 1581121) (lf 7181475939) (lf 3260687)) (node (lf 123708011454617) (lf 876621) (lf 132506789404901) (lf 3309935))) (node (node (node (lf 1155085) (lf 12886392896) (lf 1155085) (lf 1155085)) (lf 95119232770189) (lf 6174687252) (lf 9372026984762097385646)) (node (node (lf 237589) (lf 131956428636256) (lf 237589) (lf 237589)) (lf 4026826772) (lf 1008927827197264028) (lf 17114816731)) (node (lf 4228128799) (lf 1728707) (lf 486445941139456036) (lf 3178789)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 7315742819) (lf 15033491552)))) (node (node (node (node (lf 873787397950718084) (lf 138548666662936) (lf 873787397950718084) (lf 873787397950718084)) (lf 1026915284316102788) (lf 1712335) (lf 13429788193594314408036)) (node (node (lf 1433735) (lf 131954281152576) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 123709622395033) (lf 974947)) (node (lf 1253401) (lf 532541) (lf 140202699612375) (lf 572024230804963390)) (node (lf 53328528793625) (lf 1468229558850879559) (lf 128108608413863) (lf 3293511))) (node (node (node (lf 13221798021) (lf 139648446742556) (lf 13221798021) (lf 13221798021)) (lf 8486322024707295297670) (lf 123709085556937) (lf 132507057627309)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (lf 62126769446929) (lf 14967070875) (lf 1126035161941164210)) (node (lf 972865490711134344) (lf 8523341871) (lf 123710025212065) (lf 3260675)) (node (lf 123705863954589) (lf 128107668906183) (lf 7047274569) (lf 3244383))) (node (node (node (lf 92918464454789) (lf 12886310976) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 745555) (lf 110621361578709332567638062)) (node (node (lf 1220629) (lf 16912449615) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 8389369933) (lf 8389615723)) (node (lf 3394471143134332092428) (lf 35738289143856) (lf 7181459491) (lf 3211543)) (node (lf 2617548835) (lf 1486246157188972620) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 1695926) (lf 112710479126669) (lf 112710479126669)) (lf 8707655931444491223180) (lf 1761367) (lf 62129856946225)) (node (node (lf 83572884127876) (lf 131956697071716) (lf 83572884127876) (lf 83572884127876)) (lf 100617327796375) (lf 69825498701915) (lf 68726792364093)) (node (lf 4228112407) (lf 55530505183301) (lf 130307766132901) (lf 3309863)) (node (lf 6778298403) (lf 7315628109) (lf 7181459499) (lf 16912539772))))) (node (node (node (node (node (lf 286739) (lf 12215058456) (lf 286739) (lf 286739)) (lf 10773348921001831055364) (lf 14832738501) (lf 16040943787)) (node (node (lf 253969) (lf 16107618416) (lf 253969) (lf 253969)) (lf 3288719403) (lf 119311441748167) (lf 508967238012370992)) (node (node (lf 87421443301523) (lf 139653412798566) (lf 87421443301523) (lf 87421443301523)) (lf 1107989974220161174) (lf 69825364451415) (lf 68726725247036)) (node (lf 12819112095) (lf 6778560517) (lf 1044961022799544484) (lf 3178801))) (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (lf 1324114368627269666) (lf 53331750395977) (lf 132507057873125)) (node (node (lf 1187857) (lf 1695939) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 1794139) (lf 67078128943186)) (node (lf 88520954929301) (lf 8389107741) (lf 9371950412022486253726) (lf 1148555360443678942)) (node (lf 53328528777233) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3260747))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 468400752277372964) (lf 132505178579089) (lf 8855504637150434525356)) (node (node (lf 7674638256168252833928) (lf 139651399532616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783085) (lf 68725987057755) (lf 8523800679)) (node (lf 10404368998033204142098) (lf 140200686117039) (lf 8302034753247350751392) (lf 3178761)) (node (lf 106113677893785) (lf 7969930299079227113608) (lf 7047258185) (lf 3260771))) (node (node (node (lf 92919001391241) (lf 14362706006) (lf 92919001391241) (lf 92919001391241)) (lf 1342130966160039970) (lf 14430134419) (lf 140203907735727)) (node (node (lf 172051) (lf 125358687682646) (lf 172051) (lf 172051)) (lf 12282388643) (lf 123709890977949) (lf 1040507)) (node (lf 990879889489084564) (lf 12953567408) (lf 15772475619) (lf 3244315)) (node (lf 6644129827) (lf 1794255) (lf 132506789159081) (lf 1491079)))) (node (node (node (node (lf 1335429) (lf 10201194520) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 14832738445) (lf 62129722712165)) (node (node (lf 647199) (lf 109964048269376) (lf 647199) (lf 647199)) (lf 4228243499) (lf 9076798002144061571222) (lf 132507057660081)) (node (lf 118208171548823) (lf 8254890027) (lf 105785658223678075989245982) (lf 16980590812)) (node (lf 12819095703) (lf 125907571875973) (lf 61029808365639) (lf 3350935))) (node (node (node (lf 11074084997) (lf 13892812828) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 62128917192777) (lf 130307900350637)) (node (node (lf 3288604689) (lf 15436636262) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 6241869851) (lf 2023603)) (node (lf 119307817394327) (lf 8389107741) (lf 53332689952801) (lf 1148553160883421374)) (node (lf 53330676293657) (lf 44535120437257) (lf 62129454243941) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 123156577386536) (lf 40133852274697) (lf 40133852274697)) (lf 92919941079177) (lf 132506252353681) (lf 69826572574823)) (node (node (lf 5570207763) (lf 15034081376) (lf 5570207763) (lf 5570207763)) (lf 132504104607919) (lf 68725718605853) (lf 17114783959)) (node (lf 119857371906203) (lf 864796144030826654) (lf 1013430876934635680) (lf 3162383)) (node (lf 123708011454621) (lf 8560262142083443753096) (lf 7584161833) (lf 3342701))) (node (node (node (lf 6198790635083801870468) (lf 16107536496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128654538801323) (lf 5570600981) (lf 9372026984762366017742)) (node (node (lf 1677893637) (lf 139652339056726) (lf 1677893637) (lf 1677893637)) (lf 491556) (lf 139103322218653) (lf 16980599019)) (node (lf 1302559) (lf 12953452704) (lf 55531981545509) (lf 3244321)) (node (lf 12013838499) (lf 1925339) (lf 1080992019110232232) (lf 1105999)))) (node (node (node (node (lf 1335443) (lf 125354526933016) (lf 1335443) (lf 1335443)) (lf 774711505958748292) (lf 647239) (lf 62129722662989)) (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 123709622509769) (lf 1085498367650955440)) (node (lf 118209782210711) (lf 67074370535450) (lf 140202833862871) (lf 69826438225983)) (node (lf 35736342749213) (lf 1630279) (lf 4353900032388126785574) (lf 3211591))) (node (node (node (lf 13221601413) (lf 126454307012636) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 10805715085) (lf 13422420040) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 14832853203) (lf 1859795)) (node (lf 7969714099905612644488) (lf 8523358271) (lf 53332622835744) (lf 3195139)) (node (lf 87046201075363972919820304) (lf 468418346611146760) (lf 7584161895) (lf 3244381))) (node (node (node (lf 9740205143287027277828) (lf 138549740404776) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 128104447385737) (lf 8855446076609906966672) (lf 69826438324271)) (node (node (lf 10403094675) (lf 15436734566) (lf 10403094675) (lf 10403094675)) (lf 106114751766673) (lf 68725987057741) (lf 16577650871)) (node (lf 33537319477269) (lf 35738356260913) (lf 6778806307) (lf 3293455)) (node (lf 123708011454609) (lf 745551) (lf 128108608659657) (lf 3342703))) (node (node (node (lf 86321394720901) (lf 1597622) (lf 86321394720901) (lf 86321394720901)) (lf 130304007577741) (lf 5503483924) (lf 9372022478413690945710)) (node (node (lf 172037) (lf 138553498501216) (lf 172037) (lf 172037)) (lf 4026826772) (lf 1135028616763637916) (lf 1144052860663447770)) (node (lf 6375612447) (lf 1859779) (lf 468429893160960036) (lf 3195173)) (node (lf 1351717) (lf 7315529805) (lf 7315742763) (lf 15301927012)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1695943) (lf 13429734148749317144652)) (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 123159866687688) (lf 974931)) (node (lf 17593863946260) (lf 4362575901) (lf 122610245099679) (lf 572024230268092478)) (node (lf 53330676293663) (lf 1468229559387799623) (lf 131407143297191) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 11544100904) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 132505178579145) (lf 139104127590605)) (node (node (lf 14026940553) (lf 125357748158536) (lf 14026940553) (lf 14026940553)) (lf 11215908654132681310224) (lf 14698569883) (lf 2023543)) (node (lf 972865490711117960) (lf 8523341855) (lf 123710025179345) (lf 3285391)) (node (lf 106113677910169) (lf 119311039013061) (lf 7047274537) (lf 3277151))) (node (node (node (lf 110510650499205) (lf 1597612) (lf 110510650499205) (lf 110510650499205)) (lf 1044928033423917192) (lf 679955) (lf 132507192090855)) (node (node (lf 1677893651) (lf 16913129596) (lf 1677893651) (lf 1677893651)) (lf 132504104607913) (lf 8389369885) (lf 8389615707)) (node (lf 86322065875085) (lf 35738289143840) (lf 13060772241828668530722) (lf 3227927)) (node (lf 2885984291) (lf 1695949) (lf 128108608430249) (lf 10201653272))) (node (node (node (lf 112711552868493) (lf 14362787926) (lf 112711552868493) (lf 112711552868493)) (lf 1062946280693907596) (lf 531476438915366982) (lf 62129722499121)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 53332690034719) (lf 68727664902236)) (node (lf 6375596055) (lf 6778593349) (lf 130307497435301) (lf 3326247)) (node (lf 2751766533) (lf 14027432133) (lf 4501501009324950700074) (lf 17046757502))))) (node (node (node (node (node (lf 141839281831940) (lf 105563317338136) (lf 141839281831940) (lf 141839281831940)) (lf 95119098552483) (lf 15906480325) (lf 15772442795)) (node (node (lf 385041) (lf 16912924796) (lf 385041) (lf 385041)) (lf 3288719399) (lf 119311441649815) (lf 508966138500743216)) (node (node (lf 100615582834835) (lf 138554572243056) (lf 100615582834835) (lf 100615582834835)) (lf 1107986125593821334) (lf 69825364418591) (lf 139105067180253)) (node (lf 14966595743) (lf 11953940561512800755716) (lf 1062975421309026468) (lf 3244337))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 100616656707747) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 2214731785) (lf 14362894422) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 6376104027) (lf 2056439)) (node (lf 84122774184073) (lf 4362575901) (lf 1843297) (lf 1148555360443678910)) (node (lf 53330676293661) (lf 1646665) (lf 9076870068535266164902) (lf 3293515))) (node (node (node (lf 1122313) (lf 11274936360) (lf 1122313) (lf 1122313)) (lf 468396903785332744) (lf 132506252353737) (lf 1957999)) (node (node (lf 1204243) (lf 14362001487) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 53332555816989) (lf 8523800663)) (node (lf 87421711769747) (lf 140200686117023) (lf 1013431976714764448) (lf 3211529)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 7047258153) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 15033794656) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664867) (lf 14698569875) (lf 140203773485287)) (node (node (lf 15944596496389) (lf 126458199326806) (lf 15944596496389) (lf 15944596496389)) (lf 12282388627) (lf 139103053766813) (lf 1007723)) (node (lf 990879889489084556) (lf 12953567392) (lf 15504007331) (lf 3277083)) (node (lf 441375855776923683) (lf 1925327) (lf 1080992019110461640) (lf 12886007872)))) (node (node (node (node (lf 1597573) (lf 13892780056) (lf 1597573) (lf 1597573)) (lf 125905692598437) (lf 8707854109071898083468) (lf 68727060930667)) (node (node (lf 647215) (lf 12885549120) (lf 647215) (lf 647215)) (lf 7449468971) (lf 9076770979996205891734) (lf 1085498367919587536)) (node (lf 118209782161559) (lf 8254890011) (lf 123710025195735) (lf 139105000063196)) (node (lf 14966841503) (lf 1026932878649893058) (lf 61029808136231) (lf 3178821))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 53331750363153) (lf 139104127639725)) (node (node (lf 5436088337) (lf 16107724912) (lf 5436088337) (lf 5436088337)) (lf 35737416622121) (lf 6376087579) (lf 2056419)) (node (lf 119307280507017) (lf 1564735) (lf 53332555735073) (lf 9408965512754617893054)) (node (lf 53330676293649) (lf 468418346611163204) (lf 7047274597) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 125355600674856) (lf 40134926016521) (lf 40134926016521)) (lf 128104447402149) (lf 8855446076609906966728) (lf 62129856897071)) (node (node (lf 1812127763) (lf 15301640271) (lf 1812127763) (lf 1812127763)) (lf 106114751766697) (lf 6510321741) (lf 17114783927)) (node (lf 119857371898002) (lf 1144019871287591070) (lf 1859683) (lf 3211535)) (node (lf 106113677861009) (lf 647245) (lf 62129453998121) (lf 3211631))) (node (node (node (lf 7379382255801213173892) (lf 16912842876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128654404575394) (lf 6241689621) (lf 8855513644349823500462)) (node (node (lf 1677893637) (lf 125359358771296) (lf 1677893637) (lf 1677893637)) (lf 491540) (lf 139103053652125) (lf 16980599003)) (node (lf 2214846491) (lf 1614019) (lf 59930162274341) (lf 3277089)) (node (lf 11476983971) (lf 1053962173398220994) (lf 1925227) (lf 1695879)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 1026915284316102818) (lf 778319) (lf 68727060930637)) (node (node (lf 1695889) (lf 125357211287616) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 123709622509721) (lf 1085497268139327664)) (node (lf 6715326495144419672198) (lf 67074236170266) (lf 123710025162911) (lf 572024230805094494)) (node (lf 53328528793629) (lf 56630687899719) (lf 4353927054535982366758) (lf 3227975))) (node (node (node (lf 11074183301) (lf 131951865233436) (lf 11074183301) (lf 11074183301)) (lf 6715398561535624495238) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 14026940557) (lf 13893173320) (lf 14026940557) (lf 14026940557)) (lf 62126769446953) (lf 14832853147) (lf 1859763)) (node (lf 972865490711134356) (lf 69823350956079) (lf 53332488618016) (lf 3227907)) (node (lf 88521357631641) (lf 114912455614661) (lf 62129454243913) (lf 3277149))) (node (node (node (lf 9740205152083120300036) (lf 139649252048936) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 792726454291169416) (lf 1728595) (lf 69826438291503)) (node (node (lf 12013756563) (lf 16107044943) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 53332555702301) (lf 2056315)) (node (lf 51129505521685) (lf 35738356162593) (lf 7181492323) (lf 3326223)) (node (lf 8265006124671624773776) (lf 876623) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 13423263816) (lf 95117487743109) (lf 95117487743109)) (lf 792728653582860428) (lf 50583038361620) (lf 1974385)) (node (node (lf 86321931657363) (lf 139653010145376) (lf 86321931657363) (lf 86321931657363)) (lf 105015642841255) (lf 1826911) (lf 2072701)) (node (lf 4228112411) (lf 1613893) (lf 486445941139210276) (lf 3211559)) (node (lf 2751766563) (lf 6241755205) (lf 7449960547) (lf 15436144742)))) (node (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 1827023) (lf 13429788193594314408012)) (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 123159866687640) (lf 1007715)) (node (lf 13745371906056) (lf 8389140541) (lf 140202699579551) (lf 572022031244836926)) (node (lf 35736342732825) (lf 127008023060679) (lf 9076870068535266394310) (lf 3162443))) (node (node (node (lf 1122439) (lf 12215189544) (lf 1122439) (lf 1122439)) (lf 26940786663461) (lf 114912724066449) (lf 139104127590573)) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (lf 11216124826914795094032) (lf 9224371956933029675162) (lf 1040503)) (node (lf 1269787) (lf 106115691372719) (lf 123710025113761) (lf 3293443)) (node (lf 123705863954585) (lf 128107668906181) (lf 57731273269289) (lf 3318163))) (node (node (node (lf 92919001325701) (lf 13423181896) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957384) (lf 6107619411) (lf 140203907735787)) (node (node (lf 1677893651) (lf 17046683727) (lf 1677893651) (lf 1677893651)) (lf 132503030800529) (lf 68725718491165) (lf 1024123)) (node (lf 121506840682637) (lf 35738289045536) (lf 15504023779) (lf 3277079)) (node (lf 6644080675) (lf 1679555) (lf 132506789388489) (lf 10470088732))) (node (node (node (lf 95118293049477) (lf 15033876576) (lf 95118293049477) (lf 95118293049477)) (lf 1062944631225090188) (lf 531476438915366934) (lf 508967238281003088)) (node (node (lf 47830433718291) (lf 139653278580836) (lf 47830433718291) (lf 47830433718291)) (lf 135801968320663) (lf 69825498701911) (lf 68727664902204)) (node (lf 6375858207) (lf 4899512325) (lf 1062977070778040516) (lf 3195179)) (node (lf 6778331173) (lf 14832771277) (lf 16040960235) (lf 85772107743256))))) (node (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (lf 125905424130211) (lf 13758931085) (lf 9224444023324234498218)) (node (node (lf 647185) (lf 17047142526) (lf 647185) (lf 647185)) (lf 4228259887) (lf 9076798002144061571270) (lf 132507191877809)) (node (node (lf 118207768879251) (lf 139654083887216) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220062870) (lf 105784551419033653416149022) (lf 139105000063196)) (node (lf 12819095707) (lf 125907840344261) (lf 1062977070777794724) (lf 3260721))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (lf 127004935774371) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 3288473609) (lf 15033983072) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 6241869907) (lf 2023651)) (node (lf 119307280507029) (lf 8389140541) (lf 53332690051153) (lf 1148555360443547838)) (node (lf 35736342700049) (lf 44535120453701) (lf 9076870067985174806694) (lf 3342667))) (node (node (node (lf 22541666164741) (lf 13892911144) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277372936) (lf 123709085524113) (lf 62129856929895)) (node (node (lf 1543675923) (lf 14362992726) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 8389369947) (lf 7986798679)) (node (lf 120407194820755) (lf 140200551833775) (lf 1013431976714698912) (lf 3227913)) (node (lf 106113677893777) (lf 8560262138234951729288) (lf 57731139051561) (lf 3195245))) (node (node (node (lf 110512261177481) (lf 15302230116) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498147) (lf 6241804357) (lf 140203773485231)) (node (node (lf 1946361877) (lf 131955757547606) (lf 1946361877) (lf 1946361877)) (lf 100067571941522) (lf 139103322218701) (lf 1007707)) (node (lf 990878240020267148) (lf 106115624206496) (lf 1876069) (lf 3178785)) (node (lf 11208532131) (lf 1794243) (lf 1080992019110461608) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 1695823) (lf 68726792478821)) (node (node (lf 1216014783430770704) (lf 13893107776) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 4228243495) (lf 9076798002144061472918) (lf 1085498367919587504)) (node (lf 100615985488019) (lf 34088887336986) (lf 140202833862875) (lf 16980476124)) (node (lf 8191210140627843104918) (lf 918844288368394372) (lf 4353927054535982596166) (lf 3195205))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (lf 100617059360931) (lf 62127843385361) (lf 139104396091621)) (node (node (lf 5436219409) (lf 16913031292) (lf 5436219409) (lf 5436219409)) (lf 62125695688745) (lf 4501428942933745877018) (lf 2056403)) (node (lf 119307817394325) (lf 4362592303) (lf 53332622934096) (lf 3162371)) (node (lf 87045020344130017658339344) (lf 468414498119122952) (lf 57731273498697) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 126455112319016) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289447) (lf 8265082710607389065360) (lf 69826572574767)) (node (node (lf 369309464572100627) (lf 15302516836) (lf 369309464572100627) (lf 369309464572100627)) (lf 97318390276241) (lf 8389402717) (lf 16577781975)) (node (lf 1286173) (lf 1144019320927797406) (lf 6913040483) (lf 3244303)) (node (lf 123705863905425) (lf 745549) (lf 7047028777) (lf 3285391))) (node (node (node (lf 7379454313395251101828) (lf 17047060606) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128654538793122) (lf 6174687300) (lf 9372026984762365821102)) (node (node (lf 204821) (lf 126458870415456) (lf 204821) (lf 204821)) (lf 294932) (lf 1135030266232520908) (lf 17114816747)) (node (lf 2214846487) (lf 1630403) (lf 486445941139456068) (lf 3326241)) (node (lf 15235080355) (lf 5436448837) (lf 7449976939) (lf 14362402902)))) (node (node (node (node (lf 1597603) (lf 131951596797976) (lf 1597603) (lf 1597603)) (lf 1026915284114751620) (lf 909391) (lf 68726792429645)) (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 119311441666201) (lf 1007735)) (node (lf 7895918115861830975622) (lf 67074370387994) (lf 140202833862815) (lf 572024230805094462)) (node (lf 35736342749209) (lf 1468220762757857351) (lf 131407277777063) (lf 3260743))) (node (node (node (lf 13221666949) (lf 138548935098396) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 101553901350691461298487312) (lf 139104396091565)) (node (node (lf 10805715081) (lf 117661166649416) (lf 10805715081) (lf 10805715081)) (lf 62125695639569) (lf 14967070931) (lf 1728691)) (node (lf 972861642219094152) (lf 69823350956063) (lf 123710025212113) (lf 3252619)) (node (lf 106113677910173) (lf 114912455614601) (lf 62129454243881) (lf 3211615))) (node (node (node (lf 84122371432581) (lf 1491116) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957412) (lf 712787) (lf 110620845065368920025317422)) (node (node (lf 7748434236364146507923) (lf 16107823216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 68725987057693) (lf 8523849851)) (node (lf 51131384569877) (lf 35738221944865) (lf 6913024035) (lf 3162391)) (node (lf 1335331) (lf 876635) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 1491023) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907620) (lf 6174572564) (lf 62129856946257)) (node (node (lf 86321931657349) (lf 126459138850916) (lf 86321931657349) (lf 86321931657349)) (lf 105015642841239) (lf 53332690034775) (lf 68727732019293)) (node (lf 6375596059) (lf 5167980613) (lf 125909316706469) (lf 3227943)) (node (lf 55528088969251) (lf 7315497029) (lf 7449960491) (lf 16107233392)))) (node (node (node (node (lf 4630585349) (lf 11544002588) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 1958095) (lf 13429788191944845590604)) (node (node (lf 1695919) (lf 13423370312) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 119311374549144) (lf 1007699)) (node (lf 17593863946248) (lf 499741) (lf 8265145767599913156766) (lf 140204578693311)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 9076870068535266394278) (lf 3195211))) (node (node (node (lf 1237127) (lf 105564391079976) (lf 1237127) (lf 1237127)) (lf 22542605918217) (lf 132506252353741) (lf 130307497500845)) (node (node (lf 14027071633) (lf 131954818023496) (lf 14027071633) (lf 14027071633)) (lf 11216124835161333678096) (lf 1810525) (lf 974951)) (node (lf 6107144219) (lf 106115691372703) (lf 123709890961617) (lf 3326211)) (node (lf 123708011454623) (lf 128107668971721) (lf 7584161893) (lf 3342687))) (node (node (node (lf 110511187370117) (lf 1409103) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915941000) (lf 5839151123) (lf 140203907735783)) (node (node (lf 1946329107) (lf 17047347326) (lf 1946329107) (lf 1946329107)) (lf 132504104607889) (lf 105181121531399715726917660) (lf 8523833451)) (node (lf 720662262378037388) (lf 35738154827808) (lf 15772459235) (lf 3326231)) (node (lf 2886000675) (lf 1794253) (lf 132506789388457) (lf 11275395112))) (node (node (node (lf 112711552966797) (lf 15302312036) (lf 112711552966797) (lf 112711552966797)) (lf 1062946280693858444) (lf 531472590289027094) (lf 508967238281003056)) (node (node (lf 1252017190694215698) (lf 131956831289446) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 855784546461073558) (lf 53332690001951) (lf 68727664771132)) (node (lf 10805829787) (lf 55530236715013) (lf 1062977070778040484) (lf 3309867)) (node (lf 55528088969221) (lf 15906513101) (lf 15906726059) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc2e488bc95cb0cb4571c6450e2d28b635e8a2c95c31adc2454adf867e0cf40504add8d5e1c8a4a5c94b0b9e16e44274adb86da0dbc1e0494b9296210a56cc7df0b9e1fa256bc0f114b525d616c89748c031b343948727083e1ac43008301045a19b256ac2fb04a92b4e1a3834901412b462238548959f043409c472b80c6030a394c72b0d4a1ca2279c3e109e52b3620f84190d252b2e09e815e95931bfc563c69f08dd2b1622b847e958708ac334859e958317742be4a0d80c2283255fc6d70dfd2af62ae8aa095770dec2e48a4895730b7455bc06704b913de22e84f708f52ad636b8718956701dc0e0816895631f5c39780048f231f543c84aaf81de03c40d74aad86561c0a555c06904b92aa62678a84954f10ac3414aa586ea11ba3a3c7d50e8d287638186fb05d22872551c6dd0df52a86364865f0b392a7e246848f08c2148254ec2cd06c50206205808095371b7426b86fe953320e4192889c952f0c9c44e47a78f4e0f6254ac1fd0b820922549c31905d92a460738a6c951f0c9448f4a8d8d6e0c0a545c42d076125ee1828303054625ea544c4cf150f1b7418e86fe950b0c844c94a838d66169a540c0ef024129fe352830094fb01a41e34a7b8aaa155c4934a79899e11c2538c04514e129de34f847094eb0c841764a4f86f6293a539c42b076529c610d824694df0e542c9491b85a60b0c05042bb8576246c0474a6d863e0bb23a6c74d011d29ae2a7858e94d30dd41d74a6781b20bb2532c1fd13e506260c4814c94c701fc13e4a61845a0c0252fc1a506bd2976268847094b7115c2384a598ba215fa520c0e91481295e215853494ab0444182419d863606723d0c7a107b106760ce835a94a712fc5224a5188ae11ba527c54f0add2936086848c949703c42688a44949315cc3508472948f0dec4b74a4586f611da521c10d060529060cf8a3c947f0dd423b4a3d809e048251ac07f038605a2516c6bf1205270635685e10afd244637488b111be270451686e9146a22c446f86eb12221c3a51dc1f305dd28e62ea857e946f03bc2394a358dd220e4519c31f123d28c607782ee945f0aac1b04a2d8c8221ba515c12904a928a62f18694944f190438747a3844a0c0239dc3d90e761e8a512c07f04fd288e14e81ed04dd2886027811c943f0e2c2c14a1d8d3a15c250dc20f04b615fc2c18405005a0e3a4a6c1bd129928662e6842b0761285e0868304942b1574367839d0ba6168a509c5d504ad26fe4df87090806270210cc0ef05e5085610a800b043128460e682d906d1283e30886fc941b083c12d4a0b830a282605e80a0940f042c2454a058c4a1a32501c50d1403118424349ff82120282164c2c9014127f632f822d0b3d27ee356872493331ba44cc49f985be0b2c050479d8892028214dc0bd05360282398c7310f3a0f624fbc10d073a12324fac64b09fa1c6a4f9c31905d527c62a7857093df1f6439949ed8746176c1cf49eb8dae1bf24dfc70f0e16189431a89be93d30e744ca86b30b45279e2f785f50add27960c484b90a41278e22b847c93c30ebc05483ac8e3b03bc176471b8e3a1a5c38d49df8dc60c424eec66305921a4a4edc1c3038a224a4ecc1d106d5275e328871493ab0a8c12e49d38c9619f24e8c6ad0e19273e1ce8490939b1e7c1ec49cb8d9a0c0a4e4c5130d961c9a3a0c7410f4d271e18f82f0938b13f438c49c386320d7a4e0c6eb137f1bb41f649bd89d6071422284990a9526ee1a18345014126e612e81e704bd26de2678534936b08a405049b3864e20624d8c32710d926be168820d04bd26b6103825a935715742be49a98c7a15fa4d3c62f0afd269630484bf0e0d268e16886370d29268636683490605267e20284030e0d2676116825a93371ba438349998cbe1c924cbc75d0f2f1f3c3cb4995873a1b3c24649938dba1bfa4c8c59b0e59263e4c48894931b0894171830493170d0436687249313153c2d68572930f00644c2c36d06de0f1a4c1c22912f325e419e89818d560c1a4bfc22505c60bfa4bec29912f7060c0504979867a0bfa4bbc2c7045209724bac2c7014125ce31b870892e30f241e383fb072125be22b847292db18cc16a896b888a1a524b4c3290e05259e365848a92cb0e742d147618fb21d824b1c963059a0b4444c496390b20b6c43549618c7a1c224afc4d108ed1df63ec877c92bb210c45d85df117d256e16d86928eaf1e343eb875692b3023c1ec874d0fb21e7a4abc6e90e11255626881a50a61254e09e831292a315742ea859e929f06741af494d839e02824a5c5bb1179252622a86a2928f023c02a874b0fae1d0a4a2c79b0eab023c3a08754928701dc061494185aa0d9a49fc2d110b924f60df81d3014124ee1ba847292730b74031825c926f07f4175493584fe09ec0f4826e9267112c2a3493180ee09fa497c7c50c3924b60d2835a9257001404787330fb21d3239bc0050e6b1cdc39a49298122024c1a54927800a0f6439a87d50f4113ce1f584f2924b1b7437e492388960b7434949218dba0c7437e491f81e20bb248ec08f057a246e3a587d70f0524660e58366922f16b42e288bd045a210a48ac5d9045a0972489c37b08dd0fa61f480189223139427683ec89ab109c26a8534898b131427b8530921f22042d98882921b243447b85b311f124362df85ad11fd242e43f85bf1105) (ReplayFast.packedGroup 6 0x2e663598486972f18243424b958e161c3c37586ed0c822e4e00b80150fe52e4600b80150fad28660278a18971f13d43934b8d895a1cd25c5c37d08ed2e06209894507352d562c1857f080a0e3a56dc6c90cca1672566c8ed0b8a212a4f6c84512552736158860d12b122c636b8ab506b60d6437f8173094a141c05587550f7d22be33285630c0d22b63c5892a91570b341b048a98912122c36783a0914f019422480c2914b1af451682310f9d228e02c80c291431544351489f8aa61a8a444c84d0c222142439c81d03fa20c22d0c5a10d4e169242dcab10e6e1dc43d086170405210600a87e880331fdc00c48258fe22222403c7f910e51fce3ed88068fdb1f8c42d47e98fca21023eec7ef10491f663fa87d88faf1f743eb47d58fe61f523e7c7fb0f9d1f1e3ef87c68f871f843e147c18fd21f023f3c41b13d90fb63f683ec8f171fac3c5436f80860dba1d1c41b07450e7e20d839e8743106c1d047bd8fda1ef21cdc41307350e662098398872f104c1cb43ed8fce0fb200bc01707d9003600683ec802b00541f64019915a0062444c8a7003121ce4578018900f201c00c485b90e60062420c8890031209645280188fb322ac00c47d7904a00623eac8a900311f3e45880188f8f210400c47c390b600623e0c89f00311ef645180188f17228400c43e787ce00621b7c36f00310dc61b8801887bb0f7400c436d86da00621b9c37300311cfe3c5873e8ef71e2c3bd476f8f161dba3afc78b0ebd1d263c5874887b31ef41ec408f8f7a023a002c7bd00091e663de87988ab71f3c2ad47398f9e1ce23bbc7d50eed1d6e3ea875a8f2b1f543ca474f8fb21d3a3d2c7d913991cce3ec87328f1f1f643e347538fb21e3a3a5c7d70e95156e3e1855a8e9f1f042ad43d98f4a0f62047c753011d1d2e3a5808e8e7b1d3c04740058e7a001239cc73900091cfe39f800495772b3456d4a1b801a286a4dfc0ef15751e1e20b8786930b0db44df4971930a25c24d0c349134127a636789e89573178c55c4ac38d922b0a2c0c5d50b0127c62d689f093db0dbc4f649af8bbe26ba4b6c5dd12d9245e2e189168cb3105c32c4435882210d232bc4170cad142e20a850a8a0f10542834509882a1422219c411086510de20884368537107c14d4a0b883a282a1c7c36d071d01be01e806e80d700f4035406d807a01b2228c41908a1113e20c844e88a71064229444d8832113208bc03f022d045601f8114846f010411b466d883e19b211ac041046908e602082388a431074290438d86da0e32335c41f0cd519be20f866e8ce3107c3384523883a148a28fc41d0a3d0e8e1b783a2873f0dbc1cf4673883e19ca1d0c36f0741279620e89e496972d2c5aa8b809713111c0504b878c96153c2c84b8594ee1bfa5c1c5130a892e06190891f10522d74410883916ff0d041b44b7d86562dee26d8abe96f31b3c1ce859c94fb0e7453e47518ea2023a4f7c00513de1d625bbc45b0d452dd6056868296e71a9c2c247338e6600125b8c4f515692dbe19082ea96db016412a4b6b8c1209da5b4c64b0e2d2d565a58b5506cd179e2f383ca84cf099c13b4b67899e1bea5aacaed16a9254e4a9816296cb0dec1d64b638dba0c8437e4b6186f615d25aac32d14ea03640b1813d0dba0c841894b5381b229d25a6c6dd169d2d2e5a68b4a92fb02f44be4b4d96aa2d325a7c4cf0dfd2d361908b4d10e22aa44498b5316c12d365a78b4c96bf15840f84b4f86421b744388aed169e2d7a5b0c71d10092d7e4468b5d11392d3e3f2888f169e2b4a5aec3210d7a2d4455f4b5b8d5a167a5acc11106052d5e0778af696ab2aa44ed8b4c8e5f0014101872f0fae1dc25a9cb53150a22345a8c4d9098e0c8417680f301c611a45a84b538d761af436086bf113a224444b810d092a144c4b384890d6e1abc4c8c99106112d4619086dd0d461bf417581dd0be2249a5a7c32d00ee0bb406c895302c12d36577882296972c5c4024b498a261114249854092870b5c16280a08f9b038c49541038206119406b479f80ca250a39ac143000a1cd43b1478787b2195c3cf87d90f991e063c387cf0ed91d0613183d90e821e025a3c4f5090d2d16369811306052686366851713422d0e358872696831024205827a967f0cac37f4b3d807e01043fd86cd06112cee300872704522ce63588300966f04342444b3580d204ea599c6d70df52cc63ff81fd10252cbe1fe84090d212cb6077811a965707f447c4b298c66161a588cb110491140e282850312b12c9e579846e964b0e4c50c4b238ac21612590c72d0c8a19f258dcb1b011d2c7e29783a708f52c7604781af16371d2c3eb8766963318cc1068586962f03bc53a4b15812602441a746a98cca1c92247c41d08321522244c4890d52123a3b9c7d90ee52c4e367839d091d2c4602281328ea31f3c3a84b0f8c1209fa4fdc65f13f62a82586c6bd110d2c2e0fe8866961310242774b078d8221ea4a1c44912852ba631c869095b72b6c574439186da0e42582c5d70cbe1a4a581c0f108e12c0632e86270d212bfe29c81d3127a26ec331872895fb03bc2384afb93760284161836695f303bc52d4af786560bb257ac1fd05dd2bce350846b0ae52bc6083848a95df0cac48f4aed897e2a122c0c20d0aba1602575c10d091526d61818301021226d2574c6930d2a10242fe83ec95cf)) (q (ReplayFast.packedGroup 6 0x31ee58b8c5698f31b7430686fc98ef1d3463ac1f50e65186e30d83d90f9131ce22c846e98e307743514c6f8c921c5a636c361168a246a4e5c341139531ae02783b098d3136430a86fa98cf104420a852e98cb104420b867c9887154c6214c638aba174c2bf4c6181b224ea62fc8cd12b1315e0668c5698bb0d044e44c5b865a0d6a62cc4610d71315e429870f0e161bac3768bf30c8220ea62acbf9107d2fbe5c083b0939f1b3c4e7413f8c8e163a066c13f18aa2fbc0664c0b92622b7a5f7c89b0ff2236c44284c986d62fbc1b240cd9032241462b86bd0dc6033419d8be5180e303c38c88f3023e13d4282804f0a8a23a424988c0819b1af460186e311b203bc38e82ef09920c7c0fd81f503fa302c0664c5791362424442834106c9315609f8c5397f22062628c5130a8d313e1cb85929267144c4998ad30e51313634f86e50dce0fd43d34c4b80fa00ea329c1f50ca530ae12481d9048d304635e8c0697ff067c08d4bfd8446091a5decbeb17fe184c3d24baf8c26182c2b687a70e7e116c06e8472972b236c00b800d002a201a09fc13f101a2e544004b938dda1bac406800d172527463178706827f04fc4e84bad8dd61bb45d245078f62141a4e8c9d10e1d2ea65d78b9d8c6e19043be49d18e161bac3768b9d175d1ec6317863b0efb235c00b800d002a0062283c8f9119e18d400b800d1751098e1318637185510ce36089e284c721ac3178866827f311c07786bd0b961b8c6048c030992305c3a687550f7e098c219832d06661c3c3048bad145e04fa131c5cb0d7a300c60b86e3181213243a68be913a206ac131832d0e1e18245de82ab06ce2eb2131c6bd0b96305c3718c03181213243a689d117d2067c3b08c110f62050c3be8717062e192413181f5146110ce60487190e2e3054283864908ae2ff209fc7550f5e1d3437186850cfe30b42198649147a1e9409f8c0c9083210442c4bad989218f45d64c4995ea2252623c9110e15311615a8858988707dc2b84c4182f2046a5c9c80d0dd61bb45c94c3f834614d261ec685177a10c43a6492d863624b261dc33318730ad461bc31906b130d61fa878e98670c6c52f4c31898214c2617c411082e1a0a616c3f107de11da615c63d11f130a60d58c22984f0dc41b986b88f1b1e9c398873f0f1a309644f83849847104420a853298430e144b74c01855e013c215824705221a0a5fec3f50f491ed621384cd0a5d1ec6001800118150fd623883f508e51e3e39d87b509bd1d2e60a874b0ea21ec43dd850708ae25bc23883f509bd132635e8049024202b405580850b961a141238683049217bc32581d90dc613243a7878f18021ccc012847707f2187a3a7c775044513260ec845b08e61a8c111856d0e9e1dd209fc459027e132460a84ae97f7305428349d18242011c51e874b0f1a1d342e586e30d7a2ff45fd8a5b13a225ba5e5c6cf0ba62f2a60fc33106b53076156832f06b1306e43788fd183318f43864c0b8b962fa43a6873d0ca61ccc3ca804f144210ac1d983b108b603f41bb839b18161a8a60bc6e3181e2f9408d4197832e05ec08d4c1588b212942384c1389fa0402608cbfd01ba03b4602873297fb2fa45fe4ba388b2130427c84ae8ab7115c22d84ad93de0402066c6e31812156c51e811b17ca194c19c8c030e321c5c32a8ba3095a03325f2c6e302f62f92329c74b0e9a1e34399845b08e211cc1fa83848ab71b8c6048c0f036630343b5876d06721cdc38b845b0caa194c2ad86a2981f05c40b98718981b2c6c0d940cd819a1cd2605c5550f49302620b84150e292fee08d812117d22ec4023874d0ea21d4c5fe875d17f60402603c6e30a022f92602c1f70aa62bcc3514bbd8d0a19fc2138bbc98071b8c19c864f0e2d2ff66008beb17fa2922600c1f703fe1ccc22d86a30ad611ca5ffcbeb0aea2ff61c087a497f7116c238847313a313341c2415993a21612038c15908ee01c41ba803a97e7211c5f94bf981de2a4a5fbc6130f412fd6199871897e7003400b80150f8d2fc61998bcc97df0cfc4fc4bed8c961b0c38a4beb8c1615442b84be988b213042384be78c92182c33f4be586761c62560c38715812f8e1c385d30af92f8637586290e192f7e0a6816097bb0dac1b2833f12352e964478ba497b7115c52e4b91801a2e425cec6370c5a190438588d70dda2e7400a801700312f661c986450b392f5e19a83370e7916c62a785b10ae11ea621a87310f512f5631a86ed17a12f4e371833313892f4643c8017001a00543f64a5d81d229725e7c6e313892f363718b6897970e742ae8a150b3a0a9433782350bfa079c2bf4bc981c603cc4934bc786f615ca5e2c4c1099a1e9a5e1c6450cfd2f060d68bbf83ea07ec3e64423885a108c5d94bbd8c921e924e2c6c513892da63618b6897771cf43ca83989773171c5dbc37b14912ed631b870e976713e42808958976301240d4812095072a0c2484baf90c221ac31a8b9a975b03bc177886103fa1c3c38588670dd61bb431d8b9b801a2e6a5d5c2b704912ea600a87d4974f116c2384ba5802e005400687e890831c2c376870f0c8218b44478b9d002e21025d1c6e30e2e0c5c1468ba18bee023c3e88656972b2e745ca4b9f884e25623bfc4890916010c2308463002e0dc2002c0050efe098a5cec70b0e1e1bac376864100192e6e00a80170f85) (ReplayFast.packedGroup 6 0x8b41ce89650b460b64163806c877312441dc848a92cb08b42ed8d8912c932ae27e84f9195528362f08a0c9b131ad4353822d0bb63622664cdb519922b7a65dc5d5197536f61ba83ac9b770cb45e74baf83f22eba6dcc6b705f21242036c6b5168900ae4bb8229058e01b40158256873f010c1cf406d812601b44bb4b4595be2d140504d719ae201b412d4db789da1c3a6dac36306ca0b1c6994a098b6a192c5044db388c604442484db1885a14ca537c5af0a9e29ba6d7cd631a1936b6182818b060136ae0c684909b531b5c38a4da786d60d8c1a18d329b4b0b9408b4da3807e01041824da184ae35c41704d9f84520d1c1804d9d84ae00ac12e4d9b859e01646ccc20b04bd1e8e17187a29b2f01841c583c49b133624180825d00ce2b7a6cac6c3066a195438b475788e211bc64b80f301c60e143ab80fe9b2701846c8c20f04bd363e1ff84529b1b1b5c5b44d8b85c60b943f44d89807a010412e4d87868636163318724970f1b0c5c34d83883e107439146738bfa19ca6c0c54f0b5616426bfc06904bd24ae033825e86ab06b41aa831103b60a0c49549858c5e261438486ad0b0935f628786f10e4d2cfe36b84d7167d35ee1718231060935e60378138805304d401481389aef002c11b402d805a0e426bac4db14b535ce171836e9ae3095c05c825a9adf0cac192889a94ab0b9452a4d6d8aba083c103836f0b4535ae47e8a4b11852e464158b909ad30c9c4c0c2b506b10bfe4c082fe94130e5436284fd0b1e1a7438a417f82fe28222d2c6cf0bb60e742d241f1853e0a8c0f84d678c7a255a62cc6f10d96316256ec41b083a107c3658add09210b9e00b82e688cb119406984bc85cf005400683ed05ce309a6b2ca770df5358e36c860f0df935862398d5f8d4215ba5d7c56d175e11642394d5d885614ba644c5511911356e3258590860f0b641638adf014204241834d518c221c0a687c6c91aa1132e2658d0e93b30b344ec4d598c12355e25f870e93ff1b444ff4d558cba262a4ccc6e91a4e1b244cc89f906861e726a9c32b05d5354633483430e49353e08481389a9b04ec0c081369a970a1c29a8531015e05f439e47778eee1cf206fc0df0e6d0a1614482850b21352618286b712cd351e36489989a8307e41008d409a8b037c1764d4383f21cda6a0c2ed01be1cca69fc6e90e1534f60fe82bc9a7717444d54d3981e2291a69bc4ed0c6a1c32699c1c71a6534d632d856316f134ce0db80a09a63157450a8c9f16f12c162ae8633041a15fa3cecb051a4e1e72697c0a701521a12696c1c306d534ae25f8c5696870d04366836506c62d0c14d4abd8ba22af2694c5130e45349e32f86c90e4606343924d258152029429949a182122682691c39508f51c06237869f0e013486168868e9a3f07e417549cd857218544e64d1d8f6e142268dc1f30b053466289848709121abc231811503161c9a68bc45508dd345626785309a270e545624d118986343e36d86fe9a1b1bfc37e83f909861e82685c32d03220d82684c2b3035a0d7a683c1910261329e27a8ca69a0b036c1764b43830206145a14ce3838e06dc56f8ce29a07036409d4d0183fa15d22e0c5c103fa090a67fc1f305e533f62db8cec99f70ac44e689590db21bf267cc64f0c92256267bc45719eb03bc53c4cf3805200d412d49d3885616d44e945ff841601f413f82750bfe09ba678c21b0b2933be026842f19d133b6326868299d7031c07f4ce98b6a0e541d84b878b562e1a673c6b30d4e29325a1cb430605339617186d104620c22671c91b06c532b638686ad0afd26fe2e4837b137e07e451b86a108b232b2670c42b0a65337e5b4869d0b1d3376244848d153e1adc0c68b4499a333442be4cd98dbe336266dc45708f52fde3058bf699b31b844ac437986f20eb266bc6a10b1d33563708714973f10c45cf4cd385561a0a2d8c1fd0b612f2626084cd1791334601c838e999f0e542c74ccd885617343414ccb89fa14ba664c1c7198f0b641b54cc581de2bd2661c6ed0e1533063178709130a1ab42be4cbf8806161a653cca70e4532f6104821107d132ee2ae85a2997324444e849a78bbe269a65bc6dd110932d60cd835a99670a8c152872499631e4c1cb4caf84020bba164c2dd059131de0fd8c76995b2ebc2b74cab872e1e543d049458b22163c10f89449953182c4934945928a0e5a5c4c445079503962a2854b0a2e2e22023c04701ca04824ffcadf06020c0c11989fe95d30b8c172836c88870b5c2218ae88ccf199c3924ca78c8a163a652c6c509fa1c52651c61112412f66362847b17b21c52650c47717d20ddc4ac4c9f854a08d264ec56f0d4211ba64dc4c70dfd265608884631329253e15a894e936f10c40d489b696bb1af43608b5c98f723244ac4b5d91ea230c47584450926152a498c2d312612d4622d84729267315c36e8c7b0fb6202c406832114ea0bac54286fd01c603cc0fa84cf098e13645a8873710222d7436086bf0f42206c401880f102a1834499881699330b541b54c9782de05ec298416d866205b41ad4c9585220a24121416d82da0c4a649c56b0d4532462a8856e991f28840b78a3c991b1974377872299170eb44594c898f42154c39b49338cbe24ca643c2d5169532162678abe99070fdc30d4c81855a0cd41ac4c7f85262562605cc0b06c131f61c181ff1491))) (q (q (ReplayFast.packedGroup 6 0x360c46f8e5182ae1af46018c37111e236c20783e307ca106420e83db15222e444308e251196301c7288e2108b628c40778de317621cf2728cc19198a233a727c1c306c1393625f8a5a9c97067c29847778eee088a724c41b083a2cda61bc8db10f2055c15a8c371c830cb47228e409c8f038c1764e45883a107c3748e438d9a1cb2720c33311bd38ce0c88e31847624ca705cde30f4107b60f68234890303ec24048d7820a0c1218dc4bf02c5055e18d815711ae106420f868c9a3f1a742c84a87843e091a521c6d314850c6e7188a8711b6382c20c8157083e235c34882ab10f2347c18d88de9c5713ac387431b87c60f9420c841d07b60ccc1ae83590322151c275831b1721382e5438e3110f2236c71588cb1a3e237c2078c0713e62a4c18c83330dc60c4c010835906b603241aa4d1f8d9a38ca543ce31064e235c5438e4515ba347c70582f381e60bca705c20103f6233c2ef88469a3f2a4c1938e4111be382c1fc84bf11ae103c1f183e5083210741ed80f101c603bc2638b91101a07142a18495118e390c3d0861b1a3e1cda722ce311512232a721c5a90be217bc30788cf0bba174445a8ccf11a539060ab88d70832107420f86910e52383e1558e0e9c7f06b43aa4e3d86f62b2271dc10d092137ce1058df29c73082c017827e9c6f106c20f86ad0d4a169a718c88f02ae235c20c841f1c61342e27e89c51a1614c2718ce3d0d21055e46b8e3710c2055c46b860907c638e256ec41b083a107c35d86bd0d7e1b0446f88d310f2231c3948e3115ba1ab417d85a69c571aec35e8e3311bd055e1f183e51752055a68cc6cb1a31055e46b86091c5638ec46788db02ae16c446941578bae22d436e8e3f0dba0f8c1f28419083a0f6c37e86fb097e151c0c88e2d039620345c8804f02ae048271fcb67119538ee46b8e3b0832107c3498e3d85aa218271dc60911ae0f8c4308e39973a3754490888e9c6f18cc430448f83a2123a06fc0df0f4138ae46b88610c66233c423860905a2107c20c86930bb238ac4694e35845a21e2719c6e91b0538c63668d829c5f072c2a34a838d9e2a0a716c3e307ca0f6c0e881c31196135c5c84e2b8bc616bc45a4e298c122482713c4ed09ca005a712c1cb1c4713ac2a34e21897e2bf270fc4eb0e1538760fe88f69c371dac0d84e19864e321270bc37b10e93856289839e8f93038c39943d987b21f2430f49ef81e6038c4f78cea9c270e6c5454e11864e21c2707c32d06b1383613d82750c1207cc2b84b2b96562142705c32713d5381e3158e069c13190431680169c0f18fc00b4e058e1210243854e038d2e1bf2545c04d1515380631e86ed0e192bee0b2807715f52ebe0778caf175e0bba06ec0dd174d37fe33b864f0a6a14bc0d48bb29beb1b8427c87150cee14ba6f6c0fd019d37ae2758c4697ab11542384b6b97aa2dac4424da783e60baa5eacded0e1e37d45ea8dea9b0f1ac46c34b6b829e2dac0e187e310f234cc0db89f9039621f46d38887161a1b8c401832105da2afc07580db0986301c17589eb03e618246ff827710ad343639b8d0c9bff07cc130829d062a050c3b18de30e6e20f40fc82570bbe21fa6fec69307fe1a3a5b5cded1bfa058c09e8857176a22141908cb705aa0c5417586fd04c207cc5b54dfd9bda215c5da8b53110937ee14f82749bf3170c6fbc37b1ac137d6312870e9bdf072c1b54da79b4e37bc0db89f89be701f413f4df18e320a4c38a47d1811e1f426f7c36b06ca0b7c4dd4c9583e632526f6caed110a13942768deb0dd62f42311c6230afd37ae38587091a6e13946f4c62517a1379e312870895e3144c2318af09bcb185c269c4d30e05378e0fd81f50e6d378636485a10b3a1ab42b2898b1a1e08d26efc4fd08f634941cc80531bbb1d243cd4ddb8a2612542a24b1b963606c26ecc07f02c9375e331868e9bab18e43138b949ba71acc2be4dd18b7e1a0a6dcc63710dd363e031813089e7024c27949f78da627da6a5c0410086168267dc41b083e168267cc2b919f51d2e20a874a89e7010c2794c239846352a211c4150845300620b8cf8973f10445cf4503882a140a072c48f01c917362e68c008d8b1b1438a4bb3882a2eca655c20f1b1d2c1620a8caa9437174458245ff801617fa4bdcda312f528365068a1a93ef125c4fb4d6d8baa35b254dc323153533f61578cfc93f71b244fd4d318ba634c264dc6db1935099e315826692cb0b3c4b24a4f8d5636e22d7c5af149d365e2f08d969b2717846c94d9f8d9a367a694c6cb1a5129363698a4c94b3157452c4ba38dc22e8a5f1c55d17c52b063188ac0914b22945864a558da629526d9c6d31b6534d62eb8d349a7718bc69d4b9d8c5a2e723d8c6290f6122be37788ae95b7158c56d4b9b90c22e6a3f3c0430fcd0e8e02183a28743010c1d042678412099a6e7c35906be0cbc6e6c1ad0e79370646f800d1b81372e1938c1b121104fe22c845b0e7e04fa6e4c1ed046d04fe3cd87a7072e04fa6e3c4bf08dd2a660e881c515312f1e2a785af178d371631687089b871824381437f86fe08042b94dc191be005c00a87ce89e719b41d084470a9215040e484f299af18b438744b7831a12dc29045b58b6a0e5466b847e9b7f1a9c2bf4d8f8bc20e2c6cb8d8f0b0d36d611686d11975362616c892a96db18f413f496584162db2036c5db0da2) (ReplayFast.packedGroup 6 0x2bfa46dc0951369234e04a8942919f02544bd48cb812a2a7a463c09513f122d604a894c911f025449e40a1812a028243cc901064e225a423c69b099e244a415ce11110912d6272862d1b81057e0af8169096a0532406c6110ae11ef64f2848a887b016c1c4843d07951dce54b89088de71754379460b8c162562379c55d1ada28346b840bb8176030412e46218642283a30cccc511f517061ba8a36883f0c944a7441d84c621b431989048837010c4c3441991c618f443143f18a620fc429943d18c320f44310440f86660ea21f1c69b01de28dc17783751a350f6e1bd8a36812b2b7404a43a986320d6a187c795072d055e15c835c813f06b415c835e812b025444783db11b60c644f98a93004203c407188791c8220ac1ed88db083210741ac835b0322027c71188ca82ab1b8c189409f82ae0ac415c840f03361d341aa87610e661b9c0a181db061d02561d4809511be0d0443c409d886230fa04ac3a9065a02540ab841b081e027c04e841f0e221bcc463834f179a1b4c46985c107c608b40aa88cf0b52176c2d3810d116a1534406837f137d1bce0ab83a9065a02543b98879179a234c36883e30b82176c46788b507b6236c20e84190de51dce1d4832d179e232a1d4c3a90f7a20343b986d310f11dce35288c7108e232c3b988df118e13f435283db11b61c2c25f853110c306441b2484787b6236c20c841d1c4a20ac38580e91c991ef63b988df0752025443c86d30da2231c46987bd13b221823dec1570c9616cc46584fd194a1a7434f859108fa086c07d82fe8ee7107420f87288de7389469c882a891f1cfc3cd43e5838622aa1d4c87907b6236c04a81570836106420e8e4511be1e8c37988d30b66192c1d486b10d5e1b541808bed043636042ca88cf091e20343b98db3090e2a443de882b1b2e389425043a982ae0f6c46d8e4511be025437988d30c9616cc3d1841b083210741f2821b1b0216442ca88cf0d3a1a845f6848f101a1dcc6d98a4f0f7a0c0c6cb80fb116a03bc51b83a902391dce40683db11b6106420e88c709fa232c7128a911055123e37988d307b6236c72288df0ee6231c27e8395119622d424c848e8ee7106c20e810d149e0c0a1f2c15707b6236c72288df012a1bcc469864b0b661e8c04f83e5060209bc17287bd0ee6233c107815707b6236c42382ab0cfe27063048708908f025417f80fb04aa0d84022805d0322047c4064773812a153c43082cd0416383401382548de7025420d841f045a0c0435a85a68b83025420d841f0b810f6e577882b150a0f6c4478419083a12fc2678e2f119517062ae85d50b39134e1668b4a87b70c741ed4095812a211a255c6fd0c2a0c4c1ac816d0dfe12ac67c43e3812a211c1168cfa87b7055c36e83db141e233a1edc3db11a6025442385d51c6a33ea1edc3e3119e0f6c36e8157012a211c20e841f0d7e16cc37e86090c2a1834430820d02da29d417586ff0042134c196832f10f21b3439686ad1382161445a83750b820d7c20784c712b202b405283b28b83055c04a840f057227343a684a70ee61a8c2ab820289a71b740ab816d081e0c4c1ac84ab13990f8e36e8a0f02ad0f6e0ab8bf111bd037e30a84d281b71854381409590f2025406d888e812b0f8c06f80950dea0f9437985c102ae0ad420e841f06b20cb4394428b806609e206fc09501b6223c18e815701b6223c15a841d083e0d6419683331c86237a06dc0950dba2a0c1458157012a103c1f183e507b61bf430a860d14ea0bac54280d903ea07ec25f80df1722058c71681cb101a232c06d8d0c81bf025420784cb01bd2a0e19080948b830c7404a44dd8c2a1374381428b827a0f8c04e814d018a025436e8157064229d418a831318f20bac01081db051600120aac41b083a107c541409590f230dc44788db02ae0f8c1f283db012a1ac435786a50daa1ba446f86bd1b06377c4638d0b119613f45e7832d06720cec181830101f6041410d847d163e329422e88d30c9221841188b9f0b8214cc2978b9102aa29b2685cd8311b630dc685888e9bbf106c20e8e3a9b07360c46980951c6e08c410d88db0dd2237c40686a50d6230dc447841b07c60f9420c841d07b62a445c888611c4a232c2e08db3118e13f45e7832d06061c1607d84328b830f9404f826f02ae172c1f1809d029a1ef403e85c103e600d4121816705561c1449a45c182ae09f413a863d055617044674d8382ae236c04a86e911be20342e586bd0d4a1abc358823b0cea106c04f809d083a16243258bcd065a0c0c180821b046e16446c0801303ce1a844678117090e2184710863d195a05641de85ea812b025436688df1b0639444064d838d9a237c36888d30da6231c61b8b1f111d342e1f183e5083210741ed8e251cae2e4258fc1570c961b8c5e68ca5065a232c3abc1d106c9025661b888f11b608ec1f183e5083210741ed8d8311be1af43718e53101a28cc5c88e250386232c6038e5901b2025446381570b961af465286490c9613f420780f308ae1ed421986a319d61d5c3af8bc48eaf1af427e843308ae29446858b1f0556377c3ab856b0491025620d83e3013a025420e8db3021a39240a68131092e396e0af802700dd396620d841d10c20bbc0fe88cf183212fc52d8471118e115471d4e57986e223c20c841d091e074424a8547118e395625f8ad69ca7)) (q (ReplayFast.packedGroup 6 0x2c1c34d86bb0e4e14744ba80a106ce071c52e88209ca308b41a082ff060200fc3588b429b030c8447443db87b63602717c2ed1c5b0c6444943db8e3a1afc61b8d9d07b6387e18c88969b3b1ba46b8c3191b390f6e1ed8d709b3b0c8444d4d7181de1a6c18c8d7087b738b41ed800f000e004418c87e887b7387c6be83db186e250c06a822d0bb60e7450a85a500ce2b6c32f8e050e12190c1678d9c9c3f387c716c31910e1389e27284ed17a1387e06a8d7d0d7a1aec11683db0bb60e742d186b5167a387c596c319063e208a1edc0d50d360c6444583db112a17545964e1f81aa08b461b86bb0bb60e742d285a30cd21ad42b283090222044c1b980a100b201cc6ce80bd01820f1401b815e9b3b03bc06a8a3b04b135f63608d73863222426a5ca9d10d1346e31485849a331afc36088e495bf1a5c1758adf0df931b635a822d0b4636740cc479d8bb2197c6a586c1160e23a411686e91a8e16846938347073e0b243ce4c5d845a066465d4c598452028261bc6bd01de30dc71382ec986f1af44888b0d186e035451686c111d61fec03688c30d362bf41ed84bf18353146272870a986f1af41f1cbf9113906ae23186b883330b946b940d58d7a06ac06a88550d82212441e8341033227243748b1710a5066606a884b07c60662499c39b0759066606a81ab0d7a215441e86bf109e214c0cc86c110921aec1a086e90e4e14647028bf283331bbc716407980f205a206acb1701a9052650a84470466028206ac199035603540a48cc90dd224cc4e48341198a21fa4d5c4930a9124ce3608cc511c5084e1ce8d18829306ac0cc80d50d7a30da06ac6bb0d7e1b0410980ef01aa1ac437486ef0de2221448088e90ff22e541a085130e5219a4447814918a213a472844bd863e20da0a4c44107fe0fec05089ab0226165c18440d58d8224cc35f86bb1c3e2bdc62e851313921c8c1a08345110215743328bd109c2118462c84bd01aa052262ec6c10d7e1aec58388e50682262c6be86650c312bde2738e2e9267221462e88e88c33003400a80170fb9084e35e89091222258443741998d3603bc0cc821319ea2bdc41742138c3206640778e530d7e31b468d8c6d01de24cc63682130c3131b630c86c10d7e06ac35d8c6d11de238443e88f306821ba44c587270cca14647028ce3802a003400b882498db18640cc80ef18da338c729c6e91ca329b441b4ce399c620dc699ca411181338e34d8e210e1531b60cc8ce30d7e1a6c52e88328c33066435e869b11ea297441c4199962e06621f1c0ef0d3629e20cccc6d03320f8c374861887c70664699819901de0f8c499caf511f50f8e0cc8c6d042706ac07786c10d361aec57a88e310fe0d044c587270cca14641778afd15f612fc3878641153e005400687d4833331b436086bf0356046410986ad0dd21bbc37888f3110a24044748b951266230435f890101de1b041f181990ba22412499c7f91265084e10988f312c22192109cc6d01de1b0435f81ab1ca2084c7298885118238dc0cc89049ca725844ab870b1c0a18a42728b9a9ca31afc4808e4d92c221a2109cc6d0d8206ac08c869b0aba174c109888511d21fe450a8233137e2bf4724c4bf0199084e4b089570e16381431484e507da0054006801704260db42c14c6d81de1af44848b0915ea23f2584c6bd122225846364933942a2f8c1198b09137e24ca722c5cf0b8a22ea721c00d0425390657689329c772dac4414a198d822c1c71b88e68b9b2a4441741998b9a066450c4e378cbe262a71ac015002e00343ec4e2f8c76266a716c6651315389e190890883332ec451e8199170137861ce865f0bae3782711c65f1a5106ae0d58bf901de388c712ca751135388e35e871d1c230c7c6f588229c131ba4703c62f0e11380e49b88e29bbf0e7c4728abd11cd1dde123828f0eed372e1968c389b07197c2eb868c835706ac6c0cbf91125312619382ec835706ac34d8bf9107e03bc6248d7194f2226a624c0ef0dd2312434d8afd097e306442c4d338d7e346e66288f69a1b175c5504c3f802e1f021d4c32d0751107e2e785cb117d06ae35e889d10aa06ac2928c3f01de33ec35e8a2d083e241c685c5d1137533ee3b982ec883f1af448880ef083e2bd41768bdd1b9506ae08c81ab09421af451680ef15ea23f4671c5d3165b15741f141ab8d7a227447a81ab165a230c0278a80965b1af444e88f503561b044758a2d161a1aec1ce89cd01f62cb266ec9430e4e1c9428e86630141332630c885296872d0c4c54cc1807e010417f4c6d8d7a21ba61fc855186f331447e4c0b8d360f6c4764bdd91ea13ac41c4b4589ca18b45f9411f82f2047a56fc1f315bd2c7e10d8b0b865a0bfa57fc697141d13ce021851313921c8c279894295f72c2c41d4adf8c1215fa56ec2b506bd2b4e3048e02812b0254713406d812a01b24bac09512e92a7e04a8e08952f02547034a83812a2bea51bc095181505fe04a817e860f02541834985812a2612173c09505cd27fe04a8b4493f3025466449d9812a338a3cec0950f39273604a8cdc937f02546994999812a26624ddc095198126d604a89fe85930254164497d812a31b2264c095099125ee04a8bdc801b02540064015812a005248dc09512351dfe04a877e802f025400b494f812a2b7a4a6c09512f9250e04a8ad2927b02544dd48df812a) (ReplayFast.packedGroup 6 0x21ac1ba8dc718312b6611d841f15b239d23bbc2b50b962b741768191033606b406c8133008a26046178c2b0eed015e07b8057157b070409943b58d8222444708d73076a3a0c47443b589061b0455e83b511cd2af636088c51531267e317899e80b708ec06a805b0b332cc406a89f31009016e06a88030d82203c40284830d76157455e85130292016c40b865f0ba234a42cf872905f61c7a02dcabd0a4a035440186c1101e1afc2e5859900b62024584c2ed15ba260463a80f102e21e4c3b4839b036202b402683b0829336744ff89611001016e0898111007e0e742e98a15029208cc11883c90142016c3f9459981aa1b044078483157a144c2ae88030d76259c24486b706320c142cc859b1cb22b7c40c4abd8aba0354360880f1016120c4088b09102e197c2e88abd16f20e4c40485cf15162c3634b831902da270e60e89c2961303544058a998d2e0c640b68c1d013e270e63a874c89071b0435e80d50d762c3440d87fb11d6043424189c310aa08b47518a55060a253417187cf00ba095454ac20b10dd270e35e8b0d01aa206c3fd86c111d6043424189791386125c4618ea7161a1af406a881b0ff61b04475810d090625e44e1849511ea3a940c886bb03562c224bcce95046625e24e1c6bd01aa206c24189c3038a20e454c891e93871af444e848303222a547558907056a270a54ac6bd0906064454a8b09920e1af444e8add16121dca4f4c69712270c845a741ab922206aa452caa91211120e24186bd161a1fec4bd886e89071af436088eb01aa206c58686bb1226241c4f48855114a125c24a88c311ea3a944888ea7035715742e881ab05c608c435c84830b4527a608687fb045a17646798eae914b1af475088fd03fa3acc35e8ea111fa07f448989071d56035440d86c111d62c340868a5d0a4a1af436088eb161a230c5ae85d7132a34d44f484e709c200344524eab8d7a035440d86c111d62c3408687fb0d763ac442a822d0bb233cc7554eb18d7a3ac444e4eb38ee60baa758c6bd1d53299447e4ea18d7a244c54a89069ab308b46798ea8952b1af42e8855d0d8223ac58686bb152a18bc0d58a59041221ba54ac6bd0ee62b7c48441ab8aba1fec3178d3b1222296401c87cf15d206aa489c6bd0d8223ac06a881b0d322a5424b8495118623d42e48ea5161223f41bd89131ab215ba54ac6bd113a035440d86c111d62c3408686bb1d422a5442a822d00523abe52a83051d5b0b8c3e74a958d7a23f415a8a949d433a8419686bd01aa206c36088eb161a043435d8ead10aa08b40148ea99d5232ea756c6bd113a2c243b989809d572734754c19906093a8635e80d510361b044758b0d021a3a8c42a8ea1092e125446188f51d4a2c24753ce9311f93a9635e87731d062422751c22d05fd3a8635e889d056a3a8447e8a958d7a035440d86c111d62c340868af501b204cc0228a949d431af444e88dd0d2e2c243b989091cd60bb40718de31d190c1e11683069d3f01dc0af46a98dde1aa274ecde306ee1e8274dc51d01413a6616f86949d2f08b4183825c9d2b07340dd80a09d2707f452e4d218bb23482748c6f10a321c8a4cfc55d0ba234ec5bc868d0d1e267c060844e9d1f03dc62549a9841a26a2746c6ff098e39b2745c0150fe53a260e080a09d0f1a6c34c847305d215ca742c00d002a005c3ea4b45903a2d1441d4e838d2e2d3a38fc6b10d5e0c0c38f848a9d030b2448a4e7f845a399c05086b51cfb19a472b44f3821a125428984890742122c35784f319ba11140e785489cf71a5c60e816d0e9a39e61598dce9cef22d4568479f85ae07043cf4e758dd2197c2e8862f19ba39ce3468e7181821a3a1dacabd0c5e34ec1cf83b51b0539be31e85849cdb1a5c63c8c690f4139ae19382ea9cd308c42d14e679b46250c46d49ad844a26b2732c20f00e600ea0eac09303a931d617682eb0042038c63a4e6180ca39821aac19b06a9398e03280a09cc3070409d4a839506214a72ec2b5199937ae43f882b110a2bfc44149138d36244a679c05d045a0bfc1828c6d19e625340984a0d8baa283261bc05d005204dc4a6803504a9297634c8a5c896b12d44374a838d3223ec46081fd14bb0dec2e3857293ff26cc40243db81c6378a06ac6bb01aa0f6c52e86bf186e37ac68c88810a260d0439387a30d622a0c4ff4deb94ba0f6c61b80d50d7a046435d8e5d0e3a144c59c8deb064222126f5c513167237ac18f88209cbb1aec72e8b069cbf08b452a806d0de527fe6cf89ff111e0b645bf42138926084a72ec22d06822ce417f83010a2e369259cc22d06822ce43934e598dd21c8a5adc65f0bb22d6a72bc5a70fce167a729c5c90759394650788e70bb2197c2d04b5b96b634a2706c22d0baa15742c1820f1ada31740d54b998926176c1ce8b990b45297652e871c99eb19942b185a694bb35c41ed86bd1bd62cb21edc0d50d7630dc35f83db14ba220407782ed06821e8c5418b6b18170c844804b6b8dd22d0a541c00f000e1f6252ec3db0d8230dc06a81190d762974470887d045a0d0417f8a55007e01b445c86f31815297638e83db186e035434d86bb1ca2297467a888494bb1aec06a8c3707b639443f1869b0d321a5c3748d0f14ba0cb41a2893d12ea215c18f8961104221fc5b589bf00ee242c57e8e0d097e0984541813d062d29763748d0f0fc6)))) (q (q (q (ReplayFast.packedGroup 6 0xcb433dc3190d2e0bb4079859981c60d641ad835505d50ed6176831306b20d6c175837f01920d52030c0d500b61ffc40886c1101e120c35e86bb1a8e205c18c83b5102616fc17680f301c6027c17581f303f22004558874300a201842cbc80906f629ca030c22d073a16942ed86690b461ad42b28b3d0612044408987f3014201841678258876b15742ea89a91001054e1d683b307363774028405b8b2e054c02d8483076a03545838803110a12540e88aed1705165e02d84830682035435e86c1076a054c3ab83410476203c40c851313921ca43588669167a223c720443789c22f421dac153076a107e43e89e911090ed61da805b09061aec1a08cc1086e165c086830305fe25e435886b7043638dc4fb841f05da03640988045145e091a2cbc6c102a623a44708e83086f120c02d8341076a054c36086bb1b02043418186b1076a1b0402d815309060d046608d810d76043418186b713ee25e41b082ab05fe086c34d8e37083e10dc12181fd05d223b453c88fa886f016c2418e37076a1b040a983411982360435d810d06061adc4fb841f12f20d8415582ff04361ad434d8243048e07cc174847306ea16142c186090b2e1cb428e891b10d61a141d5885c876b03540a9881906420a4e741881082a7054c241805b0dd2343c11d86990d7609c4149887f0b8a07f457a80f1104229742b888750c120e743878e27115e07b467a429392c2215a138c34119822daa0b0c00d002e3a2a0a9c48300b61ba4583834119822d0a02dc4830d821afc06a869700b605840a98525092a124c40588051012173c13889ff086e2062138c6e91c4627246e5881682a70a4c449815313d2226a0a9c29302c2016c06a8805092e222c0a98e931129054e149816100b6035440284971116173c44984830d821afc2ae815305d631d468581f310b21e4c215863d073636f42c241538aba1ba42e788710d361a5c35d8d0b085635cc38684bf08e211bc52b852f01b2054c1ba819109ea208c2c28b1109ca13b45d28665115e1cb413081e9065a09a418b827115950a4e0b0805b04760c64149867b0b320ed424b8e83150519ee149831902c2016c36086bf0d2e19ec24b8777119223cc45c85cf086f0bb407182eb18ea1bf437f8de30f261eac1fc84c708da39b41cd83ad13c210da3bbc319052633ca3a7cadd1302027c72e8c79033631fa33dc29306320354408881901aa202c2ae869715be17440b68c1d0dfa1bfc40b860d0c2a130c04f89588b33035440888ed092e3a4c45c42938526267a1dac23b01aa1662149c3191a5215742b384830dd21bd418c816100b61a6c35d83b5092e2b6417581f316ba0bac0fa81fb03e60bb436086bf01aa2b744c0817101e2038c1498865117231d431e87930ed216141cd81b106ea2782149c2b5185e027c33d842b1cba35cc149467b95621ccc3a1874d00a60a3c12342938b0a0a4c1ba8b8107590ed618c805b01aa0bac0f988010c7a318c250416180b6120c36086bf01aa224440781610a4a126445b85cf06323a4c4718b091bbd05863608d7d076a380a02dc4830d821af435d805b0cf61d3c44888710a262bc4086896709121adc357846100862c444c888b50692250c0a687770efe226c5768aef05da150c41180d9016a05823bfc5131cb219943bf47779c2235c23a7c67b00b61ddc6b88b0d1b3a120c5698513047604344b386af1c460bac3a78b2a961b1aec241805b0eee19ec5698d7104761b0435f8697161a2214175885703f607d467388750b9e2bbc41082ed038a0364071813b0e7e1bfc022879b08da0e6c1d74ce7873a34c46738a03152d339e289839d0ba6280c2438adb1ba60e1c5e84b0d8d76120c5698513021a259c24486b70d5e010c7118991065a250c051898111aa2c32588c669068e1cb2569c6c111d20c9c70186c10d2e0c9c46284830d7e39ac0f981fb03ea2b4c6ef82ed01c61cdc7464ad395a6318a3bbc67b00b6120c35d86e90eee144c39186650cd21dfc01f810d116a376c27084e717a11dfe28989670912118402188b51bb6139c006877e8eef0c643608e0309061ba4360896110c519ee3bb8dc7112a07f417587771b8e22540fe867b14ba222a33dcdc711261ddc44a81fd0b8a016c360889110e204342418699073a2c4c67384f51a1a226457a80d91d0e15c423685310a5e064433d8b109b8f1ddc4cfc319133e24dc476499f85da03cc07182eb03fa07d4466899e957b03dc55e4d9d926e21fa592c4ed00191dde34b83b50eee224c6ce8b25169e226a592c3b50eee224c241805b10e210f444586e916493676241805b10e210f44458d9d1ae22c96438810d164a342e6858898964b173c34d842b1ae61c3425f847114ae14bc06c819109ea04cc2448045164935ce304863d188a1a123bbc77710fa0c646948e83110934a62ae84830d361ba417581f310ae18f460c8585154b12fc5524777876a157402d810d06321ddc69488f30e9e23c42e88ade9a531ddc679c2ed01e6038c1758e8303ea23644cfc7370e6639ea21ec10d073a27dc4ca85d3142a2c4c56d8461008208cc118851d06e2028421e800c8eef043424186e90eee1d3c478865f133d1d3e35f82b50b962b74176819101b204cc022898118ea30ac123828f0e9d1dde24186e90dea04342ae85670d7e1a6c3bb82eb03e62d7620e8a590b0a) (ReplayFast.packedGroup 6 0x15442a98bc88d770dec5938a448b3306b40fa87cc8527126c08686d10d761adc17282e306321664640829311660bb4175840f180e2f02149c49b0b9e1b8c199871906b613d42958191052612423abcd3b0c5e0e3c01c8a588b3321143e386e30666006c2cc82ec8d771b442418305060604c4119834d0122061c72d46978b9210ac1588bee8cf708b436885d90b461ad41828dad025a3a02279cdf10f0e1c52242c0e301e60d52241c12b076910f607a80f70fb910de0718354883f1b8c18c833306250ed60e088ce8223118c08880d713ca36ca0a4c2e508c604443de80d681ab1594734405b8d76035435f805b1a3228b440a8881021a05244778513092a122402183a109e6054e289810d092a122c3578489008639644e482a71cee250a0a4c05b1a321afc44080d5102a043451686bb02920d041818cc10d62054c4c1877682a71afc02d888101aa205468c810d02921aec516834106060b8c35882ff196608da0a4c05b1a321afc06a8815145a054c47b814911fe0ed424b88bd108e2404374897310d1054e35f805b112e28b40a488ff1c12265448041498d7e016c35d8d1901aa20544408149112e043418c823b11a21b041da849715ce0e8445e867b05da10ac19680f305fe0c0c527809f09ea054c236852e876b1afc02d86bb1a32035440a88810292043444b88d1076a0e8433d8a4d065a2a321dac897075f01a4141c061026d052635f805b112e213c0a48e1d13e5052602d86bf112e052447f86970506240443c8b4e8507016c7048a2c8293016c35f884f11a22a62030c0d91525016e06a86bb0906016c0308149160e200c41e87e30a26125421e831b11060a0c0e88b830a920ff4663845086371254289865f0bb2388c5ad89230e521abc1518a0701410a0e0a488710d76120c58380d51006018428987e30cea0a0c6f58e5906320bb433480f1116a20842758dda8507052443886bb09062c1c06a880300b620f403087e30aba175418c8ac3116a0a0c56f88848507144c72c8af71bb6199421b414980c2120c35d8283045a0ed42898149021a12546a441498d76120c0308283076a144c59c822d16b6035440b80d5100a0524409831b103227fc57f431b81aa1aec141822d00c20ed424185131732202434d86970dd22724196837b06320bb406c80f106260d6c23787fd027a064418d414981aa1aec141822d00c20ed42418513173220242e4880b00b61a5c0a48cbb0726107c40c82ed01e61bfc23684c7075e2784736874700a1107e116855d0a262e643748e0d15ee28341c743b58506018424186c101aa1aec407841f11ce0ed41a08ea3142233040848e7e883f08b432f85d91cae248c35a8e66876b1b04448831901aa203c141822d0d7622bc1cf8cbb11c60ed457f88e8876b1b0444880d5101e0ed4196806106321a5c17680d901e220b40e284eb12a50a0e030805b09061b0406a86970d761ffc424810d0a261254244896700861adc3578e2316222644428877f065a0d044a1883f1ae2028c17680f301c60d64158816d062227cc0ed89ec80c30a0c030841e85270e4c24283b1008a04c2141c75700c2120c06a86970d76244c116828306820bfc6608301021a397c3588819102638dc1908a0f102d0a0e489822d0eae018435d8293021a3a8c52a83050d6e0b8c3ce89f70506224c44d8895108e222a149c06101aa27fc03080d505262062489c06100b61a5c4298913109526561938e82915b0ebc4f080508eaf018402d84830d821a5c35d88e9109208b43ab834106023604358879d1432283c47147578d82016c424822d00c223a406a880f09061a5c35d8891064e22bc1cf8cbb1ca2238a1dac0d50d821d5c407406180c21aec2418b0701aa200c02d883d0fc61ba41da88711a1e3a543bb834512ea0daa3bbca111d361c9a1dac0610d76120c583805b107a22b444180d5100610f443a887d0eee0ed443f48ad8fc61ba432f85d91a4e0b246fe8e911bd21a3a3bbc5c30d320dfc06a86c10d7e10ac1bd8e87013e054a21ec497073a01a42ed8a7d15b60f241fd8bd10a3228021dac55d0baa26a442b4061890609c403084830d760ed4086843d0eee08b452a830505c60a0c3f480071286259442c4283845a120c1a4832d115a0a0c4ca800700ba3a0446a867a932b1e2c33d48ad845a120c41280071286259443242838d2e0c640b6831313e62a4c1888359013e03240f980210506076c15588ad00ba09523cec6b5045a283462e4777887a0cb402d883f108a19ec425443d80c20ed4086805b09061b0435f80d50d323a8c6a3883f10a2212c21e884d0b7e1ddc421842b06fe0c6404f837b02a51dde0868ce51d46016c24186bd0d76125c4fb899516261adc3e384f50a3a2cf4184805f0466028455e8955103910f602d84831a8e043475188510dd21b0435f80d50d76157418c843d1086172421582ed01e6027c175815303e60dd423685850a5e182427a8b20887b125c21e43b580c21bd402d84830d821a6434b86bb1122231447088490f3a239c3ab832d068e0c643bb88e30b7e22bc1da88b6915f01a42ed899d0f5707cc4f94777845a15742ea8cbb135236840218d6d020a35623abc6c100b6212411684830d763a8c66087a3020a04243ee8e7f12ca218a030c48300b603543ff8061100a0d0454e880080c30354408880b00c2)) (q (ReplayFast.packedGroup 6 0x338a545c63311a609fa52ec29d1b910f6e07d89e282bf057c1ed889d1126286644d8d71190926566f885310a5e303c0568b1c87b7057c00083db11ea23bc464884b11e60c9c36b8d9514311dce1ac835b05662c6a1edc15f07b621544238c8510a512163ad89f687b7057c242899511ba1dcc48488eb169e133c17686d90db629441ed8702932b38644ca4485892e057c24288dd0ee624244618b4f099e0bb436c86db1592038c74e82ea890b057c70c88d91ae21b8c19983b59526103c4f9848506b1057e0af83b50f95281e3ae80fe8f97208c596891e876b057c41f8001112e16ec1da84239122224c44e889708ae27b43718ca50b161a8a1dac893107e2234369810d092e0e8444587bd112a216421186b10d5e1bac37683b509222e944f284ed1bb1108e60c84e509da108c5d2415f82be29720f7c8c91096281c545415f82be1f2c3d4415f83de04ac0938109020a00fc3e5885510de057c54c807d1d592a660af89f300fa01dc0f981fd0f9e028447e822f04ca2d7a546c4e516491f2e0f7810d0e9e07bc08687ca83df07bc52e4a8b905e28be1928d45145a32045174a079096232408c814f140d2a0e0528b1a940f1b8c18c840f183a05b458d833301560d623d4ca8f107107be0f788dd10aa1ea418c899f952627cc198832f01c6378c73c873c927713b46e047a991ba0c6454989f3183a0d6c0718de3033637323b6c395104d0d76209845709fa27d44e2871b0dbe1b8432a87a908260d741f8876d055a0e543c341ef83de1d3c3e5c00117a61e223d4c19b035a1de23c4c8c511ca1b8c4f98c07081e2a4c6ca8bc08ef333643a883f50eba33aa3b6c35d07e214cc15987a88ec300f4731469798ce0cdc27e8a5b086614c467581ad0eb62f5a33dc62f0bba15fa0f7c0010da6125c1d081ef0d621adc17184910b3219ec17f823701363144290467b89ea0cb4149c6e30e3107be369830500020c0c151823703de125c1d08293069a063424886af0d72118454f87088bf718f4591429386320a4a211c6290e110e6e1538e5683c313f421941ab86522dea000c0010356227444981e110460e6c0ef43d189a22b5a1cdc22d0da2043424b830511161e7415fc4d101e2291444a41e18356224c44e800103c2077e44886e303bd0786116810d14aa3a8c45787e9000e03dc02e8131129a09541058858835706ac47a81e1105e2cb43718333081e2a4c0a8831283c306ac47a87f11192000408c814f063206bc0f0839f0cf623c43718333081e300c50341e1845a043452a8ea3115e0cb4412835b01ee017468341ab80020c640d7849b021a06ac751819b18b5077e27e822d0da2271438a832d0c8a0c0435a8e56835f01a42ed8da7133906ae11686d10b1211e4086849714aa3a8c18288af065a0d641ad82ed055606440d680d918da04c42ec804500ba006434b87c0811f068c6d84001800206ac449889d111a162408c808f1116125c44884fd13da10cc1cc87930f361d7c4fb816f02f2267c4cb408f8356224c000889d107e321444d888d0b120e942e787bd0936225423c8c0705da0bac42c80e301e607d431e8de30e7e06bc3cd8e130e790006596814f0356224c44e883f111a162408c8001011e0e9424b889109fa27b421983990f261e6c4cb875f0dbe32944e285f502f22ddc07f408f835620fc0a7800111261b4424d888b021a173c0ef808f085a2a2c29a8533072612fc26784f511361244357870a83bf06ac4498c071139023e0d58893107e222c2e7889d111a1ef444a855d093611e40a780010b1235c419088590c7a06bc3aa873d0e9a023c5c087cb0ec21e240ef81f305d2378c2c2845b1275077e2e782ef01c603cc39b81df04860afc2158a5708da0eb20efc6e303be0784351845908d2050c298853514ae0c5c21183d10e2617ea0d7c6e318060ce444c8717192a2962000c893113a162408c81af074a125c44884fd08ae27b4219839902de1e4c3cd87530ebe33ac07f83f512de000457a8384835f224c2c4849b111611e42e781af010a02ac0268a8b18561de412341af9126222c2e7889d111a1ef444a849b08f216246b886e3180e06bc3b5876d0f2a1d441cd8c031be222642958dbd1a7506ae0d58a5d91ea232442583191902286650c882f1a8a28b4517ca2f06be0d6c1598bd6945f064c0d0873c945b378c1754a1991ea212c64088c90232053c3718333081e281e0b689c386b202ac58d4799951e20ba3bcc22307361e643bc49978a620fc426087a487b7038c1fb8e0b05d506ae0d5831907b6237442a899706be0d6c15982ad13e62a4c1988bbe932f23740cd81ad13850f6e5008497074a162408c83db109213f44f684330732265c4fb4a01866e32d24fbcceb05d90f6e24b83a50b123204207819b035a27a44f688c50e7a27cc1ed8a9293db13f466d49e988262eea4cfc6df138906ae0d5859986322a3c41c881d105216623abc4030ead26565e988e88e9f2f4c42445998dc60ccc207843793e62a4c1ac81fb086d0a4e41d82f319021b8c20789f3180e2a4c60485988357126c14988dd10aa230c2e787bd11fa06ac3b98909169e133c56487030db21b6c1bb874f0c3506ae36889110356241c384842b1ae50bce0fd82f292271484248429380c20a4a457c6d11af5211e19388528f9b1b8c38b47bd83fa0dec2b986bb1772) (ReplayFast.packedGroup 6 0xe6c3d143db8da222bc18282e510490cde50788f083df05e44498799000201bc0ef817911c223bc0f7889300d20a0c08487f1066e25fc11283af9642219219bc89300d207520f7c00100de05e444981ef0a0a115c0a78119117216e41ca847f01f61c4c1418045076238b41ad89f7015a1d6c70d41ef89e6278c45c80fb075d077e369833683ab2bdc09d417980de00040f787e502f2108c0ef417980de000444b8179112207541e8882283ab13f41ed84fd09e6222c0348139038206d46dd8ad282f3225c00086d302f20cdc1d086d3021a0004034813903aa086c0bc83930d660bf617e8894886f08b436885d51ada26721cdc565073507be000806f03de17d42408423845a1b44086817914aa3a8c4c68c3706dd0cde21b80f50d2d07be19b81ee8837036452d43378da612020f7c41b0b1612ec0f7833591a20ed20f7c5ad066e13f40f78413066a108a25dc06f0b16043400084bb00d204e40ea821b083605e41c982fd153d07560ea82fe8b1701bc25d80690002162c34b8480883701bc2fa8001083612ec3af83a30ef223dc4668831066a238a3bcc0690bc226b41e483c70716261c5748105027202fc467475f80021acc3a7ca8f10611ace034810d027217d40ea8069021a04e418182ff0d6e117c114848b1416364a20dc06f0bea000425d841b119a0ed234bc10d086e05e44c680f706dd106e034858b0bc226b44c3841b01ee0e8c6a68afe8beb025c04c85b1869a33022c5c10501ea04da20dc43702f203dc07a841a89e716e41ca81ee897700041d0817909032f4c19bc8c5076907be2408b1e82f304344e6406f80de07ba0a4c17908f901be19b883f00de1f2c42c8c070dc6286444b86d1111a04640a78149112213f422b847b194a26546f886a30726191426684c10a9a17d42d3859d09e6256410d85a9056e349412341498dc61b44000810d097613d438c8149065a03dc07a8ce50fd112ee446848b16261abc44589610b9e1ef444a41498da200040a4810d029e1b8c4468119132a1c6425f832d19ca1fa403e816902ce06d44f2814d0976122a19bc337108a0ed219bc6e30666302419b442390520ed2037c06f03df07bc44941119a8a28b2037c58900de108c2c5806f107e162400086d3021a27341d086e3021a03640008119090a0bb407a81111ae1162e037888d0b12000421b858b112116660fe861a8b1713f43718119180e27b42198ca50b1603ec3288b77026a03fc0c889970eb110de369810d139a131409b85b107410cd6192843680df01842c4800102321664037874f066a1e22037c6d3021a01bc4e684c5026e16c602f8198898b1b4c0868137026a02dc4674485965a0bb221bc1a509fa0d7c500835b0a660fc426289d686bb02bc29941118da621642dd87e506ba13d424584890d661154357846107261a8c088854f1132225469b867b197a2e921aec8590dea053c4468bed0e2a265444c8651097e133426087310f8a18742d888951c021c2c5f086ad15822e921a9c2b30e790cde18c843706b50cd64f6841309fa10cc22b835d066e0cd434b8353099a13042428d250ef22c1c4ac4485898213342dd8395082613f4124824703fa07ec2c687150dbe2f143d0875f0f2233ac6104353866e0acc1a9848517ad12de27c8c3088bf1adc0cc8a4c85fb153c0afc5ad0b25044632586d30b1e165434e821b16d21c5419684f515c20c22037c10d0da60e8452688cb09121adc04d8091036a12dc09983091aee01ba063c45f018e11fa047c1d90b250006047889d0002057c0888a8f093620e40308069113a1fec584810502122c9417e8a950f9e21bc590c20504aa0b0416780a0952b2c8454a825a964b22740348b090212041459287cf0f4621bc112820504aa0b041a64b25821201a43fd8b2110de366c10580a10452096a590c3bd10de2c361058c4a96132bc40988191036a0ea61d48ad28223125c1d08a8f10720184369810d131a1fec0888af10f9e0c6402e8b110262026c0c88c5b15a52c0e07a87d883ab060c0ea834c9387001c02e8b110582082c151c22904a9023e0478893000223bc0af82a301f6043447084330a0a1e6444988c90232053c37183330632103c6ca89c295ff0e2c7328cab0592364a56fc7ab04a90a8e151806115bd25fe07b897e95bf126c0348afe95972bc45844713865a1c4c67882fe8547125c1d08061054525fe07a882485471b4c4c6811115962092047c15f00022b7c3f2808f09ea13f444886d3021a125c4c683a1092236cc35b845506e20a8c581408f95be023c07d810d08662242047cadf12fe208c0478b0c963f11ec34f86a10e322c7c2c94b0d87a222424bfcadf02be023c448849b00d22f3c196897f05fe08a43f28b110fd203d4586408f8002225c446815f0da6125c4c6888b05260cb466082ff060608a417286e3180e0ce43f487150ca22c4441184d101e2023c6504b1180ba03dc586caf102622c260da80a09607208c2688b02960f194465249d7866a02bc66c89d712b12bfe0988af78322103a578c063038204c2573c1b51d110a8e07b82a282230b940884adf890610541dac6e306660c641da4ad981b2341a569ccc118b20bfa565c31900ba0ccc55ecd0706b52a7e547883289071b8c5fa42a3821a1b4c6d18303060a120c0888225054604c402e806306e236ac0504a9989ca))) (q (q (ReplayFast.packedGroup 6 0x69e0d0835e82df2fe40b7419780aa1c640cb8b3882df069c4828b2706a235c40b741af86ea2c920b7c88511b20ccc282890110321204292822d06b20d6c0d782b90562064433c88e9073e36d447d89f7163605cc0b789e28cf312540868a55115e00a4403450589021494325871b06b20d6c0b982b90562275c17641a78cf22354593823b06660c7436b8717090214940d38359051222c20d3c6d7156a1c5c1ac835b0a0a1bea0abc1a702ad2cf607d8ac48cf30ccc18e86d70e2e19e437e4b27964e214c61d890480ab1b7c370805496731c5c38c864f0e95015634f8054964f0c9c38e8333164e23544288a2f064e1b5c597c4810a4a1dca593c3331ad2211419386d7157e31a4263835906b6303c67c4b25897e29423b9c7730e31187e3e2861e84df13641374b1f8da6285a57bc6090d1927de1ac835b05720ac44fb4ad18c762e6a553c015001a30fa54ac6eb0dda2e42513c4e7144d2a2e3208bd094c718dc4b9870f09ce2e4a362c8c5082e10543624a6182e62c6a4dbcc2b17f919e633c83588ee732041ad81730ee5043e087814501ad24ae2f182c91256028223acd5f08e910962128502928f018c09d47b388ae1a8a3d7c6d70e2d1e6624c8ad08f13125459b476388ae348a3a4c6d114c11bee055848585122472240c71106a200721dac033071d0eae1088a8a86ef18cc34a426f8c2e1bea130cb4108162cbc150893482ff013c45c404b89da012a02acc3514ed007e268895f0242007c02a416797261904400401d80020ed400e889b128e059c44c81f31126201426786d701de22345b3860919ee2fa453c8477112211541ba856d07ee225430d858716e617bc2e885dd1b5212841d08b4682cf0ed40008805112600744a3817f113603bc0f984cf0dae22345b386090c1a18543088dff112a37d423b89b702ce1e841ba802512b21e442c38287070a16a4553417f913603bc0bf84cf0dae22345b3871717d211dc2f7856d190505fe267837682cf14040b88d14803b2bdc00e8001076a224c40280ef111a12143718339067621643c4889503f208040bf87330eb21d340d48121152a046a054c6411749012e31d870c803b0ed4449800115ee012c05484d1100a03bc5f4889903e6059c41f86e3180e1c6442c89630a5218dc3cc827702422254130801d03f205fc39a831682cf224c2688823099a12fc0f9848102ce2162054c001100a224c077889903e611c423b80dd0d3e0dd401287170e321404137883f00aa067c42c89630c6e1e6413b889504c207e418b87370ec61eca02ac4770a6a04840548c2d075610d402a87490f5d09be44681fd1762378c44a873d1a76195444b417f96ee15ac3e541678fca1c3437686eb174a01fc5318a25052a09bc009800b01f205a40bf8166961318f4656404b876a224c000880515ee0ddc26684bf01de2fa43878481107e2f3c5e68891112e012c1168870890318244468481112a18f442c437781de2fa4446847114b6115434f88910e321c5c5b484f50a02193c32488970cae14d40d48ca106ee222c08e80fb139d2bde1da8947800228c4402404b8dc62f3438c8717128e225c29486450b4a0484025888a928f1c5c57b87188eaf27443ab8d3a8f67116422d814289bf1cdc3d984de86ef0074077847108ee1a7c22c87170c9e30043298377128d2c1e1c0847695ff1334213853495ef14046004ae197d2249a56fc4ed09ca0582565c55f0afd2b062768a9f8c821c32329c01d01de07f4024804f0ca50ed600083b517f220421dac3190e3a000440583b4952b304c6924a6b83f21d643a98384941307e42ad44818b8a07f417785750ae2008c0718c8880031204000888686a70d7c088835294030d6c0558289181e2c6a4fbc193132d27b63258cde93cb157c68d49d781e22c6a4e6c88310f6282443a49978e9a350417549958b5a29aa465c5c30d751fb637186a28fa703cc65747cb81c62d423ccc7cb0f1318f438784e509da2e9437589608f0f105c20a871a8977083c10387ec890312ec240475f89fa357232bcb9f0cae1e1c3e984290ea91c4e1c5858682f3192c0bc46b39802336438b469781c62e9a33dc10b09110e6e1c9859283ff07fc1cd41ef80be07ba1edc39d0d9e174c2ae8bcb07b619ea2fac19b1c7d12ee00084bb10e1123e24783988b171b5c6348c008977000443b83b48903000443e4423870229441fc857487b7168c2ce81e7193d0d76055835c87370e0c2b941df90ce0dec42e406f978e23f2000c39b00de23d43fd800103be1b44116842311d60f6c022806911860e7c65d88fd0b860dec52883b3097e133c2158909120e10b66dc89110e0d077e037889d11ea2a3c41c839b0ff6237400081191206077c475845707b6011403488c30b720e5423d8ac5076213fc07d8527085a11c406c8ceb026a1d7456582810ea10f6e037800107362274547883900c21fec09d8d4d03820284437822905822b7a1d7cc1d18ed0e6e037889d10aa3aa443788f50ace0e6c1d78a8512110ebe4888960873712fc26789091222306a141c19b183d07be1c582111d1d07560d284d114ad05e62c8869d17d901be037800102f207bc3f884230736238411686d1112607544178b2d035e22e41cf8cbb1a7223b20eac22d0fe20a0c0ea8109075e25fa1cdc22d0da21fc402e806307b6041408488250142) (ReplayFast.packedGroup 6 0x213c47f88ef056a30cc41989f3109e1fd40f98e1d10d22b0421a8ab5183238d425f89e50abe0dd45748d170d7110d60f9884f00fa387455a863d03de012c13e85eb086a181471a4c77912e1fd418c8a8f05d60bb441981f301b222043668c730bfe0b3c160894301421e8c0848c7596221f622ffc6790fb217fc02e82a28cf30b8c11286790d3531ce08282e515e21a6a591c7f50d962a4c06c8881021a263457887d912862b4c231810e952f2fe440a4a8394ea1bfc1fc805b16ce11a42f84a59952e2c8a255c359048609240b8828f1505123e36e84aa88fb11f423d80fd091d18562eb865b0d1d17c62f886a28c1b226c634888d1ae22e2c0f981fb03ea1b7452c86fd0c2a18345b3ce4716cd296652c88970dba016c4468a750dfe2d44636c4690d45296642c8895113218cc52c4c6983fa2e2a5f0c0690bb6096a253c4a70d452b8644d8d71169928e62df80ef146208040fc8be107021a5c5704a038aba28e24efc05b08c2121c501851900011c4e2f08712831312e40c447ed80b61fb23a8c5d90d561d22157c2af056e1d42246c463020e12322fbc0291af10c4e146802113be0c4c38b85f703b6032400240e5911e039262ecc79099613744ac8cf9034d199e3778666897b0c8425e4215842a079c72b40a98152216262cc64d043e1652625c2b7048d310636e86a2987f18246f940a98c5a02a25c5cd7105d52d1e67b8890817302e41e240ed81da2e2a5a2c6fd0dfe0fe45a3861a82ef0cec18981770e31191e3238b4498771b341808ab9128530de02d89110dd20072146c33906220a3438b4c35841a2162618c7150e360a1c66c4c2f844a2c821bbc5df06ed27f636685d913f91aee1bd85c31492038c07987730d7530b61158e7c8aef15dc35c43d98d061a142f783d89857073c74a80008fa31b041ca85b90b25047e0b8811e8cb3105c3e88658959718ac5654b5985ca2d62610c20d13c9307e04982cf0bfd306e103825698271ba44e84bfd83b21cba5fac2011a852fbe5d487088ee71334260846d0ee50a865f782a10e492fbe03e8dfb0bfd0a8603e85ff054209d25e1c61117850b2616482d1001e001c00887c297532e745d4862510d52f860778baf1ac1016602c820b00752f5e1c1892697a703a46ba4a29889228a2583c94d016e09721dcc49107720e823d8c4cd160d141e3d885070c4a23e25e5c18306952f2653d85910bee07925e0c067078926ae222851313552efe27a876296a3326c34e854f0aaa1bfc5a886fc896b1c2c70284b50e112eee4888708921f16cc2c8490b910616a448785cb121615744d4883c974f18d4276899a9733180c150866c97070e544604b7b906e13a44794b73882a2d725b5c17118812d9e64d892696c323144ac4b5d8826336c4624b2f8d82336a517cc9b1ac6256426c86170e05036e26c80da9363029c540478198121b5c46c4773991215ca37cc625172118762e1837b1bee1be423b43d787ae1872242c8471362177c319820d05a209fc59483b5880e0ed221accd10afd06760ce8157086a149419986e30f0106ae24281ab11b2214c51781ab090a214c46c86bd086a149419986e30ee506ae0d58b5d06662cba5aec4350a4a0ccc5ae4b2f8dae298c36b86bd165d298e35e8c08890b1af40ab823b0666298c46c835906b602ac3718717181e1212531c33314c52d7636b815703561e02531c6d7035608ec0ab84350a4a1e0635e87808f0f15bc1fc846e8f07131c639408982ae10d43c3808911f22a3c41884eb176a219a3b3c32505d90af63048af31aae11ba044c333086a055c2928a65151e0c64723835906b60bac05581f904022ac43b387830362022415e4a018f0e10d40ab881714c620023c3ca8f0d7a0ccc21a852506a235c43c383590dc6280438b47818e2e0d641ad82890156303c15e878103612d6e00780070fe510d635e848087e314cc1f8843496a3136430d4b478bde2d162aa858e923b0d7448e445d894a117423d46238abe188a06ac55d0ba229642be80d5007300e41b64a078e72281a5a1c6371c550a4e2dc85ad1175067635e8c81090214941998292832f23a4086881882af2d0c19980ef033a2d0c35e81570f0e12042928b450dea065a5a2c67502df1af40b74b438d7a2d0a23ac3810c2611d25a1c319168522be2ea88ae942f08b436886ad0d62285c72b4b43951e1204292833306b20ac4149c787052629861ad83590156298209fc457027d1f2607987c88eff1b3c3bf4b418da23a5a592c5c316c129f63688b248d371b3473345fb8bb629f21abc2090bf504fe34d813e86a70c941a9435586ae0d52359c7870d651ef63248dfe80ab1b5c02a45c78b8e1ef232bc4170cad1dde36587768eff12543bf49918d9a26424beccc112f905e6361817893db1b0c4f64b39800e30da593c6cd19b90c6e365831a964b17546ac45b58d8e16d210cc32104310eae00383aa9623001c5884b2180222c82183c6d1060d054e3668152963710245a246ab8d5631b238fc6cd0e3d29f624b8a7c941b1574506410f85ca043a3ccc1cf0f311d8e363876294df1b1c537479d8d561e7255ac4e51c0127de0e68d8e93af0d446b848b18d963a42354c6c90d51035636880d4883b159c20e429d8c6e37520f6c29d03d922be2ae89a88df7172c3ff467980c60952282c5cb048d044e01f81130141)) (q (ReplayFast.packedGroup 6 0x7425f8155150a24020aac88107b223dc0d288ff0242213c2e5815501f22054434805b0fea359c48186e305d60bb418980d9065a119423ac3610556246c084813114e20bfa232c1c301e220ca1ecc121109e055449b412182aa03e440a852500b6247c4198869024231dc0004121824221a2150c6e30625055618f8154832b15cc177846b0fd90556419886901f2205470f81c30fea25ec44040f981de0bb400e84bf034a23fc4688c0b01de28c423b81f306ea0c7c41984e509da38d42f689e5147223da012c319133e260200ec1a511fe03e448688f702aa00742668474803b03e447b81a5121a23fc0d189010542055417781f904022fa4468801d1ac21f2c654401d832a20cc02d85250e22007407c88f71c3a213c0d2890d004a23fc468837b0ada15ac45e87ed08ca115c40a83d911c9119602d86e31806301c5bb8481187a06a44d843d9838601a424b813a82ab069447f80f911ee24340d18901032a20cc150805b0a4a1c4400e802511a203bc07180f3102a070c0b1813d17460554579877308de0e0464487ec82ab04f41748e1d10d2213c1f2832d02a9068e2678611143a068a150c2a1102a240c0ca8833004a1fd41ec81c302d21c3c4348ab304e624f41b343d98542225c232881507b2240a232c815120606942928435886a22021eccc7710d10a860d288ff01f223dc07782a10347133c6504195834a03e448688f711fe0f6448084d1151e03c444b869714b6292c4af8be908e211d447288bd06ea11542328903122228440d2890d092e065429884f512ce0434440419591ee069447f88d10fea06540d184810502135c1a0888089af125c365872709ea147429784210eee1d842f344818e7a1ef44ac446581e2134402d81a511fe11c422a8a4b117a296c472847517d229dc4688465102a125c2408195034614b4600852b0d061c5c33e82870c15120629884f511021b4c575446581e2134402d8a770d2e067c5188a3917ea2f9c3248c230e2d0f660d288ff0c22135c5564385841a39ba095ce950256260a07cc86901f218f4387435d81e60bb2012c1a511fe00942e5884f10d2243410685a9161203e65548900804b21a406c802501f2213c53a82ef120238744888c1881f3036407c8a6d106503e601280d901f2239422b8a790543311c48040f9804a240c434835d102a2fe444b82cd12061b2c06c8a7505de24040f989110e1e335c150864101f238d428c846486bb03dc591889702430b34696402581b2069447f8be910d230441ae84fd11ca1ed457f8aa9004a14d42688833070a23dc1778e1d1102213c02d8525090203645f481a511fe234460183d9102a04845d78c3d014e0aea1ecc10d01ea03dc3698604870b24044688567183218f41ec8c83055628ec512402580b6069447f8c110f6a2bfc1ae80d917d2234421584310a4e11dc34b8c03173e1cf43c887bd070a009417747bd97ea2faa3dac35d1822016c292848101b2069447f8be910d2064429587b503521ef45a5858b19a51ef63da81a90232016c0d288ff01b20d7429484770a560644608852509022fa446880cd18060aec61e868307ee1ef23dac05b034a23fc06c835d0a5211dc1ba86970a563044292848117d221a446888150f6a20cc07b80f50fb2300c54281d7163a24040558357187a1a0c47b85ef07ee2f5a3dac0d914d90d76608805b0a4a1c4400e80d9034a23fc5f4886911a21ed44bb81910a5a10c41ae852f099e0f6457a884f00b61b8c38c832d115514b66008715186229dc296868292ef069447f805b0f6a304406c8be90a6610c460086e30e291e7e5fa87a086ab125c56743538e161c3c64f8c82834b0694419831f06a60d5449b884e834b0d54427835303fa069444b88d10fea1aec45e886905de03bc40a81c30f3e25044a7888086ab22040d2889705b60dac0d2889712ee20cc1aa8a11952220524bbc7f513b221a2339c4490126178c349867314510d560d2889712ee0d0448186e306aa20cc18f87f5129e028c196867500b62344188828d02ee2e8438b49f785b62dfc3668a111d2a361c34d4977834a352c44b4355834a225c16d81c316fe240c37183550bc60e84727805b065a0cf44e2871911ca13d4369810d1b66263463a4355834a225c16d87f506aa25dc4dc825d152e253c17d89f716222c0a54bc1a5112e0b6c7274355834a225c16d87f500c6253c727435391ee0d541a9462f80ba36422ffc22518350d56190890106aa0ebe18f883286a723dc1a9883306aa2d3448043558c5e36dc64187088287050c18a435391ee0bac0f9898518fd069618c81a4866b34241d741a5866a240c54b88d1034a0d7c0cd8dcf13e6391c5448bf5120223dc3748e4c834b2a4c4f9802103e60694030888111a20aac1a98e4715120d5448086d50d3e2e9c70e884f10d231cc2ff4ba793a22e9c25f84e508de38d448ec37513c90d4e4f988810d9a23441ad832d050e0cc47238a8912021ba439384f50a620d7425f873d13a22fd447b41a591021b3433a88d1106630cc0d2892d065a0a1c54d833112020d4c374872709ea2472650c6111ac92a8e25f8aa2993f19044344b49897e182459948df9356237c5a44c9589c238d2513c8ef144e320c385870909c218b471a4c838dda1bac71a4c8186d60d9419f897498ff2a6c4804605931a1f6221ac6cd0dd2) (ReplayFast.packedGroup 6 0x28c40f981fd11da18f430548e1859a21922dac10905fd140e32585b3072a33c42da44239126108c43e82e305ca08b4183882500ba095410588648847108c116887c884727dc02d89d911da224c43e865b0b3e0c1c0518063060a095407d810d03e623846018beb0846140c4f149f78b7e23b44ecc7f910c9273e116884e937f2c444dac109014126c66398d9f0d3625ec4cfc0911d3d267618f8865105e18f44b08db7156a1bac671499995ca0c02395c7cb01e6322216cc2d90e55001e0038c808243001c0904475800e11d2095c0070255264600389f691bf001c46f4987800e30aa4bdc00715cd039600380e492f3001c61d4039800e00e24bbc007160d24ae003892a81ab001c06a4779800e1de2183c007060d25d60038e948fd7001c3f54967800e2c9a18dc00706351f6e00387da8fb3001c3ec406d800e01b24a8c00712e9253e0038a36929b001c4fc494b800e27624a1c007137d19860038660927b001c574465b800e196a492c007184d132600384c89237001c4bd4915800e246a1b6c00706d90dce003837287cf001c1f34913800e261a1f4c00707d10dc6003837087bb001c1ee48a9800e22a2486c007129d240e003894c9203001c4a148ff800e24f246dc00711b5234e00388d28537001c14d48c7800e231a47bc007141522d600388b4911f001c44740a1800e0282477c45f021a00a23ccc0070a2627243cc893c91cb21c4468ce3b104122f62808c0f0a6122be0738bfe912f1b4c526810d092a244a440c5e308922f022dac3950b72192c2da80fb161627b2339c5b10b3e08b41f645898b1219ca30ac5891731007630a801c90f330b400e4215842a0072434ca030039213e5f0801c8ea31d4400e483393fa00721dcc5890771035606a801c902b285c00e47498e9200723fdcdb500391fe6457801c8eaf1d5c00e4437886e00721edc3db00390c1e183801c8fef162468c47f592a200723cec79d0039084e109801c8d571aac00e477f8efe00723f8cd2100391fbe751801c8fd725e400e47e593220072354c6a900391f8e6c1801c86370c6c00e47e19bc200723efce23003917ee2fd801c8fb72d0400e47d994fa00723deca0d00391ed672b801c8f23162452e478996260072379c6f3003901b6036801c8eef273c00e45a58b4a00723a0cd6d00391b46687801c8d9f286c00e46c996f20072338c9fb003919b669a801c8cd734ec00e4669933a0072332cd27003919864cc801c8cbf2f6400e465b936a007230ecbe30039182e631801c8c0b2b6c00e45f98b12252a2f5cac3003916062c0801c8bd32a8400e45e7942600722f2ca15003908ce119801c845708ac00e459b8b360072113c227003908c6118801c873b0e7400e45db8cc200722ecc6690039175e332801c8bab196c00e45658aca0072116c22d0039174e364801c8ba31b3c00e45b18bb200722d3c5d50039168e2ed801c8b4316242f4459f8da200722cec5d3003915b62eb801c846f162411b45638b1219b211cc589047115762d3801c8987168400e44018b3e00721f6c5a300390f662ce801c8747162433543a18cbe0072146c5890ce109162b1801c83c7157400e40a78b120e8a04cc5890bc9025e2c483a08087245400e40418ba2007201fc5890bd500f620084508023090c0538244801f03ac65740078fc6026401e86cd012e16c43f1803d0da2007436687fb0dc600fc02082ff065a2da43fb80070da61fbc4e287f11bde0b543f040078022001c00787d7063e001c007801100861f5a0d5c6a512e5010e3f1803f00820bfc196803d0d9a1fec37186d30fde130c00881aa807b010c3f180410022001c01f800f007a0c7c3e187d7060a1ac4560870b1b8a13941f6403d807e078c008800f000e00f438e87db05da0364078813103861f5a0f1c011001e001c3f487e3063200fc02082ff065a2fe41ec87da83572a445ad40438ff206ac3f280430fc6010401f82ff065a0d043fd83210fde1b7422b8c9b0dfe1364190805b0dba1fac3f68311051a078c2fc8740898700f401f82ed01b204c44e281d10fe106ae00881ab17f22d6a1ecc03d007e0c8e1ad8ad9152506ae3fc80410fc600fc18e86dd007a0044003800f035620944f986fd0dfe07cc1fc84c306461f7c12a8e0f05fd0c8e0b682ed00b61fac6848335183a256406585f083571fe418e803d0022001c01f800f123e0bb43eb80d9038a04c2021c7f90dba1f8c0218011000e003c19083230fd22fe43ed81ab0f9e2d3c3f883538a261e22191c05b0fc6010c020803f060a0bfc35b832d068212445b887fa831312f437e40d381a606220d2c323124905560788d74803b0694480886906a6007447783d902aa225c0e888d109a6213c1d7c2f30ad90d4e6058353003a23bc27583ae8adb1b745b786fd03ea2a0a0aac15512021b741a8887900b6234417686fd0dfe0bac079846918e22a0a296c6dd05da1bf407982eb03f22a0a255c4ab06bd055623289030dd2007447788690a5a18b432081548a5b00744778a9301e238ac41944d7858a375a232c31906670ccc371805b15260c4c4f943d9902a03bc0d283d8886b03bc30e871c87b329d448041a590d200745134155992a1c2a090c069021a0d544c18e9481f31b3437483410e4d007609080f9102a007425f81a50a4a016c0aa889700022a1421a890082ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19f44d2852e84830e942e7805b0822104c26b880b07620eb41ba8b7306f623342ca8001047e105420b87810cd614bc46a846d199a0904177459580b6165434087458dc63022340c23f0ba2237448885131392396415386810efd165602d88d90f0223745b78513092a08fc0f982410b2a22a4340c10d10ed16560f1841708221abc2c287df0c121a0446a44d78b9e31aa1a9c41508220c96267852e847f08fc000886511ba0c942a788cd18ce12fc26788d90dd2306442f423f864a153c466886511ba0d4c46a823f10be135c4b6887d101508fe192854f119a219446e835311aa20a42ab8087082e104c208805b116616e4175859505da1c7472383b100421ccc11f874500a120a642f889310520cac45a489396860c8446c4353864a153c4668557112622341a9831905d60bb401082030ee2038c55848938b66219446e83250a9e233420b84111126202c43b834110be359c46c8683055624645ab88289127224c43b48b59ace2362449c1d110ca23745bf89a1122a217a432c3250d3a298a417c05b0e290c9602d8325119a16b4417432580b60c9446a85b3105d0c9643288450bbe016c41785b911660c944dd878090fb2fe4446432580b6237443e832510162fe45b988df111921f60008c67097e32e426788d890d30b6c55543258bbe1264034844517120f24053886911ba0c9444682db12d615ec6bf432586660c9c19288d9137a20a2434c44513ba22d44d5486580b616ec41743538b76016c417835310972fe440543539096235442f805b082e21dc34e84150e2a237435088650002135c04b88b31a460d4c46244d78c66111424c85dd0d2a135c46988b50a2e1522432cc67097e133c60988d8909716ec20b8411056a1a0a417c413082e163a412c9f316c61e7e3cf861a90231bd45c5456183fa2dba247c1fd1aa50f9627a818e875f0c841d7401d864e0eba000c01d0642000442588c9075d0cde16782c101410a2e4ba82291456260a118c2310085000600e89f9000220440778996800321940008893003a276c1f28b53003a0c8436e832d150a12fc4a94001803a1b7418e86fd0c1227ec19b88ed0002219416782c101420aac00e899d17f2204418e835106b221f4196810905fe093c2b04001803a2fe4408831d0dba27ec19b88ed0dfa18244ce88690b4e000412a8063051621f2000c6bf11e200741a88bf91022000418e86dd066e23b463c86ff097e1bf41fc8609133a2194464887d04520a2c05180911526123c0b680d9065e317463d882f094625ec03b8c7317bd0a2e1a886bf000219e436688650d36240435a86b105ca1c942c288250c2a0a2a434c35104ae097c03185619b7e21a42bf86bf0d5a1ad42b080010d3632cc11c49fb803a1b745fc8811063a1bf4304899d10ca232416889fb13fa14b447689af0bbe01745948257071e0f8403f89d893fb178c6bf49fb803a27e6577882e93b3288c13c499d803a07cc5b748d785ca235a19bc3370039265e53a801c9323178450f4947839a251a4bfc1cd11fd252e2d180690fb524c6358830291eb08b416d8ab9121a1d42479c1e30d710af626d870283770af40dd88c691c30e7424648b987421c8a3a5c5b10985173648688da8b8325d409c44238aca167c17186b8862707f423a40e781ce28f20c9c54f00b6064c4cb832f050a0d620c9c33103260d6a00ec01d1c5e00744798c3706261c220bfc3a10b6205fa189c0f1105e00744798c3710ca18b4320831286af15b41d0817f8e4a1c8c3478e73031a0a64480834a803b0d5c00e80ef11e605fc47882ef06ae212c00e80ef06a223cc0fe88ed10ca359c2e088f482ff212c077817f05dd0d5e00e887d129a17320c0c115031606041b3401d91e6204400e884b11c221f4696882f063e03c41ab88f106a21d2c1b4832d068223d45e684228e9725d44c18229025233fc12a435790fa0b6c15ec4c906c60cf44ba42318ea2018c486403f8682264200ec8f3007e23c4118823b06ae2b3447688f502fe0af4464874b105e007430486250c6a310c2ba857105de338c01183810aa2038c25189268e9705fc23ac0f105dd00760bf8db70e1e13941778ce315e61fb4432854f05aa007215ec8b906f62c9415e8a4886af05fc4ce82ea82ff07cc0fe898511d900fe1a888f30cea05fc0fe88ed10ca359c01f88f486272a64385423184e221f20bfc2ef10ca21f4078882f1296246a01fc87d1126219437185cb00b600fc06c80ef05d203c44088313105e276c1968474807f23cc43281fd11da18f40f9887d1126172c11d82ed063e20bc498890d13f605fc2e0881113b6393c23a82ab122a25fc12381090ac20d5c1188045027215fc1de803e8b83224c4fd88f310ca07f4476863d03f607d40f9805b02321d2c32581e313b216145f2855b0b8105fe4fd887d10ca23cc0fe88ed0c7a07cc176831f105e24c448685cb13fa20443a5864b13f2182c0bf474b90220bb418f805b18061b8c2e588c90e2a1c5c19d865318961d2a4fdc87d10ca23cc0fe88ed0c7a07cc176831f105e24c4486805b18061b8c2e5821b047a08fc4fd833b13f21c5434189fd10222a04056874a93fb393c17f8109122927e6322864b0b3e078c30589f893f72da438b859f03c6182c32289f98aba161445c839314d127de07980f101c600145c6831693b321940778a211172) (ReplayFast.packedGroup 6 0x36407780f1020e15f42038403070e0fec42b82d900561ff44a18168820f08342d385e10bbe0f544358bed09ea2734401810707710f6e51d82a487ab169c1268305060204141968b69102d0f4e18d82a503e636dc23a881c86af074c486404d9806301c21583ad076601345c042a58dda1bac3568357002a005c006836d054a161216cc2d90d4a1ac42e643cd8e3a1ff21abc6ad0c761614201870e86a71194488432588ca2e9218dc6ed0dd618ec152c63d1735090600b8e42837706ec264423f8dda1bac23a8b908427111c1e140d589da1832046c80117f22162045c02d0f721edc3ca87a5072e191a043c4cf170901b624a8b36805b08fc03688cd048201b44668413082200b426b88b2805b00b406a808b11b100b60168087011a0a94459408d80da0d5c4664087811a00b403688cd0d321af404388dd11660e842e1837b15ee15ba046c06d119a104c20885a90ada2d94459402d882610441ba83ed005a16a42b68c8a805b01b4046838d005a0c9418d8693042612644058bf9111a0b5442f4213882a104c1e4839d04250c6e06a88d9074217f418d432581aa236434687e30baa0c6e46e831b0dae1b1428684610ba20e7405cc493090d023603688cd01aa236420184050d1a1a541d085db11ba1b5c36283571166124c2a588f70a81022e1a98444810f15b41ea83d3079a023404580870d7a1b0446e8b6110ee0e841ce866d116219c418d8901087602e46fe42a587da11142b6841516ba08ae1ce8493078101b6036822b116501b61928845054a202c5fc888d07aa0f4c1e6808d0116021c3a28b6100da21da192c0d507b60f54043808d01160f341e982a510161d145b0839d0ba208ec5fc888d0b3a035446c841708221f8430288d50b960d4c33e84930a2618242438dd308c20e1c18d42a5882a104c109859d073a17940f186c9054a0c941f684970a2a02843b0844707910c9624b839d01aa236420a84110f12042c050876107920c9422343ed81aa1dfa120c8d501aa236420b841104810f6e1ed88dc8483184412043db91b2105420b86d7105d0ec63758de68713139c38740d5847e0352072c4450d2903561ea8087011a0f341e9808b01aa22cc1ab8c5f0b9e237437480e50e110d5e209841109ad039630487570b2a235206ac3d507a60f34046808b010e0ec444680e517f21d144058b610ba20e7424b85e913be0d5c388808902ae159c1ed88d50a0e03521abc3b1111a2fe440583d5010e023404583cd07a61d145b084970ba20e744ef88dd06ae317c2ce83890c0a0c6a1abc3b1111a03944228bf910160f54043808d01160f341e9874516c2237448884970ba20e744ef84170822217c1f68b9d06ae23523c5c513166d1d1620a8413165d0ec61d888d50e8a2ed442f4781893207442a547458ada12fc63384e7088a138420d831a87630394422805b082e10442e583b10cfa1a0c30482ab10be258438788cd097e07f46338a3110161b460e8836a8d9f0c84541400380062f2215ec611057913ce36184f28a071b0c28146bb86a2321a0bbc6e302ed1a0611586ba89a70d4426946218dba18822e3c22b0b8d19ae3638d228cd316dc62c461d8bc621a22f4c49711c10b660e682d88a93024c4c345258bbe2c6224dc5250935128629284a0893b149424e44f18a4a13c2277c52509dd113e292844e88a71494229444d8a4a1132290c5250a41147e292851e8003152400045438a8600022a3c547000115162a280008a831504000454b8a9600020e7c1cf0001074e0e98000837306e400041bd837a00020dfc1bf00011436286800089c7138c00044e189c200020e8c1d10001125624a80008927124c00044998932000229dc53b000114fe29f800088831104000444b8896000229ec53d0001111e2238000888b111400045398a72000229bc5370001145628a80008a2f145c00045118a220002287c50f0001144e2898000887f10fc00044e989d20002273c4e7000110e621c8000838b071400041c983920002275c4eb0001072e0e580008987102465f441b8baa28121f6c2b51ba10ec620a84170daa1ba438a88dc871318ec30e40e5847e03943fc885e8637005c00a800d0f15039643b823f045622cc20a841301ca01b410940e581ca0004446823f045622cc2d189f3185207cc40580690cd1039602d874501c909062df867c82a717441ce83ec81cb105420980e502a6084e59788c482a708ac459888d17f2202c034849911ba1ba411f85d30b460e742fd815313be18144b8838905cd039611588b311ba1ba411f841500b61b440728b5d00da084a072c88f11ba1ba424c80690f32039409d88c5097e106a115c22b0b920904422823f18ca182442f841308220eb41ba837b0b022332115c3b10002090442283a5047e23542d885cf11ba0e84491866b11fe223418d839f0bd2130c356822b0cca028218dc31b109519ae1d086711c2a1ca22e7c05b0e890ec6209841107620dd42e78e5311a9173e1208845047e173c2e188cd0d9e217a2e7c3b106ea104c20883ac8b2b172463243b1882610441d888cd09af170c5b243b18482211411f85a706a623640f18417082219ac2be88d50c12172433e4241874a08fc209841100b6173c26b880b07620eb41ba837b16e623342ca800104821a043bfc35311b11a062e78415082e1044335891111aa)) (q (ReplayFast.packedGroup 6 0x28fa129c7b907a220e2118c7dd0f8213cc3e74215920a2424460850311d105be4a5859f045a0c1c118821504aa179c145805d00c6196c48686b505ca0b8c3f787d507d21f041f383dd01f60424086812d0c32114405088790b9a148c1bd845708de07840b74215860e085403182530d56196a10ac437045a167c17b8749163e0cb41a08305040a159429f8214860b08b417b8b1f0e920d042cf8305020a0cb443b81cd012607cc18382310cde00d4018820b1146110429fc64500b61f344374441839a04ec21b8307046208b42cf894b102a1ed42a682450882190c226853f0e0e016c3ed85a9086e04643f58867101a24240cb86e30f65110624d84408cdf0fa41b9866f0f690bde43b81cd01221adc17282e305ee04343f78131068200d40cc83e7112d0bde17182e50d6a21dc0e68093060e08c4116859f0f6a21f41a082f70cde04c401a83e890fb21dc0e6830706c121de183859f0cb6243435a87ef02120434050887910ee0d823f5c3070462252c3f54877821a03ec21b894b03a2070c43b8d6b107121de0f0882d116e292c47147eb917e016c2cf822d0fd6239c43b8749065a0d0448386e30e2e19143da854d0f6521de183822d05ca0b8c00c805d04aa082c43547eb845a2c7c0868a5505c61e744c187eb003223e44778b11092a292c41a486589461d123f2c1cf037a02822acc0a7086d05be25f854280af133c3d3402d90ca05bc48388830d9a24145fc8817151200b447384950a26043424586af17f2205c441802d11ce0434432816f120e1b344828a89092a144c24586b7166e22345778835038a21f400c80f70266015c02f8901012e1f92016c865120a1b74193805b08ae31243d3887701c6136426386a30ab200b2446c865120a2bbc41a816f120e2fe440b80f518e60074428487d90ca24140eb88778dba312407988698d9e2d8a432c353151e20d46288bee84c72fe4044856704c61c2212cc51310ca240412c4865839e111c00042278aca089c0a9485f888a152a42dc3211031212e24c8b3485432dbc1508a74908b11143464829965e29441d3c3a70a5d0b1e163897488f713f423d880b1aba27a2412c20f1321202e29880ad0a5d1ace0e8836886f31b8c35e89c5105a1c6427c87170c8a301c5b4822d180619243598b810cae16941bc88268feb20741b182cd103d1e7e003879f037e25441b147e385b61e7c1b14079823601e408e438f887e0e3a058c0b501620f123f0c3810e8919de208892e885b10b43128bba8cb311140e284990a9510b621685af89ca24ea1d6c3950a9e0dec3b18ac514de163c2d789e1075a05ec14889e70cee19623efc355021a1524467410f820a03d4578810f014117363d285cc8f7303dc07a87ce8f4f391c64d86ff15921c0c36c83f70f1a0baa3d2c2e305ca1f3a21bc7d9020a10da0c9c3190b5a064a2bec1c901410fee2be83fb0d191e8628782a48b130b742c444f389fa13ca3cfc90d03a6001a3ccc3490a2e1c9a3c7c3a10fe11cd613f827701660a7e0c1829e8bdf234c3484599837e074c05044bb805627421e4c44507910c462258000853f0a7c05040e58bc6039212cc6cb0a261c9a0bac02103ea16642f98315062205d4064873480cf019c12c42c985921a4a065c05b17ea15a435180cb05d90b662cf82d8864b0fe42f78416863700ac70342a58ba622e206ac62d151501e605284ba805700ac03c82a501aa30d441f40d5805601e448886eb0dda0c9418d82a503e611d441180d50e1d00b601688248f1b00b43cf43af805a0eba00ec02d003914b6016852c832700b40c9472b805a1caa012c02d00491b3e01686ce890300b424044ab805a12aa19ac02d06691e260168b66855f00b4157477f805a2fda3bec02d16891dce016878e800700b40014755805a2d423a6c02d0ee51d1601689268e7b00b45174055805a015239dc02d14c1166601685988ca700b43294731805a336236ac02d191117d601685f48d8b00b458e413f805a04fa34cc02d175d0aee01682ba8ce300b46e7461b805a36ba302c02d1789173e01689448b2b00b462644d7805a30f225dc02d18191186016878c882f00b430d4415805a2ef2209c02d12b110460168730880f00b439d4403805a1e921f6c02d0f4d0f6e016875487ab00b43a643d3805a1e82120c02d0e7908fe016885a83cf00b453d40798f560a92015c2a503e61bb4375802b047601e41208a31172611d454a81c312362f4203cc31b054a07cc03c8db705de03c407787fc80f30a940f38079005608ec15286a50d6208fc086831b0712244403c802b04760a940f983d509fa0f4a1eac4751b6e20b21e9c9110d860a9436a86a50d621c641968301020e0a5c1b1423f860a0c0c19e810680f30c6c11f83d3054a07cc37586b108ea0bbc06c80ef07aa207c40084ed0cb6070c03c43d59b6e1ff432d809300f60b4c49a423f87a600ac11d82a503e61bb437586b1002a005c0068241047e0bbc06c80ef0fe6196c0e1899e87a71bb43758bd1054a079e0f982ef01b203bc078882110ae200c2768a34820f079c11b402b8056041a1dcc7fb045a29541cf42d9845a1fd2083c31b054a244437686eb0daa1a9435886ad002a005c5f980390afa169c2ef824d0efa2da41968301097500ae1e9831b07122444152820f040e0f7410686d50d4a1abc35886ad07b6) (ReplayFast.packedGroup 6 0x1f720cec2e31361049e0a886cd087a049c4c640c78cea02ec039809900d21f9c2d488e302a20f0c063882d034623a43748ac108a602447308c2f0879031e005889100e6238c04f819281770544388800b112202ec0ce869b0122018c0f48863185e366c06341e982a21a6c0318216833b0b9417187dd033a0b9417187dd00162244431806f058226fc10a40bb80e6238c0a8800b112201a40f488e701761a6c35882e505c61f7411880a70b560f1c1e28499151e068c229882d11d22b0443142318d361ad4005822d0bd6213c355820b05c102ee0f488e700d201cc471800b112202ec10bc22d042e097205dc0a300d20e94053854f0b560f1c1e287f70932108406080bb04be086c0f985910b2619341cb87930f3610541ed85f509f614ca0f4c15103d21a6c4bc8881014e08b20f4c06902a2002c44886b505ca0b8c41987dd014e22041758a8f03e620b412f825b052e26fa039c15100e601a42f08437135a029c0f488e70462220434d86b505ca20943ee423182a21b340348437014e1de42f0838b127a0eec34d8d9f01220b74495857b0d2907a6005889102a201a421b80a70bc216cc3d5825f055607a41c5893d042e1a6a0f4c3c50b0e10845cb407382a21b34039801305c608940b78dad1642218a039c39f0ff60544388800b112201cc063c0610fb901ce039820f00ba002c4488a8f105a031c4df407380ba024c0f4882d12f610f4578813b03d220b4039809312f6083c02e81510936085c12f88a30bbe14ec56a8600842f0b3c4314215951e20b2103cd930182365a0f4c00b151e22420cecd9b10c50546005889106320544005889111d604640ce415180162244475840f083e054454941e1892a1e2a0b7c05d00c607843ee412b8276073c05080c78242218a010ca8f10720084475810d0da626343e787b900ba2c445788131013606441d4402184760e5435f8a9313e6031c010812a80c300c401f86bf0476031417280610d362a4c4f980f1004220e409488eb0257048c0ec83ad0e5d04a61728b1f08c608a408741238fa229bc2ab872e80c31afc031810500c2152409880d901ea1d9c41c406180c6018403ac10505ca1b340918302806301d4018885c82470c641968abc8063002c44581190476048c461808902ae159c45f895d006226ba091c00b11162a4c06c80f118e6209a03ac1291186048c03a87c105c619e434d82cf10b901d642e81230252230c103807502430b0415140758242048c09488c3025605bc07d8109116e10cc050833709ea259403a82fb04ea18540f4420780ba018c3e081e185c61a6a094c00b111604845f888be8243002c44581190242177c09181e10f8204a40f5c2e30cf20b7434d41e18246002c4458675047604844ae85df023204a402e885d05a2095411486bf007e05bc45b821b0a9e164432281e083d31b3439686ef14450786114812b01f60bec4f184f50e5104ae005812b111505be005888b021a04ae5888a8f104d048e2e681228253022446141238b821f02090c93f10ba01bc3e08225040a095a037c05d1b3100fe2d485b30b7216b445f88bb006226bc42e40318062083442e403180c6017400c87c105ca1a6c461800b111608ec1998985090900661718225040e2d7c2ff829505a2188c135400b8516002c128824b02521132005c28b02de1f3432d800b024204343698b1f14aa025c291853f05fe263435b8491006a12541a083e70a41002e3e6865b12a20a2c00c853f01f60414018800b007e00d41f387dd03c2179c3e7403f801600c400c853f020a0a2c09d81c3007e083c3ee83d10fad00fe00c800b006214fc08280fb0f9a05bc14581f30246187401f8231041601bc43141238032251c1fe828b0a7e04140058039006205bc05387cd0cb6254412e80990786114c1ef83e107ba082c2f3833d074609b4154400b806200640b780a70f9a196c4a8825d0516002c0f481eb040e04ac2f1812307fa251c19e8d9f05520e8c1f0839108a60f0a091c7cd0cb6254412e812b0bc60a2c1028031003214fc07d816f02460d84196834110de2f340f088e682571f3432d895104ba0a2c103816f03760262037c12b09e601ba095c1e1118500c60e8800680331f3432d895104ba16a40b7828b00620064172810511ae260c29182ff13961a9c35280d901ea0cb4095828d042e126404c820d0af209a4303866f042a0c14183421782561f340188019020a0bfc196852301ea036417289cb02de190c18389f504a504ae3e6812a80631f34018812b8c3a126c3f140318516081c102812b0f9a196c4a8825d02de026424c8361065a0d041838bcf10dd006609587cd0cb6254412e816f05160064220820f00620efc24d844b013100663ee812b0f9a196c4a8825d02de1afc145801901f62b141ca87c10bc2246c10b40198fba05bc17f832d06821f3c5e78bcd0fc60062018c03111451f361148975000d1ece1908c848cdf1c1c27384e10029196e19f85b48c870a2c0f989c71069179e3668341007e2cec1b4851f03a11736102885c8b83082c42e453f93061702291c98312ea04c2125c28b0496018c48682fe858f01a424c81388517001c163828a889b018c220c90d06c10ff64ba8947136a04d2182cd75060a20e44f68834860f239c5e688ea860b35d43b64159806e00bc451844d07fe0ff40ac42f789a2))) (q (q (ReplayFast.packedGroup 6 0xbac0f981f9139e391c2a7873f0d461b9c37283ed07021e1a06bc83b011a008423c885906320ccc437886701ae01a42f08437135a029c54789f305da207c0f980d918e6096c3e18229040e26fa06bc86710760234010847910b20c6442e839f0ff60bac5498e4701e6035a093c5bf0b5a21ac01b82dd0085035e5fe8122818f168c11340c386a22bb443684bf00b628cc40f84e509da13ac5cd869701ae20040058271107621bc06380f3021e030c4338afb0b8a2bcc23783810daa1fb2061caed10da207c27284ed17361bac0618708821f13e437084b71be2202c45e86c481af1a5c2f680ef14622fa423b81f306ea279443387b117ea0f4a063c2ef08ee07cc48e8afa818718a456840bf847a19fa05ec45709fa197a05dc59906d102ce30786170f19026619f890d12a22ada03dc177048100a62f1802880e70b444fe406181421d840e7821302720e4c59e403980c601a402d8021120200dc17f803101f6344a01bc22d0b3e008423c869b12021ad417f8879136900ce1fa8c15005f100c68e402980d212641e4402180660434369898d00c200bc010832d0052125c01b8097045a29541b7805d064500de019803700420b9452a822900e6036403082ec806f0084019810d0da600e4248818d006a01844c6803707ce01ec29087d71202299c57840378066043401b407b951e00ba01cc0330d6e118c369810d131a1abc492803780ba0084196802f00c20c8a014c021005200cc0c8802f00c2316a014c0210066043409c802900d2018c22f8b1f045208b401c80a0806b008401986d3021a125401a845f163e08a41168037119e02841638039831a025c59b403780c6073c09c40358066125401086d3021a00a459c81cf05ea233a010c0330da6043452186b70042125422f848b005214540e78ad2804300d4019810d0fde16b42a786bf05fe086c01785670b22290c35b85930726293424b803106f6279c5e38a4f09ea046404486d316b20184010837f0f9607e4176851d0e7e0364569860500c6341c2984035806a00cc08682ff0452290c35a802f00d20d5424b897b08be20943a74035805e00cc08687ef05fe08a452186b50da62d64030898d0062025c52784f5006a2c441b683e907ce0f743ea8b4d172a0e143e1403592aa1f5c4188b4d00ba083c176883701b2269c098802d03223382017c03300c21b4c086898d001600e406c80990fd203dc01a8037104602cc44580bb092a04bc03d8097005e021c52182ff11361ad45278a4b112a27942c189a70b0a093c0ac863b15a6146c5d2407b801601ea017c32d001600cc01c86d3021a263404c87e901ee208c05d849509a204bc059888b005e017406c805b012e02f424884f514ee1c64297889d084210ac480889905ba030a05ec00b092a00e406c80bd104502ee00580330da604344c680990fd202cc01c80f71046017406c813901762ce40c18229045a028404b81cf149a02f62688bd48177043452187ef0d6e025c52640b3807200dc01a805d021a002c1aa8497016622546c985e10e26240c05e83cb15a61a2c1ff8453037902ce02e8355007200dc2fd8497006a016c086854f0166290c17f86b7043629341c9815e8167017459c89030306086c114825f014216a405f839b07850266019800b00b61b4c08682e514aa118c5ac821b045a02640348355092e1f7c4678903091a1c7c05f839305fa178412f8577079502660058033007203d44118a55045a086c369846305ca036402d8061021a222c04b8a4d0922125427a84d1007e021c44d8a4b112a00ac35c854d0b260e9c4af40398da604344c6800b00721fa41728a5516b21314114822d092e025c039403980160184086801b00ba04dc24a8497111600e4049809b04522b4c14c825504ba07cc10785a9112a0dec46582f10f961d3201cc00b021a017409b8497111612545888823007201ee3ec82be8073002c0868b11104601ec35b805d026e03c424b84950262016c03086d3012e1244043818511ee226c05085490166146404c803905fd026600586b100ba0bd44bb8255041e1c2470280990c4a2e9203dc00b021a017409b80f1092e125409880610da62c7c52188cf120602cc01cc039041e0bdc01d403985e207cc01d885900720e32039c10d08c6043c06b8db3030e12e40a5406186321b4c086898d00162cb442c812913861fa202cc15704c500ce0058891063200cc1718225024e218a019c05900e60544366800b1122218c01982e511ae1a6c16780610f5600e2030c009072100e61f0840500f62762019c86300b205440b7803906da00cc12a8965066e24042da403390c605440b7803300b200dc0908073045a0184416897b137e04ec6cd83bd01310186431815102de00cc473822d00e6238c005889103260ae40d3819280670164019837500e6238c168804313fa00fc2a78b0f0add01660a886cd0176031c47385b10bc6218c0958059049a082c46b87dc80b3054409581510e22002c4488061151e05bc3ee882d024210f403e8059137d04ae10281ea818f218c0a886cd018e08b446b81270d6a0b8c43c87dd12ca240405081090fdd049e0a886cd11ae05bc34d8dad12ca30bc3ee40c7818e01cc33a80bb013201a424c82ed05d603640f98d4d0255031e33a80bb00e602640348151001622440638a8f105a049c639819d161a) (ReplayFast.packedGroup 6 0x5e20cac5c90b7e202412f881282f308b40f9805b04b6204c01c82cd04ae09542d180450b2d05ce0b380b7102e016c3ff86fb032a07cc598802b03f607d401c863d1ace306440d84bf0d2e378c399879302e6078c305858510120dd43af842b126505ce325817919fa1a0c2978535056e05cc1204195816e205c1bf8195007200ac02d81670df61ffc6b38c19103612fc23a810f071e192c324864f180e195c29a86c5014a2eaa1c7c1671ace206c0ef802b183212fc3fe8adf0bda300c6038b9f0d0614d415b86c4863703cc63e4195902602dc40b805b02ce1bec5f587ff06fe201437a85c708ea0bbc3e987fd01c62bcc3a6846f0702065440d80f909ea14c4488898b03221c242fe8adf18ad065623786e3021e118205bc37f0636204c05b8b310ffe17140ca86090c4a18d42ba857118862bd40b08383070215440718864832b059c402838f0d022024330881b00b61ffc2e2870f05de12fc0ca80f101c603cc57985530aa2043c3f0846e871f0e3c138c27110350e3e2a781958ffe17140ca40b78636204c1bf880502ce016c16d894d0ffa1344003827106c6206c196890d0dc60e3c05b87191012128402184f509fa232c04b880f03e62b54244439b897e0b721c8c4fd0dc62fb21c7c58911e90e3654e803886ff0c64500881b0dd2059c54782ed0ffa038c079828313e600e40f983350ffe25cc40b809f06f21d1c5fa8051102630643fc8adf0b662b2c4f285e106ea29cc4044379813e0a0c33882b104810d5601c891b037e074c48a8323921a0d8a17dca011009097e04c825e82cf0bec38782fb02ce1c2a17dc4e705f62e4c183430f8c5a00e2183cdc500710bee27082fa85830e5416043058c7200e217ec63107f50bee273816085ef110c01c42f58ada1b22178c4a1090d09be1c08ac704dd0b86320803885bb306401c42d98ff200e2144c685051219f2167c63300710b0635f899484a7111412942bf976a00e215dc63700710ae62f78038841b17841068d7e82f316dc325842b0862109c0ef82b902f21c6c38a821f0d3a1a7c36f87310b1e100c0a48cb0857316dc325842b0862109c27e85010b9e15545d98b050cd10aa6103869485471384742429b89c609a214cc2d50c6e1cd41b14297888a1e0214acab50071082610480388523005c006801506dd0a362b2837285172fe44074275899e2302136c02b12c109ae1068038847326e411c426984d2139c5bd4269972a13ac5c842638d7e347a12fc79d0e91096e16c859f045a1e744cc414989fe0522129c7e5000109466f8880b07a9040608084ad0eba155c10e8797189d093e2ab821d1ab509365948038849700ac3ab4249923600e211ec3b9045a1bca118c6c7072a329c3b1422789ea10842a3420785aa00e20c4c831040e20dc30886dd0311081e41882071041088601c82cd153a25fc1b5421786d608561668038841f227c39b4207847609c43cf88390fea16fc196890d01460de20f5c351047600e405782cd187d0576138800b1036057421681ea82bb09c4005881b02ba07ae548883882bb07ac23c8271120e016c005881b0f3e08ec2d9815d11fa153c00780ef05de07e45f4816f0f6204fc35185950dca1dec1e9830f0119057601c802b059a08340ae41eb84e2002c40d81eb107200e416680ef05de07cc103802b02bb18f460c8b6d02ba253a103c2710016206c475871d01de0bbc02d88fd0a9e003c0fc84570d4616541868ded0e7d07ae00582711522206a0f4c3330759077e27c8cd4835b066c0d683d4839f130423741cd88de116c22c8744837b1b34365887a826f197409b8c8c82ff19942e983a10b6205fc4a8868e834f00ac2758c18834706e42be41a1888a0e3a0cec63d0071064e6978050830739c4227417794a61c3a0b7c69902bf03bc6fc4159837e0a6c1b141518cea258c2f1868e82971b5c4f5860f0c2e0bac55f80cb0ad2129c1e9408997f2022209bc725031a147a097c6d90db60f4a061c46b0d4502be33f80af0cf900e601c88568183111424c8000812700ac385406586ca04dc1b1406188ae1264049806500c2318409d4039825e030401c890d039a071c4008a91103d030601c812f067e0d0443786e30d7a2434051832d01820dac00382ab118e20ec43585cb0e321c5c6018c0709f2135c2c5860910da030c38740c1807204bc1a0886f0dc61af4486832d06d6030438c84f50186151a097c12f1466207a09bc1bf118d04be01c812f100203bc09b82ff01f6218408d413780720d8c1b28297128504be01c81c306c9026611685a3013104ae1fb83f3076502be05782ba824f0cac26e832b0996044463c83d281af1bbc6aa4039825612fc093886b01ae219c01c885909760074436412b824e035c433885902560c9c3d3412b90da1074094c02b0e11049e42c83190072216462285cb025209244c08247051e2b740b8812715ba172c0d680ad03421a1440f8609066621bc09583af10d904ae275899a8253216401c8add014a26040b88c1d13e6049e1208e471bc5035e01c8a6510b102362c785930522088201cc83b10b2016c18c8333011a2fe4437802108f2115c06b8567024e21740ef85c308e61f2c17580d901e22fd41d681f3103e1dac11680370072095405181c115e20aac09d80fb06be126c21981730361049e046802108ae1f4c02d8069024e)) (q (ReplayFast.packedGroup 6 0x28c39187270bae0cb45c884b3130220744108901045a108c46b80a787ea1f5a051c039066620e42e98351096213c413485130a2e17f43548245065a260440e87b510f208b41a54083854a34fc3848e0509621be2029c351165900e60298039165901d616880e480a700e441183331072208436680d7106e0d4c5fc87fd1c8e07841ae8213074a014c40e802100ea1ce4399875d014e020c05180ff12022e3c219407580d2075c17682eb01b207cc0fc807510621f5c0ce8712814f00e44118bf90ffa208472381e106ba084c1d28053103a008423c80a708ae01a435f8759029206440cd81ad01fe0a0421985290a560bb452880d906ea04c408480a1110220d42d982b119d905261af835b050e05241ea405397f216ec684821d0e6e2ac439987ad0e86014c10f8231035a0f541ad817d07e108c61568a86843f0ad456e8505043e06b2109c1e1104200e44118bf90ffa084c1188021103908c601c88230443391c1758283066908760fa82ea8427209c2dc81e10072208c199883910421b3406b883706a62fe435f84570eda19ac1188ac509fe08820f0c03910460ccc41c88210d9a035c41b835317f21ff435f821d103a16ec1098827012e078441684570eda19ac1188ac502f608862ab89ef05d9084e01c882301ae20dc1a98333107208845fc87fd0932096441680a708ae094413d80a10ec2111c1098aa50a9509ee36683470cce1c9c2878269172210e42a542518d9a06443f28add068e361441a42218d9a1e6210ec03910460ccc4108bf90ffa1afc010821d093201a411087e500c3353c03080a08443369c090421d8072208c5fc87fd1042008422b80d7106e20e436683530d7e209c3b6803f0cd608c4562817b0aae15544f7803281af00e441180d7124107fe15a8de30955035e01c8823063a264c01c88230dee020626384d90d7e312407180f303ce31b201cc039106e12f436e83cd169e074453a80f316de1b745b1838f0d9e07d440e4039827212e441a803901021ff44108a3103e60a641244081903a0b6c00582bb057e0e34110836b162a0a7c220827b0416020201cc4b9106a07fc41c882101ae03e415f803909622e420ffc83103fa1b8c25c854f0b5a1bd435f8b7703fe09440018ab10e7e1f142b989f1043a0e041eb421d897220d4418854f0b5a15cc1c083ed0bda00e45c881f789c20afa001c54f03fe227c6028c43043a07dc22c8a4907ee000c33b4251906216b435f854f0dc62ddc60384c50ca210a444f8c05043a07dc22c8bb914921ec42c98467160a100c128442990621b8c41085ad0d7e153c5bb84c50caa194460381ff0e7e1cdc39986050482094427e84f9105a1d1436984290a6a06a425b80ae898b153c2d681ff0d7e16442c78ca5043a1cfc3cd85c7072d12e625c8189103912e64108831096e33143fe44b7849225d419e82c306c5129e15387e48943077436a872e82e708240b9448d82f6142a245c71d06422424216831f1071121630d8de5025d11d61828bf288e3008443d445f8b7a333a1f5cbf9101108e611c825c826f0fac09b42798f22041c13c41378dde04da1acc3a310a10a1644e881b00162152055c05b0b5a153c1ac835b050a02ac69e4307802e0c1a080cc970201038622d80e108e1114e0ce858488a321c45fc8802839b2fac2ba8a490ae6184c3a6855303990c1e00a800d17f21fca038c6eb060d00e60388038841b083401c4299853200e2037c06f00710486090803880e701cc01c41a7834e00e2130c2610071035606a8038889b2a7c01c44438f1e00e2220c735007110f64d88038866f0cdc01c44318d7600e20d5c1ab0071109e3f88038870b0e1401c441f985e00e21bbc3770071106660f8038881f308401c4405959600e21ffc52500710ff6485803887570eac01c41ef83de00e21fdc9a900710a7614e803884cf099c01c43f592ca00e21f9c97d00710f9e455803887bf245401c43db969600e21e7cb0100710f2e4d780388793268c01c426584ca00e2139c27300710b5e16b8038858b0b1401c42c3858600e21e1c62b007101f603e8038877f24d401c427d84fa00e213cc279007109ee13d803880ff01fc01c43bd8c7e00e213bc277007109fe13f80388777189c01c4205840a00e2108c21100710b46168803885a70b4c01c423f847e06921dcc45100010ea62c080388747220c1d18835005a002c40b80e905da0e8c18f8834874f2a6c48243a38746205c1d3894d110501de03b8038874f2fe444c402d805a22621d1c02d1132002c441402f8e7605f4017438f89a600e2105c20b007103264388021107d008e22c84f90dc20f3c35e87150c9e2e8c45e825117d2073c6ae880b04821d4c01180c9184a1cda107c45909f21b8435e87150c9e2e8c45e8be9039e202c12080230192083a16ac4110c3d0b3636f8c6e84db250401c413984da00e2068c13901a204ea094c8e911c61064094427191a600e212dc4450bba1a520f5caed104619644454195993200e20bcc2bb0e1105ce52c8038815f009c40140718c820b541308bb4804f0dfc4028173004e253423a87fc804f0dfc40281730476059c05b881700b607cc0bc85b3032a300c603864b07222f34407832d16b21e8c3f98039015e0b3430481eb06c238e413f87fd0322009c26880f1063e01c20cac15d02f3059c13881950dc6) (ReplayFast.packedGroup 6 0xccc723835d003a01cc33a809f03de0d4c13483790f2a1d1c012873717ea01440ec81dd10fe0ff441e829505b2012c5e885930abe103c0d7837514e60e5a134c31906ba391c132873706f109965fc86cd004e0d4c18c805b013e2a4c06c89f303e60d74547803903ae07e40ec81f503ba0de43ca874700a20174426819d052a0b740258bf3097e10144f285a906ea29cc5288843072e164c305405d98e6008421e86b5035e1f5402e841904c906be16e81af070907be039867506320ccc00e8a9301b20d74723828313e62a3c01c8bf910320cd41bc88530e6e2fd40eb88fb110a1b346398021100e2cec23c81ef00ba0d1c24d897b027501ce18c8333003a2a4c06c835d1c8e0a0c4f98a8f00722fe41a8802d04d2206419a8853006f0b4401b88fb0e5e177c0eb888518e618bc403403790a607cc5fc81f9110a206402d802113de00dc0398457170611fa13dc6bd090509a61a9817884cb04844df42258d9a081417182250cf236b419b403b841600ea130c513003909663588a7e80471304011418383061a320b4c1690071058e0b1803884a3124c286800080cb13241ab80648487112474c41ed83da181a0bacaef064229d45b78a8516c6326c26c8174847b139401c407f80fe00e20f8c1f1007108ce0fb88c0846308cc200408f8aae023a117cc531135086643d8bd3100507de0fb83b10431087e1bd83810706118210cc219057e087c0068017002a0dbc1b8820d092a29345e8421f8dea09a454881668433139c15f420d8dea12fc270820c8053005c0068015060e2fcc1b78028841b09a456b820c84270fac445420f85162242106c4e109ce18620ffc36d03e607f422987d483e3053c14d41e195da24120e2caed113506b6306883e835321c40ab8882834f1e8400e40a99082139c2708bad01521c220aec1c500710206038817305461c2a026c1a91a5e2a02019c4970ba2013200ec033114a007442a888702ba069c04080998b3e08b42d180990602085435541a7913a244425a87a882bb04e447e88c3003a221c0ae8351050a122c0b7835882bb057409c88fd1186170c019801d10aa221c44e81a706b235ac1bd8bf90d0200e4539881b03e60114010812108f2291c4bd849b1a05069e019801d10aa221c21680390632297c49682ab065a1d420aec13911fa230c040889d0b86007442a888700b62fe41d680211035020600e885502ba221a01ac7fb073e11e4010823c806700cc0d3881a8067221c00e8855006a078404081ad00660d6421684bb1caa00e20d6c59f03c608b42d387bd035a235c3a08b548067221c00e885503c2020401988c30bc206b435383fa8067221c00e8855006a078422b85b30102016c1ca866b158a191c0bd803301e205fa0f0c8fd0102007442a888700b6069c40d800b006a227454989f3063203640f980f100722f7421681c502d20d64425807d0b7e230c3d281e90b3e08b43a488d71b5a0d343e7828d03e1018624c806900c1069e00e8855110e1e7c1f140819212020458b881a81030204443801d10aa002c67d408181b2007442a89090102212c0e28aef0071020600e88551212221c005889d034e23f436e803508f20c841cf87fb01021bfa0d6c03508f2126403485590ef1069e190852c80c71f9409d813500c626d200ec1a7146606b447e8319003a04e40298908839708bc1328b5e835b29940d3401d8072241c216801d1211069e44381a7096e22720d3ca33007222740d38909103603bc0d68e31097e16bc518847703e607f41ba89e511f906b6519889d034e242401c8943050203bc0c8811b1502072c4888a3103fa194c47e839b192d069e01c8b171036070c19080530862241a0c4c0f117d105fe0d3803882fb072c01c417389ce11320a5c6bd0642052a065cb6f0dba1bf4065848482930cb46c640a78dd2029a07cc6bd1805035e10a820c809b168c03480c70bd2244a01cc03901f21ff201cc04d106e00e441180d7103a05240e8838e82930134554883681af01341d7883680a7391c64d80db18f228b41e940398232013441b8039064e391c64d80db18f20f4c1f680531ad2172c15a8add1bc607fc121828f0be900e60268837007220d406b881d0292208c1908333107238a422140378b6208b449c80368293208406b881d106a0b6c01c85b1001608b43fe825703e6013410c883681f3013458b883681af20d401c80d703c6010407c81f3059e15fa07cc04d16de20da06bc23b009a20dc4398b6e814f0aec0bf40a38dca2282041c69d0dce1f842b9404d8106208c0268835057e01c410382bb04c22a54384404d8106208c02680a3152a0b841c440a3809a024637a870b01221c22026c0391042167c026881d0016062412f823c809b00e405188210b3e20e435e85cb1806301c05388310056078c16e819d097e035c21188f305ca1f5c10885850c160dd44138a510099035e25f803903c61af422a84b308f611bc416837508c605cc2c282110fad029e35e85cb180e300c37181fd01ae105405340d78982083a053c0390eea0f540088223180a0bba051c6e912ae1c2c70280a309e212c407c882081471bd4048c4e1061e09a2041c35301061c22029c81d00a60ccc41c803917f21ff441085d3045a00dc46b809100c6107c053408380720d4c02983331072020c41a85d317f21ff437a870b1c0a)))) (q (q (q (ReplayFast.packedGroup 6 0xf64121839e83030b7c1b4415385060da207bc07d01ee05a20a7c8c1110a053c0ea889a829f002c54888188183118c4128370813f172446085cb10a616fc47d85b3013e20645fc889b04be221204fc069086e2212006c00d022a0a72032c343107d00360068609097e2ccc032800d059212c40fb889b013e074406041159692003204fc00d0c1212fc5998609097e07dc167828c80cb003430484bf03ee0194599881880cb2a4416b401797f22802006c1f7029e003413d806509620b5c0e580170552314a00bc00d04f6053c03284b1039607dc22281c5002e094425f8aed11d22be440c4065801a17f420481f715da2e52006c409001a090c357824f044a0452006c00d05ae12c41508e550c1212fc04f80651121027e0fb896911d100361dd800c802f166414a8180801b07dc0a78409001a1a2400b806503020d9a00bc409172a182404f8ba4801b005c00a800d06da0a4422286930782081c24c8152822b005414882610442121c24884950542062c0a982830229053e16784090c1212fc0fb828d030a053c2fe8e8515de0b5a0a7c409030a053c45d824311c608fc3b184f5028e21fa11fc409034e0eec7424185881208fc2d482930b86391413480b5030a210a11fc3bb055a102417a823f154e12c40a38874847f0ab40fb84bf0c120a3420485fd04d22a9c4f884a305ae080411f42f5849e089455342ad86f6182425f8c9c851b230447d85c306f63272121c26104420ab20c0c53903021662032c065097e18240fb8243051a0a52164c2cf01110aa630484bf12d10a365998884848716640ca423585320a54050418d8bc611144ad41858b62094c15682a30a6e0634164418184f60a820a9c3071749053e12782251d09051e10682ac8207083414182a4816b094c356824f044a0a441ec406b802a051c081403380661bb40bc4033829e00cc05a856d076201ac00a414f816a15b41d8806b002d00ce05a856d00660ec4006806b887618d41544033816a15b41b883e9051a0dbc1b683dd06ae174417a81530bb601ac11a888105b600cc0508181092206340c2836680d7176c2b681f7037619cc15d82430e1e243403580a1029e0f140db868706cd0d5e05a856d03ee2f440dd8673093a0f041e3844900d502d615d80b506a71bb4384424b83860daa05ac3b1016a2a9c31a8352816b092c33a80b50a0e3a141a9c2bf0e1e03c42058207147609fa05ac1f706a6171c5f985b105b61a040f982bb079209fc05a844e86a707dc31a8a4b057f0afc387434f913207dc44d41258212049420f434d8e5615ba1a4c2690e9500e603b8038868f1a542a381b904e10d162b6884486870d0c3068899126e225402089ba86870bb4078834500a6226c173834305d50d1617680e301e6172c306821d0e7e1e6c17581f303fa2254049819d03c6182c25f858511160dd42158a5112650d0e0fe809311290d06304826b0afd0cae15f832a82771914150405f80be03dc09d420b848a0a6c156855d04c20e7a102c20504161fa2033c0a1066e019a195c23d174903d607b80f50fd108fe1958d631aa6123c6a281f9047d0cd60dc80a0865f072416b8546864f09845df889085830eec15c41658c8a0b04134414f829e13c201cc165007106e60dc80388393072401c42e789d600e216ec4e900710b5e2718038836b06d401c41b7836e00e203bc077007101f603e803881ef03dc01c41c7838e00e20e0c1c10071070e0e1803881eb03d401c42bf89da00e20adc15b007105160a2803885631c441a7401d8e5a0072156c72300390a96393801c85471c9400e42a18e52007214fc51700390a6e2eb801c85330d1400e429586860072147c34700390a1e1a4801c850b176400e42838682007213dc663003909be32e801c84d30e8400e42658e420072129c5d30039093e378801c844b1bbc00e42218d960072106c6cd003904fe350813e83d31b1c0f442098d8e0eb20ffc4d904dd07be35f890e83bb1b1c22f41cf8b9229ca0e5c49904a506f6361824e835f11640e741a38412072a01fc03f0bf100662ef801883370b6c072413785a20dda055c4e11985029e1d18b2a807b02d401e409f897e0c7438140958e0e139c17340738e161c24187820c80bb00843fd8479073d01660d1803880a3143c00e404b97f20dfa01bc32100b60a82013c9f303e6009c012805906a60144547803917f20d440398531101614bc34b819b006e0c6419a81bd107a012c2b38bf500ba1e14120802d065e02ac053404b90fe0a54025817905ce00b4202842b0bc221d2039c02500b212fc69f405d8632391c1bc8bf510fd009e4f9802500b234fc0288025004e2a3c01c805906a60d4425f852f08420174039802d0d2e016418c837904ca0d7439b40738d9a0f3c09b82d712cd017627284ed151a005404a8bf306e607fa01bc6970a5e10cc4148a5b14a203fc07989ef07de29aa013c1f3006e2fe402c86cd004e0d4c5478039004208942198073097e296c06c89ef03f20172039cd3f00b100de18c8282804b00945448bf910320144547803913ae01cc4f98a9304f60a0c723835d10a6036401b801c80e7275c110402595120d440168073004a214a039ca8900a20d440168bf91032275c1bc82831c8e1d6c44280ff08660082028ca8900a101661a980590039014627a805b151e00e45fc831913e6) (ReplayFast.packedGroup 6 0x112c17b82c117e501ce014808100ea18442df807280eb00a4141883c8003018c01480750002081c0538b6e800300a400082830102123c09640018052000404882a1027616641b38207110504ee13d888281230a7c02883df06ce166429e888304f60ae4006c2c1060a2f42000c11900520a6411a83df03a60244441844b02760b7c000854704d2003434a85a10926086209dc44b00a2099417b82c117a10246468802880e701cc0d2812c80eb02043088075060e02042e2802900e604b203ac063023202043088029046a074c03a40638052018c0488115839212dc44240e58212196c11b82e30605018e41e87ff041a0a0c0e88062812300a404080e510060a0c08a812d060e0244040802905060454096830704da205a096c17d06cd04562e282ab07be081c14f881717860a82072c0b300510346129822505360a8a059c1d106a502460e88599102e09ec0aa82a104c2203a03acaa31c6101ce15583df0cfe0a7c09d406382a60f7c14f81091262040a01ec2250ac500a6048802901662fe40b3803d004211e4039403d812200a40598bf902ce00f4488818b048500f604080b300522fe40b3887b007a1264547815d05ce1c3c2a2805101a900f60fb8875148e34e406c815d05ce05a4387803d01aa01442a3402981662fe40408029039201d401480b317f20344040402981020244059806308f20084442806308f2008424a826119460e8c16880e5063a00a426d8e3d10e900a61308495063a05740148545097e38f2072c44506e60392014c3a308f2008411d802910e9034665181c880c72fe403181c9194601d618c87a7098e1364723835d1ac60bac0fc874480c7045403a8a8f00c501863f280610041018e010815d0632017c46080630b8605941d1405f82ba1264034805f1a9e034420f880680c70c640108e470b7e1b0422b839f11820dec0f48a4714a20bac06c84bf03e62fd4031877f0ad212a43514063845a08342b7854d0aba1914142867f0cfa018c155842104aa151c09682650fdd01d60d3832909b638f46a883a31b8601d401881ca834f08ec18c8293074600a41cf81a70b5a245c1a441a780420a4c1d183790c12072c1048030822b0454442402982ba1264014416582ca07a421382910539045608a832909b638f46a883a3034e16b41988155116d069e6a882a4822b057465183a3056616b42e181cb022a0eec18281b905ea069c55342b399460a961d1831906f2182403a81cb10f6082443a42939c8e0bac50780db17ea04ba145c20d0525090e0fb89110442098424a828b04860a9427382a7179624a41dc418b8442098412182a5054e2f2c1a5818b058d01ce4888072816702cc12c429384520a4a0f5c6c1019102ce57780b2839709a421340b3812202040b9896311321bd40e280b3100a10d444585e3088a01d434983bb060a09ec5d28051065e0cd42a340b391321bd40f58d7106f61f2c3c182eb01660dec3c1834d09b21c020b9c6210101024615982810566024442989110e1205cc1b8870a81230acc41f80910652020441e82bd06b2136c0aa8e3d1092210c13081ca86e313841adc30f17e50cc61348dc306890af619482bc85670dc415941cb83960a3e13d828e85670acc12c43078c220692159caef01210a2e48882610486151425382a48373126442f409183720244140cc550ffd06e6048808103720dfa0e4c167103106e65fc8167045e0a2c7188191037207240508281063a0d6c1af833105661cf2145cbf9070a205c25f82d705ba0c1c112826f04860a2c528837b07d61114160829f028e11421c2cbf902ce328c117428f851e0a821bfc091100a07fe6628080812307fc1bf8853122202421bfc08103fe299412c4377856a12aa12cc0a91135082e1298225041507fe12c815d01020ddc0ff8499005222241bf4029888a00042a5829f00a20b74006802904de0ae21bfc6f5108e0de617581f904021c0c37e84d90db21e220ffc37704b2020437a884306f607fc3c1834d0c1e0f4c42382eb0f962fd21a6c37b0b860d346fc437784b20dc653280808523093c0d34259907e02040fe8810837f0cb401b4117822e08540a941178506002c10681bf0b3208a44c1830104b20b940818261022d020643f837101022254005881315220a42040c37110fe020447d829117f2204c0aa802086e704542a04371909a02041d788fa858b0b14138829f03950dbe0bd89ee86af098459b42918522020455488fa86a70dac1b2829907bd0a4604088fb05221b7443f83af17f2204c04088fb0632016c426802108ae1a8c62486ff01e6038c26384d909420baa148c89502fa225404088fb071e0ebc4264081852222540138291112a02244888080864703bc08c8bb103f607d4329824115021cdc0c88e490d2d0a4614883230e3a204a191c4b710fd0a46191830f05c23a14376831f0521092e10a824a86870b9c387432380e20d4c7428a33057d0c46028810285bf151c08a869080f301e4607811a859309240db81c707be0c8a156c1c701410aa60e98cc6852b1f9418880a085270a3c18042918e121c2c702830f047a3a120c1c465112a0a440c1814b112215b444d81f70c4a106c2108d5719950a463368089030717541f088951116052c44d81f70c4a060c2d885c7107d0a36141820d054508fe24a829f0cf5075602781ce830b)) (q (ReplayFast.packedGroup 6 0x2f34166871901fa385c04d406185de001404085bf0002008c37186bd01c603cc0308beb15e6087c0e6406185d2038c00086bd010200142df802317ea020c3bf85510dbe030c648404380021af404080050b7e07f418d8beb004600540e683810dc60bbc6028744802b038c177401195520012003c08911c900160028081000e1bd400a8c68800b02bc030815d002a001c0008089069e226c173808103fa00042e280f90022310c0218beb05de03640718163027a0012008c0810c1207f417780d900f1001604081fd00021b8c2e2831b0e6e1ccc0028775062e088c19d8011048101e60b4870d00fe2eb2030c0150002001c0ff82fa802b0204003856100c201e400a813e80f302040038cc5039100560578007010207f42e28beb02fa0184173870f0c120b841878c431a021f4c177838101b2038c3a2816902c6128c1398015029a061c0964061800e07fc08a40338d7a015403c4007800200cc05780070002022444d82e701020d3c41f86bd10e202ac0e4815d0042018422b80d901c603cc3f686e31806058c0b4854f0aa2154c002813d00fa01dc2cf83171b160cb446d40ab800e000404480ab069d02ee34c80808157000404480ef010216fc05780550d7a300c60b87d314621a6403c81f91ac2156c6494007800e02bc0be80ab08620d62055c173000d01d60be838e800f02bc0be808100ea0d640fb820710a61b440e4800701de07dc57c8a4511d200ec24984450bc6152c1288aba800f02bc10386d1039203bc0be800706ce000404084bf0156057c01d8445031a066c2a382a7053a144415840ab83ee18241fc819b1182170c1bd8bb708e607e4100845908b6137a03ac0af00ea02ec42940758f3e04840e48001010216fc05786bd01121b8c6018885068601d4304832d059a1c640558c9d070603bc5188afd182e282403c40ab815e02042528773070203bc6b0407181560d5403880d507122f42057caef015e052e54881c88283191415c413f83ee12dc44140af80e602bc090813183a20922090c1d1042e20f207ec215026102be057807301e201860008081011220fc35e88710192291c445806900c228ec09040d382aa032205fcaef069d02be0008a9105f5010e04085c50002192c4f880bf170d00ee11988be8067052c040401f80020224019885300761ffc00f80ba807720fc25b883c80670d640008081011200cc525803b01a60004040889b05f60aec077817680770204525837b00761824021800b11c9010e44d80c91aae2942019c0010112258c1ac8033008602bc00f80d385922392028c6e30001010e4b183590002226c44582fb057603bc00f815101a60bba019c0430016221443a8033071a01a42f1805080870004040889b111621c406482bb00d2178c27e81510086097432285ad0436098c417403b8102170c01d40af903206ac05740d38e1e0cac0f9860304ed02ee03880bb0dda034c15f8bf281371f2c00086e3010227dc3d88a4904021d1200fc0e9033e007a046c063011a026c14680fd054104c62d18d7e824b094c122829b080100065198000819f0b2444240018002032e06582d3019e0f7a08bc1b7055903f6358824f1486147a067c235036e0d92065c36306d6071c11a409185960da2046c27b00c70a0c106897503020394050405193aa08e2000c051000100ee1bd81af193a13341a6400181960004519800f92220242000c0810002032c031803b01de003c26883d1115e257c51880dd192e0e0c0fc84ac801f08ec07787b117d2016c2df800f0a9e045c38e8a3102de07e409f8afd01461a8c30284030e8a0c343bd8793019e023407e8396801f21c407787b117d2016c2df8a31001e1a640b781f9009a222c092889108ae296c23e80a30a4e13fc1448412824b08b448885a505360cac385403b80020204031823b100a21c4064820d08ae0f44086888b00d200ec09d4117870608044c4403b822e020411d81eb0b7e153c35186e7014600ec041411781ea04944c640838fa6391c17581f917ea1d143bf84cd022d00ee04087d3047607ac2a786a301460c2c18681310106075c0fc81e5131e086c1ba88d70fd201f401d413181c6033c17780fb03e604c409081c1036a0282041c6e7010504ee11688d7040a273a086ca4701e60432041c74501060ba43d8411787023272086c5bf06f61a043e581af039e07e45fa8ab10efe1d0c0c940cb800200940008081113635c4065406380c6014441f40d385c20d6a05dc70916361c2a031c081198a014403140918e121c2c11e8ba880e70c4c040406380c600040408871122220144e085c5063607f4340888b00b627c462185750ae22bd41c0846d08d61a742a880e30f921d143c98769073213dc448810d092e0e7424484f5095e0504298880b155d018e0d68051804e0002014c025035900361808da505fd00060008029001a24441b28063054214e4385400d805208d40e982d306d500060148001022e22140008029022e01cc000802901220e8c16d80bb06d2026c13d82a10a7a0b6c34882a100a20032048c073000200a4040830700eb08540964073805208d41548000807301dc01c80d302d1018e0ac83648003018c6648029000201cc1ac8207012201d4150827b01750246014807306b2081c048836700a20a7c2cc853d04f60ae416084748123014414f823504ca) (ReplayFast.packedGroup 6 0x2414442800700670a0c09682c307be0a7c081803d0541001e00088190d7e001c42985bb01de05f41a8864b00aa06f438b8b6b019a300c25f8a3100661a5c52d81fb0959001e00388848073004401c404180f2032201cc17d018d005e00082830016024403140118592059a006c361058603941ef40078022085409482571b1208a4486811707cd000609c8001000e003400b803901e235bc5498064807300e40008007002e003408c8029008200b40ac831900a2027c42982b506ee0d7c0fd81f51872391c0b88de30e661dac3ba81b1010a02944db4051863231e464d80db0632014c18c8e470822101c17587710eca0d7403081db0dba05b40a140398002001c00b800d021d005e02e806901c50036519807c800f001c1178aef000e08bc00b8001001a084c01c8041005a0144140805913fe014a02ccbf901de28f40e28e3280a308bc1098041005a172411d80c307262c5c4ff80db18f2326c1ae83d30e8e0bb4456846d06ea04543814039800e009c00ac8051ae21c72006c007045e005c00080b7012a00340208059005a005414080390632014a01cc281038a38c200ac0b7012a016c2cf80bb045a030c05c8393041e2b1407d8129002a0c241438066802b03840cc400d800e08bc0008027035a201411680af168d001e0398819152201cc00080170506001c006817d01a207c45ca803900b602dc00a8439012a08ac2a388e909ea0a7c66d80a1072602c4028840c800f206404c800710a603bc4608a3d0322013c08e8c8f103203bc17781fb03ea03342ad8e20813302dc04a811710320264077828305de07cc62b84bf01aa296c25984b111d21ddc05782f907e502562cf80bb050a08c2039caef0002005c141807315520344088803980020a0c2cf812d05860b4c0bb8039093e040c15081130d621abc184859b092101ce000801705060264554800d01a22bb40be80390a8e10e47188bf2809305f404a4017802e01cc5be814a802f005c024889b01f32c5c17d404980e600040be8049018e072446080ef000e214c0278a3103f607d4647811d0ab634ac57e40c7871e02f2024c07302fa000404c80bd039203bc42980b70d7a315c25f80c9146224140fd81f5182e1a5c04f80f90e66012205ecaed1c622c5c3ff409595da38c2039c00102c601cc04a800702bd02560b1807d85920002039c00102c60264554807c808701cc0a8804280fb02dc35e80010b3e02ec40c885301de1b8c05e8c0711d20bbc19186c906722b8a000c1690002049409d8253005604fc03e870709c2025205cc0c7017104960b4800103ee04ec0aa8071005a055c092400180022bbc44241158c1204da05ac1150dbe17c2040c0230101010602081730169044657681f080fb02ec14d822500fa04420bbc17d007215120b9c26900460d1201cc17d053e00e41ef8235025904460f6811082df0df4079896e8217125408585f6821f11940ac4001800222141d7883c8193111410380230d2900060b78000816b032405d8269021e02d2064c253017609a40c24001910a032405d8d710dba000437e40c193ae0cca05cc253017609841ce80c1017105be0b4817d071e22120a2c145031d035606a84ee809b07cc1ba804c82d304e40b3caa911090596015870882c7009450c408181020ed413f415f967e20646998852824b0c7c0324111841602dc092405180a201f45ca407b863e044403d401f803e0e8a0accd7100c900061a0800081830304000415582fe000202ec05d0001054e0d1800082a30844000414d881e0002094c26b0001035e06b8000800b0014094413f833a000209dc2d9000104e609c8000826f0ea4000412184b6000208ac00505a9024e049800080330064000402b80560002087c2fd00010436002832481fb001439740e3886e0002070c8250001035626180008193169c00040c38ff6000205dc1e3000102de2ce8000815f1794000404180820002055c0050ef9029e09b800081470ffc000409d8756000204dc41d0001022613380008107001420b4081849a000203fc3cb000101f61e1800080f31774000407387160002030c005040501461de8000809b161400040438b0e000201ac55f0001008e1678000803f177c0004015870e0002008c5e1000100361278310800f00042cf825f006900162b3800080070d840db800c800300140088023003e01cc00880050046007c0ff801100020224003889b004600b415d86bd0102001400f85c503fa0c6c00a8af50e1e1d34579832b021e11bc2f6818307021d140288002800f00140088023003e01cc00380050022008c00f804303fe01340dd80b6809b000437186bd010200140088023003e171404480a706360054177874d15e6043c23780a3043d010e00280110046007c02181ff1031010e0118011120a081c0038081000a007c0e18361121a01dc45385c71181001e00280110046007c0398023000e0002011c0810086001400086bd0b7e03bc3d88023017601345188d610ad61b8c6018c0716ee1202024c77507aa012415b89b68087000435e8081000a16fc02184d1013a03840c480f10f6229dc45e8c030901010e030800101020014044804300f220fc17d80c9021a222c1c8859f027501e61648061800219d40d480010d7a020400285bf00861b8c6018c07004601840f981f9100620f40e183e7065a))) (q (q (ReplayFast.packedGroup 6 0x9c419684f502890066001889b0032000c00d802c8047112c21f806b0141006e001800704760b441ed80d302b9006600180248017000c016802302ca000c000800f005a00f400c86bf0052002c00d81d701820c6401b8097001a010c019803b11d2115c1ca866b158a391c01fc16f007d00ce18c82f3006500de0038023058a048200dc0030002003c005802d007a006401486bf0082006c01b80970182010c18c800d006600ec4748457072a08743358ac51c8e00fe0bd8a0680670c64723821d0f4e1cdc26c812f0065005600086bf116e115c620400d800e000418c8097008600fc35f800d108621241ca87a7098e0052021c007092a0d5a020c00b007a201c18c80031c8e00b400c87c7003f1e9c1ae821d09b21cdc09788688017001c0018001001e00b401e801900521afc0e2834f003e1fa46b88d8b03ae054c3f280410372025c4458327001629d44488763072a0dbc56240418002001c001802d0d7e2afc36b89eb098e13641ed810d010609c43d787150be6042419684f5031e04f418a401f800e2bbc0ae80f68033001c00f82d101460064037836c807b000c016802302ca00e600180010d7e221441587550dba2a146368a74806f008c03c80428053000c0144025913635c402b4017800635c2007c119000f003c5fc804b004a07245778001001e012c0128bf9039226cc35f80071c8e326c06d835d03ce312400b8a84806b0004175808f06ba1e2200bc4691881001e001800f009600945fc81c9136600b400387a709b20d7400b87ff043a1e2436c80338d9e1bf200bc2d10079001e0038023088a00cc03c868d05ae0b741378160802b1b74055400f8006003c12c8aef0006201400780ef02aa3892007c0030002003c2d986bf100a001c00a819f01d22f6c26a84d114ae2fa408d808b091a392a00ac003100a00540d6800301de04fc04984bf065628c423b8035009900560018805000603bc00a8093097e005c19540158006226c6b88086802309bc1128146801f000c0078805002a20fc05f80010d7e03a42dd819f148213445ed8010802b000c0078899100a028c1ba80e912be11dc26d834e801f000c003800f002900ce0118079088a04841a3829f04e1005e23b83750299001e0018139045e000c07c400590e2000e00180050166001a006c35903ee214a005c495047e0a52003c0050006001c0e4800d002e19d4548800a802f001c01b400d801a000c003814a801b000c00381551109002e0198000800f001457780ca800b000c006800b0002005c32586bf000e025c03888c1110a1b8c2818715000a13d4036401780e22414000820700e21afc44286b30dc6005a005c3af001500360058003001a00dc0008007039216ec35f807111820104548803880830004027864b072a33a40288cef0c8e19a421240398dc600041a881c9000e01c4460804f0b76192c35f871717da047c0778a8117f61eec3df82af0ede1a0c21781b2806f000c0388905029605f40ca400d80160034093800b00060122006c00d0dea002c001803716fa05f40f08e30806f000436b86bf040e005c5be812c802f008c196833f121a1c5c2258140801b003400580031106081c01b832d025a0d9c0c880e7100500360018007101222fc1038037065a2d5c096400b8006003400581d100e200e40208001000e005c4218503107900e6038804710a60004003804710860e542fc86bf0dae0c84542845d01550036001800d001600e42388848807301c401c80418262221201cc1d1000e0d4400b83db05a6042c1ef4017800205241f3400b9466000c038800d02fa002c05e8852801700040be807100ea2064077805500150036001800d03a20d6410381f706a2011c1ed8852801b0004006800306b207dc00b85b900722bbc42940398146029c1ba84210766011403f401783ee001c020400d86b2081c00181f7008e04b40df885280172da419683e6800704e40b480390006002c519820d050600040e1800c8017005c001800b00ba000421580ef146229d44298cfd191e0c8a005c00711822024421832114ea037c63c8d111a0a087407587448007005c00380031536053a001c01702d200e402c8001001608341418007012e08541b08191022e3384145822909ea1adc178800280bb206442d8b4c802f04e401c805d00c2005c1d380010506002c04640178386005c48283590dba05d2030c8d115362212020c8c116ae202201cc13900021b0c030864b0b6601040038aa9118210ac3418039110a214c1648cfd056e01ea01cc0070072092a030c0010082001c0b387b31182241404d84f311d228cc00082070016070c1b0890d067a0cfc03b83bf04f202740448a5507d10106000816700ba1b0c32585b303be010402c89d31552206442980ef009e07540de8c8f144204ac1be855b01690106003804080bb011c02c8aa91032214c0778c8f147a28840c88c57097e28c434b80ed14b607d42564059800e230413a8a84808f001c0234051800219ac35081dc808f0e8c16d803c808300e4164403d82520e8c00f808080732cfc0a74007827228cc0034011808e046c06e8100800f033c0038011075e000401c8359093205f41a880d707b62bb416182d307be05dc19086dd13d620f4304890d0cb604243c88107026a09f45f6815b07c900e65768296800f000401c80110082) (ReplayFast.packedGroup 4 0x3fa009c58d000100460998006801b025c000400b8b660002004c0070002000c18c800906ba08ec7238027001627cc44280fd00be0764091803080170004007800700060c6400285b30d7e0d7423c802702ba391c0ab80db193631e43c481e7006a0bac0ec839505da07bc00a80d90c9a1264034802f0e0a04ca004c00708e2001c010823b110a001c0008003063200142d986bf05da03cc17581570442009c13084951c8e036c64d8c79094200d41c98487196e2522001c003001602a400180090359002e00481390051002609c8003000a226c004801700160004001800f000e16cc35f8aef1c8e31e406d8c9b02ba00d41e9840307b60e4c3ad87b7066e05ac11f8509112203fc219400b80060024002889b038a08ec001800700021b5c32585b301a605741ed82ab17da089c341400980062b82002c003000a00ac0bc802c800b000c000800f00720014013800b018a002401686bf018200dc008809700860c640068853007623a422b83950cd6087401f8ac4801b000c18c802d006e002400880c5003e0032008c0a30342029a002c0030016071444d80190052005c00280010006001c1728105002600b400d803711162bbc193815d01ea004414780230a8d006e0008003000e00b435f86d713d62afc5778c9b02ba04341ed87af0e2a)) (q (ReplayFast.packedGroup 3 0x30e40078add043a05c46f187330ed61d6400b80ad014a1a0c123801500262b12000c0030632001402d800706ba115c0048e4710a6036c64d80011881001e00280030016002418c8e4702ae009c00384bf001a0ad461c800f15ba0cb40b8805311d207c46f18261044208943b5801d002e19145ba400d950a214a003c003004e001c002831902ae007c02988e9003609842a188851526006402180d900220edc006401f8006009c002800b00b6002418c815710a6212406d8c79006a0e4c021883c8013000c18c891f0011003e0078376800f0574003401b892a001a00cc00f032d00060f38000802f003c0d84015801e) (ReplayFast.packedGroup 0 0x9c80030632247c003800100060c64002800b00b60d747238027056a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h29 h33 h42 h44 h58 h60 h64 h92 h93 h94 h106 h122 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3941 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 Z884 26),(R u101 Z1935 101),(R u101 Z2740 101)⟩,⟨⟨(R Z295 u69 69),(R Z4045 u27 27),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1129,(R (R Z2195 u44 44) u171 171),(R Z2882 u184 184)⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4160,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,(R Z1389 u92 92),Z2392,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z736 71),(R u42 Z1729 42),Z2590,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3963 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z938 u3 3) u27 27),Z2011,(R Z2779 u22 22)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4083,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),(R (R Z2275 u106 106) u124 124),(R u57 Z2926 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u29 (R u26 Z1507 26) 29),Z2432,Z3257⟩,⟨Z772,Z1814,Z2643,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3986,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z982,Z2052,Z2799⟩,⟨⟨(R u71 Z370 71),Z4112,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1209,(R u42 Z2330 42),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u29 Z615 29),Z1586,(R Z2482 u128 128),Z3328⟩,⟨Z795,Z1865,Z2660,Z3767⟩⟩,⟨⟨⟨Z183,(R Z4007 u22 22),Z183,Z183⟩,Z1023,(R u121 Z2102 121),Z2839⟩,⟨⟨(R u42 Z447 42),Z4140,(R u42 Z447 42),(R u42 Z447 42)⟩,Z1232,Z2358,(R u57 Z3117 57)⟩,⟨Z700,(R (R Z1653 u92 92) u94 94),(R u121 Z2523 121),Z3443⟩,⟨(R u1 Z827 1),(R u101 Z1892 101),Z2689,(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z897,(R u101 Z1939 101),Z2753⟩,⟨⟨(R u7 Z314 7),Z4066,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1139 7),Z2218,Z2898⟩,⟨⟨Z525,Z4167,Z525,Z525⟩,Z1393,Z2406,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨(R u71 Z746 71),Z1751,Z2594,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3969,(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,Z2026,Z2784⟩,⟨⟨(R u7 Z341 7),Z4092,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,(R u37 Z2284 37),(R u121 Z2937 121)⟩,⟨Z577,Z1516,Z2439,(R Z3261 u128 128)⟩,⟨Z776,Z1822,Z2647,Z3689⟩⟩,⟨⟨⟨Z158,Z3991,Z158,Z158⟩,(R (R Z996 u28 28) u148 148),Z2056,Z2808⟩,⟨⟨(R u1 Z392 1),Z4118,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1215,(R u42 Z2336 42),(R u121 Z3036 121)⟩,⟨(R (R Z646 u69 69) u93 93),Z1598,(R Z2486 u128 128),Z3359⟩,⟨Z799,Z1869,(R u60 Z2664 60),Z3816⟩⟩,⟨⟨⟨Z187,(R Z4012 u22 22),Z187,Z187⟩,(R (R Z1070 u69 69) u93 93),(R u42 Z2124 42),Z2850⟩,⟨⟨(R u42 Z453 42),Z4145,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u26 Z1305 26),Z2370,(R u121 Z3132 121)⟩,⟨(R Z704 u94 94),(R (R Z1657 u92 92) u128 128),Z2548,Z3470⟩,⟨(R u65 Z843 65),(R u101 Z1899 101),(R Z2697 u124 124),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,(R u37 (R u7 Z1962 7) 37),Z2764⟩,⟨⟨(R u71 Z320 71),Z4071,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2222,(R Z2909 u128 128)⟩,⟨Z535,(R (R u29 (R Z1469 u25 25) 29) u157 157),Z2412,Z3211⟩,⟨Z758,(R Z1763 u106 106),(R Z2616 u179 179),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,Z958,Z2031,Z2791⟩,⟨⟨(R u71 Z361 71),Z4102,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1191,(R u101 Z2304 101),(R u121 Z2941 121)⟩,⟨(R Z593 u92 92),(R u29 Z1556 29),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3318⟩,⟨Z780,(R (R Z1843 u44 44) u164 164),Z2651,Z3742⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3995,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1008,Z2060,Z2817⟩,⟨⟨(R u65 Z415 65),Z4122,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1221,(R u42 Z2342 42),(R u121 Z3040 121)⟩,⟨Z653,Z1606,(R u57 Z2493 57),Z3386⟩,⟨Z803,(R u37 Z1876 37),Z2674,Z3824⟩⟩,⟨⟨⟨Z247,(R Z4035 u27 27),Z247,Z247⟩,Z1108,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2857⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4149,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R (R (R u26 (R Z1313 u25 25) 26) u58 58) u154 154),(R Z2377 u106 106),(R u121 Z3143 121)⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u58 58) u178 178),Z3488⟩,⟨Z859,(R u37 Z1907 37),(R u37 Z2706 37),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3958,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z916 u90 90),(R u101 (R u71 Z1988 71) 101),(R Z2775 u22 22)⟩,⟨⟨(R u71 Z328 71),Z4075,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),Z2267,(R u57 Z2920 57)⟩,⟨Z546,(R u29 (R u26 Z1501 26) 29),Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨Z765,(R (R Z1788 u3 3) u33 33),Z2630,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,Z2048,Z2795⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1202,(R u101 Z2317 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z597 u92 92),(R u29 Z1568 29),Z2465,Z3323⟩,⟨Z788,Z1852,(R u60 Z2655 60),Z3753⟩⟩,⟨⟨⟨Z179,(R Z4002 u22 22),Z179,Z179⟩,Z1019,(R u57 (R u42 Z2070 42) 57),Z2830⟩,⟨⟨Z440,Z4128,Z440,Z440⟩,Z1225,(R u42 Z2346 42),(R u57 Z3110 57)⟩,⟨(R Z678 u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2506 57),Z3424⟩,⟨(R u1 Z814 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2680,Z3868⟩⟩,⟨⟨⟨Z288,(R Z4040 u27 27),Z288,Z288⟩,Z1125,Z2170,Z2863⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4154,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1381,Z2385,Z3178⟩,⟨(R u7 Z722 7),Z1724,Z2580,Z3505⟩,⟨(R u26 Z873 26),(R u37 Z1913 37),(R u37 Z2719 37),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3943 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z887 u22 22),(R u101 Z1936 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z304 7),(R Z4046 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1132 7),Z2198,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z520,Z4161,Z520,Z520⟩,(R Z1390 u92 92),Z2394,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z739 71),(R u42 Z1732 42),(R Z2591 u122 122),Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3965,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z943 u3 3) u27 27),Z2022,Z2780⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,(R u71 Z1172 71),Z2276,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185)⟩,⟨Z573,(R u29 Z1510 29),Z2434,(R Z3258 u128 128)⟩,⟨Z773,Z1817,Z2644,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3987,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z992 u28 28) u148 148),Z2053,Z2802⟩,⟨⟨Z386,Z4113,Z386,Z386⟩,Z1210,Z2332,(R u57 Z3010 57)⟩,⟨(R Z621 u5 5),Z1588,Z2483,Z3351⟩,⟨Z796,Z1866,(R u60 Z2661 60),Z3771⟩⟩,⟨⟨⟨Z184,(R Z4009 u22 22),Z184,Z184⟩,(R (R Z1046 u5 5) u22 22),(R u121 Z2106 121),Z2841⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4141,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u121 Z1276 121),Z2359,(R u57 (R u29 Z3118 29) 57)⟩,⟨(R Z701 u94 94),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u121 Z2525 121),Z3445⟩,⟨(R u1 Z830 1),(R u101 Z1895 101),Z2692,(R Z3906 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3949,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R u101 Z1940 101),Z2754⟩,⟨⟨(R u7 Z315 7),Z4067,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1143 7),Z2219,Z2901⟩,⟨Z526,(R u29 Z1456 29),Z2408,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R u71 Z748 71),Z1754,Z2606,Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3970,(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,Z2028,Z2786⟩,⟨⟨(R u7 Z342 7),Z4094,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R u37 Z2285 37),(R u121 Z2938 121)⟩,⟨Z579,(R u26 Z1519 26),Z2444,(R Z3262 u128 128)⟩,⟨Z777,Z1831,Z2648,Z3690⟩⟩,⟨⟨⟨Z159,Z3992,Z159,Z159⟩,Z999,Z2057,Z2811⟩,⟨⟨(R u1 Z396 1),Z4119,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1217,Z2339,(R u121 Z3037 121)⟩,⟨(R (R Z649 u69 69) u93 93),(R Z1600 u93 93),(R Z2487 u128 128),Z3382⟩,⟨Z800,Z1870,(R u60 Z2665 60),Z3817⟩⟩,⟨⟨⟨Z188,(R Z4013 u22 22),Z188,Z188⟩,(R (R Z1073 u69 69) u93 93),(R u42 Z2126 42),Z2853⟩,⟨⟨(R u26 Z454 26),Z4146,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58) u154 154),Z2371,(R u121 Z3136 121)⟩,⟨Z705,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2551,Z3471⟩,⟨(R u65 Z845 65),(R u101 Z1901 101),(R Z2698 u124 124),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z911 u90 90),(R u37 (R u7 Z1971 7) 37),Z2765⟩,⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),Z2254,(R Z2910 u128 128)⟩,⟨Z538,(R (R u29 (R Z1470 u25 25) 29) u157 157),Z2414,Z3231⟩,⟨Z761,Z1765,(R Z2618 u179 179),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3975,(R u65 Z68 65),(R u65 Z68 65)⟩,Z961,Z2033,Z2792⟩,⟨⟨(R u71 Z362 71),Z4103,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,(R u101 Z2307 101),(R u121 Z2942 121)⟩,⟨Z594,(R u29 Z1557 29),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3319⟩,⟨Z782,(R (R Z1844 u44 44) u164 164),(R u60 Z2652 60),Z3745⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3997,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1012,Z2061,Z2821⟩,⟨⟨(R u65 Z418 65),Z4123,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1222,Z2343,(R u121 Z3041 121)⟩,⟨Z664,Z1608,(R u57 Z2497 57),Z3388⟩,⟨Z804,(R u37 Z1879 37),Z2676,Z3825⟩⟩,⟨⟨⟨Z284,(R Z4037 u27 27),Z284,Z284⟩,Z1118,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2858⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z4151,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R Z2380 u106 106),(R Z3155 u93 93)⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),(R (R Z2565 u58 58) u178 178),Z3489⟩,⟨Z864,(R u37 Z1908 37),(R u37 Z2710 37),Z3928⟩⟩⟩,⟨⟨⟨⟨Z35,Z3959,Z35,Z35⟩,Z917,(R u101 (R u71 Z1997 71) 101),(R Z2776 u22 22)⟩,⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R (R Z2270 u106 106) u124 124),(R u57 Z2921 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u29 Z1503 29),Z2421,(R (R Z3235 u64 64) u191 191)⟩,⟨Z768,(R (R Z1791 u3 3) u33 33),Z2639,Z3651⟩⟩,⟨⟨⟨Z87,(R Z3980 u22 22),Z87,Z87⟩,Z970,Z2049,Z2796⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1203 u22 22),(R u101 Z2320 101),Z2999⟩,⟨(R Z598 u92 92),(R u29 Z1569 29),Z2466,Z3324⟩,⟨Z790,Z1855,(R u60 Z2656 60),Z3754⟩⟩,⟨⟨⟨Z180,(R Z4004 u22 22),Z180,Z180⟩,(R Z1020 u92 92),(R u57 (R u42 Z2074 42) 57),Z2833⟩,⟨⟨(R u26 Z443 26),Z4129,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1226,(R u42 Z2348 42),(R u57 Z3111 57)⟩,⟨Z683,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2511 u33 33),Z3425⟩,⟨(R u1 Z817 1),(R u101 Z1889 101),Z2683,Z3896⟩⟩,⟨⟨⟨Z289,(R Z4042 u27 27),Z289,Z289⟩,(R Z1126 u94 94),(R (R Z2191 u44 44) u171 171),Z2875⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,Z1384,Z2386,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z723 7),(R u42 Z1726 42),Z2586,Z3506⟩,⟨(R u26 Z878 26),(R u101 Z1932 101),(R Z2722 u181 181),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3945,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z891,(R u101 Z1937 101),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z305 7),(R Z4048 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),Z2205,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z522,Z4163,Z522,Z522⟩,(R Z1391 u92 92),Z2401,Z3192⟩,⟨(R u71 Z740 71),(R Z1735 u33 33),(R Z2592 u122 122),Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,Z2023,Z2781⟩,⟨⟨(R u7 Z339 7),Z4088,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R u37 Z2278 37),(R u121 Z2935 121)⟩,⟨Z574,(R u26 Z1512 26),Z2435,(R Z3259 u128 128)⟩,⟨Z774,Z1818,Z2645,Z3668⟩⟩,⟨⟨⟨Z141,Z3988,Z141,Z141⟩,(R (R Z994 u28 28) u148 148),Z2054,Z2806⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,Z1212,Z2333,(R u57 Z3011 57)⟩,⟨Z626,Z1589,(R Z2484 u128 128),Z3352⟩,⟨Z797,Z1867,(R u60 Z2662 60),Z3810⟩⟩,⟨⟨⟨Z185,(R Z4010 u22 22),Z185,Z185⟩,Z1050,(R u121 Z2109 121),Z2843⟩,⟨⟨Z451,Z4142,Z451,Z451⟩,(R u121 Z1277 121),Z2365,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R Z702 u94 94),(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2529 121),Z3446⟩,⟨(R (R Z833 u25 25) u145 145),(R u101 Z1896 101),(R Z2694 u124 124),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,Z903,Z1957,Z2755⟩,⟨⟨(R u7 Z316 7),Z4068,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1145 7),Z2220,(R Z2906 u128 128)⟩,⟨Z529,(R u29 Z1457 29),Z2409,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u71 Z751 71),(R Z1759 u106 106),Z2613,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3972,(R u65 Z65 65),(R u65 Z65 65)⟩,Z952,Z2029,Z2788⟩,⟨⟨(R u7 Z343 7),Z4096,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1187,(R u37 Z2291 37),(R u121 Z2939 121)⟩,⟨Z581,Z1553,Z2450,Z3263⟩,⟨Z778,(R (R Z1839 u44 44) u164 164),(R u60 Z2649 60),Z3691⟩⟩,⟨⟨⟨Z160,Z3993,Z160,Z160⟩,Z1000,Z2058,Z2813⟩,⟨⟨(R u1 Z398 1),Z4120,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1219,(R u42 Z2340 42),(R u121 Z3038 121)⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1603 u93 93),Z2488,Z3384⟩,⟨Z801,(R u37 Z1873 37),Z2666,Z3820⟩⟩,⟨⟨⟨Z189,(R Z4015 u22 22),Z189,Z189⟩,(R (R Z1074 u69 69) u93 93),(R u42 Z2135 42),Z2855⟩,⟨⟨(R u42 Z455 42),Z4147,(R u42 Z455 42),(R u42 Z455 42)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),Z2375,(R u121 Z3137 121)⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1692 65) 101),Z2560,Z3472⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),Z2700,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z912 u90 90),(R u37 (R u7 Z1973 7) 37),Z2767⟩,⟨⟨(R u71 Z322 71),Z4073,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1158 71),Z2256,(R Z2911 u128 128)⟩,⟨Z540,(R (R u29 (R Z1472 u25 25) 29) u157 157),Z2415,(R (R Z3232 u64 64) u191 191)⟩,⟨Z762,Z1773,(R Z2619 u179 179),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3976,(R u65 Z69 65),(R u65 Z69 65)⟩,Z964,Z2034,Z2793⟩,⟨⟨(R u71 Z364 71),Z4104,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1200,(R u101 Z2311 101),(R u121 Z2943 121)⟩,⟨(R Z595 u92 92),Z1562,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3321⟩,⟨Z785,Z1845,Z2653,Z3746⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3998,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z1017 u92 92),Z2064,Z2824⟩,⟨⟨(R u65 Z430 65),Z4124,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1223,Z2344,Z3105⟩,⟨Z665,Z1614,(R u57 Z2499 57),Z3390⟩,⟨Z808,(R u37 Z1880 37),Z2677,Z3854⟩⟩,⟨⟨⟨Z285,(R Z4038 u27 27),Z285,Z285⟩,(R Z1123 u94 94),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2859⟩,⟨⟨Z467,Z4152,Z467,Z467⟩,Z1378,Z2382,Z3158⟩,⟨(R u7 Z719 7),Z1712,(R (R Z2567 u58 58) u178 178),Z3500⟩,⟨(R u26 Z866 26),(R u37 Z1910 37),(R u37 Z2712 37),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3960,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,(R u101 (R u71 Z1999 71) 101),(R Z2777 u22 22)⟩,⟨⟨(R u71 Z331 71),Z4078,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),(R (R Z2272 u106 106) u124 124),(R u57 Z2923 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u29 Z1504 29),Z2427,(R (R Z3236 u64 64) u191 191)⟩,⟨Z770,Z1799,Z2641,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3982 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z971,Z2050,Z2797⟩,⟨⟨(R u71 Z368 71),Z4109,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1205 u22 22),Z2325,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z599,Z1584,Z2470,Z3325⟩,⟨Z791,Z1858,Z2657,Z3756⟩⟩,⟨⟨⟨Z181,(R Z4005 u22 22),Z181,Z181⟩,(R Z1021 u92 92),(R u57 Z2076 57),Z2834⟩,⟨⟨(R u42 Z444 42),Z4130,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1227,Z2349,(R u57 (R u29 Z3112 29) 57)⟩,⟨Z693,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3427⟩,⟨(R u1 Z821 1),(R u101 Z1890 101),Z2685,Z3898⟩⟩,⟨⟨⟨Z290,(R Z4043 u27 27),Z290,Z290⟩,(R Z1127 u94 94),(R (R Z2193 u44 44) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,Z1387,Z2388,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z725 7),(R u42 Z1727 42),(R Z2588 u122 122),Z3519⟩,⟨(R u26 Z879 26),(R u101 Z1933 101),(R u101 Z2729 101),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,Z894,(R u101 Z1938 101),Z2748⟩,⟨⟨(R u7 Z306 7),(R Z4049 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1137 7),Z2217,Z2895⟩,⟨⟨Z523,Z4164,Z523,Z523⟩,(R Z1392 u92 92),Z2404,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u71 Z745 71),Z1750,(R Z2593 u122 122),Z3548⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3968,(R u65 Z62 65),(R u65 Z62 65)⟩,Z947,Z2025,Z2783⟩,⟨⟨(R u7 Z340 7),Z4090,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),(R u37 Z2281 37),(R u121 Z2936 121)⟩,⟨Z576,(R u26 Z1513 26),Z2437,(R Z3260 u128 128)⟩,⟨Z775,Z1819,Z2646,Z3670⟩⟩,⟨⟨⟨Z155,Z3989,Z155,Z155⟩,(R (R Z995 u28 28) u148 148),Z2055,Z2807⟩,⟨⟨(R u1 Z389 1),Z4117,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1213,(R u42 Z2335 42),(R u57 Z3013 57)⟩,⟨Z638,Z1597,(R Z2485 u128 128),Z3353⟩,⟨Z798,Z1868,Z2663,Z3811⟩⟩,⟨⟨⟨Z186,(R Z4011 u22 22),Z186,Z186⟩,Z1056,(R u42 Z2122 42),Z2847⟩,⟨⟨(R u26 Z452 26),Z4143,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R Z1282 u90 90) u93 93),Z2369,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R Z703 u94 94),(R (R Z1656 u94 94) u128 128),Z2541,Z3469⟩,⟨(R u65 Z840 65),(R u101 Z1898 101),(R Z2695 u124 124),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,Z1958,Z2758⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4069,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u7 Z1146 7),Z2221,(R Z2907 u128 128)⟩,⟨Z531,(R (R u29 (R Z1468 u25 25) 29) u157 157),Z2411,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z754,(R Z1760 u106 106),(R Z2615 u179 179),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3973,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,Z2030,Z2790⟩,⟨⟨(R u7 Z344 7),Z4100,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1189,(R Z2299 u173 173),(R u121 Z2940 121)⟩,⟨Z585,(R u29 Z1555 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3317⟩,⟨Z779,(R (R Z1842 u44 44) u164 164),Z2650,Z3696⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,Z1003,Z2059,Z2815⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z4121,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,Z1220,(R u42 Z2341 42),(R u121 Z3039 121)⟩,⟨Z652,(R Z1605 u93 93),(R u57 Z2490 57),Z3385⟩,⟨Z802,(R u37 Z1875 37),(R u60 Z2667 60),Z3823⟩⟩,⟨⟨⟨Z190,(R Z4016 u22 22),Z190,Z190⟩,(R (R Z1075 u69 69) u93 93),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2856⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4148,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),(R Z2376 u106 106),(R u121 Z3142 121)⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u58 58) u178 178),Z3475⟩,⟨(R u65 Z853 65),(R u37 Z1906 37),(R u37 Z2703 37),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3956,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z915 u90 90),(R u37 (R u7 Z1974 7) 37),Z2770⟩,⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1161 71),Z2258,(R u57 Z2919 57)⟩,⟨Z541,(R (R u29 (R Z1473 u25 25) 29) u157 157),Z2418,(R (R Z3233 u64 64) u191 191)⟩,⟨Z764,(R (R Z1787 u3 3) u33 33),Z2627,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,Z2035,Z2794⟩,⟨⟨(R u71 Z365 71),Z4106,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1201,(R u101 Z2313 101),(R u121 Z2944 121)⟩,⟨(R Z596 u92 92),Z1563,Z2463,Z3322⟩,⟨Z787,Z1851,Z2654,Z3752⟩⟩,⟨⟨⟨Z178,(R (R Z4000 u22 22) u27 27),Z178,Z178⟩,(R Z1018 u92 92),(R u57 (R u42 Z2067 42) 57),Z2829⟩,⟨⟨Z436,Z4125,Z436,Z436⟩,Z1224,Z2345,(R u57 Z3106 57)⟩,⟨Z671,Z1620,(R u57 Z2503 57),Z3422⟩,⟨Z811,(R u37 Z1885 37),Z2679,Z3866⟩⟩,⟨⟨⟨Z287,(R Z4039 u27 27),Z287,Z287⟩,(R Z1124 u94 94),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2862⟩,⟨⟨Z477,Z4153,Z477,Z477⟩,Z1379,Z2383,Z3166⟩,⟨(R u7 Z720 7),(R u42 Z1723 42),Z2577,Z3501⟩,⟨Z868,(R u37 Z1911 37),(R u37 Z2716 37),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3961 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,(R u101 (R u71 Z2000 71) 101),(R Z2778 u22 22)⟩,⟨⟨(R u71 Z332 71),Z4080,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),(R (R Z2273 u106 106) u124 124),(R u57 Z2924 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u29 (R u26 Z1506 26) 29),Z2430,Z3253⟩,⟨Z771,Z1813,Z2642,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3984,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z973,Z2051,Z2798⟩,⟨⟨(R u71 Z369 71),Z4110,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1206 u22 22),Z2329,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u29 Z609 29),Z1585,Z2472,Z3327⟩,⟨Z794,Z1861,(R u60 Z2658 60),Z3757⟩⟩,⟨⟨⟨Z182,(R Z4006 u22 22),Z182,Z182⟩,(R Z1022 u92 92),(R u57 Z2080 57),Z2837⟩,⟨⟨(R u26 Z446 26),Z4131,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1228,Z2353,(R u57 Z3116 57)⟩,⟨(R Z699 u94 94),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3430⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),Z2686,Z3900⟩⟩,⟨⟨⟨Z293,(R Z4044 u27 27),Z293,Z293⟩,(R Z1128 u94 94),(R (R Z2194 u44 44) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4158,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R Z1388 u92 92),Z2389,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z733 71),Z1728,(R Z2589 u122 122),Z3524⟩,⟨Z880,(R u101 Z1934 101),(R u101 Z2736 101),Z3940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
