import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2477327 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436636262) (lf 155653) (lf 155653)) (lf 368675) (lf 1695823) (lf 1126035161941164210)) (node (lf 385041) (lf 59927477755949) (lf 9076798002144061571222) (lf 3326221)) (node (lf 47830836387863) (lf 549473243426676778) (lf 53332622934048) (lf 3277149)) (node (lf 1302559) (lf 117111747322053) (lf 7449960547) (lf 10469629980))) (node (node (node (lf 73733) (lf 15435874383) (lf 73733) (lf 73733)) (lf 6912548903) (lf 6510223377) (lf 17114816747)) (node (lf 2214731785) (lf 4228243495) (lf 1008925627905540248) (lf 3277083)) (node (lf 17593863946260) (lf 1564735) (lf 6913024035) (lf 3211631)) (node (lf 10671579287) (lf 1468229559387799623) (lf 139104127639781) (lf 116559507521576))) (node (node (node (lf 40134925950981) (lf 139652339056726) (lf 40134925950981) (lf 40134925950981)) (lf 128104984289447) (lf 14698602707) (lf 69827176415294)) (node (lf 7674638256168252833928) (lf 3288719405) (lf 53332555767837) (lf 3326257)) (node (lf 50031738724379) (lf 1144019871287591070) (lf 1062977070778040516) (lf 13422878792)) (node (lf 10625756950164884652048) (lf 7969930299079227113608) (lf 8523735087) (lf 126455380754476))) (node (node (lf 110512261243017) (lf 102816082665643) (lf 14295908548) (lf 141304291655872)) (node (lf 15944596496389) (lf 12550824099) (lf 123710025195679) (lf 3227975)) (node (lf 18143888236565) (lf 1614019) (lf 8781695141208057757862) (lf 109961363914776)) (node (lf 123708011454609) (lf 1925339) (lf 7382630448) (lf 13423345736)))) (node (node (node (node (lf 1106053) (lf 116561655005256) (lf 1106053) (lf 1106053)) (lf 6778363945) (lf 909391) (lf 139654554501334)) (node (lf 1302673) (lf 96768634470540) (lf 123709622509781) (lf 3260687)) (node (lf 5838725143) (lf 105015911276699) (lf 141302345490649) (lf 3244383)) (node (lf 6375612447) (lf 117111478853765) (lf 16040960235) (lf 123155772080156))) (node (node (node (lf 565253) (lf 17046683727) (lf 565253) (lf 565253)) (lf 10847144907794660253730) (lf 941365585509941392) (lf 16846119099)) (node (lf 5436088337) (lf 11879702695) (lf 6241869907) (lf 3277089)) (node (lf 88520954929289) (lf 69823216705583) (lf 15369789603) (lf 3342703)) (node (lf 14966579351) (lf 8486466157489704943750) (lf 139104127590573) (lf 126455112319016))) (node (node (node (lf 40134926082057) (lf 139653010145376) (lf 40134926082057) (lf 40134926082057)) (lf 828759099802173576) (lf 51132995625029) (lf 141304358756543)) (node (lf 1812127763) (lf 3288702993) (lf 12839352759550854397980) (lf 3277117)) (node (lf 102815008792731) (lf 141300197744825) (lf 129757943210180) (lf 14362402902)) (node (lf 106113677910169) (lf 745549) (lf 110621361574202983892762670) (lf 13087752250))) (node (node (lf 9887797121271134789636) (lf 129205167038635) (lf 52232641470487) (lf 3219847)) (node (lf 46730922074117) (lf 491540) (lf 122610245099679) (lf 3162443)) (node (lf 33537319477269) (lf 1613893) (lf 128108608659657) (lf 117657945423896)) (node (lf 1335331) (lf 6241787981) (lf 811091) (lf 14362869846)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 368645) (lf 1958095) (lf 8523833403)) (node (lf 1433735) (lf 129754184654988) (lf 123709622509721) (lf 3162391)) (node (lf 711652314142883974) (lf 1126004372998078618) (lf 1153045214564843680) (lf 3342687)) (node (lf 4228112407) (lf 125907840311429) (lf 9224444023324234498218) (lf 139648446742556))) (node (node (node (lf 107761535877253) (lf 125358553464916) (lf 107761535877253) (lf 107761535877253)) (lf 783718705347707014) (lf 6107603027) (lf 16980590828)) (node (lf 10805715085) (lf 12819226795) (lf 14967070875) (lf 3227943)) (node (lf 972865490711134344) (lf 11732696719070832476190) (lf 1876069) (lf 3309947)) (node (lf 18144022470681) (lf 44535120453641) (lf 1067481769849749676) (lf 12886310956))) (node (node (node (lf 9740205152083657170948) (lf 16913317990) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 8560118009301034123400) (lf 50583239802900) (lf 9445881521099197104318)) (node (lf 12013723795) (lf 106114751783085) (lf 69825498701911) (lf 3277119)) (node (lf 120409073885339) (lf 141300197695649) (lf 60480052543558) (lf 2064519)) (node (lf 106113677893785) (lf 1695949) (lf 1076488969238724782) (lf 116560715481146))) (node (node (lf 112711552868493) (lf 1053937981860438178) (lf 51682885648406) (lf 3285391)) (node (lf 5704491029) (lf 311318) (lf 9371954918371161129118) (lf 3293515)) (node (lf 51131384569869) (lf 46734143692805) (lf 128108541542600) (lf 16912678936)) (node (lf 6644097059) (lf 7315628109) (lf 2023635) (lf 2064576)))) (node (node (node (node (lf 1597603) (lf 14362992726) (lf 1597603) (lf 1597603)) (lf 1368103) (lf 6510223437) (lf 17114833147)) (node (lf 927837191354318982) (lf 4228259887) (lf 119311307448473) (lf 3326231)) (node (lf 18143619768341) (lf 4094124061) (lf 6913040483) (lf 3178861)) (node (lf 10805829787) (lf 1630279) (lf 7315693645) (lf 13087604776))) (node (node (node (lf 1630343) (lf 123159664394326) (lf 1630343) (lf 1630343)) (lf 2751782921) (lf 12470404365078758055954) (lf 69827243532351)) (node (lf 14026940553) (lf 16040583343) (lf 53332555817045) (lf 3244331)) (node (lf 972878685320454280) (lf 140200686117039) (lf 7315693637) (lf 11543830572)) (node (lf 53328528777241) (lf 43985364631560) (lf 8523735147) (lf 116559775957036))) (node (node (lf 110512261111941) (lf 58827831877675) (lf 119311307530437) (lf 141304359002305)) (node (lf 46730922074131) (lf 106114751766673) (lf 105784551419033653416149022) (lf 3195205)) (node (lf 837756402579759250) (lf 1153027620231119008) (lf 135805726957799) (lf 94568200896536)) (node (lf 123708011454621) (lf 1794255) (lf 7315529777) (lf 126456320278586))) (node (node (lf 918820095555379332) (lf 4094009387) (lf 122610110881991) (lf 3178761)) (node (lf 17044108140563) (lf 34638710399019) (lf 53332690051105) (lf 3277139)) (node (lf 10738704538) (lf 55531042021381) (lf 7449976939) (lf 102265050841116)) (node (lf 1017911383730471075) (lf 15906480325) (lf 2056371) (lf 14228676692))))) (node (node (node (node (node (lf 286725) (lf 2064579) (lf 286725) (lf 286725)) (lf 827427) (lf 663631) (lf 17114783975)) (node (lf 385055) (lf 7315365933) (lf 9076770979996205891734) (lf 3162383)) (node (lf 5838675991) (lf 549473243426676762) (lf 436900847076114464) (lf 3342685)) (node (lf 2214846491) (lf 125907840344261) (lf 8255299691) (lf 13892812828))) (node (node (node (lf 4630585349) (lf 15436734566) (lf 4630585349) (lf 4630585349)) (lf 3154436131) (lf 101553310987325458780586000) (lf 17114816731)) (node (lf 3288473609) (lf 7449468967) (lf 1008925627771322520) (lf 3326235)) (node (lf 13745371906056) (lf 4228341807) (lf 13060772241828668530722) (lf 3244399)) (node (lf 12819095707) (lf 127008023060679) (lf 130307900350637) (lf 117659019165736))) (node (node (node (lf 22541666230281) (lf 125359358771296) (lf 22541666230281) (lf 22541666230281)) (lf 101716168335497) (lf 14430134419) (lf 69826371108926)) (node (lf 1204243) (lf 3288719401) (lf 53332555702301) (lf 3178813)) (node (lf 10404368998033204142098) (lf 1144019321196232862) (lf 129757943210210) (lf 1105999)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 69826438324327) (lf 16912842796))) (node (node (lf 7379382255801213173892) (lf 129204361732267) (lf 14497259716) (lf 3162371)) (node (lf 1946361877) (lf 12550824083) (lf 140202833862871) (lf 3260743)) (node (lf 51129505521691) (lf 1630403) (lf 9076843046387410583718) (lf 10201194520)) (node (lf 8264866511433774596240) (lf 1053962173398220994) (lf 7248412720) (lf 1572943)))) (node (node (node (node (lf 1204357) (lf 117661166649416) (lf 1204357) (lf 1204357)) (lf 335877) (lf 1712335) (lf 2056315)) (node (lf 1433745) (lf 129754184655018) (lf 119311441764553) (lf 3293455)) (node (lf 10256777031044749778962) (lf 102816351084699) (lf 141302345441441) (lf 3277151)) (node (lf 2080595991) (lf 125907571875973) (lf 15906726115) (lf 125354795368476))) (node (node (node (lf 9463472261) (lf 17047347326) (lf 9463472261) (lf 9463472261)) (lf 96218610196643) (lf 1008921229322190992) (lf 141304224768237)) (node (lf 5436219409) (lf 12819243183) (lf 8255168603) (lf 3326241)) (node (lf 119307817394327) (lf 69823216705567) (lf 15772475619) (lf 3252619)) (node (lf 14966841503) (lf 1646665) (lf 130307497500845) (lf 16912810024))) (node (node (node (lf 9740061028098951421956) (lf 126459138850916) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 1044936280432255142) (lf 46734814781461) (lf 9445881521099734106334)) (node (lf 5570224147) (lf 3288670225) (lf 1826911) (lf 3309885)) (node (lf 120407194837147) (lf 141300197744817) (lf 1892455) (lf 15033491552)) (node (lf 123705863954585) (lf 876621) (lf 140203773485287) (lf 109963645616186))) (node (node (lf 86321394720901) (lf 102816082649251) (lf 47834326425623) (lf 3227907)) (node (lf 5704458261) (lf 4228177943) (lf 140202699612319) (lf 3195211)) (node (lf 51129505521685) (lf 46734412161093) (lf 128108608659625) (lf 123155503644696)) (node (lf 319523) (lf 7315529805) (lf 8188084306) (lf 15033958496)))) (node (node (node (node (lf 1335431) (lf 16913072200) (lf 1335431) (lf 1335431)) (lf 827437) (lf 1712209) (lf 8255266875)) (node (lf 1433759) (lf 1433647) (lf 119311441666201) (lf 3211543)) (node (lf 963857191877664902) (lf 1126004372998013082) (lf 9445746397715736690848) (lf 3228003)) (node (lf 6375596055) (lf 125908377182341) (lf 1941613) (lf 94569274638376))) (node (node (node (lf 1122439) (lf 126458065109076) (lf 1122439) (lf 1122439)) (lf 1035923583015338118) (lf 5704933395) (lf 17181941996)) (node (lf 11879456909) (lf 16040452267) (lf 14698569883) (lf 3309863)) (node (lf 972878685320454294) (lf 106115691405487) (lf 59930162520133) (lf 10201653272)) (node (lf 53328528793629) (lf 44535120437257) (lf 1135037413930401964) (lf 13087637548))) (node (node (node (lf 92918464454789) (lf 139653412798566) (lf 92918464454789) (lf 92918464454789)) (lf 1044936280432255112) (lf 46734747664404) (lf 9445881518900173848766)) (node (lf 12013756563) (lf 106114751783081) (lf 53332690001951) (lf 3326271)) (node (lf 102815008776339) (lf 141300197630113) (lf 60480052543526) (lf 17046757502)) (node (lf 123705863938201) (lf 1679555) (lf 1144045712696787118) (lf 117660227125306))) (node (node (lf 95118293049477) (lf 1053944579064422562) (lf 47834259308566) (lf 3293443)) (node (lf 5704425477) (lf 106115288604825) (lf 9371950412022486253726) (lf 3342667)) (node (lf 3394345040695296950284) (lf 55530236715013) (lf 128108541313192) (lf 139648178307096)) (node (lf 11476983971) (lf 14027432133) (lf 2023603) (lf 17047224446)))) (node (node (node (node (lf 873787397950718084) (lf 15033172047) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751782947) (lf 6510223433) (lf 16980599019)) (node (lf 1187857) (lf 7449485359) (lf 123709622395033) (lf 3162395)) (node (lf 13745439023113) (lf 33539064438813) (lf 7181475939) (lf 3195245)) (node (lf 10805829783) (lf 56630687899719) (lf 7315693613) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 3288670217) (lf 14430150867) (lf 69826438225983)) (node (lf 11879587985) (lf 8781505959783715651750) (lf 53332555816989) (lf 3309867)) (node (lf 1269787) (lf 140200686117023) (lf 59380406698052) (lf 12483354682)) (node (lf 53328528777233) (lf 43985364615176) (lf 7449960495) (lf 117659287601196))) (node (node (lf 92919001391241) (lf 10994520702001000833058) (lf 118761551708356) (lf 141304358772929)) (node (lf 1946329107) (lf 106114751733905) (lf 105785658223678075989245982) (lf 3227973)) (node (lf 981871590655615122) (lf 1153027620231053472) (lf 128108608413863) (lf 102264782405656)) (node (lf 106113677861009) (lf 1925327) (lf 7382859856) (lf 16912957498))) (node (node (lf 918828891648401540) (lf 7315234859) (lf 119311441649815) (lf 3211529)) (node (lf 1677910035) (lf 67624193466427) (lf 53332689952801) (lf 3342675)) (node (lf 87971467575436) (lf 11953868503918762827780) (lf 7315742819) (lf 12886179868)) (node (lf 3020234787) (lf 13758931085) (lf 1859795) (lf 14362894422))))) (node (node (node (node (node (lf 286739) (lf 17047249022) (lf 286739) (lf 286739)) (lf 368681) (lf 647239) (lf 17114783959)) (node (lf 1216014783430770704) (lf 97318390292621) (lf 9076798002144061472918) (lf 3211535)) (node (lf 2080563219) (lf 549472143847800858) (lf 53332622835744) (lf 3162463)) (node (lf 2214846487) (lf 112713432342661) (lf 7449960491) (lf 116558702215196))) (node (node (node (lf 172037) (lf 2064463) (lf 172037) (lf 172037)) (lf 6912532515) (lf 123709085524113) (lf 17114816699)) (node (lf 5435957257) (lf 7449600047) (lf 1794139) (lf 3178785)) (node (lf 17593863946248) (lf 4228341791) (lf 15504023779) (lf 3285391)) (node (lf 14966579355) (lf 7896134315035445444742) (lf 139104127639725) (lf 123156577386536))) (node (node (node (lf 40133852274697) (lf 126458870415456) (lf 40133852274697) (lf 40133852274697)) (lf 128105521160359) (lf 14698569875) (lf 141304358887647)) (node (lf 1543675923) (lf 26941055115281) (lf 51132995575837) (lf 3195197)) (node (lf 10404369013426501156891) (lf 106115691389105) (lf 127558718603460) (lf 1695879)) (node (lf 106113677910173) (lf 8560262138234951729288) (lf 69826438324271) (lf 139649520484396))) (node (node (lf 7379454313395251101828) (lf 102815948431523) (lf 1761367) (lf 3187075)) (node (lf 46731190542357) (lf 102266595197074) (lf 140202833862815) (lf 3293511)) (node (lf 51129237069845) (lf 1728707) (lf 9076870068535266164902) (lf 13892780056)) (node (lf 8265006124671624773776) (lf 1679437) (lf 1007715) (lf 1695936)))) (node (node (node (node (lf 1335429) (lf 123158724870216) (lf 1335429) (lf 1335429)) (lf 827433) (lf 1695943) (lf 8523833451)) (node (lf 1695889) (lf 1062946280693907596) (lf 119311441764505) (lf 3326223)) (node (lf 118207768879251) (lf 855786745484361882) (lf 1013431976446263456) (lf 3293535)) (node (lf 4228112411) (lf 125908377247941) (lf 15906726059) (lf 126454307012636))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 127004935774371) (lf 1728595) (lf 140754468946156)) (node (lf 2951695242168969035784) (lf 16040468655) (lf 6376087579) (lf 3178789)) (node (lf 119307817394313) (lf 8523341871) (lf 15504007331) (lf 3187075)) (node (lf 8191210140627843104918) (lf 44535120453701) (lf 139104127393965) (lf 139649252048936))) (node (node (node (lf 9740205143287027277828) (lf 16913301604) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1044931881915957384) (lf 51132995510293) (lf 9445881521099734106302)) (node (lf 369309464572100627) (lf 11215841098488869093392) (lf 53332690034775) (lf 3326269)) (node (lf 102814874558611) (lf 141300197744801) (lf 61029808365639) (lf 15301927012)) (node (lf 123708011454623) (lf 876635) (lf 140203773485231) (lf 12482895930))) (node (node (lf 95117487743109) (lf 129205167055019) (lf 52232641372183) (lf 3252619)) (node (lf 1946329093) (lf 507942) (lf 140202699579551) (lf 3244363)) (node (lf 51131384602653) (lf 55530505183301) (lf 128108608430249) (lf 125354526933016)) (node (lf 811043) (lf 6241755205) (lf 2056439) (lf 15302393956)))) (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 827397) (lf 53331750395977) (lf 8255135803)) (node (lf 1695903) (lf 3288719403) (lf 123709622493385) (lf 3227927)) (node (lf 963857191810515078) (lf 1126002723126591642) (lf 1153045214162190496) (lf 3260771)) (node (lf 6375858207) (lf 7822338331541218279556) (lf 7315742821) (lf 102265856147496))) (node (node (node (lf 1237127) (lf 16913170516) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 6107619411) (lf 2089087)) (node (lf 14026940557) (lf 12819226791) (lf 16846119067) (lf 3326247)) (node (lf 972878684850667656) (lf 106115691405471) (lf 7315693667) (lf 10470088732)) (node (lf 53328528793625) (lf 43985364631620) (lf 1957999) (lf 109962706092076))) (node (node (node (lf 92919001325701) (lf 17047715966) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 414377900465750036) (lf 9408965512754617893054)) (node (lf 945853788618670227) (lf 106114751766697) (lf 69825498701855) (lf 3350935)) (node (lf 120409073901723) (lf 869299194036617376) (lf 56631426072614) (lf 85772107743256)) (node (lf 106113677893777) (lf 1794253) (lf 7449976913) (lf 123157785346106))) (node (node (lf 112710479093893) (lf 1417261) (lf 51682885550102) (lf 3326211)) (node (lf 83418980732527781374738436) (lf 12416516248) (lf 1843297) (lf 3178833)) (node (lf 88521223397517) (lf 55531042086981) (lf 128108407095464) (lf 92369446043676)) (node (lf 12013854883) (lf 15906513101) (lf 2056419) (lf 13423370312)))) (node (node (node (node (lf 1089541) (lf 15034081376) (lf 1089541) (lf 1089541)) (lf 3154452519) (lf 53331750363153) (lf 16980599003)) (node (lf 1140957193) (lf 3154468903) (lf 1008925627905638600) (lf 3195163)) (node (lf 18143619768329) (lf 4094009373) (lf 6778806307) (lf 3244397)) (node (lf 12819112095) (lf 1468220762757857351) (lf 7315497005) (lf 11274936360))) (node (node (node (lf 22541666164741) (lf 126458199326806) (lf 22541666164741) (lf 22541666164741)) (lf 26391030841352) (lf 14698586323) (lf 69827176546398)) (node (lf 14027071633) (lf 1450033) (lf 51133398294557) (lf 3178801)) (node (lf 32437673631771) (lf 140200551866543) (lf 130307497681093) (lf 1572999)) (node (lf 53328528744465) (lf 128107668906181) (lf 8523735143) (lf 123156845821996))) (node (node (lf 110511187435657) (lf 10994736874783114616866) (lf 14497259730) (lf 141304224555201)) (node (lf 46731190509587) (lf 797232803100295312) (lf 123710025195735) (lf 3342661)) (node (lf 981886983952621714) (lf 9445602264933327044768) (lf 9076870068535266394310) (lf 12886147096)) (node (lf 123705863905425) (lf 1794243) (lf 7382859824) (lf 139650460008506))) (node (node (lf 918828892453707908) (lf 4094042157) (lf 9076798002144061571270) (lf 3227913)) (node (lf 47830433718291) (lf 67624059232283) (lf 53332555735073) (lf 3178845)) (node (lf 10537353356) (lf 11953940561512800755716) (lf 8255283307) (lf 13087506460)) (node (lf 335907) (lf 15906480269) (lf 1859763) (lf 15033983072))))) (node (node (node (node (node (lf 141839281831940) (lf 13893173320) (lf 141839281831940) (lf 141839281831940)) (lf 3020234757) (lf 778319) (lf 16577781975)) (node (lf 1187975) (lf 130303739125901) (lf 9076798001593970114710) (lf 3244303)) (node (lf 5838659603) (lf 549473243359428634) (lf 53332488618016) (lf 3211615)) (node (lf 4228128799) (lf 125908377215173) (lf 4501501009324950700074) (lf 117658213859356))) (node (node (node (lf 4630683653) (lf 2064591) (lf 4630683653) (lf 4630683653)) (lf 6912598055) (lf 1008921229322191048) (lf 16846250171)) (node (lf 3288604689) (lf 11879702699) (lf 6376104027) (lf 3244321)) (node (lf 17593863929864) (lf 8523341883) (lf 15772459235) (lf 3309935)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 139104127590605) (lf 125355600674856))) (node (node (node (lf 40134926016521) (lf 16913268832) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289417) (lf 1744981) (lf 141304358887615)) (node (lf 1812111379) (lf 3288703017) (lf 12839366271999406604316) (lf 3244349)) (node (lf 10404369013426501148690) (lf 106115691389089) (lf 129757741859012) (lf 14228185172)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 69826438291503) (lf 12886425658))) (node (node (lf 24740957921293) (lf 129204227498147) (lf 52232641470535) (lf 3195139)) (node (lf 1677893637) (lf 499733) (lf 140202699612375) (lf 3342663)) (node (lf 51131384569883) (lf 1859779) (lf 9076870067985174806694) (lf 116558433779736)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 1007699) (lf 14228652116)))) (node (node (node (node (lf 1597573) (lf 125357748158536) (lf 1597573) (lf 1597573)) (lf 6778331141) (lf 1827023) (lf 8523833435)) (node (lf 1302663) (lf 129753983303820) (lf 123709622509769) (lf 3178773)) (node (lf 118208171548823) (lf 1126004372998078634) (lf 1153045214564909216) (lf 3318163)) (node (lf 6375596059) (lf 117111747289221) (lf 16040943787) (lf 16912711708))) (node (node (node (lf 13221601413) (lf 123159530176596) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 5839167571) (lf 17181942010)) (node (lf 9731940489) (lf 11745452199) (lf 4501428942933745877018) (lf 3211559)) (node (lf 828750302635278472) (lf 8523341855) (lf 15772442787) (lf 3219847)) (node (lf 1318945) (lf 40136939708425) (lf 1135037413930598604) (lf 102266124582956))) (node (node (node (lf 9740205152083120300036) (lf 139653278580836) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1044936279962468488) (lf 50583239802948) (lf 9445881521099733975230)) (node (lf 10403111059) (lf 97318524526761) (lf 69825498701915) (lf 3211583)) (node (lf 120407060603027) (lf 141300197695665) (lf 61029808136231) (lf 15436144742)) (node (lf 88521223381137) (lf 1486246157188972620) (lf 140203773452463) (lf 13893058618))) (node (node (lf 95118293082253) (lf 129205167022243) (lf 51682885648454) (lf 3260675)) (node (lf 46731190509573) (lf 507926) (lf 8265145767599913156766) (lf 3260747)) (node (lf 51131384569877) (lf 55531042054213) (lf 128108474212521) (lf 126454038577176)) (node (lf 2886000675) (lf 7315497029) (lf 2023651) (lf 15436611686)))) (node (node (node (node (lf 1597587) (lf 14228774996) (lf 1597587) (lf 1597587)) (lf 10773348923201055637508) (lf 5436448841) (lf 13946306040904549089338)) (node (lf 1695919) (lf 3288719399) (lf 123709622493337) (lf 3277079)) (node (lf 1253401) (lf 4094124077) (lf 1859683) (lf 3342691)) (node (lf 3468267126628559306774) (lf 8412634141899923931268) (lf 7315742765) (lf 12886278184))) (node (node (node (lf 1368199) (lf 139652204838996) (lf 1368199) (lf 1368199)) (lf 3288670247) (lf 5839151123) (lf 69827243663423)) (node (lf 11879456905) (lf 16040452263) (lf 1126021967331868826) (lf 3195179)) (node (lf 7969822190145161576584) (lf 140200686117051) (lf 6778806341) (lf 11275395112)) (node (lf 18143888220177) (lf 40136872591368) (lf 7449960551) (lf 13892943916))) (node (node (lf 110511187370117) (lf 32438613270563) (lf 50583239688212) (lf 141304359002337)) (node (lf 1677893651) (lf 97318390276241) (lf 69825364418591) (lf 3178821)) (node (lf 120409073868947) (lf 1153027620231119024) (lf 60480052314150) (lf 92369177608216)) (node (lf 123705863938193) (lf 1925325) (lf 7449747505) (lf 125356808634426))) (node (node (lf 112711552966797) (lf 3288703019) (lf 119311441748167) (lf 3350935)) (node (lf 1237015) (lf 1531963) (lf 53332690051153) (lf 3342673)) (node (lf 87971467575436) (lf 46734412128261) (lf 1925227) (lf 94568469331996)) (node (lf 15235113123) (lf 14027432077) (lf 2056403) (lf 1695939)))) (node (node (node (node (lf 1409359877) (lf 15302516836) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 5436416017) (lf 16980598971)) (node (lf 5435957261) (lf 7449468971) (lf 977398781112287384) (lf 3244315)) (node (lf 144128933447761928) (lf 1423171021246398492) (lf 7181492323) (lf 3342701)) (node (lf 14966595743) (lf 1468229558850879559) (lf 13429720636300764741676) (lf 13892911144))) (node (node (node (lf 40133852209157) (lf 16913186902) (lf 40133852209157) (lf 40133852209157)) (lf 97318121824393) (lf 14295916691) (lf 69827176546366)) (node (lf 14027202705) (lf 26941189365801) (lf 53332555767885) (lf 3244337)) (node (lf 32437539397651) (lf 140200551866527) (lf 130307766132933) (lf 1597575)) (node (lf 10625473221738958618640) (lf 128107668906121) (lf 7449927727) (lf 125355869110316))) (node (node (lf 110512261177481) (lf 96218878664867) (lf 118761551708356) (lf 141304291885280)) (node (lf 5704425491) (lf 864788446912512144) (lf 140202833862875) (lf 3211591)) (node (lf 1286173) (lf 1153027619828400288) (lf 9076870068535266394278) (lf 13087473688)) (node (lf 123708011454617) (lf 1925315) (lf 60480387940400) (lf 1597632))) (node (node (lf 253969) (lf 7315267629) (lf 8191327264458147414166) (lf 3326217)) (node (lf 2080579607) (lf 279256166205571098) (lf 53332622934096) (lf 3195229)) (node (lf 10738704524) (lf 11953940565911115702276) (lf 7315742763) (lf 109961632350236)) (node (lf 6778331171) (lf 1062963875027648652) (lf 1728691) (lf 15302418532))))))
set_option maxRecDepth 524288 in
private def p2477327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8644d549c78a4a15124e2c0f7025d270e208840f0f3e208c3288321121d270610982050f4d22ce16d88b28ca7016c06046518ca617b432849bf84820d524dec42f08e526ee20d85e293730164127473b8e7602624dbc0f7099612024dac58f04e126ce1328288936309940fc49af886a133423749ad8e5a198c00346db8e561b6a4d5c32105d926a614b85dc934f03ac07881be934b040c09149a380c209424d0c41b0bc1267e07d81228cfb1cac33e499d8906121422084f093370b541ab499988c2118c21d84a08de71bcc1e749978b2618c24cac5f108b5264e21d8991891611724c7c41d077126362fd8566931703ac093498980c20f124c3c371130a15542a882250b6e21824c2c51f0a4221824c1c5e708a1260607f80fb10d5252e1b7894a92ff01244bec41b077525ee265848692f3040c1774977873615524bac2d905a202624b9c46d07711af616686bd010925c60dc850692df040c09048cf8c3220ac40288a1106e233c2fb896a92db0c6417446858d0a02124b5c38d08c125a61cd89678a3215424b2c5f708c1258e30c882b100a228441b88cf12c317dc4afc63312bb0fe4230495b834a05724acc077051d255e2d6892692ab1304228495387ea18ca4a8c42f08a11bb61fd85468cdb106c283466b800e19ac33686ed0b2a0f3a4a7c6ed079d2536217844e9297146429d494389f2048248fc0cf123d250607884c112670dbc22b492b837224a6024812691431864402882b119e17d44a089290fe624ac49988a1109d24f60e8817e9267084c10687c50f5a01dc497c2d5052124ae30c8805105624cc46749298c3220144158941125221042238753102a24ac42983a7127a24bc3f9493d8c32201441588cf0b4e250c28c884e92571864402882b119e24cc30c8815128224a4420880510561fcc22388cf0c661974424841b125624bc1cc83b506de24f4427492f8c3220ac319865d125e07144a588fb02f1252e2fb85ed08fa121c08784a2925f187c30e86190bee17b4278847d090e128c095810d02ba05e2495c6191056186c2fa85ed125e0ed41cc892a925f17d41b4836f125d25262b58542928f01dc0bf494581d6114a4a1c619100a20ac46785930b4e213c1b7853a927b15ac3d682051279250630c861f0fba1e4449fc319126303c4174492b8ac6157415b85d292531864217892b12621e44078892908a213044244931925618ac30f86190fba201441588cf12620c5c3f9893d8f8a24ee03b817f06a60a42498c92b0c561864402882b119e24c43f94939857a0d52498c5f505d203ac3b981d102fe0fec03b8547126124de109884e92571864402882b119e24ac07880eb0f221dcc3f9893583a218cc1fe817e92571864402882b119e24ac499c5a70b5a24c642782130f8924ae21784530c3210bc495492f8a82213a496c5ad0c6524ae1b4860b0bea17ac29b8547109d24a632e87f28ddf0c5c1744671879e19c4377492780ee0a42492c21d06460bb2491c3810916116a490c2af03e609ca48fc1a102b92476024812292370e2c2a249198bc20ed42da83990acd245e134828e922b241c12785430a8a0fe401683949227106c1dc49118a4a181c1d185690ac5243e11082ec921b15ac12546d18d121c94368468f8176026207ac00701ea198c396868e921710f423049098a4a0e1c2b48544920f0e4c2a246e9887a116a02bc05707120f12332c6650dd20f3a482c5bd09a2190a481c72f0ccd240621085e291ff16242e982b905660c3a47ec5790b0214ea47dc1a5096213c247cc42f08e123de1db80a5076923d607582e891e7184418048f1864e0bba45fc1df117d23be1698355056a0942476c3870a8123ae2de85da91d317d431848e78cb2222a472c3a3090d1bae37583ce91c70cf419f809891c30c9c3f948df84ca0c5246ec43b08b9074e0e9813091b7187c312885491b316f42f048b7866622da46bc8a5106923562688640919306640cec311062a067446448d383a204ba468c1d103a61faa467c61b0c3a0f8a466c65906b2232e19c833b013123261588098918f14942a048c58b52150a371c7250dc5230e1d18607090523062f68310917f19741af48bd870e151245dc01b06c20d8c1e248b985120a2c1fe8078916f0cd404c48b5870e22bc2a248b385a60262458c43d08b922be2fd845e915b1a4c34ec72f0d3922ae12e86b70d5d22a62d4862c914f0b542b7824c914b130422b46b78e5e1ada451c2f305aa0922450c3830a8d1fe63fc801a913f1d1c40b8098913b10bc22947c98f921cec00d489b8cae1faa44cc7ed03be210a44bc49902691a463968690912b06940ad4893864e1902448c5bf0b6e223e04283cf0d0a1cbc375488d86d2117a22cc5fb08b21512445c6190c59222621d8482910f187c30048858a4a15ac2af48838342033c08848818876120243fc1a3096d21f62c9862c90f708842a94879887611f243bc43f08b921d601d812490e7021402786830e5a19e2438c06f05211a363738677810a19dc346486f83e608ca436c36908a51116222860090d7001c04286670e5e1a12434c00710cf19b4335486581ee0bba431c37510c3001c1e7866b0e561bb235ec6830e5a1af21efc3df003519a634286690cce086c003485f820611ca42ec2270b7e154a42dc4190986141a42cc4bb099a140242bc38708b5) (q (ReplayFast.packedGroup 6 0x1e660078798953f06d40904a738fca29ca4aac42f12a929660078a58953b08144eb4a9b8b32178a54cc5890ba125560728954952f184446a4a958c222862549c55d0ac60adc2e94a9187461494488855d056e174c2c48542951f12e425f86f2951b107420a8a7e951716e43754a8987320ed2543c6730dc20e7a542c2210a321552541ca7d0416295a52dc00f14b52a060d181ab096d29fe26784d5111d29f602181bd024d26364c6848694f7049c0908043130129a621980fb0199294e40b8a6914a529e61028a778f6e0834319862f0f7e186c30e85a714cf003c5334a7588661142539c019002e003c396474b8c5e187431985ad0b4a1f9453480190e9529c610e82ec94bb1f3c5348a5c94c329a45304a6f8832223a536c4cb073211fa535c5850d77001c35d825c94d318bc319861b0c3a16b40074a67802e006438648ad8192050c456810a94cb012420d8929077611342834a638b26178a52bc32714ae23c2530c62f0c66186c30e85ad14bf006400b872e94bb18bc319861b0c3a16b452dc019002e1f2252cc019002e1c6a52bca4d05d92956024891294a718bc319861b0c3a16b43ccc0190f31293610e8a4c94a3132c2804a4f895a219a526c21b1301292e16385e29493101434683a0948f15142a183f9072929160d080cf0229290e2fb845c8487086417880f70262090c0994a4185aa0bcc1aa45af872616bc1484a3f84ca282400c4a3d85c6280c00b4a3b8c5212da51cc47f0902181c1d34a3785c60b841ee4a3587f61182518c6290f660c42464c625061d230602980c090df0b4416c87fc900b146c2f548038be62302400c4cf09a21bcc33886870cea1ffe28e85ea8ffb22dc04c814906191fee17083148ff317dc22f47f7827204bc24681148feb17fc23047df8eea08343c545618ac217bc2b247b382ae0f723ccc0170e691df62ff82e10ebf0d84230474b802e1cb23a3c08f1191006e3a5801a8e631d44398472f8e661cba396c73d0e591cd63a387f88e571d2439547258e9e1c9238dc7350e351c563a687148e271d4c389470f8e6e1c3a386c7390e191c163a087048e8b187451843e38e8a0f8a1b1c03906c5191e15c86468e7f00dc43743a9881a0ea21d2c40d07490e9e20683a68dab1d1436a43a1880a0e821cfc405073d0e76202839c87c71cfc1f1401980320f8a007c00f07c5005e00b83e280371ff400d47319006006a397c75f00351cb63ef801a8e571fec00d47259002006a38dc77d00351c563ff801a8e27201400d470f8f32006a386c7b300351c163fa801a8dab1fdc00d43dd87ba006a1b1c36300350d961b2801a87a70f4c00d436186c2006a1b3c367003519d636a86748da71b5436946cd8daa1b32360c6d50d811ad636a86b48d571b5435546a38daa1a8a34cc6d50d311a0636a86808cff1b5433f43cf8e1e0f3a042c70f0109001e38780068dff1c3c38646e58e1e1b92345c7250d1519be392866e8a471cac29146b18e561ac234ac72b0d291b8639586e08dd71cbc37546678e5e199a37dc72f0e351be639786fe8db31cbc36c46c58e5e1b12341c72d0d051a6e396869a8de31cb438246178e62185a291c7130a451a2e38a852288731bec21c46878df210e21e7c6f1079d021634580848d071a0c04246738d0e0212003c673000d19be33780068ceb19d400346478c8e16242e9498786d6261a48ac00f122923fe20888fe919302544644a338ad6231a518c43d096d015e24c8056922f169448b45c98812172226dc40709b5136620384d88847100c211439586c20e52032c03300c9018e01980628853102c214442b881610aa213c40b084d045601a8114822300d40884113806a044a437c2af10dd174620885d0846300dc1184233806e08ca278c40f09e10e5e1b083968ba710442e944f3881e13ca277c40f09dd0ea61b183a8874b0d8c1d243a786c60e9a4dac2b3136923ee20788fa910700d444149e99196196c272865113d21442517c5bd145b14642a94a2b8c0e0e8c2ae4a29885e040c238498987462622513c2ef00b62712344c6890109240e085800712061a4a512c4330bd5288e08182f0938f15ac4e34a218bde151a50fc22f0575287608187d28ccf199c0034a1b81561af250cc5bd0c7d285e2ed85e30b720b2c4474a1589961952509c1a302f1284610c82ec8d5b13d432f423f847e04ba331c06f02fd085e00382170cc61cb43564a0f81ee283610c82f08e2f001c29186750daa1c5a505c265061d2826313830e940f03cc433c143000e219c34f473b8f9e1cea502c0610271280e3138269061d28063ab820d0ed927fe02a812e93f7189c2c4858d13f619324fec1f50c0127ee2f9830e93c7278c17746698cd202124fcc54913e615ca4fbc5290a8d27be4f78084875b13fc1d6846e93eb1d24265847e93e71494303856693e302140df89ef8d061cb435249ed8c0e22124f5c08b01120d0a4f4c4130b6a17824f3c40f0816144a242c2210b7a155a23fc47f0be212124f2c607074612124f1c0f702652786075845093bf15a42a049dd8926043c09849db85860b2c368c3310da20212344c7250d11276621082cb0bc10c4e17a8354861b0c4c2fc830c93af08343df49d58faa1f7426887d293a70cdc1ad49d185e60d7a4e7c8cb01320b441ad49cd81d625424e5c32110c9272610687ec9357) (ReplayFast.packedGroup 6 0x7b43c745bb8bce184c30a8ae70de515fe0f5823c87ff06e409040cb80021dc441a87db104a03ac47a8319041607f410685bb1556032c0da8763131603e4090823b10d2062c578894f0c260c1c2c2857f0bb9032e07588f50632082c0fe820d0b7629f4555882507fe0b0c11d8673024621a40658ae7158116ee3f888470cb6215455d81c087ff23d418c878f01d608340fe820b0fe208143e1882509ea2aac53e8af10cbe07b65608aef03da1bcc33286750dae10cc1be894483db2bbc4098aab109a15dc2dd81ed0bba17843cc859308260e0c03b83fe958319dc56586130de521c62ce8af683db2bc45778635104a184c43881ed0f1e10bc45284c1037200a41be85010dae1bc426d48718c460a4c3a88827104a184c2dd81ed0bba10b42178593107e139c25b814b12ea21c404c4a8b81fe29e619282ee81f3036407c812094bf16642ca85390de619d421980d908a51e664138019001e005c398400180021d9c3cc8a5e94cb038c1744a5f94be18ca530c9630c5d1e6652f87e70cba20bc31885f50c361874077820d10621e642a34a5f840a1ee42d4820d10611e661b4838312fe2022077c8170f31000607780010c661d943178a610eb21a942d382090ed91a9630e861b0eca003c352400181de00043e7862f0c36187452d863314ba169c3d782090fad295e30d861d14e51ade02181b7024d00060ff80eb0c222b2455f8abb15a61a1433b8711000229e419086330b26297c532869d857a0d6a000cabf15a618445648abb0d0a2aac00083210c66164c54582bd06b6297a000cad30c222afc5648abb0d0a295c55581b90d3a2b34000814315821adc31f83070b7207f412e4a799592190431f8ad109b216e42178aea94cb19dc37b86850c22178c2ee8af5084616e449486eb095e27ba3a5c74b0f61297e4e485a914f1280617a835e83ff228431740ef81de1d6c07581fe86270cbc196868483ff1d6c3e386590fba19743ea8a7d062607fc16382c30f5e280431885a9041a1f5a189c75b0f8e0c8452f82bd0625297e3e687cf14be170457785dd0f96164c10686310fae17d430d861d0a8e0e0c52d4a5f8ec62aac53e8b070b2618c430581fd041608345654a018f9a1f3c50041ff955629f43e68ac70b72170452f84d5036a19045748a650242049c2f386f3129e03e401e84530cea1b6c0ff837c958f18fc2ee860b132d297e3e687cf160e164c3188a018c16186c30e863f0c82296c2dc83e514fd1d8e0da8191024103be5638b0101de1d8a352c7650c36187452f40ef8eba19743b58ac30c220c9c47882ed0436190454b80c5099e042c352869301de199a3b1cb010eba19743b58ac3157e1d8c55582050eb228040fe820b0b5223a41b4845308ae10cc25f86670cea1bcc34285b913b12c260dd85068d4b1d7432e876b15862afc30887630eaa0c9c320863f152a2a5c2dc8b09160e0b2c2eb868314fe1a9425f81bf0a0d2c263b4876f0c0e132c32e85930c6217dc30e8179123e121c24083a309452c1e2f18a8b08421a12582cad108a22c0e57384c696031dcc32c875c95ff008411e4afd8cce21a434285bb129d2bee25c85009137226c32c865d1091226e44d87f295f3100c20485e095ef178c57ac3e907ce115a1b3c36506ce1802365c0070d952bce3ff837c95e3106425f85e307de115a577c2c30092106c11e82a30bc114ce10e823c83db2aac2298ae7005217ac16181ed0a6616042bd85dc8a670b0c332894f0dae2bbc2f085dd083614cc1be4aef8b7e14dc2914aed905219643f14aeb95ce1baa574c419097e13fa000c00500022b2a573c45107da114a263c6710e02131a572cad10d061a2437e870b09b210bc44e845107da131a55dc043024e02a4053812314fa2b4c2f1823d0bc215e455d4ae18cce1aba55dc1eb0c2203ec57086fb1576199c014820708ae0fc42cf4ae18e0e2b82562caab15922b12571c16d08a112be2188141097a2b442574ae18c220c9c4bc864115bf2b4426c4a57824e00f452b4add864e0c0a548c6070ad22a42563cac7114208141068ad90cb21ec456dcad70fd92b663e2884f15af16a43184acb95561a1433985c70cce1b84024891d08360eec1dc843301fa0dac1d08acb0bd52b1e075861115a62b1c0218a7d02460c9c07d864115a207f410589790cce2b5638384d8958f2b1c569c611159e1a2c0904ac78c222b24174831903fa082c10681c1157e2b1c49485c695a310c42538450959b2aec06c80e903fe199a553c4310972133c25741c18c222b240e0892902421a2c55f85c68d4f12b4566468b8c22064c55345c78d061a1436b86670866114422983ed06f907063088ac9159e07044f786a70d520ca4434863f0866171c2e2868b0bd52b3e0c381890c8127be4f781c0959b03244334acb8a3e1baa564c409080e18f2563caab0d0a199c2198ac588a212fc27c86eb0b7218f2561c61109aa2a9a560c2c71516165c2ce86ea9517178c2ee841915152afe3088329157b170431f4abb83fe083c33384330bd614dc22943bd877a150a474c8e90a8d2ace3cf8ab29573186c3184ab78b6a157a55ac599129d2ace0078019002e1c3a558c32106a92abe2ff8486955b16f431e4aab886212e42284aa98b7216542ee4aa7865619024efc38313bd2a9609d84cb096d2a8e049808905bd2a8630d85a10c61))) (q (q (ReplayFast.packedGroup 6 0x2e9c3ea8ba3046a1f1c3e68af5063a1ebc4ea875b01c606e40908a5d01f6040c10a8659040619bc43487dd013a216c59c894f0a361a1a59cc4bb099e1402343c94f0d0e18342f54a35843209224eaca3513aa1f4251acba30f8e0bcc08b8af5063a1ebc16a8ba70faa03c426088a512a20dbc1bc82030f96114403084330492086459849d595ea0c743d787db174e1f1c5ce8659146a275422e87cf0bee10f459c863093ab1f54246849913aa1f2c5d4c41b09fd28d63ed87c715ea2e7432c8ba3063a1ebc16a8ba70f9e05b451a86310b5a169452d843d08ba1f54246849913aa2d943e54a358f9e17dc30e861b0c56296c51a8290958b146c5624af58fb62e9c3ea8ba90982130c25d87c70f9a0ba406d80ed0426080c33788690f5e253c52e851b0cb21f742dc860d15e92ea65d48a650eb52ea65d187c705e61f6c5d387d50a620ba41098203042a036c3d7866705aa297432c87dd1752152c28c85bd0aa60864125824900c215c25d4c6df0fb22ea401d80610f96106c27f83b909a20e825d4c7cd0492094c10c856d05da1f2c18981bb0cd92e6e3018b9a974f2e9c3ed48bf85e60b5445f4ba78f8e19741098b42974b164c3194ba3841a1e520b7c16902de141a5d0c4bb099e13fa5cfc9ad0dae0dea5cec31d16852e6e2e783390c992e6610182150cce2e5e06d82e89647080c43446f581e20dbc44e46a183aa071404c41638a4a24445888a2a813b039410182151646058c4d6866f0cf21bd43508b9708a2115c21883750a7202740dc81b70362108c57e85da813b049c090804f01fe02740a38172972f03940b684bd024e297c0278b95814602942f1416381ca10cc07d8a6908a2058c0904b9383a227425c8c02306fd2e3e05280a10a092e36563846e9717022c0314b89837a0492334c21d0cd12e1e11c8122970b06a40884b8385e215545c0c0f70732120a5bfc12301b203a43334b7d9422158a5bdc6850cce2de606b82e896ef0da42304b758b8216e44474b73883623aa5b8c36b07692dbe2df85e096db0e6c1dc4b6b8b7a259a4b4c5bd12d12da61b4853a96cf18c42fa854296470dbc10189450bd210c45914b65883614125b1ca190bca15425b0c021024d2d663068b5896bf10bc2374ab58b2a2ad25aec43b08b52d6e2de8a190c86183453f4b598c1e223a5abc36d07692d5607b847e96a717a42a84b518c1e18f25a7c38908bd29be2108a6e969b038c4954b4b873211d25a4c39b0aa12d1e2cd85dc968b18743174b4394ba1eba5a0c5e716292cfe0ea8b3d85b60d7a59dc22114452ce62d685a514b52cde42e8980966b14942b14b3381ee132c51c4b3185e20bb433781910d2e042a597c42f08661554596c66716571b7c1ce4b25855e2c92594cb270e62282e1708a0a964f0b8c0a68310964b07cc1384b2394be14ea590c39d0dc2253a346c5530aa2087c346839c963f17fc22e4b1d81a20452070c03d01c2049a58dc0e312d92c6621a843710c121ae13781f88203040407e886a962f0dec36c867a962b134431e4b1388ae2aac1b5888e96230adc1184b0f8a7617a42274b0d8b0217aa448c5e30bba108420c889096170c9c54b4b01864e243a57bc325064619ca57ac63d0bd613443434af180f605fa577c80d074620e2575c43308a52b4e1ac835f05b2232a566c18503261402565c51b0a752b1e2f48554958b253c28e8868957b1bac1898abd111d2b061938a18957707f4333457f80860b2c2bf4a01864e0c1a2e2c5c50c7d27a60da80ff024914ce1618532939f16e431f495380920ee2472c0a90bc521c619382ec8f3b100c20485da8b7714942b48542838300043ca81c10f5616ec55f86110f3a18bc319861b0c3a164c55983e512a616b43c983270c8218fc26585b90a221e942678a7f15860b2458345bb83fe1e820e0c7a10eae1eac3cb86590cba1eb43d280eb0f5607042dd81bd0cbf011409345bb88362b0c55f85bb064e23c40818a95023a29241dc45bb957e1e7420d86110cda141425f8a7f0b72135e193863e83832aac5618abf0f3a1e6c0e08421037a141409381210996134405180f70f462c1c2f085930b7a18c43d485f70bda23920e0c79b15862afc308879d0d0a070419388f102062b1454a864101ee1e8c21687a9099612be30388e483832afc33986b1024e21cc001832705da2a5411440cb8b6e1542000c0cb000207043ed449f83f6081c43441ed85da293417741c18ee220d40f6861103820cac3458ac3159e190442381250996135c024850f107e123c40941c1957e184441280eb11ea2aec18c820b03fa083456581c083db1dc441a80eb0ee207b4107c0ff0242061c17741ed8fe207b415e8a0083db20d43b8885503da211c3f88771041e213442387f10ee2209441a865f0f8612bc492849e895f1d44413809b008627a4465812301320d6c08182ad107e138c328449f90e219cc34286830cee1b6c37a85bb139e27bc25786eb0b2e178c20984230a2214541d584e3093d273e4388929024e108c01e85e306fa165c22984310dd5197e3a88827104a197c04d82d906b60c844bc890f05de0bb441f8851043208745268911149200f401483b71025083e3a88827104a08243e1865f01360b641ad832105de0bb41078a4c8cbf27a44e741ed90aa1fc44128af1155629f410288f50f860c6410581fd041a) (ReplayFast.packedGroup 6 0x2c9452081d10f0622fc40e873f188e207c10c840d081e0bb417880f7189e30d423f88170926250440349bf87a22e9c3cf82f3081a0f6404b809508220c3418785fd05c20b8c119815b0aba07444df4c4f9032209c208840f185620ac196832f0f3e07dc20083db0e7e2c946238275148222fc40f81af03a220743c184d1167214142108a6f0d7a2aa20fac2190eca31343e781f5144620620fac79f081a103c20881f51896220c61c84870ada17ec5154c4d904e2eec1764c4b881a025420783d1174e0c442ff82e30222121a61cc827081a0f6404a840b081e220c23f8487088610ec0ad8c2f094507d610c840d012e0254207841104661cfc00a81f50222121c2fb8655061e30e44154c4981ae039c33a4c478f3e103420885250ad61572622c32110051e7e0fb879e98870e6c2374c3b80e605f25fbc3db07b20f4452d840f08222fdc19b8654931b1034207841113192eee207841106420c9c612882a83ef209c1ed83d907a207dc52d861f1776081456b87b69863265c2f14bbb841a207a44bc897102d2b8e42d8b9e9387102c20781df0a2107de3f2882707b20f6c205840f07a207dc41583270c2230ec61886410eca2064268881d0cba30bc4f3849714b224fc40b41f78fca209c11a86590c322eec4e141f3881a10440fb81f30acd05a60b48ae29883179c5564c3f8c3e18c261ec1f3046130ee6188979103130e643887ce986f11ac2aa4c35881a103c3038c33891a21e2618c40d081e104448782ed05de208c10c80f71319279e0ef89e6985b031417843418c6a0d02614c0fb05e12eee3018bba931b181c4c64af18bf6121a464c7e5104623245788c288baf17742eb85da91931f9413282d511920a2c2d4881e98531edc208840f185620ac2058c2f185a187c4cb8c28985f19740ec8510985b1edc109881e98570cdc612c6590ca1286e3f28c25103e2bc430f8a1b105618c431785930b5219743db8c29903a16f420082e10bba176c15e82c90582106420d8b5b100e0c842b7830f03e6092a578c61f001a306c1a48351141602341e88af0984f09f41744c259192084c3db4a1b8cb22eea464c5190fca100430f82e104ea099450582d511920c84145882b0b2616f4177885d0c8617742ed81931435308e41880eb0ed93086106884a90bf10bc42f4c1f8c4e18942e949b7936e1902156c2ad0ba526e606f866691bf219409742b591be004c13282b510de0a2246fcc1f0fe10ad6009800d11be01dc15a89b8936308b44d84c1b8c3e18ba3fdc5a318350ad61328013001a237c170807700de006445b88e30a5e1fec0d182b50681307e009800d11be187c3188c1d8b5a169400c4c1b8b5600624c7c047131d02c60bc817d016201ea60cc5a90c3a18c246fc1510c5228dc46f4c17957e2b0c58386bd037a028c09349d581d608544ea4c1581b229d2609c2cb058629fa2eac5d50b82141c27f81bd14fd304630784cf0c7a175427f48c9866e2322607c3330619303621784d108dd302e1c987f498130dbc52e4c078c820a9431e4c05866609b418747fb8c4e1fea601c261051128263148151062116362c68a0880d70754035817e9803082c0fe886893630b8429689b0956f086455b4bff82a228ea2a0c5fb0a812ff6179805b025d2fee0218b888b5f0e3c2d74bf9808a263a534c0d914d128c60088a3090d714bc4354bf78c4a18843118a5a96eb00dc01c856095f3103420885609003101c4004abd95922af250bc79d142d175e20185d695cb101c572489195f22242582c40716092cbe2f48b2e95fb102457e45af805e16ba546c40715192c862048b7494df100c5374a7f880e29fa51fc40716411e063c0888e800308d400049b985c228fa48ac9b912292dbe1618b6e82c715a40b1477d85c61df2518c62914612f2e2b78bca90d70b844354aa78c1e2a9a4efc52513bd1d1e044874694cf1edc5334a5b8f9e296a5d8c03717612e9e3138ba6875300e41d443a780720e9a5fac17f02f201cc0a687128bb320ac00785d897e710c4219867501971b9c379839d019517be2f78a4697e318542f54bef84d20c525f6c5a50c592fae08183fe97d3106c1da4abb85d203b455d45d99056006400b87128baf17642eb4be787e610a25dfc5a50c6528c60ab82e3002a002c1f08a31177e0c525f2c39b16a5177e05480a70bbd2d4e5a9847297c717bc2a14be18ade0e2c5e58bc50a912ede16d8bb697bf0dbc2294b2189a2133c59049b98ade26e259ac56b16692f762c985da90db145c2f4886d0a89275610189d4874b00e41d24bdb89a22d925ecc5ff08f9014e16d805304a52f5e296822d0abd2f5620e850497a710741dd4bd186da0dcc4304bcf91f6121a5e6c5b704b2161a0bbc06b02ed2b1e5638472979701641c583c297930c5c3e14bc7840221a25e2c3f508552f0e1d183c497830c9c54a4bbf856209c25dec3130d0a13543204bbb8822103c3254bb9968211c25dbc05f04a5175e53785d70b0d2ed624c84629767039c01f81269763156c1d34baf849602dc1274bad81e2038c3b34bab909e20544a0883694b31e0c52c468f83321a3a2b2c6070ada0e8c2b24ba78c3e18a43cc42b585620ad40fc4ba38b52239a376c3fd0dd92e7600c8017001e0f8c1728366970f03c44a84af5970e0bc252ec4530bd214ea4eac53914be10c422947cd8fb6)) (q (ReplayFast.packedGroup 6 0x30e62de8642985f02a44f84c2589a611d260ec39b0efd305e26888f897ef13045c34be18f9a1f5a5eac1bb17a92a1e3308c1a8dcb1b943594405880a2a1a03ac07502fd2f0e30f862c977710f45ff4bb98406199a5cec3b711ee012a49cc93904792bc6007801915e12e161c9845e928f251c1ca4b1d8726151a584c1db0392026257cc48d11b92bc600b872e95a704cc09c810f00b60262536c1cf013128f6007801700321c52510c3210b6a132c3284a1b8ad624524ffc4e70c9d279e2d682709387004400480130e5926763e383190ef5264607b8a6c931b038c08849758b42151a491c43b124525ce007801700321caa482c017001e006400d48e3802e006439248cd87260e341f188cb802e00641b048c9802e00640078724917f0e2423148b780321c12459c0350072120a454c81311521ed244bc4cb16c921be171801a90572e1423e48278a0e129c26d48239142290c41b43db88760f6a046c08d1165207e0468c1c8ff702343fd42b5811a0ad2347c08d0d1d20760468b9c8d4302343504819811a2b4a007c08d001d005e0468016902f023451e4807811a25d23fec08d10dd1f9604687fc8033023400c47cf811a238a3dbc08d11951e7e046899c833b02340ce4783811a23323b2c08d116d026604680988dab01641c28bc2882316942ec440f8b2a223a206c52515422a4a205c0b9017e0942200c2b30ba50f6e245885687b311045ff43d18cc218ca1dfc38708c5091e41d85a90f7507de28083e90a09023604687e483e70e6c5f4412b8b72161a067c0a50bc1032e3088302811b209c046882b013b186404bc6590c5d02562108b08811b027404b80950c6a0d0c04e80cb10320c841e88ba705de0bb407b8219131a208c2de8a19044e089432185e5095618340c980cf025603dc4c688230b7a103c206847f0f3e0f44124824b077e15c40468491091a015440e839514de23ac2c9854714422bc2046c80700761004046876500c603ec00e8b370cea107c37985db07de0eea095c8270692306a088c31d05d1033e41382bd069621f42ee40cb813a032c19080cf12f21d92067c8270cba270a065c09d0642209c3cf881d11aa1344482860b0bca179c306860f104611c408382ed04322be42b5856d103e201c4cb84010a76080c5e8409d904e1e7c08885f1025620ac067876503e6197404e88190c12040c178821915f215b45f0409d819e1d94088812b1056181c41185bd08ca209c0f9865d103a17b42f881f7080218c42c985dd11d6106420d88071322205c47a80eb155609f43db8c1715ae207c28c809d019607d6366831e83e717b43178826819f04ac067882a8257209c20784111849033e08888270f3e102c20780cf0f9e2eec626861111e22a5410c864101ee208c4c68af90ada20642b5880709a2207c40e8c2f0cba279c3c184970dea205a067c79f05e617b42f9882703ee0f6404b809507b60c3c18880cf164a09c400a815b03a223241aa8af90c0e091c08a812e819f1e7c179882707b2025452088bf035e074440e878302b6033c095881909a22d9428088070982018444b412b881a103c23f848d0926205c40384c10cd90446206809707b6103c1e8841103ea25cc3e78bf7174e20ac088812b03e60c4418685fd0bfe0b842b3848704e2208c58e881883e71e7c17983d1174e0f6404a81f3061e0b84171815b0daa07444ff41f3904e1e7c04b83db143620645dc8af90ada07cc4038271148222fc0d78bdb10392ee6413879f03ee0f6404b809507b6208c58e8271002a23240ad4b1d8b7a209c3cf8a41117e06bc0e8881d0f0624142688b1516720cbc19685050c1a29ba50dc8270f3e07dc20683d9012e02541ed840f090e2634221882302b6286c0e88a4104e104ae3cf82f3104e0f445d381f707b2025c04a83db0816103c0958a45019e056c61781d1103a29041aa82bd163a0c3c13881f311912c76206840f082217f42ff856708fa208c24985bd1342201a095c3d1174e1e7c2068097012a0f6c2078311061a17fc1708b1d08fa09c40958a40822325cc3e783d1174e02545dc8883022203441884bb992e62fdc41588270f9e0f445d381f50f3e10342088bb91046263457c85670ada17ec5f0865d0c5d2f8640c8765103a12842688a2908ba205a5dcc1f512e61f3c5fb882b188e1d942de82f1044e08945f0881917ca30e440e84d1177130e64b98bf71056209c0fb84010816103c617878305de038c197812302420284010887297c31d94413879f03ee10341ec8095011a103c2328c4b08fe121c09d8c39088610ec1d5848f02b6205c50d8a690daa00745f08675103e1b9c1ce8b6a988f1d94413879f03ee10341ec8095011a103c08180fb1032312c23f8487131a30e422188230756123c0ad85bd14361b5400e8be1103e2dac516839d044a26fe33a86e692e707d4413840d081e10445dd89730eca25e4177881901ee121c4c685f71046195454a882a92e7209c5dd81f505de03dc3cf82f3104e2eec2068411137e25cc1ac83550cb2091c4158561152a208a4b9c79f00c2201c01d80f7081a103c0d781df025a207423f841b16ca25cc40c4c3583a229024dfc79f05e6209c5dd840f082204bc09a81df03a220743c1831905d203c440b8249091a0d4c40c8651152e20aa0fac21903ea31343e741f583ea1e7c41383db137e) (ReplayFast.packedGroup 6 0x347613f85e0999716dc6654d1b84520bb268cc7650b19345e13487fd051934563508261181d344e137830e86530ca4180829f0c7d34462d585a3002d343e2c98c3e9a1b0f541f085b09a1710bc47c846f020e26fa684c47108de04242024d078b7a08846828c611322155a682c22105e1340e31e864305322d62680c61f0c3a057262ec03518b9234e01a803311a533fe1928cfd83260bba67dc3ed0a7533e6409890910a133de081883e9943168c650497b92f62d92591c215164533d6010804e99e703ac4ea8a5c99e31ef4677c213108533b625f8ca899ab11042738cd499d721f46044a158b6a2852674c2830bb9339e64f83668ba3163c15985d086cf0f8c1b34ce5886211421b3c01706cd0dde1bb85ea912b12c444a4ce38b1e2c921bbc1f105e103a6074837699c3028c4c5425784ae23ca572c5d715ca1902115c22b03f131360be817900ee01bc6264cdf8c7e19041518ae48fc70fec3f14005800a08a266ec36f19b70b9c52e4cd9802200243974cd785da0bbc113822513011c963e082b502e61c92647c0d701920482443cc8f110e0b8c1b14cd5890e334e44184b699a312944664ccf987a1182666c6291199332e28f85509667184459988f0999330f40bf4cc78ade22d2662c61f15ad330e100886098ff010463f481f903e18c21b3c00f00320d9a660c18505dd32ae3088cab10e10dde1bb84569917062c17748c58ad623125f9c42f17e526e607989b8979b165c5e649898ada2622411c6191045101e2038c8a8bab16e42ea4cbf865a29c25fac2b517e92f363098bcc988f002462349898926262250dc52514351b562b686d4969f12645a74c798c3e0c425fec1db17f930f61fd8c78855f0abc61e48c58a4a2312649cc9316261efa65ec78b15ae1dda65dc0df05d1108e2ee85e107d6108a2ebc60d0c1e179c2eb46ff8dfe08a265cc5a714cd22de00b800f116d32de30d861d14b1115629b845499570c04652c1ef045131d6024823c82e705cc31380169687016c09c43e987d2131a581c567073211ca55bc42f18852a1e4388ab70c7d284601484568fc700bc1ca46ff8dfe1aca2ebcb0313050f46317861f16850b7e16f87f085f32c842ed42df8fd6284404187e70eba03ac3f1866115560b7c54387c70c220ca419588f505f20c5c3d883d10fda080c10a8a5f14ba2c1c29b86bd18a218ec2eb4c558b5a29ca16fc7e70eba03ac10682050fda1ec42d48bc305be3152589c5a70c611bde33f86f685bf08d410682050fda1ec456b85a91542306430f8a730002256449382a701760b7a431c20310c528463f587e701061d7458984bf01d62aac330863319561e5c63a87c7152e1fa45088ca49957083410287ed0b521ec2589c0eb15561f8c2288951085a179c3f486410c7e286426584d50b8216e43f78a6f0a0e06f45898cab0fc2048c07b84ae994b184454a86410c7e32943f784f90b6a159409380450fc1329631f8ca50c8132d620c8afc99672e3c0924cb1843232be01d824c995b1694134828a99570084075845108ae179c218863f0b822c8464e836b10e532a61ba8456994f12fc20c8506994b13545904ca395562182650c5270a85327e2d68630993b0084075820d008601240fe85c69937199c33d804e9933183c26786408107020c3f94c7b8bee18a43138c7a98ff011c334438580c20e14018408381061faa5b1c5bd16c531ce116824c92eb149c4ba408381061fc2638c42d08b9020e04187e918fe2a5c638408395f2020a21cc67508712e665cc868481071fc404187e69877054461d4c2f8b86161a606c31d1261020e63f87e318e608d408b82ed05de020c2688bf7181a235408486430a9e18341518c2f151e1ad463bc1eb0451020e17782ed0fc6045c63b81eb193213040788a75114a00a40414c998f621f8c1e887ed042a020c06f843314ea2bac17485370bd61844306831f0d9a2a3a63bcc770fd12bae06f8aea810719d433786670d2e042c041807f159a2ef43068a8e880f10242038642992f084c3f64c7785de119408b8c9705d203cc06f82010cde1a5c0858ac318ed325e18b8c7098070b3c6014b8d87362e3264ac4d1175126de4db82ee96672ccc3204b55861e2d5418a4c9394ce2a843df4c9187f216c2647c52d05c2221a646c38b0a9131862de8c6099172c845ac863e9913190c320860f16412fbe2178433021529d606f8a7496ab068c0ad444585c611120b9c2e3029a2fbc00b41478442155c178839916a9027e26080f11906114434f8673086606ec0a38507013e05ca643c2211459321614b82ec809b2bfc0264bd98be62f62641c0f108a210cc6004c8185d2009c1bf4c7f864e31c263ecaa10bee187463dc8cd08c131e6017839698e731cc3cb4c7798ea1f1a617c501185e13fa63aca870fe131ce3f8820d0fda08143d883d18b520f42638ca870f8d26fe4df839e98df05440bc4c6d8b522f0a628c0a718a131ae54683b498d31ac41144c678f7e0dbc3da4c658bd618dc2a94c638a9e190a5e7c443179e0352630c5530bca2ab2620cc4108e1317e03083870ade0f1262ec0330269316e0c8847098b32e3c11e4c57972e300262ac99d05d1314e521863098a302ac2824c4f899e2bea626cba70339312e21b80c508e5311e02a8c47025e070c04c475f86ca1d7a623c05b039e04ba536c1c314d9)))) (q (q (ReplayFast.packedGroup 6 0x3f4051836912161fd423085f10bee352c67385a50c6103f6207878d005a212c27a85930b361f0461f863318a618c433085f90bee17b41f3861d08c201dc1c0817f02fa0e9c0e881c502ba247c5e784a0814720841068acb0a761ea41098215040617942f487c101fa106c1dd85e30bb6028c14d8a7f16ca2b3c35e40fd8c6a13d44088993107a134446a80fd06421dbc61a808285bf032c419802d081e1e3442588210e9e0f9420c85990bc6176c14d82df07da21441098c2107ce1f0431885a51192313445887d90fde02744298ac30d7a028c62883bb09a22044245883c85bf00b442585990832178c2ed829b0796032c419882109fe141c0c480a70cee1ca42e484d1107a292421d88dd08c2122c1b483b51021032e016884b019633b4016884b10a224ec0658203042a2aac41082df14ba2bac33542df881e1e34428844709ea18d416f802d1096084c3e08c210f520b544ab88210e9e0dbc29c8537102233842d288c9189a1f6420a8cc3085e1dbc392883c99c3103c3c6895707ce18c2661c611157e2b0c5128c95160e06f4670472583a20bcc03084930271032e0168851081e1e34223893b09ea18d416f80eb0ede07440bc817f0276212c173821318421f043d4807300ee30d4392832101961f6249dcd5f10a5103e016884b10a224ec41987ef081e214c32c8d51126132565918672881f03c426088a506f232a4555898314ea208464a81b30376330c59084fb0bc218fc2ed8299081d325641085070a02108426a8b21177218fa49dc02d10962144410893b0ede038c0dc81211636216c3ec861f0fde265c31786310426085432c87c110a616942d680fb167223245628b6996d2242a49dc85110422be441e893b063a0c646a887c10fb21fbc32c8c3f10a616942d68bd51192204424c88b092772be441e893b093235a44084bd588362e8464a84d1098614145ea81b31642340c2f04d698fde106c428809d10a63254268850502d705ac174493b805a212c4288a431162084c3e086310b4a16b4464402d90a21fbc49d883312d62b5c3e0802d0f1a02744298aa1132e2c4c6a488c90162242c09d8151070e1f6440883170c22106c18282770bc5317e24c8c5e805b24ec419896b15ae1f0418e8aa10c62169c464890b070e20440168a650edd25ae2fb896b07cd35966a48d6182a202c24b2caa118322b5c466896492771fbc6b287a91ac21e3410287c110a22a842d48c190c6624ec4644d6590a235a43ec8d650ede1fbc0758821198a187c3188c1b0f82164c32c80f910a535a66b0878d1ad21fbc18b87c110a20b5455085a91832249c4644d699aca23d43b74d659aca1fba6b3c0f305d135966b0878d0e9e07441798d65025e03dc177832102f20d540d0808c9acb35843c681d10076018402a805b1022106c1dd836902fe21446b283e715ae01ea6b2c5a711d135866b08c0d0f813586078896d1ac21f626b1c06105e6094a6b0ccc510a1357e45080970fdd357609389d50bc6176c0518b209ab7028c35e4bb997720c4a6accb230d8d330e590863d1a06260c27e85e0976b13045da40f9955603e466185c1160e09f447a4cc3984e17723b1cb211a06177207ccaab036a13543b18ca7024e03e4320860d0042330a6abcb651aab061c6604d5386be0d6416c87649aa318bc60d863307ce1f642d683170f81331e24c8cc698f31d9404c814918f1353e1798d4292e30154129492d8d42345413081750519240e06289029127184444941b181fe06c409046f1908a197449685c58c5e0f9e30e861b11910df626080e5024e04844528aab130614044b883b3014a03fc01183e706fa1b5c37886830cca136c19685c49a9b18143264bb5836614024b8c4c112e11c960a88724937f34540bd48e3870e2ed2016c8e31a92212c1d5800f121618744588c3d005a18c424b85b1108a15c420d89bf057a0a2410687a90e7e09326a4caa10726242c00748e39a9a2a84471861d11622b5c24b87c1108a106c4df87ef058e1ea41798d489a9b0eac3a7884b072e242c23085f7087e0d9440f8d4b84261f026a4caa111c6242c30e88b106d218c424b853f108a106c4df82bd04a600ec1dd49bf8c3a30c23fdc7fb13ed03f6238846f01fa26fa510c39b14412e361c08bb4808308841cd8b8d12ee26bc2ab84d30a42147c17682f1054a041c0204d478af617aa6a2c0610ada093a651c0eb042a080c679837514ea328a4a4c525129132362b78c8c92b712c44ad44158c2217aa086c443021a120a020c98f111e1a1420a866700820ee26a1c35f06ae076c3b24c4d82a205f46268073146d350632c8c1a9a7b0bc4176819102150ca619480251a7934fe1948025064e34f6478887111e618fc06281eb14d534ee2ff836691970e241c088ca98ab31543d84d3987c60064007801706c20d9422d4d378be20d9a69ac5f70c3a186c230895d001e0e5a699c23918ed34c635982289a5f16fc10f85569a5b011c695c2cb04792cce1938b3289af184426b4d29840a1ec223bc47707492e260228b889a4f038c5f54c558b4a315223cc47907492dfe081842f08e628a417889790436088410e8195080a0e7c0218b7f0dbd34960d283109a4702844f74a21820625e45a98a2108e933363138ccc9a430b2c161888e9a3f189418785d10c990cae2688474831f0cac181818f0c81) (q (ReplayFast.packedGroup 6 0x3e4246874909321d0400980090022006c01b80330e8600d45cb808f0e72081410982010e6e1d3433a82f3025e093c0d7856b10b200b442d839b19961bca047c0130012004404787c916160274389408f80121e341ea890b198a0e5a043c7511386020c07c848d0e9212643a080130012004400d8091011e021c0f3871b06321cec3f7841b02dd079e048808f010e002400881d1013a05fc3a981791616340439d863118de20f207cc1e70e92004c66c80830012004400d80f90de21cd425183ab01d623d44c5812101f60084410884509ee132c3a180350a0e2784052842d0bd212bc0168cd70c760bac2a944f7875623d44c580eb024203ec422802101fe2aac39e803700661d0c0098009002212fc26084f70e9e1c344198a831aba1cdc453874c8e9f18d404887430506080443085770ba61d3a422c0210a02224c5c784c110661ce41028201193520ce3a8808f010e024439d861f04ea2b5c18f8d590e99208639e87510026002400887131142025a3a7c03709ee176c2f188eb0b72304c3a785650e6d1bc60f387490106122c3a0843b01f2004c004801100361d4437881e70e92020c24587410876004c0048011003600e401a8b65099618c42f684868de3164c01c803516ca132c24386070c0a00b45b987528b1b181466a40f980263364428811d02320024008801b0e7a06d40de81af03ce1d24041803700661d0c174858d0e6a128c37882ed108a1cdc410824f049a0d1416a88330e721d4c14180f890431d0c2b6856f005a1d3410a8cd68de3004c66c80fb05d60c8417481e70e9200dc3a1889510661d4c410832d0e9e19cc48886f0912b1cdc17a8938906718d40098009002220cc1ad889505aa22843128bc90f9122561ad8d4d057a0b542da8ce90e7120861d587430ea60cb433b86730dce3004591839d0e6e1d342aa856f10d916360098cd910a204740048011003606e438d81e70e92020c048808f010e00e401a843b09161d0441084870c0e18140168753112a0c84193858d0e7522560de874305da335c01483bb076e13ec6314821802633640048011003606e438d81af1041218e14185e290a700a44be48458e86082c526482190422112428c0090022004c00d8cd903721c6c0d781e70e92020c048808f010e00e401a82ef05e20c8442884a3087620843a988f10e76163442284868b1b17cc2f6858d0ea1214600980090022006c66c81bd036a0a840f3874901060eac24587350e861a0c33c86890d52269c0918c9d19e91b961cf86e50451079e0098cd90106119425080130012004400d81e700260024008884b8e262086410873c865706f465941e78756040c2688979065611c4196832f0bce0bc458a854f0b6a1d3c2028b7517f615b439b40a396161f22041c0a30026020c66c80090022006c01c803503ce1d2423f84cb0a0206bc0dc871b10961814422484b8072004c0048035002222242418735085a2782422c8fb02f1079e009808319b2028c004801100361cf40f38713104302743a844f994de06f428341e792f2040c17882a109a20cbc27f84710bce10d458a85b914dd028e009808319b20024008801b01461d24410884503ce17c422e84f8908b25e43a44821802600240088a430e6a28a43a884d11141079e00980090022006c0418cd901461d240f388b109f31cd4514873d0ea2134431786590e25079e00980090022006c0418cd901461d2427c808703ce1d44410817f0c6220f61fe83e30b4a01ea410c01300120044071871a83cf004c0418cd90146023c2778321001200443a48103010e06bc0f3812510421f2447887130c9e20ce32c875090431d2400980090022006c3a88d410ea61344195832f065a2e3c6208b650809028e01c803508fe132c048808f010e1cf43a88821116618143a988fb11261cec62280a289f30244047808702062044090889f09f231c42384821811e00e401a85f10bee025c3cf48119452040c4a147d981fe2a7a0f2c369072e14ec2b685190059020e01980350262004c008800901061cd400d81af1022079407887d89023004c008800901061cd400d84c10fb1079601c803512a227d4280408395f21d2400980090022006c0f287530106134404780870122224c39d8033006a1d4462e813106a2306a3f7c0370066004c004801105d20c743868cc50e9a083445187368f1b30fc2d2878c8fb31fbc38d41e5806600d40988c5d00260024008808f010e1f640f282f30e6e0834102874d0e1a2e8c3a847d9806600d43ec47ef83a21cb23ecc13103a21cf23c6c5ad07c51bc6591874c8b8b197460d458d8122004c318830f141216344f383e28147181c302802d18721d4a016c02d108a1fbc428865d0de21714419878d0145171601688450fde171442847c1948618ba3c6c851005a21143f7865d1aa1028e17480f101461e323d4c2f31a860d6416d87648edf1894326864f0ede26d4187830d05c622523b7c01505c2225418846f18fde21443788833005a21142e2c65d0b8a1f04109884b12d618ba378c851005a21143b787ef0cba354447a466b88ae339453a821510c5171601686f0881f14dc22485ea87cf184469f43298c220ca216fc0a1077103f621082cb0bc5032e5458a7d124a292452a40a3926a1712016c851005a214c04e87ee805b032c41982df005a103c3c6884b0c6a) (ReplayFast.packedGroup 6 0x20bc3b588f5103616f45e087d50e7e1ef443789d5198a210a437c7bd0b7a206c2ee85db015633144218519042a21743d4ccd7065e1af239fc28304fa1772096c2bd05aa0d3c3de824f04260a0c42185dd0b7a14aa00dc8470fd6196444d882f025216f426b87d50c3e006c3d487eb05e604b402d80550eca1cfc1aa830f03a222843c4826112620c743de401b8b7a135c3ea8219085228bc17688430642006c18747a98b7a135c3ea882f05aa0b6c16987bd0426210c00d8911181a1e22096c12d0fd509464e5812e803717fc2f985bd09ae1f5417082e30036094410c8c6105e2155c265846d01ee0e64243883884a301542fe82f3122a09242b78353011a04bc09c810f093904a63f582f3105e04a42fe85f304a214ac43789150e9216d426b87a890df14ac2fe82f3043208bc45086f500c2015452346f5938a0bc2128c7eb05e6094410c822f05da0bc4450832101ee08fc1aa4251908617cc2fe87eb05e621bc03085250dea09441d487bd057a16d45a3486f90861fac179880d19e20dbc37a8055128e1ea63ea873f85c221ba37ac8a30fd504b6179824882531fac39f88430252086411788a105da0c8452082130f7904a639f88430fd60bcc4178833101a0dbc4a387d50c3e33c416a8249025a016c09487a8825b0dbc17982490076016c1db876507320d5418881d1025a23ec3c4847f0dea20e24a3cabf0426224c47887bd19fe0b54124803b076e0eec236841f14911cfe3f582f3105e0244295894712921cfc52349498e9e086443882ed0faa0c8430f830f164a168401649478e9e1ef429587eb05e601844a38317063a1f543c488d111de244416d8355135609424a3c7eb00c20bcc498878911a21c940978a4502f124ee2d486329273040c478426b9232229c0e4880684570b84135822a8ca70b6c3294935802a099415a8b54919310ec2ac860080d71fd403588c8925b228432987a98eca29023a3c76501321d1c1aa400980121ea248cc0091aa524460048c78921b00246a74909801224b2469c009137d232e0048d169193002468c48c780123132462c0091a29230e00488ca9177002453648b380122cca453c0091a851d7e004875e91430024584489f80122b4a046c00901191a3e004868e8d4300243504819801220623d9c0090f6522560048a36900f0024403477d80121df21b0c00906c10f7600483dc910f002445d43df80120f7a1b2c00906c91ff600487fc87a700241e947e580121f92442c00914711f3e00487ce8f6f00243db419d801206723c1c0090f051d9600487648133002404c4851845a0ef2425c4d5159e1402422c48b08f90ffe07183fe90570b1c2ee45d19056120a2a5c54b0ba100b64a4802c907b152c68f48339a8a00b2410c54b15311fbe443802c8f9327b4016478d950e00b23a9cbd700591d46581802c8e9f2314016474d98e600b23a4c88500591d0e4e3802c8e832624016473f943600b236ac6d500591cf64f2802c881b103401644af895e00b239dc9b1005915962b2802c8e732cd40164737973600b2399cb7d00591bc6515802c8c132a4c0164607918e00b20b1c1630059180e577802c8b9f277c01645bb8b7600b22e5ca910059171650f802c8ae727cc0164571946600b22b6c909005915ae486802c8ad324640164567922200b22b1c8c3005908be117802c8ab7156c016422d845a00b21d1c3a3005915862e7802c8abf172c016452d8a5a00b22aec60300591566303802c8a5715ac01645258ada00b227bc569005910a62a5873e8467152c11943e38ace00b21dec56100590ea62af802c874f158c01641d38aba00b207cc5590059028e295802c81231494016408f8a960ea2043c54b0ae1020e2a583a6806f152c2b940358a961822019c3370c4a3532009c6190c5d002601b80090e7a17143a8401186b60d6416a82f48013004c00480110f92020c39a873d006624fc38d4033806e076401980870cba1d42019c0130022002404187350f9200cc01a88f505d21ccc09782f30e6e0834102874d0e1a0f9c3a88ba30e25021e0ec8013001200443e4831702fe1d443868077177e2d141f140838026002400887c9010600240088013006e125c2448cd90e92040c478884a810700dc004801100261f24041871b11ba1d240438cd9020623c439e871303b2196c287895b02f1021e019803503a5020e01b80330026002401a801116361ccc24b813103be1cb201cc3f7085100de4e183bd06d2004c0088009010e1cd400d808f098203e408b8083012200e401b80f117ee24c453a8aab0e920c743a8802909261c3405187410e6e25041b584f70e9a15dc5d185a90ba627e227bc7430ce2218434b821b1a790ef600980110012021c39a801b011e05be07888a4811f1d44004801100261cb4004801100261c6c047816f0e91079e1a4830e82df03e404184930012021c0b782f30e6e08343a681d103ce081439c41e7928e16a42a485470a4a15ca0b7c8d301f1023e0b780870106119424e80090022004c07c801b011e1d34051820d0e6d028e01b80331145023e0098009002230645d1808f0ea6187c051416f8e72002400880130e3603e40e88033006a04bc17982050e6d023e58983e312ea149c2d083bc810f03e404180130012004400d848d0e92270c3a8808703ce1c6a043c08705d200943a889c30106))) (q (q (ReplayFast.packedGroup 6 0xa441478aa3054e09cc00a80ba896b233c30e861b0c3e182c53985a7096920be5e087d0896b1f1c560802c896712cc25a8600905313a425b48258b7e0b042f0481b89b620360b687090e0e1b84375839d19951ff60ef81328fd713dc04888ec8fcb0e8c422479d8cc218ba3b1c79d0ec50df60dc837c830f061c4f8418f8c22063a2a0c9650a811f561ea8d608d1f1264347476b85e61daa086c4930219194e0ed86528cc3125452144f5893222fa24ec4f50939128e27a84a283c713d40f144a189ea1282289c4f50cc110ae27a842a884f13d421344f189ea13c2277c4f509dd006e289801a8a1b143400d45118a22006a287c50f0035145628a801a83bb077400d41e183c2006a0e3c1c70035072e0e5801a839b073400d44dd89ba006a0efc1df00351226244801a8a17142c00d44918922006a247c48f0035126e24d801a884b109400d44e589ca006a270c4e10035137e26f801a89c7138c00d41d783ae006a284c5090035125e24b801a8caf195c00d465b8cb6006a0ecc1d90035197632e801a892b125400d47bd812602243f247a98b4223b22e7c5a70b9d100e2ac83a3074d05b6201879d0b262094564860b0c6105ae0b6816a881310ec23044039052102420185db0b262094576888a882318c464f84108f1b0c9c3c640bb9a02026405d817a85af0e1c24c88ae859f0b5c16780988f4b0bb4180821904aa0aea24fc49f047a010c339479f8b6a0f8a3c4c56f12351dae0ed8b428dff09ec182426f84de0f7a347c38718be2d74047455b85e6268a22cc387116a1164230428581221802122c7fd100e0a140a488d2825b26d41f1410d87460432018c48b0ac5006e423801b025a00c430e86310f7a0f841ea85b1048a0c7418b87890faa15061ea8d64848b1fac2a083e10f4a1ef41ea85b1048a156c40684a51036084410082e912162be41b4853d0a7e20e41d2868f0736332c1da8c4b082e2182347c3e10fd61a3c04e88488d1f0bcc31a86090be6252412582ad0779156e1ea87bd07c216c42c9876b042208041748b7901c6199c48587890d5e0e4c04e8d6110921f543358327178232aa2a0c2050f7909161c3890a806304b43de801b108e00c42ad8245120a084c421838d0b4e11844cc856f0a8100c609687bd108e006c018855b840a1e92018c7bd0062156c4668cee848b186c122455b8c361ef4122c6310b4233ba0f2c05b026d00c63de8031120a084c4ba884280631ef423085fb087e07941e98055042600c4376884283cb33bc2d389f6825b1fac423801b048a1e942ad812d03ca17dc30e89050b5a118416a83fb052107963f5855b0c5e18c456b889b0b5a241421e890b03ca1e2422e88d1093233220f2c43d15ae210c31885ad0b2609143d282d504ea0fdc3ea890b03ca2d3c0178427180624b20f2c1e51ac60e5a096c01b108e09143b586ff0c5e226c096868f0f111bfe42386190c3e21243ea812d16361e22347c76b04ea206c34785bd17821f546628c3f1086164c10a866b0bba176c05587a88d1f1dac07187a510361d3c42182e9042a080c18c87d5187e164c335860303622e544c0867318d20bc2335c32d0b8226a41764603824e048c0db8980825b211c00d87eb0ab609143d282d512ae241430e8c190c62210c2c98b69108e006c2ad87eb048a1e9416a8957120a30644218203042a146409687d5157e177e43888f1045203ec570455b8b4a2ae21fbc31907d30f9c1744245848a2ae4318861d041a210c46688e8848b16a41068842825b211c30f8631193e1694463890480371fac00d812d0f4904a63b28310803708d4094801b105e211c00980eb10920ba41f4862f0c16187c3ea8a8b064e09121f4c81b0206254410789790242048c196816d1a450906153868e8253006c423876b025a1e94120808d039200243ea82db05e61e0c094424185e620bc5c98789048224c2094c849178204a2120c319114e1f52096c01b105e211c106820510861ef45d18c6d109209043ea401b905e211c44d801b025a090610287bd157e1844423881b160221c426b83271126086c2dc8cff033e0ba410682390632210c04885a90a8e16ec1b4880d0776107c572419f81e603c406f86bb149e0c1a096c84700361f541068205108633143de401b8f4a006c3b5882f01d6211c44d88f5025a00ec091898b01fe040c07d819f048a0c9c196886f01d623d40cf881b048218f456f870b0d12177c0db828307d1090607588f5108e206c2da85b904821ef41f4874f02da19ac42142419072156447a82130506210c120852b0122180c0e943e9908e1ef418f874f0d8e2c8c4214245943218fc32082ed0b822b7c0f586fe833f206c2f381690bad04b63d2801b0ed6211c44d812d04320bb41788871064203dc08187d51072187c0cf85bd085231842ab830f09960e642f98aae833f006c3b5882f04320bc4081883901f603dc176832111ea211c3f586591136206c0cf82450482275414188430e9e1ef2122c8390ab2196440d880d0c061034421821519e6084c5dc83690f7a026c1e18bc508560fdc497424181d623d4423881b19ba210c3a787430f7a0da418e827d0e7e251422b85e30b7210c41f4419f8ab2091412085250ab60d54251847f033e1e7a096c82f0ed603ac47a87a50fd6226c40d812d049a21bc2958525108620344ea8c0890df) (ReplayFast.packedGroup 6 0x164c3bc8c350f5e166c45e87d6937f08b41ee49a7934e14024d5c21905d62d2c1de49898122150a380c99d11aa000c196832f09a226644c482cb08420bac2f084ff0bc623e4238857907e210d43388701135526662688999080a34244d78b41136316e45908a6f03ee13fc2618848933313444698998935713fc28281bb0991267646a8003065a0cbc268810308e211d419585e7086a101458a89ab009226724d5c4d10206000c17888d5065a0cbc19580850d6631da4d4c9a905e111be26885e9134611ba4d4cc3718c9268e2f2854d1629235600184d118820bac630488f80c2126409c43fb887e002c0e8845d127a11840bc849907f6053c482839686e3311c1b0400392f2134417788d50c86042408385e70c1e1834176846f0546153c53784ff06e20d3c0428d0910e619e435983ed0776223c025800304510dc626888d50c1e190c30682ef02120bb415185e708de153c53784ff0a0a041c4d18b8f03760eec1f6867105ba1c04264837103d621a24d3c0a909fd268e03f84d111aa261c2f3860f0c1a11bc537839f09fe1b7c25a83f10bc5267620d8ba916420fb41dd499990922d924c4c4d118b2261e2688c50893f048424f812292130cb431f4903946a0bc2465c2e30252054c04c48c586ea21823a3c8a102711c4e16c806d052109162a3802d0bfa10a4481874682e70ad412283d707c205cc38980731196169442a4245848a2fd4462890902a217642d68854930b1a242f18cb50bb9010e0218d2a8767215458d87dd11b618c407181b9130a213c42a812110b6049c2c98b95042a080c10987c50b4a16b42ec84a51a4e06c407d884110c22bf42458acb0bb60ecc40a498590aa038c4c285a902221f124c2c855117b0054318451d8ade22f21f9c36f0a76302456585e90a3a009406e844f0cea12f4262847e878b0f1c1f983c491e70c9c30886bb10d22804479869f095a0c640a141d783ae02624c0c0150c5d25ae3b2830e92cb026c451414184320e641f1413f827e05044304959874a074a4a7c5bd028d25260e681e101311bf626486650df90afe1108c7503f6081c15f82c5048109be19083270fa22824593830f04de03ba4a3c1d906b524be30284e30c9d24b602f824c923724641ab81e10ec9245625884f0922310f442b46e38dc61c2a482c01515422c4c00b47a9870e1ea44858016920702bc12447e58ab210ec3f246db8db60b7247dcb17009d23b636c837a886f0e6c20d8b6d08e611d401f843709a621a415648e98b6a074a24fc0a10ced05b60b6849e8c0705b430148d382da2f521bec16d06f9233e0b68c94808305b402048b582da2ad2457c16d1a41229e0b68ca2830f05b40c344c782da131a430c16d10c1228e0b68cd6911f05b463f45d782da175a445c16d173121ce0b68b5890df05b4562484982da27c204fc16d013d211e0b68bf2908b05b44ea46bd82da1af2343c16d0d0d210e0b68bd0907305b454747a582da2d6a334c16d0cd11bce0b68b7a8ddb05b458c46d182da1b42080c16d02011bae0b68b368d1b05b4346468982da297a342c16d160d1a0e0b68af68cef05b44f741ed82da07b22e3c16d0b8d0c4e0b683128ce705b444743cf82da0f3a332c16d0cc919c60b68670896b05b4375447f82da1bca23dc16d0ced11e60b68688872305b4342408582da02121a7c16d0d050b760b6894e855b05b433942a982da29ea153c16d13b50a060b6898484ab05b44c3424182da26020fcc16d10e50706295878c81ab2afc56180bb88360ed41dd80471491019632e8632802b05b400a8c7d119e186430d861f0bea019405d85a70dda151c2a18369070618cc32e80d503820c6418b87b508362b0c55f83b5077607e401b85bd046a356c2f041f982da14ac3c98049008e29244f88bda83831f2c3d781c1083616f45b982810bc1070629582050f29035630585ed0bea0a4414782bd05aa201c1a9834f06960ab412a8921006e07041f183a5021e04cc23c81ad027628043e5841b0ad102ee30e861b0c3e17d400b8019001e296c1b083170a8e16a45334065919e187430d861f0bea019400b8019001e296c1b085450a8e16a45338bc10a560814559406585d217d42d3854707220e0c376801518fa233c30c861d0c3e01940168083017618cc0be817f038a197448f835103aa0d4c0e884f1094611fc03182490432090205dc60b0bee17e42fa82a911e20c9c43880f706060c0410c813b04aa07e406a83d280cb02ec2fa85a70a86151c1c8838306d21bb400a8c7d119e186430e861b0c3e182c2f685f70c66197401b802500ca0a9c0e0817f022e0aa40c783e711e20c9c12b8a9712050a9e1a682a711420744154832709ae16d43d242a98fa203c43bc42a782da00942518bad016e05f435081c502ba247c14984f1018612041d28241043207ac1f186670b6a1b7c5de84d7162a0e8447b87ca848321c41788a1d0eb502de3c288f50ea901961a9834f055a070403280b7027204bc24e80f708f628342b9406580ca0b7409c812f0552127423d83e2817717d42d385430a8e0e441c186ed002a31f430c861b0c3e17b43198291051e0b5440382d906a60d3c1568921006e01940e083e3074a043c097401598fa187430d85f5096a29cc3cb87e70b4e1bb410287b1002a0ba4078877b124e25640be824102fd005630d861f133a)) (q (ReplayFast.packedGroup 6 0xaa647f87590cb21f1465f89d71542005423986310f72164c07582a891ff074453687b90f86197432c820d0f8a1efc20d83ad002a324c31884a50b262dcc2f185db059616e463787af11e20354308868b06d62af202ec05d14da1ee202ec32103a21f0c47f865d0cb20d2417780f700ba04bc3da803b08360eec1b48c6712ea00545898a6718de05fc4f5802b00f523fe4c08b930f071efc10687928267069448a405d81ee074402e87c500061eec249813280bb03dc0e8878300ba04ba47ecb3f0f0523ce2ed829b0d7921be43786868caf0114120445b9a661ac4156411594da11cc47987af0c3e0f4431885b107f2045432b89ef0f8a23f43dd411587f229b42c983ab0836176c2da81150876257208ac7590f7612841958979132a116c3e283210bf617fc08a8d250ca923f61958a2a91e729b43ac84730f7e111c1d58a8b11e61eec21d8a4f0f8a184443888f109ae224c45980fb091223dc1b9836d0b72200247bc2a311fa2a341dd83b5008a153c52448f3820623c452d45c390e20a8c47880fb042a2a2c10681eb11e6170c2ef447394da1d6401a84730f5e23fc3e2832712f223da47fca4f0f8511ce01a840908e51d4629482e10c0111ce47f803514da1d6423085fb085a17c43e2862505ee1eec08183ab074a1f144bc82f108e611c410c839b099606543a8873914f616d43c982a7134123fe01a8a6d0eb223fc4f787bb020631ec3fa8461085a11cc1cd85f1085a17ec3dd81030c6a25e4178832104320c3c200875091ff00d400188f788121eea01ac8cd0f8623dc2f685f3143e1f145368759075628043d786310b2614fc47f8a0d087a0eac01a8b73091213743a28883110928362ac87bb074a040c50683bc940329b43ac83270c2225e43dd8a190ab123de50f87c5087a0e4c1b48a6d0eb223dc3e180150c0214f431848f78bf222543d7832712f21eec30882ef10e218fc32080f70546132c25b848702760e6450088f7076e07bc01f8240943f22c45198a830aba288450f4a8394da1d6445884890f76188c26f8a7b92f20c843d8865b0c9d28ce311836914da0eac250860514663352536ca370f85293620d85db05360ee45ca823b009619e41a78109184928de51b87bf15f21eec4c08a2b000629343e248e98b2614fc29e88e90bb5297e2ae81d2946f28dc52dc7c5149f18643178a4d8cb21ec251cc53b159614642e44a378a622be43dd87011456125c31786330bee186c648845a946b132c6214a3387322fa2515c65d0f61288632d87b0943f122424b87bb14421d6250ec2a10451112e22585ea93e717744f985da881f103c52e4a0f941e093a154c20b03fa2bd4154824111cb029c4724a1b8d260b2c11b83911a7a0424178420f841e127a0f6c31303d9285631e863f065e1362502c483088213c24fcc015050927d61f783eb077527ce05586bc93e3197431749ef89122d72469c45d11a6118a4f6c52508e91476294851c93cf29d42bb80eb1556115c1b489750f7e33b459182dc93cb035c33449df835213c24edc5a11971275620d89a1142a13fa2aacac7135e155408382808ffb125c3fe49cb98a21af24e1c57710c106860d084b691bb122446e49b181461642259c4b3096d077632b862e826f016c0ee81369353077c24b813893470dac339499d80c2126c09b494580b628d208ac6010caa10f427740b988c62f9c04480b9026221dc57c811488b315bc22c41cb83ba072c04c48d5887e0d92469c43f07120d9223ac52d045a100a0fbc0f705e107d60fa847e83e307dc00181f10eaa040c17782f1065e0cb41d7849f01ce07ac06b86670d5e08a43c2877b08ea307424a863688eb11d431d8b52875f040c217894501d626f4091812100522bd41d780a103f11f0624b88768df3126c50241f18f1e07dc3ba800303e21e1424b877b03be197428780090996224c3bc41f183ee1dd4001842f0ef6077c32e80090ef22f0444988f109ae21c420a8abf020e16e40f88b05045203cc57041f7846a07dc3ef46378f1e19743e041f783ee1e3a280c155061907de00a8ad7040a1dda001c6370e02000c3f8832b022e0cb419784d1035e074428081f70a0a1e3c25d84d1084226c44398b148c6f1c0400187f1075a0cac190863511aa18dc3c786ad06b20bcc3d5820d109a234c67c4637875a0cac2688003022e057c0bf83270e021f6c3f88447064218dc04d8b8f0df2204c20e899d05d611c42168b770775267631a899c8df312645c684f514862ca403d463789a20cbc196846f0626212437c81f7099210d45b28d0888df269c4248500875b0cac3808003065a0cbc26887f1106a2fdc47c878f05d6074446a83ad085e18dc2688b5f064218d425f84b908de19cc4cecd2d0d5a1eac17983588c6f18345868b1488df11bc1cf8b150dbe183425a446f8c6e11ba195c701000613442328771020628a42388835085a179c58a832b07561606250845c88df17ac4d18581073e101637082dc86571344081832b08ea0cb4197840508de153c4d4499985a622824c3c0910a56241c42883dc875b269c217844f075a3422380c99d11aa000c196832f064e0c8426886351332261c21085050bc606ec2c989c50e02270c61f875a8e03000c193832f065a23544ce89990842261c2f185930e0230fc3ca49c78bd6041c43749c58a2618ca4e1c593187e) (ReplayFast.packedGroup 6 0x145432c87c500a61ed453687b90cba106c2f085b90bc6093c3df8c67042a166457582e704062aac430405d806a1ec406587590a2a0d2c02e451580a61f0c53687b9049e26043df8c67174a336a065c3210196014c3da87c3149e1efc3d8865d0c66164c4bc87bb03ce23743dc41e781d63022065c0530f6a045c19087c3006a1ec427987b90946079c3df89810cb20d241a587c500061eec20080eb05da0f6406582190ad61e4a0f3c0530f6a13cc3dc87c3006a057c12787b101d6079c60487c50b26239a279c7c300a61ed43d8809d022a1f1430d8aa1000618c43dd841b0b2616242c581970bb6178c5b982ed0546156410c83a907c615d41cc8235075f2fe435e4295887612820ffc62705c2344a01ac0530f6a00d43dc87c30eee093c3d8831901e21ebc0ff8759052a13041d786590f8a106c33688a5036606ec555898306d62c8431f85e1065a027c35e43af80a600d43dc87c30eee03c412783190f5e07fc3ac829514b62a1a14ac7c30f62197452781df00121e0a0ffc0530f6a1f0c12783190f5e187c07881ff098228aa0ffc0530f6a1f0c3d8865d149e33ac3df40358eee00d45368758806b014c3da87b1049e1f0c18c87af0c3e27c40dc8a2b006a0ffc42d8bb309761efc07d81150406270a0d5c7090372216c5158b65097621bc26d403580a600d43da40538f86014c3dd82950f7207fc0018a4f0f62197431a86330b26343433581ab0eb225e419783ae8357126c0ef850f0a2a13cc20981ab0d3a178a0ffc7b10f8a196414a81ff0f7111d62668d0a852b014c3dd87b1141a000c04e87c480a7014c24587b90f86124c3ac848f08ca093c3d882950eee0c643d782fd0f8a181432c83370edd0bf60dc84c101d60df40cb821504062aac60a85070d1221a4210866b05590a56029848b0f721f0c2498759091e093c3d8815f052a19643e282fd0f7e0f641938bc10ab20e8c04884f70e650f663e1824f02be0bf43df8015162603ac55587af063e1b3423a847f10722ba44f384cb07b2299a23ac5770c1a16e4533863d09960f6217ec0eb1556065c10681e70b0e2114676832d063e27cc36485b90ce10a560af805309161ee43e184930eb2123c4c087bf052a03ac3e1824f0f6208541018aab05fa30544c18b230d8e0c7c54588670b0e1f14302896308e9161e19381e688eb193c19087b705da0bbc183809b053a090217ec0eb0f8618cc2c98a5d0a6e161a0c1c86108fe29a435182fd191e060c0a2429581d61f0c4c087bf099611d41f286330b261f6452e8537052a161e22485eb0c1618ba14ac0eb14ba14dc5558203042a229c60a8983134e2bf44c288cf052a161a23ac7c313021efc0af87c30c662d142c980eb049e299c2bb88a7097e12e441c821504061b3452e8861063e14dc53482fd1449014e02987c2878b17d4317412d921a2664004405380a604b431741e781d60bbc10a8ced155603ec1018b2310c21b1c306831f0c82170c31f412d8bee17b4305861f12c61ebc19389b680a71ec402987c50cb21f0a029c12d00a61ebc5e080530f5e18442c785590f1a23c42fd8a7680a7163c31a8a830d5a187c4a78053074615642218a310ac6277c23e40539506014c23a83a30ab21ec438685d10daa01642fd85ff078e100c378842b19c6079c5db405388ea0e8c2ac87b1021a0184179870d078a0f1c029842a929f10042de863515061ab430f8235065e0cb439ec99713e5163e5418465075604b411a856f0a4a1efc2de851910ba10045b5832f073a27cc37085950b3222d451f860f155910062de8b6305de2644321412d8f261004487812d112623c426580f70e7904b631a83a30ab22a0c3d887af025a0cd417780f7140a1cf2200c7930c6a2a0c3568321064e1ebc30f812d08020c44099894e880317cc2ff8d0517021212096ca830d5a187c2ac83a3080217f42ff82e117b2158c09980f705e20c3410c812c88030c3c188813313b6163c2004a838f6219743e14a7781ee158a0fbc1f70ac5276e2ac847d17b217ec2fb83e3055e0c3a47ec22f0ab5093e3e18a77041a1e4c29888fd13b61ee43d882e9042a080c07880df01d619d433387770eb20f9c373867b0d26074417987af0012197400187bb1a7a2a0c10c87b518ce106c1dd8b9d00760e84043824e94ef23f44ed87b90f621efc00a893105d223d43bb875903a20f9c3d78c6f192523f63e287b10f86196453b88fd0f252a1e4c087be91fb276c3dc87b10cb20ba407880eb0eee1d640e882f311f92a0e4ed87b90f6203c407587770e4a1d620cbc1b5065e065a53dc3270c220c0c552889294b714c463388a4949f1ec451bc65d130128ce24d81df027128ae0dc866c89df186c08a41a5896206942774a21870e287e24a846293b71ec44ed87c5013a1f0a481c0f7120528463fa83930ef9102623184090941276e4ed87c30f62264c3dd8003141b19743ce49db8f861ed44ed8ab9022928062f181bb03661af24edc5930f6a276c3df8203153a0ba43e187b1146e04543ac861b01ae2c8c624862f0d7e1b9c335865d0006106c5b985e307422fe416649db8f6a1f0c01ac8bd13b6168401a890a83db199c0f649d7887615644db4911892a24424dcc3210619160e2c18b0c922b29d433389b914210136026823c832f03fc64584d5032d23fe2fb8661002a333a239c32112f1))))) (q (q (q (ReplayFast.packedGroup 6 0x179c30688730aa212d416f8b2a89a316f420d84210832134426a868d0a3e29fc51f8d2e8a030cd4280458f87722e441da458d8742292436f804713ea12d22c3c4d5131e11ea00bc019001e005c1b1457794de176a2a0c51f17990b7e2698c5a815302a416f453d980e269c1c84515865e19a4178450b844221ec1788521048110de1cd8bf91446040c1128227086d13be45d866288ef1b8415642ab85e611dc450833905a60d5a0d3c35906be27ac0d382ab013112ae28c836f06ea211a21ac78f086a1e2a23bc35906be0cec0464435886a113e04e8790886b10d40f88787064e224c54a84d7099616d4227875505da08642b2877f038e0d2c3c241c78876071a227c65d03be10fe248850e886b0c9c0f88611046a10d45e088f105da224c5618abf09ae084c26785b9115a0c1c0f788ab194910d60f88787064e184450c819711e20bb444984d701f608642da85b90aca1dfc47b836f06e60db4400440d96362f821d6c6db06fd0e0602283b9015204921b8c4350bd612ac621435190d204241564349891221e2154c2a90a0d0d0e2678b508553129c28241d78972113a0e3c489116504ee00a8ad68197071c0eb40b38d060bb2058cb95009502be0d981bb05590226057802b006a02cc3f0809d102a032c00a8aa1162602246a488cd0162150409d87cb062e0a563088adc84630a8c12040cb8426203a059c0af006a02cc5068c970cc2283448882a8816702cc0578231052a032a195c2c912010c0e2fb861b0c3a230c2304231815e02cc1188295870e0222118c035015e08c44c9826f842620ea12cc73f05d108c604e8035000624da0c6c77301df0cac3b440b3815e00d407780b3031a0e0450f418d8a2618645898c9681df2e344918a0d070200d404e84610bee2c4c109884f065620ea059c9610c5d02be0158035016602bc3f3880901de06342b78659106e19741d6882d0ab20e8c206418d8cb220dc2de80151626197440483ad105e063411381ff16c615441908517164e1e2439a82e104dd07fe2de839d0dce1b840ff88eb0bba02ac20c847b065e1e920ffc5970b3a28fc5a882dc831b16f463082ed0aa6155c26784d5065a147c5378a3f0b3a176a061c3ad105900ae01a802b018603be10287a081871f9c05986590cba20dc20d82131062030c0cb82010422032417380ef0b2609fc46c802c81df19ac2f182c90de5030e32e8659106e084c4188701105a106c1008211018603261748c2710c5030e3b382f303a20054589815f01ea030c0628c2d11e20bbc10c87d1064231bc1aa80ef011a0b4c4358975021e0dc2059c981015f084c418408b8c220c5c478830304ae190456180c9095a08444334053879a0964309830506020634433402b89de027402983ab005618c42fb85ed0c3e005430e8a4308c20da461e817d127a04cc48f851480d708bc124402b87560274035802b1a9202c40458af9127a01ec5228bfd006a08143d187010f59022e1d5806b005635240588aa1011223340a7875f02961f5429f803503fe05fc03d809b011602cc05781e90b2602741a1835505ea0934116841b04620c5c20d86ef004a2dcc412877315161bca118c8eb0fb907fe55083ab0a1601ac04488cd116212846a4814f0ebe07a421e853f013a04cc35081d506a20d4c149806304a608c40ff83990106106c14a875b12a61e5214ac2050eae1eb437780e70bbd08c62c985770ab107fe441848681133524550890b08c2241400c836480d70fe41fe895d08c624f414a402b8756142c686809d0b6214f423084630be210ec21f8477094224f40e8817900560f7c03d8089015e05740ff83490fed00ae0e881790b1616246868593001a01ac015815d123e04bc04982f304620f8c01a85778836292c3ca8bc10f5914f61d5850b0c5602741b48c3d072e05fc0be893d00160714350813302ba30142f985ff163e220c28ac41b09422a24243450b930218cc69a862e89e7187c00a87d689df014c01a84f306d213bc22e850b0c6218bc2c9851308360ed42ed83990b6a084c3f68aa1119a14fc29e8a5f07361fa4246858c8a17295c30c83f9138913be01a85f7087a13ba279c90b08c217dc277cc9705532c4c5508a72822b18443c64053806a014c08a81dd9542325a08ac1150c5e18c415481150c5e07743f986310b2600d453988b1087a125c284875d177612dc3e3813b0c220c5c0c78abf05d20c14012820104ee1bcc20fc41f0bc50aa61fc83fd08c6142c0bf4115802a032e3f6805d842600d2029c65d13e217dc30d861d12be006400b800f0ebd00d63d880530f6a1f0c01a805d0f7213bc4f8405d8f8600d43d8865d0c66164c52787bf0196014c0f387b4806b014c3da80cb0f8600d43d8805d0f72027408a87c50c36065c318862f09e6106c2c982a9065a176c2f1863b13950f6632e894680bb014c3da80cb0f8601741a587bf002a324a1a5c84503cd017606580eb069620443dd805d0f861ec430e844107b21f1432c860513fd0f6602980cb01d60d2c40887bb022e111c251803511660f621a5c0530f6a032c20d8117088e128c07587c3126625444f084ff0f7e1eec21684cb002a22146698c92819701743e1803500a61ed43d8875903a2145406582bd06aa0bcc1548792849f355442440cb8f861ec43ac85150cba014c3da841b0bc6164c45e87b10f86) (q (ReplayFast.packedGroup 6 0x65467e4289851200d202bc559021a0e8c030852513da015c44341478862133c30783c90c7a1704553884b0a7a2aac0eb8ba9134e0ab436c8027018e2bcc43440418b7a006a01ec6650e32167a01bc73f13e5009630689ce8027006c1108925121e0c940098147022e12140128345054e027401e8037097212fc110890f064a0bc443889250b6e147c02686730a0a0ec4696881a806f0c941a28a750a0e108401b403d8026051c242883508da204c020803d091a20fa236c499041a0efc426403d907e20d4302822105e203dc21d803d1706146442642a7890a009400987f10c320884492890f064a051c08b834506420bc400d85b5054e132c32a86050fd2010423684690fc22a143f683b111c6329c3f342a7804a004c1108925121e0c940a38117068a006c2378505054e12e428fc5b714dd0a9e01287f10ef6121430c808915ae272211dc8b118a9009649f8013090a051c08b8221121e0c944388925040a0c640fe820d006a0ba40128c2d008208ec41a884d11c6204a11dc61915b608844878321003616d45d18659054e1944265823a890b0884438847790aa08141068423806a04ec42743b18b6e0884487832505e224941d889af0d4215521d8c5b70a9a11b42f585050c2a29ba18dc20d109d051e11088710636051c3b9431b86361d7404e8770868b212405080a704790c6e11081479852243c1108043006f30043414013921e0c8411082f110e2006c2da8013006e0c843ae88e10fe2040c0a38619125e1fa201bc31b028e1944271809d19ee1dc2009c221121e21c400d85b5006e23843f88147002500de10280350642077c18d81470ca2139401b431b90aa09ee32e8a60828f226c32d87f0827f0c6c13d859d027e0c12067c75502061e1a026c43117de1a6423f4037900e0d6a012c1fd08ed006e01b8025009a12441028035190e341c0a384e30fe6006c32e8854803712440ef801b10aa138c287401b92c624ec427892f0c0a206427187b706720d14325801b016a152c410828c809b00946438221009a08f4163851f048d01360128037022e08842428557019e17841d8804d0dee108a242cc87058e00d424287f102761fb2242c037004a077c64382c7048e0af4487832104420d6c32e865b10aa1214682846d18c1091e41f883b0fd2091c00a865d0c59033e16580ce8a3f0b0c48782f103220b2c156850b820e300223bc2e904161a9220bc7fb00690fae4188af9107508ee57f823d10d22e3c15640a5904e1412012c025014a0b1c67440a590f6147c487822105e206442ab8c87006e045c052810707d60a64165823b08f61b9c38f839d0836176c4fa859e87d726842f0839d08421b9c33f804c814b082c43d851f0a42243c1108c87006e045c33380a4804b21ec28f85210442243c6438037022e0ba461680250cce0ba46168205014b029414c8a1a87b3164c2d4858c857f321c4268c870fda0afc31a8c87121e088443d851f05e2064401b81170cb2081405282a786420af414c82a705960d6c15681d10f160c6462b40a5934208f42ee85e1014a0fac026859f0df619ea15fcc87121e21ec28f85e504420bc40c88037022e213c3808343160218f4196883b0996051c24684931062203c04f89a11a5a304c4248ca6807b123421d86051112215c04140378db62cec36d8221008600f411a83d910f60bc41d5804918ea145c28f80ff057e00dc16180350a16007401483bb082e291c2a28ca119a219ca1ecc221008630a443d855705e2148439a839d01fe0b0c23b403d8db608841ec8c2905e221ec2ab8043020603fc290873505860ab428586e1007a214c1ce43d9990e21343f6887b0442155c290822118520bc4081873504420bc417683210a42197415e82c3059609041ec835b0f1606bc070473598ea2bfc59646db8db61dc2399c0250e1b30b407a46db990e1db400a82050c551a966168b308d4322bc57f458d905600d22bac5ed0ae90dce28c85bd16d621741a1839d03fe1b9c37086c1116a176c2ee84210599063620d86a10836263c165858d0bc5001602e8635031a1c0430883270d4a111c21d86db0ec2106c50c8893157e18fc64c84cb0b721c3417782ed01ee121c1cc83b506da0dcc25a88010d5e0012386cac3157e106c06a836d14fe285c2c6898e8db7017431a818d08760c9c308848b136d1a96109805d064e184431f85b90b6a2b0c55f889314321d9c31a818d05de0bb407b82190d4a17ec21683e30ffe0e8c0cf8bdf0ec11a9644984cb064e184450c89b7095e128a2bac0150eda15d401a861f0eb618643b983270d4a0f9402e859b157e2b0c64c840705921a122bac6a50b5a15d43ab82d50db6249c3aa46db8c321dcc13a861f07ee1d6a2bac6db0aea1d8236dc05d0c32063430c87730c3e1d6c30585f50dab0c9c58083a30d9b21c431f82190f3d15d600a86190ee6187c3ad860b0bea15d4580878c8aeb0eac11a85748d5329bc68e85768d47106c23c8a7f0ce61aa45b28ba1037d1a86524847b16ae11fa344c59d0aed017602e865d0eb919a608380cc80bb017431946638592107a02ec9810c5e1db435285ad00b918ae56b80348ba3225430045c386460bb414e82fe89a30c8c11182ec8767125424c877307661e4214dc5e30536176a16fc56f1ac5087e2de841b084210641a184d118c2190c31e821f0bca) (ReplayFast.packedGroup 6 0x12041cc848b0efe106c1098bf908ea164c61f878e88eb19ac142c6bd0bc5079624b82f303c907061b48a8911d104ae09587790f1e14bc23a80150ef627c44c086310cb2164c2d3879114b22b0c55f84a5050a07041638684850b16f42a0857683831e3c3bd89810cb21e4409581c10ef104ae3c780330f0a00543bd8d4113e218c43c88593050a1dd40f8878707b61dfc5b9812a850b00cc3c2852f0f1e00543bd86310b4e296421e859308ea35043c8882b0b7a01ac1428d49112914be550878e88eb04ec3c7444f93de1e1a155c65b0556189439b827882af27dc13282e1199a25ac0fd828a82a711ec388407185c60c3c188826102ae054c04c86a1059e01c4148437b86f628e21ddc43b00610b7e16a82de84f30cdc312865b1292193c13c89d285570cdc32d876e821b149403089ed021a221a019c0330f1d09e627285e4816f09842e2406b8aba15643c881f10f0d00ce035820d0065027623a886080671e2c05b806b00661e440f887870b961dfc04e861f0ef628dc118c41b0c5618c41638a62831b292452a8848816f1e2c05b86d90ef502de019855d013a1dec32c83370edd01ae3ba809d0ef6063405b812d090a19743c8870100d61e1a104c3690e8104ae29580910ab21d0c01683690b4218241cc83a317d21dfa035c0330ab21dd404e8485022e01ac108820104261e2c048852b0e8600b41b485a115d618244d68399074619e45ce877e80d70bcc16a869903b62284130806b00aa16a205bc09d0ef61d540758447016e1dd417b812b0f16084c10a834b063e1b1c33e8b2301f6036409080a1009d04ae04e80330a561d3c436874304220804141827906d22bac22b84530cea179c60d86590cba1e440958838831b027419083370eca0bb4177879101360b6c10c80f7031a0ba410482f30eaa03a617780ff05da07ac012853d1932060c55e863f097e03a41184209806615ac5d782490f16149402d877f06961d520c6c0eb17fa1d5206ac613100902763bc877b013a19744c084350eea1e2c06a8cb700ca082415240d593e2027604e87910c2200cc19381f10f0e15640e08cbf05da0bbc449868b1932135c012821901ee132c2da80d50f1606343bf84af0bf61b5206ac7870f2200cc2e585730efe0e642c380d506d611fa0e0c1f10f0e15643088775086a02440e0403380661dea0ffc4cd15f500ce019878e806f18d4356403380661de40ff80330ef22f043c8803708ce0c5c1028775088e0aac05b41ff8cb22f043c8403380661dd401b81ff040a119a0ffc0330eea19640208790806700dc00a85310066196432e87910b7a0d0c1dd81f10efe15bc65e8b670b2619ac47581ff084210645b18ccb065e1e021ddc037002a033e4cb8b72806700dc2238467025a00cc39f80b6806f00dc32e86590f2216f415f878b006e19643c8865d145e08643ba870106e60eac1b7894b0836021c2cd83bb05aa32ba01bc78b089e1dd421a82130eea1de40968755006628b4112851910ba187c06787910a5e23d442282ef065e00da297c0ff10fa27ca067c2d50ef204b43aa89d3035e03ac47a821502420c7c07d86ca806716d42de8791006630ac3c380cf099623e2227c041089d010e021824084c7098c04c42678a5e099c2c847c3959a29e206ec43301ba11423dbc4f1090d13be1bc84aa88db186c3db403588da00d213ac4ef0069022613a8088805709d4015413b827600d20b9c17300691efe48d80348e271c4c01a426b84d600d23ddc935006910462088034859f0b3c01a47b9940600d239dc73b00691ede5f680348023004401a47b5923200d23d8c95700691dbe13a876e8f5f231c01a47a59a2200d23cfc81f00691e4e61a80348f1b09d46944783980600d23bbcca100691d7e13a8ce28eb3331401a474f8e9e00d239acc9f00691c7e65680348e3330ec01a42b5856a00d237dca0b00691bde13a8a308db7266c01a46d9974600d2352c27516491a8640b80348d33290401a45e5900e00d22d9ca53006916be2d780348b6326cc01a45ad84ea26d22d5c917006916a645c803480df01bc01a406d80da00d2131c26300690a1e143803484bf097c01a42d185a200d203ec27500f909a6134803484cf099c01a45a584ea16ca2d1c5a5006916362d1803485b309d42d8407380e600d2132c26500690b5616a803480f709d403d427184ea09c2147c28f00690a36146803480ef01dc01a407180e200d2162c5ab00690a962d6803485170a2c01a4291852200d2103c5a9006907ee16c803482db006c11082ed03f608846148207054a0bc407f8241058a05b206cc0d9133d155619089650ec90bf600182fc8a9b0bcc124808d039204ba0c1c0eb0bce18342298ae70052060a29ec5d719bd147e07b810f05de0234558408b864e022a234c0df140d119e49d803486a70bcc04981c9113d0aee450812d069a0d4c0e881af0cba1214149861f05ee0aec3c8881510b6106c5b282a9054e18c457c85931082176c28f858308ce11a41dc82ef172a1b4228fc5db096a19cc3908b9516da172215dc0030576133e57c87868577000c30f86310b262be4405841b1672216c28284d516e6176c2f1822f0b6a2c8415d82c904c3098401a44858cb20aaa236c2f305da0bc419080f7186a29040ed88b900aa04d21e4c2490496018404343b185460d1615282ec854f))) (q (q (ReplayFast.packedGroup 6 0xcdc3c9413985c20224171873102720214242872c82730b8c170808907a60f7c1b183dd0bfe17cc31a8a730e020744179872b0a3e121c2788093069902262fe826d05820c2c63780750112003c223838903ba05dc17f8085071e0bcc02a8139071604bc3c480f7182e09ba1c7caa113810e2e392813887130b04185826d18de01d40078c1b1542197464b437b85e60b4c1aa413985e601541aa812f02720234087849c869f0d3c2f0434d84e21ef2185c26d069a0c2c0bc434d8fe209b40bb82c10f7a0d341aa808d06110d3e20d8812869b0bcc184417782ee1d92184c2050f550bfe17f8659061107760ee87f08637125c22e41dd84da31bc03a800f03ba0b02184c5f913f618b217fc7cf02ef0c240bb42c180e605fc136c1d10fe20b0413688d103a206bc2ff85f90bfa0bfc64b8b130f12003c3f0889717fd0bfe2fc87190e6a003a160c2c103a21e5c10687ed0f1a1d62160c1d10fe109b645d826d0bf217f4160859103a21fc42d08c970b450b0645d88d103a217342898c1b0fe10aee1c38911082d09e600187a284ef0a9c6ab425191a200c20fcc5e5052105ce16a835e819306c414c8603172a07e2042c855010a031644d8a60810b03143b9817305d21f6442a8085042608040ae80c905060844210841b0532171a042c0c50ee605cc42a8477010a00c458d87dd0c3e2b640d5c1b9024e00841ff80fb1a4e1f6410182231646199c3378709035619ec0528421009d0216062877302e6215423b80850846088e3ec821506962114101829902de09040f8c1f9024505be0de8b9513150216062877302e6215423b87ad0fe60b543d8816f0fb204ec318884f0b26085414c8085034706f45ca8126810b021435e89ba82e72154062877301c600c40758089018a1dcc075883701c600c406b84770f5a298409d8513109e0b540b98b230f621f743918a8b02de18c4208859312160a641b48a3913e505be30d861d0bb104fe39182ad0b922762032c2a500c9031606287ad063603143d6820503450316062885482670e2c3a040c582de20dc09f884f018a1fcc44d813282df031424b882313e21fca09fc0c511362602086c4930ab20432062c0c5109e21540b7883703e20224018831d172e0ba40768201198e21a433388150836088c3ee813d0bc616742cb82dd0c2a04fa09ec2c1059209dc3418391027a0bfa111c16f106e031442788550fe6331c40a82f30576088c15e81e4848b289c3b242238836213c00a8c3083e3031442781a3827621520b7c855018a213c09d8855018a213c0d1836902de00c43f98aa103e1068e0d180310fe62154062884f027625d40f8c855018a213c00a8b1303a20bcc2ec817902fe31bc0a5808d06aa0c844f588df00aa01ea0d1c855018a213c00a89310fe60c6418e82f30fba0b5410382910516098412240c58fe6068c01880c5106e088c40a836f042625f401d81f08447068c0188061042607c60e882f304a21e4a0d1c0c5106e085429880f109822fdc4528bab08a221041b4820309561d02099c12d0fba084c16a8b93127e00c2062c44710aa0314099815d863a0224018413390aa1fcc1798531026600c41fd81d10f2605cc49e8179111e068c61e890b02b904ce42a80c50fe60b5417983190fba04cc15d81e586aa07661908765128a0bb2099c7f305aa0bcc298849902660f2409982d5026b086421480348267018416a82f30a4a156c1178746818b084c3f982f3088e0b5417482150406031409983b300c2240c09a4133888e215417482150406031401882d5102a106c5cb8b230cce1abc09983210d3206bc15d866d0552216c3ee8165116a0b742ed86130b0a0c12099c20305e614c411a82ef05da03dc10c854d079200ec114897d0a720a62062c11702be1e4c07a8321018a0bba095c1891091025e0788aaa80db0764018406b8ee225e441f403182561f7c018878e80670c8419b8765069a0bbc35680f703c900c63bd80310eaa00cc3c284850f2207c4267403182561e2c10a877b025610d43bc80330f0a01b4190833700621e440f885550f0e01ac21d8489136e182c099406d84f2025c036403184f21dec09584350ef208d43c580330f0a0c8419b87650f22026c0f88197004a32642aa82ed05de1e1c07b80fb087600c43bf841b08ea1664339822310c109e609582130f1501b63bd812b086a1de4019878505aa0c34401826104d209941a785f905c61c6c03689f104f216bc3c881f1089d01b63bd812b086a1de41868265069e0b8c38d826904c217fc08b80330f0a117403684a107121fd2036c5ff00661e1422e85f90ef60b54245877f06f6296421384b709d2132c04c8b6500da06bc460437b80661e141c787f4869f1dec09584350ef20c4430f878e812f025c095878b04261dec09584350ef20b84171871b061600cc3c282d5051200bc3fa40978ef604ac21a8779046a025c2f6806b069e1e3c3178c3f0cb2164c3c8812b0f1607c45b98372869f1dec099c9f10f1d025e04b81328557197460d41338ef604ac21a877900661e14099879103e21e1c244863682671dec32d883d0555025e3bd812b086a1de409987910c4a025c3c742998762177414b829905d9021635e834f010a27cc2f186d70e4e10641bd4133822e220c3bd812b086a1de411a878b00661e1431a81f1032e04cc3c3843b090e) (ReplayFast.packedGroup 6 0x204c20d834f0bc60ec42bc859d048a044406d80ed04020ecc43484bb012a0ab2122c14902f1046e426811b0fe2084c16a881305d2091441a82a30ee2038c1f387db076e000c41f848b14861074144826902fa118c0a888c2883b01bc03987650df61cc4171814d02510ede24a806d148605fc0bc8b1f0b2201cc0a687308547204c11a87f11ac60bcc03085251352000c1b9424585aa23d4078877103a2174c17980370df1046e42687f1023623d4174877101e20bcc10981d105aa0d541f38321048a1f6a08dc41d0c4611944268215075620d4310877116f2080c33a86e70742199c3f882e901c618945fc819706261bcc17682ef19320a8c08d863f076e18344214623906a10743108771109a08d441f8b7912f2040c10a8203065a0bc40038d308c4321343f882f305d2084c16a83e70fb609ac57c883f0006077c0198354883b20d41d5884d0fe20ba410983e70fb610743b88969107e10ec246876b06a602643c18c3d08bd1076426820305d2085441a87f116f22c8c3378667083a20fc4bc839b02060e04189441d81c614641d584650c460c4c0228625037a10745e982a90c411896244806d0bf9188e2328519042a228c02288dd19322f4c310c36d0d0d17f62fe84628c0b1cd4302461b892e18642fb831a8c3322c43cf46138a26182630f873517862d14302c5a314e517f661e817e8beb1cc40a681788b5316a43cb454d826a11a42a64349826a11a41a445ad80361eaa19cc33b0672026200bc4a10bea121423b801703a506a61028756834306a40d044f1891613c2280c00d05c909c635285ad0751024e1f0809304e21402296c52d13f915de1dd85770fc917b630f840d0ae917660a8812903aa05e22e9c2f303a20d7a2e6c8951191172e30883070d4e1902227c43b091211a409a844f1109137e60d863109be1d141098c548b8b01bc01845af987a05f2013c06f02fd007e013801f12f916a63f8820d040a04ec3f6459b844e19da2c8c2650616054418a4297852e17822c3c5b70bb516163cf88d489e30eec3f281a9116213c2241c4830aef06a42784573829a1cb22b0c15102f10d0605184ed0a9a0f8c09a83a4841f0904107405f80be109403780c0833712dc0cd834107f5157e03b82908abb0e641d1885f0fd1078e0a481ac82f700e40bf40c981c603220afc15f03c501f60af807c80f3057c03c415b82be056a0acc15f02b100c60bd803082fb05f401841c3838600c20e2c1c5006101be037803080e701cc01841d583aa00c20e7c1cf006107460e8803080ef01dc018415182a200c20a5c14b006105260a4803082eb05d4018414f829e00c20a6c14d0061144e31a851289e318d4278455b8c6a174a042c6550109153632580848a7b193c042452f8c9a0212293c6510109139627280848a3f196c04244ed8abe0212275c4eb01090cf619e8084867f0cfc042433b8676021219cc3390109139e273808489c713b404244e18ac2021219bc3370109137e3248084899f191404244ab8cb20212250c55d01091216311808488ef188404244698c0a0212227c48b1101111630c8084831b063433b44358bd2211a211c0f108d1105e1968c8483af10c40eb4023804623ea208c6290889069e31381a686170b843dd429d8a4e0c2a05ac29d194900e605a8038853f0a7c53540cb819600c21fdc4df01090f4e01887af0eb50ece07680db10c10eb632c8bc101090d8e32e8b44869b084465d8bc6856b160c33942758a42154a124c2bd0521062e0c588ac834f09a44d8413589c6021202bc49900ad002609a884d11320bcc32e800906be06263eb831705a904d644c82f3031218d4426865d0012069c3fe83630699022604482e9026a06260428485109904d6292806105e6000c2de883b0e7e124c16a8135049102262928899109a197400487d71782121404240758fae1db420d83ad0f4e01d427f8507031202241908337010a000c0128cbf00821a8c524836b18d5022620d850709fe06243d38089055a320c4244089883632fc1618b6f010a157431289d480eb1db43eb84c10062213415a81d1011213cc13a87b9164e282438a8075147909d63b2833304e90eb620d8235075a12e425f84c1006221343c98485064202140128277007a11d21d6c2d505e6141c0d781e4871f026c3b287930062130404a438b888212943b6841b0756184419388f1157e2b0c44988b31432009407b84cb091a15642438831073231ac1dc836b0d4600f45ca43898836176c14d8235032e16e423a8285172a06f45e9866d17660fb41d6428582de0a1209ec97d083604f41bf859d0bc50d8e17981d11726023450983588057038c075802b00610d3601889311061051e25c8146866b10f418d417f82fe00c20bcc17900610c2e2c68b1c855f0abc2c842ff800620fa160c5f10bf61844366426f84c22524008426d89ba10fa118c15d05d1077618b88f48337138443f41138336237408941cb8ea621442ac83a482ef072c248889e8273077c4e8408985c60b84044813907a60f7c1ee8731055629ca09cc2e305c2022439682e101120b8c39881390e1e17e42f985fd07be0d8c60d8659010a0104304820d0e2a08c427b870482730b8c1708089027205dc04280030e561cb417182e101120d8c1ee85ff0be607443c982f30a3e0cd43db417782720b8c17080890e5a)) (q (ReplayFast.packedGroup 6 0x16d404242a3867a0a8c04c405784a2015a17ec3fb0a790b66490828c857f09440bc42878b462aca142c0c50fe109d602e877084bb226c31741e5894211dc1a041b391b6042a0c5c33d05460edc0bf418989fe1c240d984da81d31384042400980122132044c06d0a3e0cdc1ac40758642289c19c4057892e17f2010c53d06b613942f240098fda0024255865d01d2008418e8a650eda000c41d893108d9008607480090cba12ac02b81b901c60ffc09380f700ea08d400182fd01f620ec4188021042e07ac04483bb0b7a09d2044c0090956197402b80e914ca0c643eb8075187e164c0dc8b390712203a03ac0090cba03a402b81b909562ce442d87a705fa20c407181fd057d015e07480090cba12ac3b681890f4e000c41d80750fae24fc5e0883100ae10ec24688b280eb0024255865d0eda06243d38003107603a423682f705aa1db4078838f00ea203c0448d6283130024074865d095606243eb831915862afc1748c5706521c74156842103760b2c2f085e30af218ec2cf84c30a05062600484ab01d2197417b8003197e20ec23681470b0d040653e847b0dba24744bf892902020dfc0c683ef16e503a6004865d0956000c41d80e90316079417486ef03121f5a0f2c117078a308a0c4c61f0c6203a4004865d0956062c0ae80eb1382065c1418aab04fa22440c48525000620ec1d1819d05b20ff41fc83f5078600ec4c581af02fd06762c585890de1062e074800909561974001819d0fae0c5c19388f1052a32640c5419d8eda03a44e0814585e607440bc8149011a0792074c009095603a4174814507ce1f5a085c2e10b2103a600484ab0cba000c41d810b032e03a4418843b028a1f5c3088327075a23c44498abf193200942ac89d701ee29bc265848b090e203c1cc8a5517f231ac20383ef08e9051630f8c3f0e6a168c51e815100ca07540ce800f112903a6004865d0956042c07581450fae0c9c43888f101d207ac07d8a7d037a2d8410b414580121974255810b01d62aac0cb800310760bdc30f831f0d8e1b0c33e869b028a29a460087a705aa1c7c0f78a3d0882054425b8c3f0996164c0328285035e0eac0938b8f19e907be152855e82170024255865d00061db41f58287021613cc318410b8cba12ac0018611064e21c41d688f115862afc64c802503160c1c0f7825d0d721a542918a2502150a1e004865d0956000c3b681d11076168c1528a3d088201943eb88f1112603dc26583ad095e0e2c407406582a217140188765050e0c32004c5c300122984032836314ca1db409687d7000624fc1f5446d95f220c21b1c06500122984001883b08da0d8c3b688f505d220c41e2c02b1326203a1b1c46d14c200242e1812d01161f5a032c63300ca05741b1406594c20024001883b00ca1db40cb85c30c6603ac555846d04fa164c4488189078a0e8c2ac8525074e074c11785890ab504a60ea81288bf303ac08189cd128628a2142c80f08360a6414241899376203a032c5c3025a1f5c18c81888013170c004876d00ca17e447a88310f3a203c310c02b05d117e6032831718361f5a297c3370a5d170e4e0846c8b0f027c2a6c2a7176909b60ef826c8a4303ac5bf8049134911b631983638b460a945a28a3c831304b40c485d280cb0d8c236806514790afe0dc80e1125229f40908beb0fb2203c07b80fb10762bf415f83ba897719cc43080fb17f5127e46d8527061e14f42a584a0891f01dc0bf4443893e2b3c09043e38252052404c433f86ae0d64168894883c3078459e433d91b60cfc1f142a391b60cf415143e382920c421dbc06f01310df6272808c86ef04d429e400f8bf21cd4039863102fa168c0a8800e855f12842768477055e0f8a1b2c091094226242d284ed08ee074c2a683a4827b2fdc41a40af80e605fa025c7f1102608d41bb8771015e1f6c49f831905d22e5c00f837d0426080433a89ad10d2199c36e867906ca04f40dd804a86fb0c64174801f172e24fc1db81b3037605842e1888b055a085c34a8521044a0df21dbc41b0552216c1db82031646218445a8586876f106c154885b05021dc41b282170dae0894348837d92ee34f21bbca2b0372038c1ff87d9098612ec5d98127022203ec140804510ba1bac35e8673044a09d42bc8890815f204c17980af0a62084c4a0808705aa09ac41a8971006e00cc46d86fb06aa1cc445082e30547098418740af883621341518111104a007c07880db040219d443486dd015e0d9641a841b10b6163c57c839b107d0a8e17982d504d600dc46d833706aa06bc450866d04c213041878a11106907de3d58813109a07dc1db80910f56204c2b78403107e1dc42b68835085e040c1788a29137a0e641cf83a70dce128435a8979065a18e41bb822883ef1eac40981f7107e08bc10c837d0432288c3b841f7909a15bc099877103ee122c24788350fe20a2415141f7812208b41b2821903ed0d96221878906c904ce099810c87b701841798a32876f1fc4179883286fb01843f882f311421bd2151c771054620d4116822f0432024447a82f105da03dc0818321107e1bc41be87890e610df610c8443095e0df41d987db10e2138c267809903aa00421d9cc1f05c60534188437d862e1d7c3ed814d06190a8e10c83db144620fa144c95506f909a647e88a0848b20d415e82d505a602344508181111e) (ReplayFast.packedGroup 6 0x42111c2150406076c06b82e7189221a4379870308420aa428388b519f613220edc12101f6090443481a308420aa445a40e98942028c27683a8816b03a404c40b18712001c0ad8009016a076c41a80b10ee208340ad80bf001102c610680f10f560b5405882e9016f0c643e683370d32228427080b683b702d40ed8009041a056c0048223017e1d9a111c15b09820e2400384450956002411184a104d20cdc3e68bad12d909a6008853d035e2942111c4c1175a088c45241db816a002410680070712076c0ad80090f4203c426088a50a7229d404a82990a9a233a0edc2f303b5088e151845083b712ac0b986db03b60ce205ac15b001206cc41a82130ee2083405a4213800e00241c481b306c601d60e882f300ea1a62104c32112ca0ce20ffc2d50ba507c607b8103077620fa0f7c525111e228416982688387236c29741b3800e06ae22284ab0c5d062e19c81c506b1061e34188a283030d5c1af81d5067104c636882ee821326343b040d58fb207c2003c0090426001a011c0230a7502f648587f51a6e1182034c4a10882139c1d18486801f070c0a58178800f002400385190fe201a43f384450c62164c5b48c54800f056c00382a500120424004815b000e02f43f481170fe201a43f38445054a18c462a843d0b0214943a58235001e1f1c545897914460c8419180d50996133c4d5400f888a18c462a815109be0c44007877c817b056c00380690fce00243f882a5017a042611a80bf81c606aa05ec43b0942111411a86310b26315427387450fca05443f087c70836045c441848707322a2c2f1829b075d001e03487f1054a056c004875d017a04c40038519046a1f9c42e80bf0f8e0c645cb821504062c8c35f81870a7604245cf84190986178c04a82cc821314641b88b490b6e210a05fc465011e111417b873502121f8424c80611a1e146429d836907821ba421580bf0e3e29ca084c51906e207cc5a48977042a0db42db8225079e1bb430b85ea800f1d7411a87e703021f1c18c8b97042a080c59180070e461acc0c38299030a08a417882ed02121a0c4f981bb15c628e20c3c5950b3214d445a86ed17e1061620d82990bc6176c1148a4d0b920bc423585828303111411a837d0e6a29cc318890b1162164c1b4849915961f8420d897d0536178c2ed8b950b920b343608728826301a43f3875d15f21fa205ec7f100d21f9c00484450e6a18c42c98c55087a242c4588369093214ec1cb85af05fa002c006815105c901a6004815b054a02f403440d5888a128404285b50e7902f611a80b581d6088a034c15b00121fc403482a4813b085465d82031646218445a84bf0139029e0e781c3013101a603480a70163130407884510546115a053c0690a321d7411a821501621f8403080b50f8e029c65d82030cea02f421780d50bd620e430a88c5129902f610a8cbb040619d43738b230e12146442e839d12ce332c14f88390f8611bc26d84ad0c2a0c12053c519042a080c053842f01aa17ac30a82fb05de041c43082e719d9029e28c885d0fc21d743f48493017a06bc09880f705de0bec0c385eb0842029c54d8434817b329c28c885d086a03542f5861505f6203443082ef020a29bc05240b583660e2c3968073070a16ac1ae8a7280d308d43ae821501621f8403484c117ee03c422b82090fd101a611a875d03161f1c0348215016232ec1018b230cea001c37386b3073e02f411480b505320c8c1808615116902f633786970cea0bc41768d3d03222fbc4d780d510c222d441c809d86ea2c3a034c75d03161f1c11a821501621f84292806100d206bc04e824d057a0b3c0c089dd0fd210bc06a80bd076213442f084fb1a1502f642484210bc2178c2da85c90b320ef43908399135e12d204ec1af046a1d7410a80b10fc2086412182f105da124c0c2832305f61fa4424842f020e108405380d50ffe178c2cc809c80d308d43ae821501621f8405e875d046a085405887e100c20af41678181038601a417782f106460bec4ee87e9085e26f43ff86e480d31d74653821501621f8407b813109261fa421781ff020e035404e847f09a21a0433f847b14de01a402880ac817b329c2928061042a07bc126821905e20bb407b82fb017a1fa421781ff138d02f624983a3078e02f409840b186de2bac0eb897d04062c8c4d688b50cf202c20c5c4450366062c17186310e5a3154039835c86fb168c1be438f83661cc41c5c2e303150dfe47985e2849f0a6412742a584f61e5a143c2a5050d02f605e842a86fb13b40d3427b841a00220c5c27b03150dde3e1813e86bb05440be42fd8a2e146425086008547080c277427b839e0a8a0e6c51f071e0df41ad415b850a09ec004821305fa056c142837f0a3e0b541ad87bf06ba077c0e642fd82b60a141bf851f03c20ce20e6c40d0ee104de432813682b700241098009050a0dfc1798771039a0bf40ad840c868f11a41bb42fd8a3e084c137c2d506b50736142834706720c841bf82f30ee2002428f8979107e04d4288842510260bbc1a5838a82b7236c28f826f00220c3c0e685f305fa056a1c7c51f11b614f42f9849e82b7147c46d826f061e0c34171815a871703dc227883486b701b41ad4389842600221bfc00906c708343d54341890a11dc3cc433d804e0ce2089c489026a113c089850e8653147c19b8010860f)))) (q (q (q (ReplayFast.packedGroup 6 0x2394093401d803a00cc41a801d00661f9c1c4865d0b6500ce004820d0065039635d88f1064e1a2c2e540c980ee0a7a026c5d7088500ce003803301921fc41c4813701ca042c3e388f1020e001c19380250d16224c55f8611001203241c48139161e0dd402687ff033e2c1209cc007064e0094449800901920e2425384c706ea084c52e410b8c3e042c1144107801216542cc800711e21a2c026853508290396004821501d6211452e810706ea33940724137801200cc10a80c9035e0944065875d052603ac422898b04062e541074033871200cc0038009019201b41c48137022e0bcc34c817306420bbc08d802501ee0b9c4ce81d910261f6c1b78cdd17be1a2c22b83f1009904de13a813700122114587837506f2039421889e0826f09d40048845020f0324003800901d6175c20740c980120834064801d106a041c1c4801d01921e8416a865d027217b431740c98012083406440e5982a02aa064c13704ea002407281e70756211452e80290191079e09b827500120d2c09b8275020e0e244098b1b0cba0f4209bc27b026e0e2408380f103be00241748b8706321f340ec87ab0f46197413682871785076617982d503b21a6209bc00901e2131425e8107026e0ba4217821502ce19a405541378712002449f87cd026e1e8c0f3883e826f077c24881ed05e61a6419081370ec907b63d5865d04da07b206ac2d501a9079e16a865d1219041e00e87e7001203c410a81071952079c53a80aa83cf001c004860f086211542f54107803a00243f381e704f603c449f87c7042a0ba43f88797071212f42628167044e02ac21980cd01ee041408387e90922156468783f305321f844f985250ac60e8c2da85fb03a502ae0048203000e2c8c3338861116a16e40128aa90bb602ac18942278012001c00e87e70a3216f4517885d044e10cc51280cd0c1a04141758107096a2b543214227801214641018389000e2c8c43086b9116a183412d8c2e83cf00743f380090eba083442281e7042a032610180c883f70e2400380090a3216f442e89f283e301b40bf817900de052417a87650bca0d520e3c62706150616165841e8303041c1a8411f9026012465f8602803b09ec00e811f0f2d01ae521810b00d5047e00e838900671eac32e81fa803b007401983db07121fc43e084f50c361cb2038c2f30df100ce00e80330fe2198424a8389047618c2035c17f08c605e4039814d06c100ce00e8033000e125450687db064e2f0430889d700d500ce13a8009000e007424a8389141a085401985190b7a21742aa811f065e27cc2c98a0d05aa12541458265148601c445f8730823f25e4200883e8067001c004801d141a0e2416a852503e20bbc197832d0066015e03682a280670bc410c821501c6080c126818b007606dc08f401d803a00cc24b87f100ae30fc3e3800703020c9c0e383a50582117202bc389047500ce00e803300ad05ce32e8172806700240ef838905aa09a418c869902721f3432e8032803b089c3f8800704ea06143f0800700120e24304861f187e164c30288dd087a1fa422e89690a121cec51d81510f66007410180e305320a82113c38904ea0a5c113806d05560a8e0bf848f053f2e9c20e422781c6001c004838905aa0aac40981b1042a080c113829f054202042e0841705320cb42f0859912f23224209883f0996122428642a18362180c022818a853f06bc4a4812702420a4c32b4227800e00240438a2f0432038c10a8227044a32bc3014297800e09d4206806d033a27c447f817e84d3001c1c4811b0cba0fa41e8422982fe05e40398572830b06143e34223890611f20fac389000e183430881f484270b9c1f341fb8c5e18740f6c2870c6506ce04c8261061906763ed8327038e01aa01fc7570006065c524818b007e0ee20c5c391055a199c35882291851061649c81c70fd1028e29284030aca028c15c855a8303001c1938a95000d05d6159855a82b71bc40ce8403056e156a098c0fb08710496246888c82470d7c1ab81d50ec90476532875c823307f410581ec81ff15dc3f280e9896205e205fc673072223b456540b7836a06f427e837e816305d4186404f830207ec0c585e4806b0ce41ac400780120834027800902b602fc003838903661eac16a804f0012056c3b88215040600d406a8813083602c45cb8b230cce1c8c34986af016e0bb469e8321030a22d434c81af10b102de11483b1052d02c616a80b6806b02c40d9815b000e0bcc1c482d5009e0f2402582190852126401a40d58a4a358a027c009041a002405881b302b6084c3b880070712085402780d50836046406b82030cce1abc07482f1143a0bba074c0ff01d1046610a87d901d2048c17882ef17120a8422d40e98406040c07d8b230cce1c2436f80a5074204741dc40d58f56204c29281f105e20bbc10c82a101d2046409081bd01a9046616a80d7023232bc0924119835e06f40da848f02fe05e41c8879900e6053c33381e90e61013e05881b30012084c3b8815b042a001c1c487ab05aa111c28c885d009e0eac04382030232035c173829f16462e2409886f3054e2d9208cc1db037a09040918cb105e101fe07b811912f5013e28c885d042a080c13480d71646199c33d829f0262088c092807f009d04c60de81b5030e04c214fc0ff0232088a134c1db037a090406a4011867a) (ReplayFast.packedGroup 6 0x55c1b4897f033904063b8809d1026111c1a587ab197e07f410581f10006065c52a8101107e0e64524843b0ab201fc5fd41f183e206721a5c09d01220a1c0d380630e610cf631482ce829f003414382d50406053a01dc03b0f6907de0488411022a1f2a0a7c28703961d345c5855a80c7089c143820303de0b5404881a7029e05e40e281d500c60264117824c826704c407f400582660012003c00703ed040600381008513001c144429d853a00120abc157000907060e080048647331c002430d800e1c5a15dc2bb00090b7e16f8004848f001c12342d785ae0012182c3d90009081e103800486071d3c002430188ce001217ec0070b1d0bee2b8800485cf2c74002403d800e00f209dc13b00090b9642b800485a7260400242cf8ea20012166c51d00090b164fc800485831fac0024015802a001215cc91100090ace4c38004842f001c10b42ab88b20012152c7a900090a864c48004853f1e2400242978d1e0012149cc0b00090a362e78004850f14ac002427b8f920012136c749000900b601680048123024400242698c0e0012132c5bb000909860038c8084b71ce4002423d89ee00120b1c163000908ee1df80048453159c00242278e86001210acc7b0009084e6468004841f3334002420d8f4a0012101c777000907ee454800483eb2e1400241ef919a00120f6c56b000907ae2f7800483cf2f8c00241e5979600120edcaa10009073600385c68373001c29141a7920e00120d1c58d0009062e2d080048283151400241398a7e0012098c2c50009049e2d3800482430e34002411d8726001208dc543000903fe2a3800481f7152400240f98a520012070c383000903561c38004817f15bc00240b9800a02442a38989119a0abc5d881e4816300140488b1d02ae069c66688d501f21802035c1df092e05e443b806b12b602e428640ab890a0fec21e84b2803b0014048801c81470014163809110260d3c0248a550b6a050411e409d8ada0012043ca210009008e1d08a490dc206f438480a4803b15141c6836480130cdc0e640078a62001604e80a30fce008c00380090712001410687a1145e0b54179821907910016004820d003a02740518023000e000c3d080ab1012106c004800504ee2e8404388b50dc20e8429c83b4815702743f3838901a9028e05187f1015602c43e340ab803a0e243098006814709ec01180a3003a001c0048005000602ac05887cd06e6343c5b940ab800e007400180230146002400280b10f9a02ac57c87a28163001c002838907ed02ae0118007003a2be41798003000a07bc405841b04ee2e84687808681470074003800507121eac08d82d506321f6c01b890c8047027401180ab0ecd008e002800901461d7408e87f1063208343e3861f0045028e004820d003a001c00480a3017e15d400180b1019e0dca058c01d000e028c05f857500061da400284f10ec2106c13b8ba1132e021e00e841b000e000c1c485db010e11d2051c0bf000a007407185ed004624ac0514023800a007420681b901c6049c004809d10b603844cb80b10346146401140e1803a00140dc800710b62ce420d8b65008a13545908bdd187d02c600e80050372265c05840bf8ee202ae00e8007001200140dc80e302422ce410a80fb10b602aa051c01d000e002400281b91672038404e8197197e216c051859501fa02fa051c6730afe12ea043c5b9010d0016002801d0712001c05185130e95028e00287f0810f2e540f340058012083405180870012001400e80ff040608540de81b5053207ec0c54087800e0024002801d010e0e2404e85930b32165460886310baa19c4305863d0d920854425880116f20c7c55f84f90ce5028e002801d0712028c05b80ff800e001400e819703f602c600482150406001c00e8389032e0a640ed818b13e6035c21086670a0a1abc31d8d1a8147021c004809d0b260fc42ca86310dfa182c25485350bd5021e004820d000a0024003801d042a000c3d580a30162021c3ed40b18012146404e801d000e0c9c47884150406326409840878712021a051c0050012001c10a80a30fb6135c43883b103d6177a051c3890f56021e06482a3038a07543c18098807707140ea85e50eca026413080b1051900160028389000e00ec04385750e6a18c42d18af117820f4a043c005001200ec00e8007071202740e880a3000608343d08a2f05e61a645e0837304321f441d58765010e01bc205865280771dc4002803b000e0e2400e81d104f6000c3d5883f05e61a64246832113c500ee04e80070ece010409c400587120074003800901fe00ec05185750e6a18c400185a30ed22bc42ac800507a5028e1c481d102fe02bc0518c3d121611842fb858481471264181861911a500ee00e8007071202743b381d1000620b413d87a105e61a64190802519320bb410c80a31012079c01d88de83cf007420d8009077225f41d0836d080904e604e801d0712001c3d0803703fd03fe3b88139003a001c04e81d1106a20fc24680ff0bf905ce24c848d101504e600e8003000d0276004809d003a001c26080f11306212c6768097012a03745908909119d027604e8009042a00745558ced05d202ac0fa8aeb0a6e289204ec2e701be001c004801d028e2c8c04e88b50a3618342258aca826f026c203410b862629c2083c6b7048100ce14c820f172a)) (q (ReplayFast.packedGroup 6 0x224c07b84cb090e0e6411c8912801b007414382d505e60bec4b88394801711042ac8001094a007404882f70016003441a87ab197e161a006c62903a202bc2e8400187c20f5400085a50002007417f844100e601ac2518629001901960a8806503aa07143b281b280d7000400e844100d601cc251800c80e7024411e815a80d711042ac8037003a024430082cf112a01cc17a8163094601ac2f28123175a1dc43d5892b03f501ce00e8091044e0a7c1b487e300e60d72000c00105fd003645987da80031564000802d04ca06a405187aa800300043148265003a024400680fe80e72eb446b406b89d20684240400d87c20f543f1839505220a3c00682d104e501763f182908077024411e86f104520adc048823d0ab61bc2005c3e1003a024414382d505f60a4414587e302ea1bc2000c3d5005a002c077827904ca00b417a801d006e017401d800100d6071403981f880bb2d34409400b805a0bd41ea80910ab211043008265006e0174035800b0a0101ae048801d072a03fa02ec4410f6a00ec44a871302be0664414401d81a6017400e84a100d617fc03ec015028218c2035c0d3013a017400e806b00fa0e9425080150166118404881ef02720aba069c09d00ba0074035807d074a128400a843d016618c409c890a81670244059406b80d6017400e809d00fa0e94250801501220a1c0d3825b03a608b427688d5058a034c0f78269024e03a440e40d380ba128400e8091050e069c03e809d074a096c11688d5058a074c00a83dd01a61d14267862e81d30b84171872c80bb01ac00e80e90b52017405e802c80bb0cd402e40e980d60074068c0150a262d1431680bd824e062c53940b3874e14b4068407d95f20172035c06b03560072035c01d002a27c4059807d00d602e6102827880d7264c03e806b01660174246843b040a22cc3ca407d80d60074059805d088e0c8c0ae802d024e062c03e80b58006202c3e9808b052a0ba40b081650cd901f602e8015091a1564458881c80d7007400a89f100d601f413c8205016501f600e801513e201ac059805d01220c8c14381a7074a046c093818b084e02d403e86530eca02e400189728173024414381a70166007400a86f7112a0acc0ba830e816b00540e880bd029e07ba035c05d012212342ac843b033a07d403540b382760072035c05d012212342ac87ef0445007600e87f0808f08bc136401d80d602cc00e8046806b077c28f82f303c200d2059c04700d61284184823502ae001a058c4990475011e035805d008e125c090809d0fe2147c0ef81590172016e09881a30f31011e035805d012202c43ed87f100b60274409841b008e0c640e8848f01661e64276847703460a74157826711aa0e641d28125076902ce02e81d10942121400780e902fe01bc19c80b4808f1fc402d809d1026106c3d584a100ba045c223809105d207f402381d10e66070424782390f320ee40d18399055d011e174801f03fa249462b8b97157619d435786dd008e25f413083cb07da0dda023c925008e34cc05941c1887a017408b844701221ccc10c823708c20da42b440b180d61fc425080910162236c19b86fb087a1044300829307b9067621e8411067a07d41ee412180ba125c0488287116204820acc3fb0a1d008628f88db066e0082068c091074e2c440e9405b8942017404882f3050e069c16a812104a6092c21e848500b608bc11686010672026445083dd01a6034427581ac8283049c0c58366823b1bbc3ca411b802a18c2031c11d0811017602e8063002a097408d81410eae0814055875c828312840a0876102af106c099414181220a1c0d3828d059a0a94397411b8276111c0ae809d05d200ac0d587e0815712ac180406380ba1fc408d8063003b081400e87aa80c71dc43f8851f00c602ac58d82f50fb60cdc19f411b8ee2017404e88130942106c09987ab0416295402489e90a66008c0818a23134a2e244f2405d80d6046c09d805d02820b0415c8495051a062c69c4141888e05040ae8620828300544f887e08237046c035813b0352046c04e806b0276111c0ae820505d200ac3cd411b850e024404e82270236055c3b08003083605043b4415780d6089c14380910236062c0f7809d034e04ec223815d087a0054048800314f60ba4015880b0b9a1f2a0a0c5590381044e28f804e803b147c04e8287003902ae28f84a101220a1c0d38121090a10f405583fb112a14f425b833b01a60562031c51f013a1284048804f02260bd41d28287034e089c03183a7045a0d82099c02d0382089a080c0ff08be1fe40d18d3a80d71fc4080815700d604cc143830882670cd404e8091054205040f7858901220c6c57c85f112b101ae0ab806b01220cd41fb87db016302c43cc81ef026502c6048812103460a7407f81c70e62068c17180b082af000c57c883e80d7125c11d806a8243050410181ee820304043b8898d0ee202740ab806d033a0c2404e8091050e069c0168141024216942c481cb0be9055e40980910006106c41f855901461eac143802d038205020a7c43d02a203a451d41018ee202740a781011636038c3ed81570f5607f4105811e82af024414381a7005a089c398820d041e0b8c20887b31192200c239883e829f02744098771012207a40a787ab197e082c0ab8593030a046412080d71239055e409877101fe) (ReplayFast.packedGroup 6 0xeac00e883501e21eac3f8820b05d207f465f80210ee2077c24d82650b2601cc123842f12a2342c0b884cb054e14342098169039a0b2c5ca80ac8043041c57a400b803a0034000883501e2044400e88350fe200bc40980f1046a0ba418c800b0fb6164c02d8299094a00843b881df03b1008607881b113e616e4010845713060dac55e8045036e262a010c4c502d619cc022898a80232524010400f896a0044430400d8fe200340078309000201b428f804f05ea009c0248511093605ea024c06d0a3e143c013c06d0a3e139401385e506720d6a006c7f1001e0c240078001001a1eac65f80570fb60c9c30888f110e2224c012868b0436067c582820b08660392008c21b1a5a0c4c176400f8fe20004007803701961284017851f00220bcc0bb83a504b6086417682f1064203dc11f8356802300040078009003a004441a8275007f07743ed40118002147c01b80cb0021003e3f8802f050e0074000809100da003c01f82f30fb60c9c08a88df00aa07aa01fc00f050e000413a87db064e02444bc883f0ab20452007c145001d00ce199837a801f0004017800f003a20d413a803181d623d41418211040200ca011c5b91429003e005806500b5001e28f82d504de017c19c400580da01c2000c01d000e1f9c0008091001e00140788c0d040e22941b480fe800b00142d44019840a04ea002c4a1000a055c3f04005806e1284048829f051a0c0c00e87e700321d7400287e9004625341b482268047029c181801d0fce12e425f81db14e615843e38317069a32ec6b382dd0402014a00cc287003a1f9c04880eb0aba1bbc12d81d30f8e086411682ed0e5a0c841d9400f8fe2001e00081ab000e00043d5800f1026081400e8835083600645fb84c11906025c0c4866c8033106c00e8835009219b427f81af054e008c2178521129a13341b582a30fb624944248019059600f42bc89a08047008c01f8031079a0e8437184da8093106c00e8835097212fc02e842f0a421dc40e880af071e1f6c49280170091017600e8835097e12e420d80230ee20744057838f0fb6249400b80bb0892012600c803d0af615f42f5401981fa0ad42ed4017854e0c946608b64801f1eac102801d106a006441f8bf70f56007441a8019107e14843b8823d03a205e40bf81a500ee01bc19c801709da13840078798803308f404881630de208a4276821905e203dc034805b0032011e07080fa8047106c0248a5513d214cc011400f801e026200bc4a1002e021201fc03107421b9c37086ab027e02040df4031931e063410e82c3068a2682003c001003a003401884a1007e303441f800707560e9424e825b04320bc4081877103a2090a003c235000d00fe41f8bf700ea17e43b8403789421384023403180620a1c11a8c0d000e106c01f8593006d00fe14c832b0bb616d413d821905da0bc40c886d1055a0c5c1a640378b3a165c01b877100761f6c18b834d05ba00b40eb403b83a20bcc19b8355011a043c27181e2806f0a0c47a4031846a00bc005859300621304003866d08360a645004031846a01d40038771083603ac0b782990bc61f6435e402f846a0eac003400d803a20d2000c00d01a20002006c001006e00bc08b8207001a0244018803b047a056c05c403b840e30342c9832b049e313c653803b083609dc17c403b840e08143cd40318006045c103818b024e164c0488287181a00fc4b984a5006200ec405403183a20bcc14f806111de2edc03d8099029600c201fc55902ae02441438559022a001417988b70f9607dc051808d013900be0008037040e062c093800d002a000c01f80ef12e6303407586ef040a1f4c3d181510bb2089c44a802f02f900fe0008037040e164c039805d06560a64102879b0836080401f405d800200dc0398003040e062c0938593001a0a1c606805d083609dc0a382990656176c5248b71164101760488559022a1d8445b87cb11ea12942208151067a28ec100818304e2132c4dc8640806f046c000400d803a030c2ac811b040e01cc4048205083604cc3d040018fe20bfc000800d0b26007401b8117106a30340398813028e00ee20d82770656022a01bc593003a20d43b888f500e6204c20d827d0bc500b61b480fa801b000401683088003000402d82ff007600dc132800d003a20d43ed88130f56051c193889304ee18444388abf00d6009410d842d033e2b9c20a81b905b9003600e828705aa0bcc17d800d04961f8c1eb82d8806f00ec000801d05ee099400588350f5600dc260809703fa161c48a8081021500de409800b0f56007441a81d1019200dc0a38277197e01741f2809f0d3a268434285790079027e19081370ec901765d38799015e00c4185814d07bd00ee000805b003a099400588350ee2204c3d580eb009229f406c81188017007416a805d05f500061ea83e1001616940058001006e0bfc252801d00e6027c0398593022e007441a87db102624fc0ff87ab04ee135c0c2803a813f164c08b84a505ee09ac179883510261eac13b841b197e061404f808b8bb600ee1278ca71641002e000800b0076007441a87db181a022a01dc01d106a303401d40a38c52110454081c9021e13a40aa81ac813b0a1c4b889bf03d900ee0e885608017002c17f400d85be0032005c00107c20f54220803b001a002c035c5590f56204c3ed887111e2))) (q (q (ReplayFast.packedGroup 6 0xb400085bd003a00dc3b0402d8276002a014c0051025001e02580008007002c0038003000a04ec00dc0010b7a006c013879a800700140018809004e04ea001c235000a04ec0ae80290002045c00182e901da036c013820102e6202c33384010cf60c4c02884210592019c0dd80ac805304ec0028af9028a02d2013c0010b7a0072003c00b000e00042de80050276042400ec41b1a3a2dca003c001001600540028007019e2022003c001000a04ec08d806303b600a42c9812716e622dc3e58895000d002e0058039000100461cd82fc8017002c00080050095002e000800500220b544098b731782164c00587da802300042de834f102609fc5b94007842a0544094814e800b001c0078004800f001c002802d035600740088027181a00fa013c0bf0022007460680c309260d4c0468d628023007400281d1008a00fc0138011002a18c40ed8179024e0544559404580020bcc03080bf000a094c15e85bd002a265c2ee402d8162001e0028007001d009e16380010b7a087c2f04007800a06ac0008027000e16f407780450185009e2328026805300042de834315862afc2a086a8804f001c00085bd0756009c5d6802d007e13044528c0d1306114406e80950052212c2f4868d042e08942a9402d975a001405f80490ece04444528207005901260028a65063a04ea013c0010b7a009c01f804500821d5a022c00501d6096409d403f800201043d040278002001400e802717821d6c02280150c62076c0938af0804f000400e80050b7a0eac013803781d60962013c0010b7a0d0c118819701ce035c1008c490dce0e745b1855119960cb43448280803b04ec00240078556264c000804104f100160008037004e001c002801d106a012402680f1107e1eac2d6842f0b6e114c5c383ed097a0b742858d04803b000414b87ab040a0b5c15c849b0576016c173801c806f000401385bd009a16b2013c771000e0014013803f106a2c6c3b880e3181a00be28f87db11b60cdc1a3883f0ee20ca40d7896e804f00043b8804f106a16f42d68001000a2c6c2de8c0d000202fc11a87db000a038c01382d5006e06c4029859304260a2c017807880a70a644f9404f80021dc4003800501aa0ae42de85ad01c602fc088805b01f5013600383da8093001c28f81df093604d4287403f800e021a00ec8d505c9001e00e883f000a04f40588006803b001c00083ab000a264c41a84c101e200743d58221041607f45978450803b00144c9883501e2044416f4007800e1dc441f8d270009001e3b88993106a0a24002c03f061200740028006807f007400382df0f560004036801305461f6a01cc0410f55001e00e80390ee2001c3d5816d000100e600e8007004b000401287aa800f1dc400382ab006220d2003c00100da001c5e087db019200da012c2f50082044a00ec025061200740e880bf05e60184507812e804b000400e802505be1eac2d6890f1a0a0ec40c880410b6e004c19886cf0da607f441c8914804b000441a82970f5608140e880d509320b5c4ca848f1162040200ec039003a009401f8770804b000401c801d009200943d54049817e009c3b8804904061e62024c001094a03ac3ed82d5017e08d40248bc10fb2013400084850516079c148825f0a9601bc04c833909d60212024c001094a03ac3ed80bf046a2f043ec8049009b164c14c889102de1af2024c001090a0f8414580fb03ce09cc2a583690562021444e84e7107d00e601c801d00021dc4023c0eb11ea2aac13e82830fb22242022c00102a21bdc1f080bf008a024c1ee808d00b2093411986a5181d01160a8862907c202fc07c822b05c20f8c16d892d0d4a0c5201ec1910da100e6000801d07561dc406480eb006e1eac2d6820b03fa16fc3ec8a7d039900de00080bf05aa009c2d88783174e08cc126892d00b2232c398401d803a20d2017c4291259009e05f8131008d009600987da803b000415587710f5608845118993107d00463ca811d028e184418b8abf1586037c1a6869f055a050c37f832a8017032414840018002002c0628001001604ec008801d0b5100862b080bc803b00743f380210fc2303401287c7064e0c5c14a86ef04ae224c0c784ad0845009600a86310b2602f4331829902a2009415f8274804b03ac026821104020902010c01d0fce024414f802700421f1c193831711ea09d408687e9085e0a5417480c701e6105412b80250619009e00e8c0d0fcd0086048829f051a0a1c00a81db183618c453986f702a222541ee83110456191c0cd85f10ea50046000800b001f1974169400d8cba0c02005c001001a002c00787ab040a007441a893109421fc418c851f0fb6004427081c2801f002c006801d000220d40788111003a20d401b84a1127e1fc400887da8017003400e8001001620d43f887ab01e20084409820505d2082c0fe8cbf023e1dc40ef802f001e091c217895115ce12f401181850302009a011c03d0c1a351a007c0f104161194248803919ca260c641845701ba1c241b58023001d00e607881fd04160ba410284bd098a01140c28027007214342658763065e0414012800e8073104c01c82490bc5011601e860d0af215ec50a8a2518021c22017c813197e08142c9805b030a009c07b8181107e124426e84411109009e07882ef0626145448a843302ce0332010c7ab040a) (ReplayFast.packedGroup 5 0xaac12c802b00090026001813b0fe1001e00187f0800b1f84001c0030012077c003851f001a001409a843e800b147c002800f0002204c2d687ab107e16d4110800a801b000c00380350011002e00082ed12ee0c842f48a350a4d0026001827500122634004800304ea001c05580e3163600ba004c001000609d400280070106003c00488130fb6002c18b803116f220d41088201069221a441f81870736040c1c0400b8006001c0028275001e204c00487db1516002c28f826f0049002e000832106720824176809b0b362eca004c00300120bd40444007800201040008003000a001c00585bd002600343cd4013800216f400280130cba04b4006800117821f2a009c0010b7a204c006c39b17ca2d8c17585568017001c00180010b7a09d4000800502062f940078812800f0004001800700161e8c5e087d3107e1974096400b8002077c00787ab05e62f043ed803302ed001e0018007001e20fa003c003000e003c46e80010b7a1dc401b8834800f00040038003001a16f4002800b175a204c3b888350362014c00980170bce183c5738022802f00042de863d14322b7c1968152802706dc32f400b80062372003c003000200342de88dd0ee220d407585d70c7a2864568819509b21c1c3628bc1063e0ba2001c0030356000c0058007005200042d687ab0b7e004c0004007800a001c03a8029002e1f6c19b801a802f00040028117062e1bbc00b801f040200742658027099a07cc1cd8c4b04aa03d2013c0010402106c4128117010620fc2348c33106a0d3465d8709055a199c05282c901521a4c1a7854f1a790076000801f083620940028b6509fe212416480a101520d3c4be854f089a1c3200dc00103a20bcc00288db00760d5441f82bd011a091455b834f0292132c2da88030109002e001800b0052106c00d80010eae2dbc009c221002634144878d2d0079006e000800b0b5a1eac2df82211a0a082c0fe804280170014003800b10261dc40008005010610dc41f8469003a1f6c19b801a803b000421b883f0836209418b86ef151623d400f8201106a1bcc21d807f1711006e0008005086e20fc234841b104a0bdc46d801b16ca0aa426582a709b6021438585b508f20b241a7401b800206d40de86d10422228a005c0290ee2106c16a8235000a006c19c809b03aa01bc14885930262178c14d800b084e1af406081b5032621d200dc00108360b5421b883f08d2006c2c9805b0bb612142738306803700042348291051601bc03b854b00360d04042401b89ce138c13187988017106c5b280b709fd000e0058003003a04ec0138001000a30345e0801b028a1f2a00ec003000a)) (q (ReplayFast.packedGroup 4 0xc5c3e380010006005431881db0b26049c1958a73094a0544009808f0fd2005c00c87e0802f003c000842f002d0066002817902fa073c21581e500f5004e27384411475002e00580150c62164c00940178736310c20d81f31996134c41289a28027003c195842f1ace0a641a6820103020ab415384708017003c00580031976359c606834d0402199c36f86931a7a086400987e10006002c000800f0836005431881db0b26049c53986630bb6129412785b7194e0b72009c00500020eac05f8061073a093466582bd0006005431881db0b26049c53985e3094a106416e401180060342007c00f00061f9a007c005001e125c19a800708ba2c7c2f8807c801f003c00c8006801f00440078009022203b400280030002002c3f8801508362be431887e90b260e6c52685e28023001400180010016003c3f8813b15f21fa41cd841b135e332c0f98825002216741f6832b0a0e04ac27f40118006111c00787e90cca1b5c000841b0021003e001800500021e5c14b87e08017045c002c00300160014142400b8006002c3f3875d0012011c000400b8016003600185a88017000c3ae80090006111c003815d055618843f04005800a000400187970b7a1fc400a83050c61001600180010b7a00243ae8005006e1f9a002c00300121d7400080070b7a) (ReplayFast.packedGroup 1 0xd0016001c000800f181a0022000c0c5000a09440008003002a2f043e380210c61002e00480070006003c60680110016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477327 : (runProg 6 (evenMask 217) (s2477327,get4 s2477327 0) p2477327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h18 h26 h27 h28 h32 h33 h44 h52 h56 h58 h60 h62 h64 h74 h94 h110 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2477327 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4094,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u26 (R u18 Z869 18) 26),Z1958,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u7 Z305 7),Z1091,Z2219,Z3380⟩,⟨Z500,(R (R Z1469 u25 25) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨Z705,Z1749,(R u37 Z2712 37),Z3969⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4122,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R u27 Z926 27),(R u56 Z2031 56),(R u121 Z3142 121)⟩,⟨(R u7 Z339 7),(R u7 Z1146 7),(R Z2274 u124 124),Z3446⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1553,(R u57 Z2503 57),Z3820⟩,⟨(R u71 Z742 71),(R (R Z1791 u3 3) u33 33),Z2784,Z3990⟩⟩,⟨⟨⟨Z157,Z4146,Z157,Z157⟩,Z1003,(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z386,(R u56 Z1186 56),Z2342,Z3551⟩,⟨Z609,(R Z1604 u91 91),(R Z2588 u122 122),Z3916⟩,⟨(R Z782 u32 32),Z1866,(R u56 Z2815 56),Z4012⟩⟩,⟨⟨Z187,Z1051,(R (R (R Z2168 u74 74) u110 110) u122 122),(R (R Z3315 u120 120) u124 124)⟩,⟨Z451,(R u121 Z1279 121),Z2412,Z3645⟩,⟨Z653,(R u101 (R u65 Z1692 65) 101),Z2643,Z3948⟩,⟨Z804,(R u101 Z1901 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R Z4067 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4105,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u18 Z877 18),(R u37 (R u7 Z1974 7) 37),(R (R Z3050 u91 91) u124 124)⟩,⟨(R u71 Z320 71),(R (R Z1123 u82 82) u94 94),Z2250,Z3386⟩,⟨(R u27 Z512 27),Z1485,Z2467,Z3753⟩,⟨(R u7 Z714 7),Z1753,(R u101 Z2729 101),Z3973⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4130,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,(R Z940 u3 3),(R Z2060 u120 120),(R u121 Z3150 121)⟩,⟨(R u7 Z343 7),(R u71 Z1161 71),(R u37 Z2281 37),Z3472⟩,⟨Z577,Z1568,(R u121 Z2523 121),Z3825⟩,⟨(R u71 Z749 71),Z1817,Z2797,Z3994⟩⟩,⟨⟨⟨Z161,Z4152,Z161,Z161⟩,(R Z1017 u82 82),Z2122,Z3247⟩,⟨(R u1 Z398 1),(R u56 Z1198 56),(R Z2354 u62 62),Z3602⟩,⟨Z628,Z1639,(R (R Z2593 u82 82) u122 122),Z3924⟩,⟨Z790,(R u37 Z1875 37),Z2832,Z4052⟩⟩,⟨⟨(R Z272 u5 5),Z1058,Z2183,Z3320⟩,⟨Z455,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58) u154 154),Z2421,Z3661⟩,⟨Z664,Z1712,Z2676,Z3952⟩,⟨Z811,(R u37 Z1907 37),(R u57 Z2926 57),(R Z4071 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 (R u18 Z881 18) 26),(R u101 (R u71 Z2000 71) 101),(R u57 Z3118 57)⟩,⟨(R u71 Z328 71),(R (R Z1128 u82 82) u94 94),Z2256,Z3422⟩,⟨(R Z540 u91 91),(R Z1496 u94 94),(R Z2485 u110 110),Z3757⟩,⟨(R u7 Z722 7),Z1757,Z2748,Z3979⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4134,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R Z964 u91 91),(R u57 Z2070 57),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z362 71),(R u71 Z1169 71),(R u101 Z2317 101),Z3501⟩,⟨(R Z594 u74 74),(R Z1577 u32 32),Z2541,Z3871⟩,⟨Z759,Z1825,(R Z2802 u120 120),(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R Z4160 u62 62),(R Z165 u3 3),(R Z165 u3 3)⟩,Z1021,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3261⟩,⟨(R u65 Z427 65),Z1210,Z2388,Z3610⟩,⟨Z635,Z1651,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3936 u62 62)⟩,⟨Z796,(R u101 Z1889 101),(R Z2855 u120 120),Z4056⟩⟩,⟨⟨Z289,(R Z1072 u69 69),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3324⟩,⟨(R u26 Z459 26),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2432,Z3668⟩,⟨Z672,Z1727,(R (R Z2694 u120 120) u124 124),(R Z3958 u62 62)⟩,⟨(R u1 Z827 1),(R u37 Z1913 37),(R u121 Z2937 121),(R (R Z4077 u32 32) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4117,(R u65 Z33 65),(R u65 Z33 65)⟩,Z917,(R u56 Z2025 56),(R u121 Z3132 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1137 7),Z2264,Z3430⟩,⟨Z547,(R u26 Z1506 26),(R u57 Z2490 57),Z3810⟩,⟨(R u71 Z733 71),Z1765,(R u56 Z2765 56),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4140,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u18 Z973 18),(R Z2086 u33 33),Z3227⟩,⟨(R u71 Z367 71),(R u71 Z1175 71),Z2330,Z3521⟩,⟨(R Z598 u74 74),Z1588,(R u18 Z2560 18),Z3902⟩,⟨Z771,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2808 56),Z4008⟩⟩,⟨⟨Z183,Z1032,Z2145,Z3294⟩,⟨Z444,Z1222,Z2404,Z3633⟩,⟨(R Z646 u69 69),(R Z1655 u94 94),Z2625,Z3941⟩,⟨Z800,(R u101 Z1895 101),(R u56 Z2875 56),Z4060⟩⟩,⟨⟨(R Z295 u69 69),(R u18 Z1081 18),Z2201,Z3351⟩,⟨Z494,Z1449,Z2439,Z3703⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1732,(R u37 Z2703 37),Z3964⟩,⟨(R Z859 u82 82),(R u101 Z1937 101),(R u121 Z2941 121),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4100 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u26 (R u18 Z873 18) 26),(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121)⟩,⟨(R u7 Z314 7),(R u18 Z1094 18),Z2220,Z3382⟩,⟨(R u27 Z503 27),(R (R Z1470 u25 25) u157 157),(R (R Z2459 u64 64) u176 176),Z3749⟩,⟨(R u7 Z707 7),Z1750,(R u37 Z2714 37),Z3970⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z928 27),Z2033,(R u121 Z3143 121)⟩,⟨(R u7 Z340 7),(R u7 Z1148 7),(R Z2275 u124 124),Z3449⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u27 Z1564 27),(R Z2511 u33 33),Z3821⟩,⟨(R u71 Z745 71),Z1799,Z2786,Z3991⟩⟩,⟨⟨⟨Z158,Z4147,Z158,Z158⟩,Z1004,(R u121 Z2106 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z387,(R u56 Z1189 56),Z2344,Z3598⟩,⟨(R Z621 u5 5),(R Z1605 u91 91),(R (R Z2589 u82 82) u122 122),Z3919⟩,⟨Z785,Z1867,Z2817,(R Z4015 u62 62)⟩⟩,⟨⟨Z189,Z1053,(R (R (R Z2169 u74 74) u110 110) u122 122),Z3317⟩,⟨(R u26 Z452 26),(R u121 Z1280 121),Z2414,Z3647⟩,⟨Z656,(R u101 (R u65 Z1698 65) 101),Z2644,Z3949⟩,⟨Z806,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4106,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 (R u18 Z878 18) 26),(R u101 (R u71 Z1988 71) 101),Z3105⟩,⟨(R u71 Z321 71),(R (R Z1124 u82 82) u94 94),Z2251,Z3388⟩,⟨(R Z515 u3 3),Z1490,Z2480,Z3754⟩,⟨(R u7 Z716 7),Z1754,(R u101 Z2732 101),Z3974⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4131,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,(R Z2061 u120 120),Z3186⟩,⟨(R u7 Z344 7),(R u71 Z1163 71),(R u37 Z2290 37),Z3475⟩,⟨Z579,Z1569,(R u121 Z2525 121),Z3854⟩,⟨(R u71 Z751 71),Z1818,Z2798,(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4153,(R Z162 u3 3),(R Z162 u3 3)⟩,(R Z1018 u82 82),Z2126,Z3258⟩,⟨(R u1 Z402 1),(R u56 Z1201 56),Z2382,Z3603⟩,⟨Z629,Z1641,Z2594,Z3926⟩,⟨Z791,(R u37 Z1876 37),Z2843,Z4053⟩⟩,⟨⟨Z284,Z1060,Z2185,Z3321⟩,⟨(R u26 Z456 26),(R u27 Z1358 27),Z2424,Z3663⟩,⟨Z665,Z1723,Z2677,Z3953⟩,⟨(R u18 (R u1 Z814 1) 18),(R u37 Z1908 37),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4112 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 (R u18 Z882 18) 26),Z2011,(R u57 Z3123 57)⟩,⟨(R u71 Z330 71),Z1129,Z2258,Z3424⟩,⟨(R Z544 u91 91),(R Z1497 u94 94),Z2486,Z3769⟩,⟨(R u7 Z723 7),Z1758,Z2753,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4135,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z969 u91 91),(R u57 Z2074 57),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z363 71),(R u71 Z1171 71),(R u101 Z2320 101),Z3505⟩,⟨(R Z595 u74 74),Z1581,Z2547,Z3896⟩,⟨Z762,Z1831,(R Z2803 u120 120),Z4004⟩⟩,⟨⟨⟨Z179,Z4161,Z179,Z179⟩,(R Z1022 u82 82),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3262⟩,⟨(R u65 Z430 65),Z1213,Z2389,Z3612⟩,⟨Z637,Z1652,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3938⟩,⟨Z797,(R u101 Z1890 101),(R Z2856 u120 120),Z4057⟩⟩,⟨⟨Z290,(R Z1075 u69 69),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u26 Z460 26),Z1437,Z2434,Z3670⟩,⟨(R Z674 u142 142),Z1728,(R (R Z2698 u120 120) u124 124),Z3959⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R u121 Z2938 121),(R Z4078 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4118,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z919 27),(R u56 Z2028 56),(R u121 Z3136 121)⟩,⟨Z334,(R u7 Z1139 7),Z2267,Z3441⟩,⟨Z548,Z1508,(R u57 Z2493 57),Z3811⟩,⟨(R u71 Z736 71),Z1773,(R u56 Z2766 56),Z3987⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,(R u18 Z982 18),(R u121 Z2093 121),Z3231⟩,⟨(R u71 Z368 71),Z1177,Z2333,Z3524⟩,⟨Z599,Z1589,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3908⟩,⟨Z773,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2810 56),Z4009⟩⟩,⟨⟨Z184,(R Z1044 u5 5),(R (R Z2164 u110 110) u122 122),Z3300⟩,⟨(R u26 Z446 26),Z1225,Z2408,Z3635⟩,⟨(R Z647 u69 69),(R Z1656 u94 94),Z2630,Z3944⟩,⟨Z801,(R u101 Z1896 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4063 u62 62)⟩⟩,⟨⟨(R Z296 u69 69),(R u18 Z1083 18),Z2205,Z3352⟩,⟨(R u27 Z496 27),Z1451,Z2444,Z3706⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1734 u33 33),(R u37 Z2706 37),(R Z3965 u32 32)⟩,⟨(R u18 Z865 18),(R u101 Z1938 101),(R u121 Z2942 121),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4102,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 (R u18 Z875 18) 26),(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1105,Z2221,Z3384⟩,⟨(R u27 Z505 27),(R (R Z1472 u25 25) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3750⟩,⟨(R u7 Z710 7),Z1751,(R u37 Z2716 37),Z3971⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4128 u62 62),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,(R u27 Z932 27),Z2055,(R u121 Z3144 121)⟩,⟨(R u7 Z341 7),(R u7 Z1149 7),Z2276,Z3469⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u27 Z1565 27),(R u121 Z2516 121),Z3823⟩,⟨(R u71 Z746 71),Z1813,Z2788,Z3992⟩⟩,⟨⟨⟨Z159,Z4148,Z159,Z159⟩,Z1005,(R u121 Z2109 121),Z3245⟩,⟨(R u1 Z389 1),Z1194,Z2347,Z3599⟩,⟨(R Z623 u5 5),Z1637,(R (R Z2591 u82 82) u122 122),Z3920⟩,⟨Z787,Z1868,Z2821,Z4016⟩⟩,⟨⟨Z190,Z1054,Z2170,Z3318⟩,⟨Z453,(R (R Z1282 u90 90) u91 91),Z2418,Z3649⟩,⟨Z659,(R u101 (R u65 Z1703 65) 101),Z2645,Z3950⟩,⟨Z808,Z1905,(R u57 Z2923 57),(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4107,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 (R u18 Z879 18) 26),(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57)⟩,⟨(R u71 Z322 71),(R Z1126 u94 94),Z2253,Z3390⟩,⟨Z523,(R Z1494 u94 94),(R Z2483 u110 110),Z3755⟩,⟨(R u7 Z719 7),Z1755,(R u101 Z2736 101),Z3975⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,Z947,Z2064,(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z360 u136 136),(R u71 Z1165 71),(R u37 Z2291 37),Z3488⟩,⟨Z590,(R u27 Z1571 27),(R u121 Z2529 121),Z3866⟩,⟨Z754,Z1819,Z2799,Z3998⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4156 u62 62),(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z1019 u82 82),Z2135,Z3259⟩,⟨(R (R Z410 u25 25) u137 137),(R Z1203 u32 32),Z2383,Z3604⟩,⟨Z631,Z1642,Z2606,Z3928⟩,⟨Z794,(R u37 Z1885 37),Z2847,Z4054⟩⟩,⟨⟨Z285,Z1064,Z2188,Z3322⟩,⟨(R u26 Z457 26),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2427,Z3665⟩,⟨Z668,Z1724,Z2683,Z3954⟩,⟨(R u18 (R u1 Z821 1) 18),(R u37 Z1910 37),(R u121 Z2935 121),(R Z4073 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 (R u18 Z884 18) 26),Z2022,(R u57 Z3124 57)⟩,⟨(R u71 Z331 71),(R u7 Z1132 7),Z2260,Z3425⟩,⟨(R Z545 u91 91),(R Z1498 u94 94),(R Z2487 u110 110),Z3771⟩,⟨(R u7 Z725 7),Z1760,(R u56 Z2754 56),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4138 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u57 Z2076 57),Z3211⟩,⟨(R u71 Z364 71),(R u71 Z1172 71),(R u101 Z2322 101),Z3506⟩,⟨(R Z596 u74 74),Z1582,(R u18 Z2548 18),Z3898⟩,⟨Z765,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2806,Z4005⟩⟩,⟨⟨⟨Z181,(R Z4167 u62 62),Z181,Z181⟩,Z1023,(R (R Z2142 u58 58) u170 170),Z3263⟩,⟨(R Z436 u74 74),Z1219,Z2392,Z3613⟩,⟨Z641,(R Z1653 u94 94),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3939⟩,⟨Z798,(R u101 Z1891 101),(R u56 Z2862 56),Z4058⟩⟩,⟨⟨Z291,Z1076,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨Z462,(R (R (R Z1444 u90 90) u91 91) u124 124),Z2435,Z3689⟩,⟨Z680,Z1729,(R (R Z2699 u120 120) u124 124),Z3960⟩,⟨(R u65 Z851 65),(R u101 Z1934 101),(R u121 Z2939 121),Z4080⟩⟩⟩,⟨⟨⟨⟨Z35,Z4119,Z35,Z35⟩,(R u27 Z922 27),Z2029,(R u121 Z3137 121)⟩,⟨(R u7 Z335 7),(R u7 Z1141 7),(R Z2270 u124 124),Z3443⟩,⟨Z551,(R u26 Z1517 26),(R u57 Z2497 57),Z3813⟩,⟨(R u71 Z739 71),(R (R Z1787 u3 3) u33 33),(R u56 Z2769 56),Z3988⟩⟩,⟨⟨⟨Z155,Z4142,Z155,Z155⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u121 Z2096 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z369 71),Z1182,Z2336,Z3545⟩,⟨Z602,Z1594,Z2573,(R Z3910 u32 32)⟩,⟨Z776,Z1858,(R u56 Z2811 56),Z4010⟩⟩,⟨⟨Z185,(R Z1046 u5 5),(R (R (R Z2166 u74 74) u110 110) u122 122),Z3306⟩,⟨Z447,(R Z1231 u120 120),Z2409,Z3641⟩,⟨(R Z651 u69 69),Z1657,Z2641,(R Z3945 u32 32)⟩,⟨Z802,(R u101 Z1898 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4064⟩⟩,⟨⟨(R Z298 u69 69),(R u18 Z1087 18),Z2217,Z3353⟩,⟨Z497,Z1457,Z2450,Z3742⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z1735 u33 33),(R u37 Z2708 37),Z3967⟩,⟨(R u26 (R u18 Z866 18) 26),(R u101 Z1941 101),(R u121 Z2943 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4104,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u18 Z876 18),(R u37 (R u7 Z1973 7) 37),(R u121 Z3039 121)⟩,⟨(R u71 Z319 71),Z1112,Z2222,Z3385⟩,⟨(R u27 Z509 27),(R (R Z1473 u25 25) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u7 Z713 7),Z1752,(R Z2722 u181 181),Z3972⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4129 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z935 27),(R Z2058 u120 120),(R u121 Z3149 121)⟩,⟨(R u7 Z342 7),(R u71 Z1158 71),(R u37 Z2278 37),Z3471⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u27 Z1566 27),(R u121 Z2519 121),Z3824⟩,⟨(R u71 Z748 71),Z1814,Z2796,Z3993⟩⟩,⟨⟨⟨Z160,(R Z4151 u62 62),Z160,Z160⟩,Z1015,Z2117,Z3246⟩,⟨(R u1 Z392 1),(R u56 Z1195 56),(R Z2353 u62 62),Z3601⟩,⟨(R Z625 u5 5),Z1638,(R (R Z2592 u82 82) u122 122),Z3922⟩,⟨Z788,Z1869,Z2824,(R Z4050 u32 32)⟩⟩,⟨⟨Z261,Z1056,Z2181,Z3319⟩,⟨(R u26 Z454 26),(R u26 (R u18 Z1305 18) 26),Z2420,Z3651⟩,⟨Z662,(R u101 (R u65 Z1704 65) 101),Z2646,Z3951⟩,⟨Z809,(R u37 Z1906 37),(R u57 Z2924 57),(R Z4070 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u18 Z880 18),(R u101 (R u71 Z1999 71) 101),(R u57 Z3117 57)⟩,⟨(R u71 Z327 71),(R (R Z1127 u82 82) u94 94),Z2254,Z3412⟩,⟨Z526,(R Z1495 u94 94),(R Z2484 u110 110),Z3756⟩,⟨(R u7 Z720 7),Z1756,(R u101 Z2742 101),(R Z3978 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4133,(R u65 Z68 65),(R u65 Z68 65)⟩,Z950,(R u57 Z2067 57),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨(R u71 Z361 71),(R u71 Z1167 71),(R Z2299 u173 173),Z3500⟩,⟨(R Z593 u74 74),(R u27 Z1572 27),(R u121 Z2532 121),Z3868⟩,⟨Z758,Z1822,(R Z2800 u120 120),Z4001⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4157,(R Z164 u3 3),(R Z164 u3 3)⟩,(R Z1020 u82 82),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3260⟩,⟨(R u65 Z424 65),Z1209,Z2385,Z3608⟩,⟨Z632,Z1650,Z2613,Z3930⟩,⟨Z795,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2850,Z4055⟩⟩,⟨⟨Z287,Z1067,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z458,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2430,Z3666⟩,⟨Z671,Z1726,Z2689,Z3955⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),(R u121 Z2936 121),(R Z4074 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z887 18),(R u56 Z2023 56),(R Z3129 u62 62)⟩,⟨(R u71 Z332 71),(R u7 Z1135 7),Z2262,Z3427⟩,⟨Z546,(R u26 Z1505 26),Z2488,Z3774⟩,⟨(R Z728 u143 143),Z1761,(R u56 Z2757 56),(R Z3984 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4139,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u18 Z971 18),(R u57 Z2080 57),Z3226⟩,⟨(R u71 Z366 71),(R u71 Z1174 71),(R Z2325 u110 110),Z3519⟩,⟨Z597,Z1583,(R u18 Z2551 18),Z3900⟩,⟨Z769,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2807 56),Z4007⟩⟩,⟨⟨Z182,Z1028,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3293⟩,⟨(R u26 Z443 26),Z1220,Z2401,Z3632⟩,⟨Z644,(R Z1654 u94 94),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3940⟩,⟨Z799,(R u101 Z1892 101),(R u56 Z2869 56),Z4059⟩⟩,⟨⟨Z293,(R u18 Z1077 18),Z2198,Z3328⟩,⟨Z493,Z1447,Z2437,Z3696⟩,⟨(R (R Z699 u74 74) u94 94),Z1730,Z2700,Z3961⟩,⟨(R u65 Z856 65),(R u101 Z1935 101),(R u121 Z2940 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4121,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,(R u56 Z2030 56),(R u121 Z3138 121)⟩,⟨(R u7 Z338 7),(R u7 Z1145 7),(R Z2273 u124 124),Z3445⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1524 u32 32) u62 62),(R u57 Z2499 57),Z3817⟩,⟨(R u71 Z740 71),(R (R Z1788 u3 3) u33 33),(R Z2778 u62 62),Z3989⟩⟩,⟨⟨⟨Z156,(R Z4145 u62 62),Z156,Z156⟩,Z1002,(R u121 Z2100 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z370 71),Z1183,Z2340,Z3547⟩,⟨Z605,Z1595,Z2579,Z3914⟩,⟨(R Z779 u32 32),Z1864,(R u56 Z2813 56),Z4011⟩⟩,⟨⟨Z186,Z1050,(R (R Z2167 u74 74) u122 122),(R (R Z3311 u120 120) u124 124)⟩,⟨(R u26 Z450 26),(R Z1233 u120 120),Z2411,Z3644⟩,⟨Z652,(R Z1658 u94 94),Z2642,Z3947⟩,⟨Z803,(R u101 Z1899 101),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4066 u32 32)⟩⟩,⟨⟨(R u7 Z304 7),(R u18 Z1089 18),Z2218,Z3359⟩,⟨(R u27 Z499 27),(R (R Z1468 u25 25) u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3743⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z1737 u33 33),(R u37 Z2710 37),Z3968⟩,⟨(R u18 Z868 18),(R Z1957 u110 110),(R u121 Z2944 121),Z4092⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477327 ok2477327)
