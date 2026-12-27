import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (lf 97926681079912863791333380) (lf 9076870068535266394310)) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (lf 103915460059301) (lf 15906513101) (lf 1957999)) (node (node (lf 117108525670533) (lf 92369446043676) (lf 117108525670533) (lf 117108525670533)) (lf 12550824099) (lf 122610110881991) (lf 16846250171)) (node (node (lf 14966595743) (lf 13087752250) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 6510338139) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 56628003282983) (lf 16644882534) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 7047028777)) (node (node (lf 2214731785) (lf 11274616839) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 5436448841) (lf 7449747505)) (node (node (lf 10268893321) (lf 138548935098396) (lf 10268893321) (lf 10268893321)) (lf 3422871575) (lf 136903762043093) (lf 25636585582)) (node (node (lf 10625612834976808796176) (lf 116561118134336) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139101174472885) (lf 1585320401457315872) (lf 3522857))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (lf 57727649128487) (lf 119310502125765) (lf 7449960491)) (node (node (lf 1812127763) (lf 14227767303) (lf 1812127763) (lf 1812127763)) (lf 4362477615) (lf 5839151123) (lf 2023651)) (node (node (lf 120409073885339) (lf 138549740404776) (lf 120409073885339) (lf 120409073885339)) (lf 136352328220840) (lf 9150593986187843240136) (lf 3293443)) (node (node (lf 2885984291) (lf 15301640259) (lf 2885984291) (lf 2885984291)) (lf 1441187618913386528) (lf 106993846205060452603936802) (lf 3359031))) (node (node (node (lf 110511187435657) (lf 3408241) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431523) (lf 1794253) (lf 8389501005)) (node (node (lf 46732801122309) (lf 11543969836) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 14564368595) (lf 17249018089)) (node (node (lf 10805813403) (lf 102266661453876) (lf 10805813403) (lf 10805813403)) (lf 35738222026805) (lf 16980336797) (lf 3211535)) (node (node (lf 29140078370853) (lf 138551887888456) (lf 29140078370853) (lf 29140078370853)) (lf 811075) (lf 1062977070778040516) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (lf 117111478853765) (lf 9076870068535266164902)) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (lf 130303739076749) (lf 1941709) (lf 7449927727)) (node (node (lf 1237015) (lf 105563585773596) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 9076770979996205891734) (lf 1711436586065690684)) (node (node (lf 12819095703) (lf 116560715481146) (lf 12819095703) (lf 12819095703)) (lf 95509714816837451367415836) (lf 6376087639) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3227993) (lf 4630814725) (lf 4630814725)) (lf 6912598055) (lf 8486430125394151096454) (lf 136904835915977)) (node (node (lf 5436088337) (lf 12080021511) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 6510223433) (lf 1657385143260479536)) (node (node (lf 14563877001) (lf 105564391079976) (lf 14563877001) (lf 14563877001)) (lf 20804059158) (lf 136903762043081) (lf 141304224751809)) (node (node (lf 123705863954585) (lf 126456722931776) (lf 123705863954585) (lf 123705863954585)) (lf 103915996946589) (lf 17248821471) (lf 3326251))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (lf 10920940888539839889416) (lf 128107668906183) (lf 15906726059)) (node (node (lf 12013707411) (lf 15033171975) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 14698602707) (lf 2056403)) (node (node (lf 981886983952621714) (lf 11543273516) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104750433446281242) (lf 1827035) (lf 3416479)) (node (node (lf 11476967587) (lf 2031683) (lf 11476967587) (lf 11476967587)) (lf 175926222913568) (lf 15772475619) (lf 3506487))) (node (node (node (lf 7379454313395251101828) (lf 3506545) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167055019) (lf 1794243) (lf 68726792429613)) (node (node (lf 99516071190675) (lf 1245251) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 117112149942421) (lf 2056315)) (node (node (lf 10537312397) (lf 109963242962996) (lf 10537312397) (lf 10537312397)) (lf 33539064504365) (lf 16980385997) (lf 3326223)) (node (node (lf 55528894308389) (lf 15033172047) (lf 55528894308389) (lf 55528894308389)) (lf 1859779) (lf 1062977070777794724) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 138552827412566) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 125908377182341) (lf 57731273498697)) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 8707709974640019669132) (lf 778319) (lf 131407411994799)) (node (node (lf 87421443301523) (lf 10469629980) (lf 87421443301523) (lf 87421443301523)) (lf 1387137825643986964) (lf 53332287348821) (lf 141304224768237)) (node (node (lf 1318945) (lf 126456320278586) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 1008928926708973774) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 127005338427555) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 11879456905) (lf 12885426183) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 101553310987325458780586000) (lf 1007715)) (node (node (lf 32437539397651) (lf 11274936360) (lf 32437539397651) (lf 32437539397651)) (lf 12148088985) (lf 136904298930389) (lf 141304157438144)) (node (node (lf 106113677893777) (lf 13423370312) (lf 106113677893777) (lf 106113677893777)) (lf 7084401006900703232156) (lf 17248821409) (lf 3522861))) (node (node (node (lf 1122313) (lf 3359079) (lf 1122313) (lf 1122313)) (lf 15637749925) (lf 8560262138234951729288) (lf 7315742821)) (node (node (lf 7748434236364146507923) (lf 15435874311) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477609) (lf 1744981) (lf 1728691)) (node (node (lf 33537319477275) (lf 13892943916) (lf 33537319477275) (lf 33537319477275)) (lf 102816351084699) (lf 14967070931) (lf 3514795)) (node (node (lf 12013854883) (lf 13422420040) (lf 12013854883) (lf 12013854883)) (lf 17248559295) (lf 59930430971973) (lf 3440955))) (node (node (node (lf 42333143965709) (lf 3424627) (lf 42333143965709) (lf 42333143965709)) (lf 1417261) (lf 1679437) (lf 139104127639725)) (node (node (lf 117110136283283) (lf 1695896) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 52232775720983) (lf 8389615675)) (node (node (lf 2214846487) (lf 117659824472116) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 14295867549) (lf 3277077)) (node (node (lf 55528894275589) (lf 15435874383) (lf 55528894275589) (lf 55528894275589)) (lf 55531042054213) (lf 61029808136231) (lf 3227975)))) (node (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 25841275035683) (lf 138553498501216) (lf 25841275035683) (lf 25841275035683)) (lf 8412670172895966150788) (lf 57731273269289)) (node (node (lf 1187857) (lf 1245191) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 1827023) (lf 7449976913)) (node (node (lf 963857191877664902) (lf 123155772080156) (lf 963857191877664902) (lf 963857191877664902)) (lf 12148170917) (lf 1549287205854937160) (lf 16980484285)) (node (node (lf 35736342732817) (lf 13087801408) (lf 35736342732817) (lf 35736342732817)) (lf 103916399599773) (lf 53332690018337) (lf 3408169))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 99135754491495030974873608) (lf 1117020816129196200)) (node (node (lf 7674638256168252833928) (lf 13422362631) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 1728595) (lf 811059)) (node (node (lf 10404369013426501148690) (lf 123156577386536) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711688361) (lf 136904298930377) (lf 3195139)) (node (node (lf 123708011454617) (lf 14362001475) (lf 123708011454617) (lf 123708011454617)) (lf 105565935583390) (lf 7181475939) (lf 3424565))) (node (node (node (lf 9740205138888510980100) (lf 3506535) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 32438613270563) (lf 876635) (lf 59930565189677)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 97318524526761) (lf 1531272257522515988) (lf 16577781975)) (node (node (lf 10478020867438799962132) (lf 125355869110316) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 9224227824150620029082) (lf 16980386011) (lf 3227913)) (node (node (lf 29139809902627) (lf 123158724870216) (lf 29139809902627) (lf 29139809902627)) (lf 9445602264933595480224) (lf 13134550210374361710628) (lf 3326269))) (node (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 90673421184014633310388236) (lf 5167947789) (lf 139104127393965)) (node (node (lf 99516071190661) (lf 15302066276) (lf 99516071190661) (lf 99516071190661)) (lf 3959840803) (lf 52232641372183) (lf 8255135803)) (node (node (lf 6375596055) (lf 16644472884) (lf 6375596055) (lf 6375596055)) (lf 35738221912093) (lf 1008926177527169180) (lf 3326231)) (node (node (lf 99517413499043) (lf 16912449615) (lf 99517413499043) (lf 99517413499043)) (lf 46734412128261) (lf 13208364209916567142438) (lf 3424585))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244363) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 126458065109076) (lf 125906229469349) (lf 125906229469349)) (lf 125907840344261) (lf 9076870068535266394278)) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (lf 95119232770189) (lf 1679557) (lf 909419)) (node (node (lf 117110136348821) (lf 94568469331996) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 9076798002144061571270) (lf 16846119099)) (node (node (lf 10671579287) (lf 109963645616186) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 6510338135) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3490135) (lf 2483134469) (lf 2483134469)) (node (lf 6912548903) (lf 138553901154406) (lf 6912548903) (lf 6912548903)) (lf 98531217821735768159698950) (lf 136904835916005)) (node (node (lf 3288473609) (lf 11275395112) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 6510223437) (lf 7315726417)) (node (node (lf 14563877015) (lf 94569274638376) (lf 14563877015) (lf 14563877015)) (lf 20804157478) (lf 119311441764505) (lf 25636585566)) (node (node (lf 10625756950164884652048) (lf 117660629778496) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557073053) (lf 1585320401457250336) (lf 3195179))) (node (node (node (lf 188423) (lf 3228003) (lf 188423) (lf 188423)) (lf 26940786647049) (lf 128106595147973) (lf 16040960235)) (node (node (lf 5570224147) (lf 14228185172) (lf 5570224147) (lf 5570224147)) (lf 35737416605737) (lf 14430150867) (lf 2023635)) (node (node (lf 102815008776339) (lf 98967589650476) (lf 102815008776339) (lf 102815008776339)) (lf 136351522816152) (lf 1794139) (lf 3326211)) (node (node (lf 2886000675) (lf 15302418532) (lf 2886000675) (lf 2886000675)) (lf 175926223011888) (lf 15504023779) (lf 3408183))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 1925325) (lf 8389500973)) (node (node (lf 10182836931262867980292) (lf 12080840756) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 864788446912544936) (lf 119311307530437) (lf 17249018073)) (node (node (lf 10537361557) (lf 105565196386356) (lf 10537361557) (lf 10537361557)) (lf 35738222026797) (lf 15101239501) (lf 3244303)) (node (node (lf 24741763391493) (lf 14227767375) (lf 24741763391493) (lf 24741763391493)) (lf 1614019) (lf 1062977070778040484) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (lf 125907571875973) (lf 9076870067985174806694)) (node (node (lf 385031) (lf 3359103) (lf 385031) (lf 385031)) (lf 6936768500368374268044) (lf 1679501) (lf 909359)) (node (node (lf 5838659603) (lf 10469531676) (lf 5838659603) (lf 5838659603)) (lf 11363464594523139899412) (lf 9076798002144061472918) (lf 208915598884924)) (node (node (lf 14966579351) (lf 117660227125306) (lf 14966579351) (lf 14966579351)) (lf 106115557187765) (lf 6376054815) (lf 3178785))) (node (node (node (lf 78582687194285503361908741) (lf 3359067) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 136904835915945)) (node (node (lf 5436219409) (lf 12080701492) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 53331750363153) (lf 1657385143260282928)) (node (node (lf 7969714099905612644488) (lf 11274838056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953493673) (lf 119311441666201) (lf 141304224555201)) (node (node (lf 88521223381137) (lf 16644571200) (lf 88521223381137) (lf 88521223381137)) (lf 139100905971885) (lf 141302345490593) (lf 3391789))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (lf 10920940892388331929608) (lf 8560262142083443769540) (lf 16040943787)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 4362477613) (lf 14430134419) (lf 2056371)) (node (node (lf 1286173) (lf 13087637548) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 1794259) (lf 3449251)) (node (node (lf 12013838499) (lf 2031811) (lf 12013838499) (lf 12013838499)) (lf 1441187618913386528) (lf 15504007331) (lf 3522871))) (node (node (node (lf 7379454317793297612932) (lf 3539313) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 129205167022243) (lf 1925315) (lf 59930162339885)) (node (node (lf 117108257235091) (lf 1597592) (lf 117108257235091) (lf 117108257235091)) (lf 434227) (lf 14295802005) (lf 1024123)) (node (node (lf 6936696433977169445004) (lf 12080242740) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33539064504349) (lf 15101173917) (lf 3457297)) (node (node (lf 55528088969221) (lf 15034081376) (lf 55528088969221) (lf 55528088969221)) (lf 1613893) (lf 1892455) (lf 3178821)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 125359358771296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670172896167502018) (lf 57731273498665)) (node (node (lf 1433759) (lf 3473791) (lf 1433759) (lf 1433759)) (lf 8707709976289488437388) (lf 909391) (lf 131407344681134)) (node (node (lf 118207768879251) (lf 13892812828) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 48934106603593) (lf 17249050875)) (node (node (lf 35736342749213) (lf 16644522042) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665325) (lf 1008928926708908190) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (lf 783718705347707014) (lf 44535120437257) (lf 128108474212521)) (node (node (lf 14026940553) (lf 12886007872) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 123709085524113) (lf 1007699)) (node (node (lf 50031738724379) (lf 13892911144) (lf 50031738724379) (lf 50031738724379)) (lf 16711590057) (lf 136903762026697) (lf 141303889002688)) (node (node (lf 123705863938193) (lf 1597519) (lf 123705863938193) (lf 123705863938193)) (lf 106115691405487) (lf 9445746397715736690848) (lf 3211569))) (node (node (node (lf 22541129293829) (lf 3408231) (lf 22541129293829) (lf 22541129293829)) (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 8389501035)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 3288670225) (lf 46734814781461) (lf 1126035161941164210)) (node (node (lf 15944730714125) (lf 116559775957036) (lf 15944730714125) (lf 15944730714125)) (lf 138001260044443) (lf 14967070875) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 13893173320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 141300197744817) (lf 59930162274341) (lf 3522875))) (node (node (node (lf 24740957888517) (lf 3539315) (lf 24740957888517) (lf 24740957888517)) (lf 59927477755949) (lf 5436448837) (lf 139104127590605)) (node (node (lf 86321931657349) (lf 14228324436) (lf 86321931657349) (lf 86321931657349)) (lf 483379) (lf 48934106488855) (lf 1007723)) (node (node (lf 6375612447) (lf 123157382692916) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 16980287645) (lf 3211543)) (node (node (lf 88255274378863047984037892) (lf 15436734566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734143692805) (lf 13208364209916567371846) (lf 3342663)))) (node (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 2751782947) (lf 126459138850916) (lf 2751782947) (lf 2751782947)) (lf 1630279) (lf 7047258185)) (node (node (lf 1140957193) (lf 1245319) (lf 1140957193) (lf 1140957193)) (lf 7449485359) (lf 1958095) (lf 7449976881)) (node (node (lf 963857191810515078) (lf 125354795368476) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148170901) (lf 1549291054346977352) (lf 1153060609606910140)) (node (node (lf 53328528777233) (lf 109964048269376) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021037) (lf 53332689952801) (lf 3424553))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 99135754527523827993837576) (lf 1117020815994978472)) (node (node (lf 1204243) (lf 13422878792) (lf 1204243) (lf 1204243)) (lf 3288719405) (lf 5839167571) (lf 679987)) (node (node (lf 102815008792731) (lf 125355600674856) (lf 102815008792731) (lf 102815008792731)) (lf 16711688345) (lf 123709622395033) (lf 3227907)) (node (node (lf 8264866511433774596240) (lf 14362894422) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105565935485086) (lf 6778806307) (lf 3473717))) (node (node (node (lf 84122371432581) (lf 3539303) (lf 84122371432581) (lf 84122371432581)) (lf 10994736874783114616866) (lf 12175328519692063703106) (lf 8389501029)) (node (node (lf 29139004465157) (lf 16912539772) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783085) (lf 12544182333624451366932) (lf 17249018103)) (node (node (lf 10478020867438799962124) (lf 126455380754476) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 9224227824150619963546) (lf 15101288605) (lf 3326217)) (node (node (lf 55528088969251) (lf 125357748158536) (lf 55528088969251) (lf 55528088969251)) (lf 565315) (lf 13134568224772871192612) (lf 3350935))) (node (node (node (lf 86321394720901) (lf 3219847) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307651596) (lf 12249124497688531337228) (lf 1135037413930598604)) (node (node (lf 117108257235077) (lf 15436284006) (lf 117108257235077) (lf 117108257235077)) (lf 12550840499) (lf 12617996333166656897094) (lf 16980599019)) (node (node (lf 10551960966121102983190) (lf 138550545711156) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 68723839311917) (lf 1135030266031079580) (lf 3195163)) (node (node (lf 125905692565667) (lf 16913129596) (lf 125905692565667) (lf 125905692565667)) (lf 55530505150469) (lf 135805726957799) (lf 3457353))))) (node (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 16644735060) (lf 125905424130181) (lf 125905424130181)) (lf 112713432342661) (lf 8781695141208057757862)) (node (node (lf 918820095555379332) (lf 3473789) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739125925) (lf 15906480325) (lf 7449960495)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (lf 837768498751226002) (lf 8191327264458147414166) (lf 2072701)) (node (node (lf 12819095707) (lf 12482895930) (lf 12819095707) (lf 12819095707)) (lf 68723570745373) (lf 53332690001951) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3539287) (lf 2483200005) (lf 2483200005)) (node (lf 3154436131) (lf 16913465468) (lf 3154436131) (lf 3154436131)) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 5435957257) (lf 11543085063) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 53331750395921) (lf 7315529777)) (node (node (lf 14563877013) (lf 98967321215016) (lf 14563877013) (lf 14563877013)) (lf 20804157462) (lf 136904298930391) (lf 25636487262)) (node (node (lf 88521357631641) (lf 123158187999296) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472877) (lf 12986944728738332016672) (lf 3244331))) (node (node (node (lf 319495) (lf 3342691) (lf 319495) (lf 319495)) (lf 10920940892388331929636) (lf 110514274869385) (lf 15906726115)) (node (node (lf 10134659219) (lf 14362001415) (lf 10134659219) (lf 10134659219)) (lf 26941055115281) (lf 14698586323) (lf 2023603)) (node (node (lf 120409073868947) (lf 102266124582956) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 6376087579) (lf 3350935)) (node (node (lf 6644097059) (lf 15435874371) (lf 6644097059) (lf 6644097059)) (lf 175926223011872) (lf 15772459235) (lf 3424567))) (node (node (node (lf 6198790635083801870468) (lf 3457393) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167038635) (lf 1794255) (lf 7315497005)) (node (node (lf 10182981046450943836164) (lf 12483493946) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 864788446912512144) (lf 14295916741) (lf 16712016089)) (node (node (lf 10537361549) (lf 12080144436) (lf 10537361549) (lf 10537361549)) (lf 35738222026781) (lf 16980386005) (lf 3260687)) (node (node (lf 55528357437477) (lf 14228774996) (lf 55528357437477) (lf 55528357437477)) (lf 1630403) (lf 1044961022799544484) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (lf 125908377247941) (lf 1908841)) (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486564) (lf 663631) (lf 7449960551)) (node (node (lf 5838725143) (lf 13087506460) (lf 5838725143) (lf 5838725143)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 1711436586065690684)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (lf 106115557187757) (lf 105784551419033653416149022) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (lf 96218610196643) (lf 1646665) (lf 128108608430249)) (node (node (lf 82209907429036952849055752) (lf 12482723847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452267) (lf 5436416017) (lf 1657385142991847472)) (node (node (lf 1269787) (lf 13087604776) (lf 1269787) (lf 1269787)) (lf 12953493657) (lf 136903762043033) (lf 141303956119745)) (node (node (lf 106113677893785) (lf 138551351017536) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 17248821465) (lf 3440941))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 9224444023324234498218)) (node (node (lf 12013723795) (lf 15301640199) (lf 12013723795) (lf 12013723795)) (lf 3288702993) (lf 14698569875) (lf 1859795)) (node (node (lf 18143888236565) (lf 109962706092076) (lf 18143888236565) (lf 18143888236565)) (lf 105015911211163) (lf 2056411) (lf 3482023)) (node (node (lf 15235063971) (lf 16912449603) (lf 15235063971) (lf 15235063971)) (lf 12953575601) (lf 15772442787) (lf 3359035))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (lf 1053937981860438178) (lf 1925339) (lf 139104127639781)) (node (node (lf 99516339626131) (lf 13423018056) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 972894631594852500) (lf 8389615723)) (node (node (lf 1302559) (lf 13893009460) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 16980385949) (lf 3178773)) (node (node (lf 29140078338053) (lf 15301640271) (lf 29140078338053) (lf 29140078338053)) (lf 46734412161093) (lf 61029808365607) (lf 3227973)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 126458870415456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7822338331541218279556) (lf 7047274569)) (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 1712335) (lf 131407076245678)) (node (node (lf 118208171548823) (lf 116558702215196) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136010772) (lf 53332287348809) (lf 17249050861)) (node (node (lf 53328528793629) (lf 138550948364346) (lf 53328528793629) (lf 53328528793629)) (lf 103916399665309) (lf 1843297) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3375457) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 48933166948361) (lf 136904835670185)) (node (node (lf 11879587985) (lf 1597447) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 1008921229322191048) (lf 1007667)) (node (node (lf 50031738740763) (lf 116559507521576) (lf 50031738740763) (lf 50031738740763)) (lf 16711590041) (lf 119311307448473) (lf 3162371)) (node (node (lf 123708011454621) (lf 14227767363) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 1859683) (lf 3375413))) (node (node (node (lf 40134925950981) (lf 3424615) (lf 40134925950981) (lf 40134925950981)) (lf 1400875) (lf 8560262142083443753096) (lf 7315742765)) (node (node (lf 29139004465171) (lf 2031623) (lf 29139004465171) (lf 29139004465171)) (lf 4362477585) (lf 48933972254741) (lf 16712130791)) (node (node (lf 33537319477269) (lf 117659287601196) (lf 33537319477269) (lf 33537319477269)) (lf 7010609527555859234970) (lf 14698569883) (lf 3383707)) (node (node (lf 1351717) (lf 116561655005256) (lf 1351717) (lf 1351717)) (lf 17248559293) (lf 13134568226422340206660) (lf 3195197))) (node (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (lf 90671650296583557193433100) (lf 5436448781) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 14362542166) (lf 99516339658901) (lf 99516339658901)) (lf 417827) (lf 52232641470487) (lf 1007707)) (node (node (lf 2080595991) (lf 125356405981236) (lf 2080595991) (lf 2080595991)) (lf 35738221977629) (lf 16980222109) (lf 3227927)) (node (node (lf 95119098552483) (lf 2031695) (lf 95119098552483) (lf 95119098552483)) (lf 55530236715013) (lf 13208364209916567371814) (lf 3375433)))) (node (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 56627600613411) (lf 16644866148) (lf 56627600613411) (lf 56627600613411)) (lf 56630687899719) (lf 7047258153)) (node (node (lf 2214731789) (lf 10469212167) (lf 2214731789) (lf 2214731789)) (lf 3154468903) (lf 1712209) (lf 7449944145)) (node (node (lf 10268893333) (lf 126454307012636) (lf 10268893333) (lf 10268893333)) (lf 12148056213) (lf 123709622509781) (lf 8255299679)) (node (node (lf 53330676293661) (lf 12885549120) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 53332287299617) (lf 3457321))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 57727112241189) (lf 99135754527527676485877768) (lf 1925227)) (node (node (lf 1543675923) (lf 1105999) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 6107603027) (lf 1666398938913718322)) (node (node (lf 102814874558611) (lf 126455112319016) (lf 102814874558611) (lf 102814874558611)) (lf 16711491737) (lf 136904298930329) (lf 3252619)) (node (node (lf 1335331) (lf 15033172035) (lf 1335331) (lf 1335331)) (lf 1581121) (lf 7181492323) (lf 3506485))) (node (node (node (lf 92919001325701) (lf 3285391) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318601250) (lf 1695949) (lf 7315693645)) (node (node (lf 46731190509573) (lf 10470227996) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 1531270608053633044) (lf 16712130793)) (node (node (lf 10478020867438799912972) (lf 16644407340) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 9224218816401005428890) (lf 16980336853) (lf 3178765)) (node (node (lf 29140078338083) (lf 126457259802696) (lf 29140078338083) (lf 29140078338083)) (lf 581699) (lf 13134568226422339960868) (lf 3375425))) (node (node (node (lf 95117487743109) (lf 3375485) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307602444) (lf 14027432133) (lf 1067481769849749676)) (node (node (lf 117110136316053) (lf 2031768) (lf 117110136316053) (lf 117110136316053)) (lf 12148170915) (lf 12617996333166656897046) (lf 16980599003)) (node (node (lf 10805829783) (lf 105565599039546) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 1826911) (lf 3244315)) (node (node (lf 125906229436579) (lf 117661971955796) (lf 125906229436579) (lf 125906229436579)) (lf 55531042021381) (lf 131407277777095) (lf 3490121))))) (node (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 138552693194836) (lf 99517413499013) (lf 99517413499013)) (lf 125908377215173) (lf 9076843046387410583718)) (node (node (lf 918828891648401540) (lf 3506557) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577765) (lf 13758931085) (lf 909415)) (node (node (lf 7822230218758660702340) (lf 102265050841116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1482805) (lf 9076798002144061571222) (lf 208915598884972)) (node (node (lf 14966579355) (lf 13893058618) (lf 14966579355) (lf 14966579355)) (lf 95509714830349899919622172) (lf 6510338079) (lf 3359007))) (node (node (node (lf 4630683653) (lf 3211609) (lf 4630683653) (lf 4630683653)) (lf 6912532515) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 3288604689) (lf 11543830572) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 5436448785) (lf 1657385143260479568)) (node (node (lf 14563942553) (lf 102265856147496) (lf 14563942553) (lf 14563942553)) (lf 170427658059798) (lf 123709622509721) (lf 141304224751841)) (node (node (lf 106113677910173) (lf 125357211287616) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472861) (lf 1585320401054597152) (lf 3309867))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (lf 89464347790445215167578120) (lf 128107132035271) (lf 16846266603)) (node (node (lf 10403094675) (lf 14362402902) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 14295916691) (lf 2056419)) (node (node (lf 981871590655615122) (lf 105564659515436) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104750433446281258) (lf 12765696389844703002650) (lf 3391749)) (node (node (lf 11208532131) (lf 15436636262) (lf 11208532131) (lf 11208532131)) (lf 1441187618913386528) (lf 15369789603) (lf 3473719))) (node (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 1925327) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 12886147136) (lf 86321931657363) (lf 86321931657363)) (lf 864788446778294416) (lf 14295916693) (lf 1153058410315186392)) (node (node (lf 12684894365) (lf 13087703092) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 15101239453) (lf 3293455)) (node (node (lf 29139809902597) (lf 14362001487) (lf 29139809902597) (lf 29139809902597)) (lf 1728707) (lf 1062975421309026468) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 16644751446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 117111747289221) (lf 7047274597)) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (lf 8707709976289488486540) (lf 647239) (lf 7449927727)) (node (node (lf 10256777031044682629126) (lf 109961632350236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1387141674136125460) (lf 1777753) (lf 208915598770236)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 123710025195735) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 44535120453701) (lf 136904835899593)) (node (node (lf 11879456909) (lf 12483354682) (lf 11879456909) (lf 11879456909)) (lf 12819226791) (lf 6510223377) (lf 1657384043480219696)) (node (node (lf 32437673631771) (lf 109962437656616) (lf 32437673631771) (lf 32437673631771)) (lf 16711688373) (lf 123709622493385) (lf 141304157634784)) (node (node (lf 123705863938201) (lf 13422362691) (lf 123705863938201) (lf 123705863938201)) (lf 139100905906333) (lf 17248821457) (lf 3457325))) (node (node (node (lf 1630343) (lf 3539301) (lf 1630343) (lf 1630343)) (lf 11879653543) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 12013756563) (lf 15301927012) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 18143888236557) (lf 11543371820) (lf 18143888236557) (lf 18143888236557)) (lf 138001528610971) (lf 1794203) (lf 3490053)) (node (node (lf 11476983971) (lf 16913031292) (lf 11476983971) (lf 11476983971)) (lf 12953575585) (lf 1876069) (lf 3391803))) (node (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 1053944579064422562) (lf 1053962173398220994) (lf 130307900350637)) (node (node (lf 117108525670547) (lf 1245263) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 1761367) (lf 8389615707)) (node (node (lf 2214846491) (lf 116560312827956) (lf 2214846491) (lf 2214846491)) (lf 33539064438813) (lf 16980287693) (lf 3195157)) (node (node (lf 55528894341157) (lf 15302516836) (lf 55528894341157) (lf 55528894341157)) (lf 55530505183301) (lf 56631493189671) (lf 3211591)))) (node (node (node (node (lf 873787397950718084) (lf 3473749) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 16644833376) (lf 1368103) (lf 1368103)) (lf 8412634141899923931268) (lf 7047274537)) (node (node (lf 927837191354318982) (lf 3539327) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719403) (lf 1695943) (lf 7449976937)) (node (node (lf 711652314142883974) (lf 117658213859356) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685058227) (lf 53332287332425) (lf 17249050813)) (node (node (lf 53330676293663) (lf 12885450816) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021045) (lf 53332690018385) (lf 3375401))) (node (node (node (lf 13221601413) (lf 3408225) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 99135754527527676485877828) (lf 1049465172316979368)) (node (node (lf 14027202705) (lf 1597575) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 1008921229322190992) (lf 811091)) (node (node (lf 10404368998033204142098) (lf 117659019165736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953395353) (lf 136903762026649) (lf 3187075)) (node (node (lf 123705863905425) (lf 14228676692) (lf 123705863905425) (lf 123705863905425)) (lf 105565935583406) (lf 6913040483) (lf 3391797))) (node (node (node (lf 40134926016521) (lf 3457383) (lf 40134926016521) (lf 40134926016521)) (lf 32438747504683) (lf 876621) (lf 68726792478821)) (node (node (lf 46731190509587) (lf 2031751) (lf 46731190509587) (lf 46731190509587)) (lf 91880723694654925561987088) (lf 1531272257522516036) (lf 16712130775)) (node (node (lf 10477894764999764770828) (lf 123156845821996) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9224227824150620029098) (lf 15101288661) (lf 3211529)) (node (node (lf 24741763391523) (lf 117661166649416) (lf 24741763391523) (lf 24741763391523)) (lf 17248559281) (lf 13134568226422340206628) (lf 3244349))) (node (node (node (lf 9887652997286160605188) (lf 3449251) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 90673421238059478307651620) (lf 7315497029) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 15033630816) (lf 117108525703317) (lf 117108525703317)) (lf 417811) (lf 47834326425623) (lf 1007675)) (node (node (lf 6375596059) (lf 126455917625396) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 1135030266031145164) (lf 3277079)) (node (node (lf 125905424130211) (lf 2031823) (lf 125905424130211) (lf 125905424130211)) (lf 55531042086981) (lf 13208337187768711561254) (lf 3408201)))) (node (node (node (node (lf 4630585349) (lf 3408215) (lf 4630585349) (lf 4630585349)) (node (lf 3154452519) (lf 138553766936676) (lf 3154452519) (lf 3154452519)) (lf 98530627489893313900199942) (lf 57731139051561)) (node (node (lf 5435957261) (lf 10470088732) (lf 5435957261) (lf 5435957261)) (lf 7449468971) (lf 53331750395977) (lf 7449944113)) (node (node (lf 10805780631) (lf 16644276252) (lf 10805780631) (lf 10805780631)) (lf 846776247694688404) (lf 119311441764553) (lf 210014909087838)) (node (node (lf 53330676293649) (lf 13893107776) (lf 53330676293649) (lf 53330676293649)) (lf 106115557138589) (lf 1585320401457315920) (lf 3506473))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (lf 26940786663433) (lf 99135754527527676485861384) (lf 7449976939)) (node (node (lf 3422724115) (lf 1695879) (lf 3422724115) (lf 3422724115)) (lf 3288719401) (lf 5704933395) (lf 2056439)) (node (node (lf 120407060603027) (lf 16644374568) (lf 120407060603027) (lf 120407060603027)) (lf 105565197238424) (lf 136903761928345) (lf 3260675)) (node (node (lf 2617548835) (lf 15033983072) (lf 2617548835) (lf 2617548835)) (lf 35738221944865) (lf 6913024035) (lf 3522869))) (node (node (node (lf 110511187370117) (lf 3375473) (lf 110511187370117) (lf 110511187370117)) (lf 102816082665643) (lf 1679555) (lf 7315693613)) (node (node (lf 46732801187861) (lf 11275534376) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 1531272257522401300) (lf 16712130777)) (node (node (lf 88521223397517) (lf 138550008840236) (lf 88521223397517) (lf 88521223397517)) (lf 1548349) (lf 14698586269) (lf 3162383)) (node (node (lf 55528894275619) (lf 16644636744) (lf 55528894275619) (lf 55528894275619)) (lf 680003) (lf 130307766132901) (lf 3408193))) (node (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 1712333) (lf 1135037413930401964)) (node (node (lf 99516339626117) (lf 16912679036) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 119311441748167) (lf 16980598971)) (node (node (lf 12819112095) (lf 12482797626) (lf 12819112095) (lf 12819112095)) (lf 33538661785629) (lf 53332690034775) (lf 3277083)) (node (node (lf 95119098552453) (lf 123159530176596) (lf 95119098552453) (lf 95119098552453)) (lf 97926090784102505085681668) (lf 128108608413863) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f4613081d2979f1bac391473590f21cd400147ed90ea1fb23acc8750eb12b9e21b84fb042a1fd2410cae710412f361878bcb95121362403c80708b50e4e17d8393063d2f260f4861d04992f1e2db861316da2e6c2eb4bc585da0d841874bc385d60c9a5e0c4ab08792bfe1b68afe977f1ad45dec6b90e1a21342eb4bbb85d62d925dcc1e916312ede1b68a7097330fc45cc4bb586221e7635d84d88f0b1e143ce4bb3966613625d8c70915521aba5d7c6310bc92eb617082db012d2be62ea884d95f221325d5c65b0e111d863b0808c975316dc2f94ba794aa0c4a5d2c7e10f8a2de25d1c6290dcd1d363a6879c9743044c068479b90ee1e6a5cfc209063d296652c87f8973b12a42d348039006116a5cdc8490f312e662db85d4972f0fc430d85dc972b037c5c84b938bb21adc26d4b918a2e2e42572c3f115c92e461f884de971f08042f14b8d8a722e2e31786e69713189c2f14b87881a179a5c2c3630785292e2e28a4a8e971ee43dd874b0e9a220c4268b6e970714b455c4b818d02106c30541b786d206da5bfc39b04ca0a420dbc2ed14f906a60d481b696fb170c36c84250c4a181a5bdc6d50c522d125bcc22306452dde30685d50bba16dc0f781e912b618ac4914b7594d20f0a5b9c043008a0c9a5b8c4e908292dbe2eb86b10e112db63098b6b8446091255dc6b515752da6311860296cf0bac1b98a5e903b088c30c8248842b223440e42118422002410a4b6587020c323b6c0c70a9e051a072c00301ca1cd443c876c96c7170c20386250bc92d8610284110bc9163e2c784c90a052d7e0c883c496bb29cc5a6488b911622343da4b5b8b8a17823ffc0fb09d91cde39b87ff08b52d6634385830e492d5e176836106192d562db85d696a70c94191810b0452089c39e4b5190f61ce25a7c42b0c5a109a5a6c6eb0e112d2e5398708969321dc4414b478c861a4c15982ad06ad2d162128b030d9a181a5a1c6870c2e28d2051c0a301420f225a0c1870aa6164a59fc4bb09f92cf637b834696771ad43914b398d621ad42ec8b3794aa0c3259ac97903d22872599c883102b21dc40a4b318d6a1c2a597c4070bc12cb634386a69003171c2f147839002116a3a8c7510f052cae130835c96531de422d87458e8a201a1dac3b307692c9e2c1872296230d641ae817f16212c9616c8096964714d407b812a96430dcc1b08944963f2a2426d4b1d95aa0f2258dc37711fd2c661758310962f0dcc1bb895e962b2a241894b1386060c0400b4b118556025a587cad507952c3634385f4961721343a687bb06292c262e185e0960f0eac0fc831e960b19d42f1478191021e02185c3cb0fbe0bac1854b03884a1b642844b018dd619a43844aff8de21c2a57ec6d50dae10aa57dc6c10bc52be6433888495ef101c2f2422d83ea0b64116825295eb005c579c3e307ca1142578ca550bb10ed61da809695df2134433881695db0a940bf80968f0b1d343dd47538ea61e12409c813110221823d7c8670f5d2bae35785dd15d32184424c881109111f6229845108fa1062573c74b10712b0e36685c7158613b2572c4bb09b51d2642487490fbe0f22571cac715be239a570c7730ef721ec3bd47ab91021eaa556caad10252b7e19c88fc94db29b44244add91be2b6e19d893e95b31bfc56bc6750e352b5651d87de8f4721ec3d14ad390921d24568c8610d5d2b3e19988e2936f26dc00b4acd867a0cc44bc4acb8a7e14ec50b4ac9958e24fc19d8928958f0cf419b89aa958b14fc29a8a04958703ac00b484b90ee212a4c0c981115e005a560c32d066224a255fc335066224fa55ec53f0a56283a2f6c5ed0e412aee54c83c295731b5431186e6956f1c7c55acaa110692ace1938ab194b61e5a3e0c08d08b61d8443d88008eab1d543e044e38d9a138c2f247558eaa1f741e24a5f94be0f0a557c7e5107b20fc41e487f90fe2ab644088369557130c2844aa994ce2182553caa110bd2a663908a8d951a222a3f3c7e715321c8a42ac87710a91f2e3a987ca954b06742d04aa3908e2a86446888a953f215443b8890953b1bfc3694a9b8b86189c30147b78d0e1aa2185c7490f6e0c2a54cc753112d2a5e44887c590ee1f1254ac891152721dc4104a91898a1b4a547c2230be92a3644687dc8f7f1d4c3df4a8b8986140a544c8190f7906de0db8096950f1d5425c886d90da1af2542c103063d2a0e2fa86b9064d2a063f98769811a1d143b44a7f80fe025a53ec1e1061929ee1c08a7983de0c3253bc1e9061929d629689d694e7290444148198ea22062538c2ed061d09be02880b883930a4c14781c904dd29be53483c494db22043ef4a6b8e1629a63ef8a67910221fa532c4cd0da5298e2db81e50446175c2fa8a61908e2146446885087830b0c11183c114bf0c8c52ec7dd14b722343e04a5990ee1f8239ec003011a1ce443d87608e77000c39e873a94af175c52ac7bb14a7219c4264a5185d60c3a527c7530fcd29364408812949715642b4846e9493034c18f4a4787ee2916001845b0e7621d44014a4387421c6a520c74b0f7128fe3788708947b05041ae4a3b91021eda1a6c399069a0a3a51cc983131e262451bc3f109ad11ae2358016946b088c2fa8a338d720c8a518c2290d1217d2517c10d0b0a28b627e86bb064928ae25185a6945315fc2d04a27932625741b182cb0785) (ReplayFast.packedGroup 6 0x7545244b8585862e1261fcb79187b2ac41224c3b843604cc3a24c1f802a004c4334981802a004c4c0487b802a004c4184741802a21ea0f1c0dd00e60fcc02a81e30e81305e00a801310c92dfe19788fc96e3095c39e4a638d0e197c5314b13858e1aba583c6af139f1e6c43149cb891e2a0421149bb9376240c1b18906938f1b5436b8a0c9387188c2e189bf8bca178c242841493770d941bc894484b3096459e49b78212085c5bd49b383ca09324d8c1090b812666179821f0645259e498892b0e79060e0c180cb0235252e1cc807f051519ee208803b0cf60a4a3d4c2610f520052496c303183e004a486c4b3017123ae175889b061e234e51d87c2919f141428386d90851231e2e286d291870c0c1808468917f0bbc178873a91031c0c440835891770e3416d82e1116922de32d893a916b0ed404b813b06a918262a787030c12229e180835c91471b24276489f920207a448d489b85d60c92446c2eb06451826381846911020c0c1ae46058c0a1b043044881828a11a243dc01310e9021601b808490f3267c132800b133e0984132801310b921de1cc8b1287830bcc1e040179196005a437c8db10dd219e44d886690cb235c432485d9166217242bc8ab10ad21d646189b69087231c421483f91a620fa418c89f106120be467882e905b228c416482b914e20aa414c8bb105121ce01c8b709047125c583446f917e11ba3edc8bd104500fe01f87da87cb013c1f2487185662dfa2c9c4970b2510ae24b842a884f125c2134429892e10a2211c48f084510862478420883f123c20f442387ba108a210c3dd0841107e1ee841e88df22dc2374015802a11ba005c00b08dd004e009846e802f26fc00b486f939e005a433c8eb002d21964e5801690bb266400b485792ce005a421c9bb002d20fe4e380169063243400b482f9386005a416c92d002d20ae4a58016905326c400b48239366005a3edc8b5002d11a6234801687cb0f9400b43e787ce005a22fc45f002d0f8e1f1801687d30fa400b47438fb61d0a3ecc7db0fb11de63ed87788eb71f6c3ad445b9062116a046c8310119000e41880028e7f217439f458d90ea16323f8c87510511e4e43a87928f1f21d43c7477590ea1dd23f4c8750fe11e0e43d87828e7321ec39c47d590f61f523b7c87b0edd1d3e43c874e82f71fa40bd47a18fd21e823d8c7e90f61201643b88048ff321dc3fc478991021e223b5c8810ed51d8e44087628e8322043a047cf91021f3a3c3c83f0f0d00ae41f802a901b20fc41147fd907e1ff23b3c8670ecd02b643380ac9017219c432480990ce215a3fdc8670ff5151e44685468ebf22343af46bd90e61af2402c8710d791e2643786bc8b1b210c2c645479056151a3c3c82f0a8d1dae416854688f7202c23d4767901a11ea3b1c80908f5116e402845a82f71e240bd475f8f0e05ea056c76b015902363b3808c8e9f1d7c04647478ec60232015c74f00551d063a3802a80071d04001473f8e7e000a3a1c74300052dfe3218692968f145460b4b1388d22c4a579c49b168d2b0e1f48ac287830d8c1e0447d95e611f2531c61314c5292e1f48a4a968b1b645a24b7187c62dc25bdc52916f52d3e3388b7e960f0f945a74afd85fa2c1a2e0c2f3064908ae022822a8b1b0f842e0440187b61002258c4910b190ffe1ed83fe80b3010402c4423808e108a210c0470841107e023841e892b1234258410f8086043a1adc49506b5164e1f28afc882b0f8c20a4069809201a2032c04900c9019e0248066896f125425b44b5892a12d208dc04b0235045e02581168233012c08c4235809a08d2119c04d0465126624c8592899f0f9c267441387c6104a20bc3e3082d1a4e24d86928d2b126c34a459189321642215c3e50855109e1f2842688530f94214406b809201aa5eac2ad17a91db60b1876c968312645a04c398d0e30de2db85f4986b1b64212860098671ddc3b2c76501192d46087800316a21dca618c2f105de079c39d4c2f8d82179a39cc739000530b6111824895db0fc421b47d38fd21f4a3e6c88d0f9902d605a8aec98571ae42eb4c298bae1ae41884c2785be025a436c88d10d9211600185c10e861f6c4224c2581b21cf2611c26106ad1ea6380835687730fac26b43b78772024c1db474584b6116c3a287a88f3b1e741874c218912122c1474bb397661c2a60fc70104ca0d5a60ec8df03d223e20e8c1d10da5306e2c585890f8130665f884d68f171e2c0464c178b3e10bc27d4c158b861b643054c1381a604aa608c08d03421e2e3af88790f15303e10085e897b30e0c06f8bd8981b1a04356450b84461a1c2fc45058a0a1b0c2854c0b8dd61c2a604c6d9084a142a603c10900a204aa602c21704462df44ad476590ba1d921adc47f096d0d561ad86cb06a9300e3278706980307a44ac4bff85d62de2589c54f17fe05ac0408b1297ff15342a7835897fb26342c1898a97f701fc0b54bf98dd60bac5ec441987c610625fbc109064d2fd6188878504892fce04081ff05212fc635b84d30bb12fbe089850697db12ec26c4be388362f8a5f5c6eb0f712fa6340872097cf152c2a4850297cb120c23f844a97c70fac2254be183de078449d4bdf85d629f25eec6b309ad2f6e25486ae97b31ee41874b498212141a3dcc7b916921c2a5ebc1090afa141a5eac64b04d92f4e0fa82610515)) (q (ReplayFast.packedGroup 6 0x1c9c6d2835f1672260c29c86e70daa2644472833d066a249c4b081e904460bac19188d306192ce63938c65131612ec1af83f111ca0cf429e8335124e1b9c4b0861f03d21b5459c82eb13220c342db8dc390da1ed26dfc2d1078536964c38da50e35292e39389871b46292c6df89270c62178c10182010ada0ec26e0c6e70a7a23926dfc97d11ca36c4393853d157226446d1835f1b7b0bac5d2c2d1174a0f0a6ddc62f0bc136e637d89809b6f361c3544d9f8952145c0ce8d9e9b6b36cc3388d909b671c6c37d8d909b630cd44b04daf8c2e088c34383271ada17d26d6c72718c936464c3855d1b21359e20e8d669b57120c2f44da996f229741e44d7b8c2e0b443438d7a9b4f2a5c6414da3930e368c6d2c6fd0df615a44c04da38e3615646cb4da18666249a6cfc5a7195a1aba6cec33511c9366e19e88e49b3307ec105846a9b2f261c3368673130136562e18d509b2704242be88ce9b2315bc4c04d8f8a6a13b26c6ca5d1119362e0cb83c49b130ddc1b389609b0f202c3f14d858dae14845454d7f87e2187c5c88aef0bb935e61548d7e803f07c4188401d803a007c6bc4d839b0221bc611c30118453606181813d06b135f606f8d7c9aff073c1364d7d86ea23aa6bdc223079217d440487e29af32c7c1884d7790a22c326bac1e91ae70bac5fa4d71883e1fa44014a818bea17cc1108a81083d35be1118b790bf235b640487c6819b033408d4d378d6a1c8232cc6591a6d35ae13581d29ad30bd417b87389acf18646b386b90d6e2de46a584fa9acf088c2fb885b10b21f2c4068b790d7613ea6b2c0fd0725358e20385e51ac31b342764d5f954e1a9a6aec3a307b1356e2c1871e9ab3196c0f48d578e123556539830c997f085455084fb197e1c7a69dc51709be333c1f687c099cf145c38588831096205443e83f10c3e2e446a78d3b09ae199c32b86bb097e2fc44038ce703d61d0a6a9c6691961354636a86070c020ac6158823298cb1b5c6324d4f87e2187c2ea86b709ad34ee25e8d3b0e15353633182c71761352e40687c89a932a9c3564ab7956e167a076c3a901da0c7a6a3c7fb102d351617f82fd10c9350e3fc88829a8325a431489769a7f0bcc5bc8a97194d34f626682ff0da5151e09985469a77220c40a84d69a7327642128a089a6f16e46584d3582e205e42d0416f878a05bc1a44d33900616ec39d4ce399c61f02698c8030fd21f042c5841e9a5f212452683fd03d62e4a696c1d90e7134ae1b3836d12c534a634187209a4f19843834d2587be0f6c26b4d23891a124c3534d0b8b76342a690c5c30c4a178a68fc9ed138223343e041d783ae086c1224d1d8b8e179a68dc0810079346612681bf0495341e68386029a2f0bcc1a44cdf99a2337c32e87829a2b27ec00a800b002621ba689c57d0e453446168836107851d064f28740983f1bf437d88f10016307a687c6fb0dfa31ba686c2c705a2251a685c1db0bad307e47886fb0dfa307a684c19b0b4d341e10b8d0583aa0912643c6af190e12bc3b04d0386ca34060ce83c499ff091400e824a81ff03b407f88668d0b1ce439d87610d0a200a67ec2f319d933ee1f383e90da533e612285d30d5133de251859e99eb1b643128c9e857b0af41e14547897a16042a34cf38dee05e43914cf182e61c8a677c49309221c7a676c3df07c221b2675c6f719d3161c3914ce783b616ec5f8886c990f1abc35484a3190d339637b8ce38d161c82670c3fd0e71337e66885dd07ee1e0a66bc93319ad33761de833e99b71a043014cd9900a2242660c3611981335e0058015002620b266accad0d59334e343871e99a319442dc85d6999f12f426c4ccd8d5a166c3924ccb8d0619443544cc9880618942f04cc78bae09142da82170c053316049808f05c9330e55386a88e83002c3a04c7d9032294c63e4c6f933e31ba660cbc514761f7c1e2487b801621ea600c1e1180132fe20d86810c0132f640487ba861707841854cbb8fba2a846554cb98b6e184c2eb4cb78ce619b46384cb58cba1aba659ccab12e131c64b68c70996307942eb4caf8dae3172574cae90d5132b641e886899571bdc5934ca98b86188c2f14ca78dee320a652c6010c0e328e158869299430914126821700a2181c22885b507d6176264fc4250b862df430082b10d2608cc32181c70bc5325e1b082d1192d327638f8c9b952a13ea575c2c70cbe12a45754c9987e2176264bcc6316ad325632786810d51324e37b83c3151a320a648c19f03b2079c6124c8f8b86188c5824c8d909221843db4c8b8d5e2ba45cb4c898d161d1a643c6830f0532162e187fb10161abc356864f0d02178430083eb083610da641c6870e4132063a387e9084131fe2948b8a98fb187c1f88b929303002c4c04c7b893a1aba63cc6290c05305e0058c1698ef16042c387c098eb0b14037827c9897002c6254c73897e1362638c0150026002c42b4c6f802a004c005885c98db087c345832318d72a5c3904c69806a2192633c0ff01da2192632c5250dcd318e51d87df078531863ef8a3b14f9317e32f8b9698bb18a462dc5290dcd31662ca873098af1884254805507e610fa62ac4a30f81314e2be841b0a0931463208c4f80061e9c12d4c4d8daa2e8a625c013002a20aa624c0c115c304dc570810e988f2dec4b44c458d9a140a621c2d1079131065cd824c9493) (ReplayFast.packedGroup 6 0x258444682170c0a1a04553c725154e317240fcdcb187a260c1d886db0dc208dc30b861d1322263c40f8c9f0b862ce44be83b105a208dc37186e114962ff46d18a410f8a377c44b8a4f1bfa06444728335128a258433a8da505d634842f0889b062207ec08480d31aa211140954dfd96720f244be4ddf94962ff43924da391221c9240fc3b1187a185c4c8861d131e170c4c186db0dc22ce44be8a4b131a1a04300841b084a262c5fe8dfd0cea17841f584071312144425d84fb103e328652684d6987b374459c897d0762368c6e586db0dc61b84525898d05a208dc4c188ad130a0bac7028197033e381c65088631122377c4c88c9f131e07a466686810c0a085c61e83229c13166c3564ddf89de1a1c6ef8c830d622a02703c41b084a26446b7c6871add381617582d11b520f244c887e1084a3282701c72517ae226a700cc830d6217ca6dac6a118aa1bcc3904da3967225f46d182d11b95368e45789831c0210ac20d898b14962ff459c897d131a22b44bf89851b6a368c4c484bb09f62a4c6ff4da39316292c5fe88af1c0210ac6da841b1b4537060f48dc09b472ce44be8a4b131a22b44bf89851bfe2a4c27d86b30e46225c5278da29b6b0ec436d86e1167225f4525898d0a222624472833512c2380c3e2888d042e364430186811b6a1c926c8c5c91b21380e59c897d1496263428889890fc2368e1e4819d1b4538061d8898b14962ff436d86e30dc22ce44be898d115a25fc4c288e5067a0cd4493896105a232843f08dff079214440ce8da313113286168879b0f8a212c42a888d1686085c4c886070b86263c0f48ca09bff1f8441c889107921c9459381970d161a0c37a8c550b3d36763e487c5101a22446ce4dfb861209324a2c945059637ea6fec945059623946fdc33d066a249c4b082eb1642318a6fcc5c308c619b46fbcca91aeb35d42f04df5906a21045508a4f0e4a1a7c1e44df38792361c3554d498d160b046a487249be30fb467b8def955a135a6f2c6f31bc937b63f987690d161c926f5c4bb09f537a616083c899ab12bc0cf82d519aa16926f3c68719061c943798c769bcb1bd43e043ef8b0631dc4e583ef086d378e0cf83c89bc319743e04a39931a260c25488af0d5a1c94390885f10c215f45fe86b50d66296c52683250212233c2618a389bbf1a1c42d88550f96224464187250d6a15f419281090a093776343898d13162ff45ac841d112a224c406880909f61adc2f94ddb8b921b4a38fc6f50e3d36e620487fe98ab12bc62a4db5912e224c527880b079216743564c419882175a6d9c6b70bb5368e2b98906997307a465c4d9d89fa1acc5934d97867a249a6bac03b08290ec61d88dca94bb0f2452e889a93032abc1e443b19496263459c897d05a226041af83b1131236744b082eb0796241c1d7894518c7318c53e4c5d8952188435643cb833a037c1e58ad5061d2e8e2548dd8961f197c35443b193020d7c59c897d05a2292c4c683b1131e2e8c1d583af12c2241c53b819d161d2e8e4a2865f174529de1758a76876326041af8b3912fa0b44525898d07620eac1d78961120e0bac0ce83cb0fba1f7c52d885114760c346d28b4313210ec64c08b390ae636741d84981967225f4525898d130226246da8db30c9e2e8c4c7855d1b2d2e8e4a282d10c3a298c4c88987130612a4357886b10c21efc4248cb111ca1ae419a8961164229f24c3c6d50a662e8a4c0cb3912fa0b44525898d18ba36e44c18981120e06744c38675131e18746ba8629132235ee2db8d7a9aeb239429f86e71aea1b544c84987967225f4525898d1302241c0ce8db913060b444dd83cb0fbe29344c3898f0c5e316c4c584bb0a22136447280df1b61261e2e78dda930336e44c18c5d1302263c6ee8ddb130e19e46d14ddb9b72260c6ed898e9bbb19c46edc94514c6264436a86290dce14fc4724db998ba193c59c897d05a2292c4c684a90c42367c28b86af120e21844c08a4d1092353c4c74c5d89a22ce44be82d114962634456897f130a1c6c6dc86bf0dd21bf44838579033a11c41e487dd0fca296c4288aa1107a2d0c59387210e4626444c586830d1631dc62e84af1306376628b85a69baf293426c4dd58be6216442a880d112213ec3598d5a9ba7212c4318b2c9b73261c38d85610aea36e24c0c9870ac215d46cb89810df61c6a6e0cda5131d316e36b8c5a9b6f12ec26c84fb149a207a6d2c1d503c232a433a89449b4715844c04da185d631961118bf496ef188c6324a4b94962ce619d88e494972ce43938a4b13221b546e04a4b9496185c6e54a4b92fa292c32789870ad215b42ac89810ce225144dd82cb0d0e36dc1e14b6b95de135a59cc60d149625f43938b391b4619d43118631128a264449382cb06be37440f08bdf0f761d345b54b398aca26244c7860d1496193c4be89870ad215b42ac8907130219c44a289bb1672260c1f88da5109e17745bb81e51b4225826d2cda51b9537160f783149b4b1efc0f288e5066a258406f8314967318d43148dc5124d292e52585651311292e525898f12fa2ce46d28dd19b3a25826e2ca63132136963938da506be37144c8862b124e373e0f482d11b9b0bac631830c9b8b37146e5cd9b124d37163068dc49b931efc6e3c2eb0619371616888e51aea241c53183af128935d619a896101be088c6ba4b39931e))) (q (q (ReplayFast.packedGroup 6 0x211a735c8470bb1328665087f69cd309941ae4e67816601926e5c40709d934b6338871a91030c3c18680db1a591d563aa888c8aa31bc46e5428184260c7a136ca050986283a03ec07d000e00c4140827f06b202e40b08146831b06342a88498828b05141818011000e11b4440826d06b9399633a82929abf357c39244498a1a11242834d718b0616046b84b5b8c662d6a731c6fb0cda1c6a6e9c65f1ba639726fbc5c30c02329423186431bed109e027842697532ea426b4e6194ce1c1a72fc6d10a0539760f7865f1c7d327630a86871939396e2e5822f0c0512ae255819f0b4d396625585a49caf160c59386b309f539565a0850c80f701ec0b54e538ae2157c005441789da120c20b4e518cc62d32727c65b0d522aa655487069c9b1a3c39046ab8c9e1aaa725c481096d2d1e0ce8b469c0b1bac32d8e048d3314442c186eb110620e444887070b3e1a646ad4e498dfe0bec1cb835899b31bdc65582f319b1121624284189c8f1a043024d478cb6351c7204e4593421ca45034e4391062c02136c2ab04d9390632d8e3e99d333a43b04e3f8b6e183c2eb4b47968e168271ec6eb0b0638f46ad86a10d3621fa71ec88f112a299c41e87070d4a167a71dc65b0dd61c1c343887d10a216dc30785f49c7323cc47b851111e938de16588e0852f0f7c1ed84dc8383067c1a381c1052e1cf271ac6030892182a6e5c2f306ce372c5bc4e338bfe10a2718c9351272144449b4e2f81be23ca613c2a5184d244e1c1837513591c3651d8a67061a1ad4386487b922621ea525cdef0b3d1c26375865b0c36262c341868b0e12292c43e84a1095a2a8460d87229bab0ddc6df4c9d883a14542c18dd50d621adc64e4e2d93ee19b43398c169c571bfc3818d149c530aac15781d29c4f0dbc1a44e25802a004c005846f060a33ea711c3a91509388635b85d49c3f16042d04e1d8952167a699c5b91a65386e2c0859e8e6b1cd43f583fe9c330a6c14c85f49c2f077c0f888bf0e72385606a830e9c270c3435c85d89c2307a42ee4e0f8362383a4c9c0c31325383e0d380969c1b05ac24580869c17170c5be82b11869381e05280a10b49381630788ac9bfb196c5a64ddf843e086c39e4ddd912e224c3e58809168536c66b487609323088c4c88c829b371c8c55a85a09987148436b8d8515562ce60c585490931264654b8328931f0fac6b0498b99861c824c1c24b15620ca2456cc830d0e330a061c0c3132a262c4c18d9b124e2ce44be86eb115a18343178629131e26441688c830d0e196c66148ad9b6222b26ebcdd111121c2a6d8c0c3132a2ce44be8d9b124e23946d88ba585d60ddc5d248ad967225f406189950dd6366c49388e513220cd44b08d891ba222243848dd70b8622b26ebcb3912fa030c4ca86eb1b36249c47286d5066a25846c48dd1112e1c843408603042e22341688a5b0fba0f0a6e8c2eb149e1efc3e58dd1078531ae3038601042e1a04635888c9b2f07a45e3498b91ca262c6cb4d8d9542320a377c6ef0e15262e47280c3132a0cec19a897d12c236244c586db0dc20b446c64dd1864608e418647b98dd60bac6e8832304721ee41864dd18dd6372e3e18dc194ce1c2a6c6c3c305d61f7c3f18a3b101629dc186898f1b1a075410b8223047a26442e18c95995232543014dbd94b622324c5c8e5067625f419a80c3132a36244b08dc1131e262c6de89909317030c4ca8b831572143c29e8537131626226e0c0c3132a187c0f48a770cb61d2a6d2c65b0bb9368e375870715522cb24bfcba50d0e0b4455d458592fe167a2bfc5850afe1f02615cc2b06192d5632d81e916a9364635887069a8f212c4418b4c993f18740f48244987b2c7c18a4c398c2e1a2435646ed8ca61bb43844c318d161a0c3e04c138b921a4a5fec4a90c2a2cb25d4cd47087d2d1e6eb88369497196c30d8bb094730c3c61883149317262c25d898d17fa1bac385887d1106221c10a8815130b20f45a384d690ff1c1c43f859e92ff208427d49458c1e1a1c5d448af8c1e30e2456c65b131d207e5378b4c90270dec1e143ef83aa0c7a1f4c6d50dcd0ec62418414822f12a42d240c39ba20ec459c897d14961b8440f8c3d09de263425486db115a239419e892705a21884061810914ba226c0cb819d033e1f1c48387fb10163174343868b1322272c2b989890a2e321421b83f1131d030e40f83b111ca0cf44938621167225f416882eb14961b8461e842d0db61b8c4c688af0186145c4c484c31556233c214857d1b222a9c3408603042e0c8c3e3874d1b820912061c81f0762239419e89270c422ce44be82d1128a292c3708c3d09de263425486db0dc622b408b8191032e06740cf8907075e030c3e187c714761fec4058c5d0d0e1a2c4c889cb190a10f44c7805118262ee2061c19111ca0bac277842d131a22bc4568985111a226c5bc8217043e26443a38775021e02ec05e80c307de2a9c34086030d9a172c46783e916820204079816a87df10b4457857d119e1b34261860313121a0426c881318b9045e31082d105d62634254842d115a25fc4c28da9079226443ee87e10fc61f9452d8aa10f361fe4642883d111a28e44c785a5043e1a0c5e4858700ae0fba062c5090a06062c0628116987b26344c58bfd0a2a366c493862105a210b44578427115a25fc4c28dff1bba1f144c888e5066a) (ReplayFast.packedGroup 6 0xb4431b4d5f83aa39b450c8a111446160c3438d5e9cdb1bac76689711416283472082eb0b6e39b2766c8f70dd62c9c730888e9d97286c5dc89769c97159c7254ec99276381449e4447888e180c2154ec18a660a9404b80b1016e13946e4c455089a18a421540b58732019c2998ea50d9a0c0413086c906ae08b4127835d030a3b1c711800f051638a405a88bb012e02c40c18b23067d093e130830103ea2f4c12781d280cf159c0334b8783f63abc1484a7f954213863758c8280d71bac6418aa316a9019e76385731d6a0c04130800f00122cac1cc806701ee14dc53f86cd0d920d5c1ae822d030a01ac1a7828f05163abc0e384e08e131c243868b8705a225025c3c3770e1e3724444470d85a22492384c6370e1225d44928bc712ed1c261bb83c30e1a1f7a31bc941143e2f1c51144e18a6e0a2431b86e706761cc21a7c185016a0a9404b80b1030604aa035c22d04c20e640078ea917a5019e1cc800f00122cac03387a918461b1c38483011c463b1c130835502760d3c374857311ce1384035470983f619dc5c3406b8e1201ac3ee87df1542299c5938a111416196c76044e180ce0e641308355001e002459587a902760d3c4738083056e2f4c27045df85a224e2270c2d111bd0d3e5d68c2080cf098400780671176239c1cc822d04c2177c14881cd03f6019c0078ec3069e22ec15b8ec70ae63ad41808e2300122cac36987310e1201ac3ee87e31542202c2b884e1002a1b9c326860d0d0223d435684a91d6e2782760cb4d1d6e0ddc4b84eb78dd62c9a384c8c9137a27a44ec8a19142625cc50483770e11177e007800916563abc32780671d860614152809705be098445d82b70ae60c0471185df1d6e3b022efc5df13493b1e26185211d493ade03587e310163adc2548ec50d5d177e75b85df1d8b3a7430d893a9d870984007800916560e64453857100293abe3378eae8bbf177c75b4ec194323afe509893912e6269475ec3771d2d3ade4f08ebd125d177e25486af10d6293c473806b87862c6c4714067845a3ad418082610732019c035828f0516177c0e381cd0c6e3adc1444ebd92d2276c4cd8ebb86ee373a75bc6c90dca3a92144c6d315e60a224a5c4270c150a2630584c3084d08b6130800f00122cac1cc8301010601fc00a83b50b9a229c3808185077638a415982890c9901ae130800f00122cac1cc830103ea2f4c4a58083002a17344538e291d6d019e130800f00122cac1cc806b03ea2f4c4a5808300ce005411688a71d6f061404b406b801201ac1808e2304c2003c1cc833f079e0ed403f828f1d6e02e275cc6790ce2005275bc48109693ad636186df1d49388e0fc8e229d5f19dc00a4ea7927224bc49b8c9d12793a96130800f00122cac1cc830114fe15c400a87a90b9a229c38081850da63a9475481651d560a3c0ea81f90ce22f4c0b28ea707d61b5c36a85671d5d3ace64189769a8f2494494893b128224f41bb8d469d6325d450d8ba5134d3aa61528ea89d5f0a3c3278e759cea3ab6756861d0c2e286a756c93b0c1e24f273ace75127224dc49d893d0bba2a8c5ac4e759cea1bac383887d1106296c42585dd12ea2ffc50d4e7592f6287c51185dd05d639d45bc4eab84c20e64180800f1c520a2c754c8bb07753a9e0b184ec9d4b101c7534a7f84c2003c0048b2b07320c047508ea503f6171c7148ea7081a005433788a70522061453f4ea78b8e07ec2f385710cde0052752c261001e00245958399082e15c40b188a700293a8e0c283ba9d43003c0048b2b07323a7e2b887a89d3b187431089da9d37071c0e78231129622d2204c409020213b274cc52d0a7e109a74bc3c315aa29da74ac4890e352f0602b8bc09d2700140078828966328ec5338b31061d3a4606d88be9d1f1264047818100d204aa595c39902821c0c4618b2a9d1b0b4c15f8c7687670ecc1aa4e8b87e219ea744c083051d3a1e6b885f29aab35545a64e8584d6229a721ca411c853a0e38083b304d20d5a740c7a1049939fe5268bb4914f1c044534e7d8e0605041ac4bef89962fba73dc1e703b21cea3c5c171043e068e3c581a29cf316dc11186130bee216c42a87cb112239de59d8b7897a30c042e581f517a1394e72984169367187c4d94e758f96213a705c81b109e136c52485d899b7085c66d4c7d83d22ee43de8c7d0f7537fe06f84bb0a222f326fbcb2f080e14d46b04db5891a36d2698c3dd1a612bae36a8df68cf70794575440f881e19ea6b8c3dd1ae105160068144999317346644df1892e126c30242e78dd61c2c43e8aa1164d0b8e171809105cd34ee2c18dfe99c733bc6714297852e34ea698c4911a611a16249868487970dd41e54aeb8c422baa33dc0370cf530c62498c3098ab123462a457f892215fa6efc0451bbd360e28b8df0803b038400e4c1b8922306a63bc49118ed35c62488d7096ab185c5aa473587b61cd26b5c3991b0522d61c788b492cf22844b347a986021ea261cc2bf18711be63128e0a8a8f1be42a341458e0605125ccc611173133261808d6a81db0bfc0764c7f8b8633224e5c047139503fe07a80fe98971b5c63f495192a2312a60bc9f7182d38ce0268e329c571c047154085890e0212411c04f1045164e02785928857013c2154429809e10a2486c07f121939ce30b82d1048939c63c2830c9cdf1e841224e6d90da)) (q (ReplayFast.packedGroup 6 0x9841168b8715ba269c0de81630cb6019c4d087090b961c1418089ab039a0a2c14881d3090a085c1518c9f05ca1e6405880b710922e5c2448577133614e43148454839b071c56e86d5039906f656e87090732003c0048b2b04c208b45c3816312521c240de88b7103d297e14581d3056e085c52f481f85d60ddc375881f169a21f44448a5b1542293c3df889b06461c8467883c314a20c3405e82a105aa00944b34c7d86ee0b9a616c7010c861b4c3058425099d2436030890c95bb2b74130822d0732003c0b188bb051607e437581d5051e193c63e8979185a2c6263ecadd04c208b41cc800f02c622ec14581f90dd60754147864f067630b458c88e295bb09841168399001e00245958b8700ce058c38488bb051607e43758e9b051e172c61080150f52190c1da8099199a31f456e4ccd91f20cec50e4c7d87320a2c0ea828f0c9e28cc4b7870712f2220c63c884b172e25a2519c2eb0c3a0a2c0ea828f0c9e1c1c73088830f862184447884b1a46369424083db004e28cc19280bd0e4605e46ef4c798daa31e2616ca730e0d1d264478720839b07341cc800f00122cac13087b7050e1d2431486030c86308400a474980ce058c0ea81f90f6e193c616896f0e9225a2616c8ad1342266c3a4c6eb0e91309e130822d07320a3c007800916563aa43d44bd39d520d5a3dbc1f904c2003c1168399051e22ec0fa8cc50bd6019c0e681d502c63aa461186eb0e022dbc30186290cb61edc4b787491a811ede175865b1ab20ddc4d0899b0e932e5c272c84b11061c1a0b1c00f00122cac1528eb9144a058c19d88fe82c7003c0048b2b054a3ae41308399045a139414581f912f62f4c4a08b87143e193c4d682d102c6365c511416387320c0413087b702c6003c0048b2b054a3ae411684e5051607340e381d517a62e1c0338a25140e193c57986d5032225044d682d1143e180c31489e10e922e5a0b1c399060209843db835d06ae0614007800916560a9475c822d09ca2f4c14581f9039a071c0ea8a2500ce281c3278b871842058c00a8643128225ec4d682d1143e365c51186d50c06182c1dd862901222784034842711fe2e5c296884702562ac652d87eb8212226a3dbc261073213946108e2a89cb00241cc800f165609841168b87054a3ae43278301050e13944a0848d02760d742448e2a89cb0adc50f84e512f60e4c07a88fe89cb1874130830103d21fac12284e5042e212c0e988630b961edc51147eb83d21e5c3cc8a5b1092175c2da81d3042e2232152c399001e00245958261045a2e1c148828f03aa07e40fa82b71562287c4bd8941054a1fac51142a5873208b413082911562289400780091656019c14781cd038e0c0400886d5054a18a43018607054e109426786d317a31c043494b2594b62a8444d8bd70e450a965588399045a098414881f5128207e44bd800f00122cac5c38a1f00ce281c4f083f1144a1b5430e828f039a071c0ea82a518461ea4380856b1432145c2548b6f0c16106c21b87f7164a31f25b7c2a70d250a961cc822d04c20a440fa800f051e22ec15282e5011e3aa2592ca4d10923062558c39904c2003c116828f11761bfc1808357054a3a8c1ae4aa39a4a036439c48718fc2218c66683c88fd72db45588bfe89cb09142eb82170b6a074a137c28f0516193c0ea86af049a1274137424f81b21d0a033c0670ae62894130822d073221c4147864f001e002459583011c46093c38485cb0fd6074c0ea8ea109ca019c5c38a1d139227d44bc861d115a26ac1da80990dd639843e1888f111a226c39181790e0e222444187bf10962ee47088027017a377a438c30104c2093c2e587eb03a60754384822d09ca15cc0338e230732003c0048b2b170e22ec4388a1d12f226ac22388ad86ee18746df87df1092299c5b748718ae6019c51247eb849e1c2411684e50ae6019c1808e230732003c0048b2b04c22e1c0e3828b056e22ec5128979143a3af44d5422d801e00245958399010608b43d44709845e2f42272c067127d12360078bd305be2c92240c28f0516193c0ea85d6849f0e64127800f00122cac74f424f845a0e640078ec3030a093c6138bd2849f08b41cc800f00122cac1308b8700ce093a223ca1d0cb62892127c573127e28745108c2d144902d63758c83115a223c16888491c82269a033c30104c2003c1cc8eb51d8e019c2998ea50d9a1b241ab835d045a061405a81c71d820a3c1ff8161049d0ffe31488710c05093e007800916560c042b98ec700ce14cc75286c904c20e641ab822d170e1b3412780b503aa159c1ff8939126e24ec4a0893d1d6e2a8c72043ff80ce14cc007800916560c0471185731d8e3a94364826107320d5c1ae8185045a2e1c366824f016a0754760828f088e159c75680510c9e12e421684d109020ed42b88061002a357c31e848d1cea0f6c2398dc909ca1c2437580270e0e0ffc43e87eb15421cdc2c487229b9328445058a0d185b088c71d470989ca1bac3848eb719062852384c8970f7e1e846168eca89cb28644bd8a1f14462d645518cb8890318dc3848e6d1351111e1cc80670a663a9418082610d920d5c11684e5001e3b1c1ae81851d820a3c32780b5038e3ad4366800916562e1c71184b90ae6372424e8481002a190c22384510c161834725890d03062c8c6af4e6d92c601ac4d34637935a) (ReplayFast.packedGroup 6 0x248a04ac0950f5107d604a81f48163025405841bd812a06f2729c0951ca53a8604a8eb89d3f0254757434f812a0d3a74dc0951d510a9604a82a482c702540b14067812a019a712c0951c49383e04a8e0e801702540054013812a004a496c09512592eb604a8bac9177025445d48b5812a22d200ac095002906a604a81a89623025458843b5812a0ed204bc095012d295e52b830c9d23288c1bb89a8829305ac2a781489ceb0afc4e54913922624841bb89089ce73a5438d856d0ab221ec33889029ce315cc6d38265120539b62ae856f182d392e52985d49c8318ac311893a9c7718ac314892e97d72fac1864e298df61bf460b4e238c3a175a702c5690ab2305c37d8d2c97372e6c2ec4df19442283c4ef8b7d14393736505867512a9372650389210ae2157c68a4da78ae615742b7887a9b4b0ddc6d1c375144a36762b9891e9b0f0d841e24d778b0636726afc4650791355e4248e5c97530fc40288ba89a1312bc68449f786fe29423ecc7d9070d24ce3a187f291e312a430a8da2812b23c44fb8095067a24ca6a3c1bf0e79025604a89f69a470fdc2ea4d018cc21c3a646c223115d29fe0aa85a093e70dfc53e496d9d220c5204ac96d012a27ca4cfcda717fd25b64cf8a7f191a25b2645c1fd041a131c1f34c6385a2324a599c4bb0b062d1a22ec89110e1025622e82370dc202524fdc65b14d1117622e8a7f12d927be1f8865b09ae2ccc383445d88ba267a4f5c1cf0465279644b89d38f962ffa233c3731576318a232cd870d591176168823708ca119c22e8c8d13e6025430686230c5227bc4e981e91d2e0d7c1bb836106ea27ec4c9887b0dfe15cc2b6871b13ca27ac32784a919153236168846508ce117430b897f0d0e2e945ff837513f61f1443d856d112221c44f54c4583c20c52613c3751a012f4e050819700b21d643a34bc784120e4a5c3cc450c152cae0cf876896030a0c1ae4ae984460ca2486c2f30645126e0f0838105d6355a24bc2c31219025624b809509361b543008df10b9608ca56ec1e904912b4e1bb8b4c955b02f41934a69878629a45a64a7f866a23c23d4c5750f51297e2b08c6e933f267c19d88f094670b2c486c373078522b65568b90914f0dcc6e6481f8c3612a456947b792aa32744a647a98ac20052384ce5d03de2cda246c65f1cba183c57441f58daa172c18086ff0da60e7437f830115e607d2116c5390a4a109a0fac5cb06021b242a58575002a09ac453864d0d220d5c09d83ba839b0dec4098a69160102d63148c34816307d438480b1016a249405bcabf11bd02d60fa80b5045a073405b422d837a07d205ac0b5045a09841cc87a903f212323d4c1f5016225e211acc8d1c7d041e0048011023a041a0fac0b50732003c13081f5117630820fac0b507320984116823503ea12362448290846b003c1cc822d00122cac1308b8702c608d41cc8a5e84df2b545284235846e0e640078261045a0c0413781f90516331411a81d30d8e2f4a11ac2a3046909be0b18399001e00245958261045a2e1c246826f199a0b447028eb0891b0e640078009165609841168b8702c61ea4147864f0f6e0b4424688ad06ee286c11182eb1ce239ca3dbc2371d5a269c4d48e3f0b6e088c6bb88468f530e640078009165609841168b8702c60adc24687a9134e26a432d8d968f53058c1cc800f045a00245958261170e0adc24682371d5a2e9440f865b143512364ba89770cb62f1a05ac0b504c20e64007800916560054453813b184d02d61cc822d04c2003c0048b2b002a229c09d848d02c62e1c3db80b5127624a445d8add051624f40ea890c816b09840078009165600542e680b503f20e643d4822d114e04ec75540b5873208b4130800f00122cac00a88a7027612343db8a33170e09bc05a4a338732003c0048b2b04c208b45c38ead0c3a2b744d3426f8732075414588bb134e07a44b140b58f6e193c1cc800f00122cac0b18261045a2e1c1378963016202d44d4426f801e002459580150c9e0e6411682610f5218f40b18067170e22ec56e826f0769243672086eb1b1a211a137c26f12ea286c270cbff0dd6369a137c1b10132138471f84810bba280c4e288d10d620fdc1f889dd1cc21e64430888f04de1c8c47d8e8d121a2852270c847154228cc27089769467213c3df884714fe3b2c3758a328f6f003c0048b2b002a0e641168261114e04ec24687a90b9a2e1c0b187b71a4602c449281f91d55348e1de8a5f8e0a297c0ea81f91a8d297e130828b056e3b223dbc00f00122cac00a8399045a0984453813b091a1ea42e68301039a297c3db4ccd943607a44bb481f877a207a52fc399045a0984007800916560054453813b091a2e1c0e68ead02c60ef432781d503f2207e05a8a1b115a25da3dbc1d31c5208d20e6c1bd01622b7438485cb045a09841cc83010f6e073414581d305460b923dbc0090732003c5958add0122023c1dd84890f5107360fc81cd12f106f60588399001e00245958261045a2e1c4ba81f9072603d447c40b195ba172c0b18399001e00245958261045a2e1c18081bd016207540f489a706ee0bac52f40b1837a058c058837705d60c3452087e11ba912165ae8a76816f1b54116826107320a440e387b6816306f456e8399001e00245958261045a2e1c4d380b1056e0a2c0e689aa81630e6400780091656)))) (q (q (q (ReplayFast.packedGroup 6 0x132c72a80d09e370d7c5cf831f12ba08340fe836310ca264c6d4c4cb1e35341611183c91b521f84174879b1a0a0c7a7ccc417007613b27cbc025037e03927cac75700b1346e205820b1a353e4e2888a049f23214455085f50d62334a411c68110453e3e03184070c6611427c6c0fb10c91ede3db895a9643002c20a495186be2c8437f8e950e3615843368cb706e625426e1c2ed1b85295e35a86b114ad3e2e2e2864c9f1314445524f87943e27b446689c11e8e246a729c6c90e02394a352c6a50b453d662e48f589f0b07a464b4f83842e327a7c0c3c50fba1f7c5508a3b16760c32795ca1f18fa282a660c5831dd23cac66084bb1eff0fc42548a4a97c3376c2ae8be09e8f0dd46058889149e1efc7a34f7994463de47bd4f7d8d021c92659ccb312c13dee4448c0a9ef31efc52788d1138a27c47a34f7589a2376c7ba418d831a0d627abc73315ad069609d81a49e8f0dd47ab8e159e8e0bc470a4f57857a3d241e242c5858a3d5a7bbc5b70c26354a538c97d1db229c27bacda712293c861b082ed149e1efc3e98f2107893dce2cc83c499230d846558897149e1efc6c382bd1b1632445ab4f7181be36da7b7c36506c22412795c9751e5628027b6c97106ea245a7b4c0f31ed13dae01280e49ed3039c00b4f6789721acc689850c9ecb1c84726868d18ed3d8e358871d0be91d262de868d0f121d226e1cdc316ad2a8e5118e9105cd02fe46289e71372275c5088a0d06ee1bac605887d1112220c4438aa1149e205441e8e4d1b1612ac05f87610e8e07640f38e7b154631ca77bc6ff1ded3d8648f853712291e7651d8a4d0f393d7e507853713f93d7616183c30fba1f7c5508a3b167629f27adc7390b0e1d827acc2650c993d5e703824c9dcf0f741ef89b90b0613ea0d2c1a502d501260248ee69eab25c424b895497f7003409e8bfb012d3d4e33a8d1c97d31bdc5f44f4f9e9e3d4c4a1837912093d4e24b837512053d4616189569e9f0f0c1e282c3033a240a7a6c7210e4a1bac2c18a109e97037c5f64f1d817a039272cc19b1cb1305678e8c149e93064c0cc87469e8f39ec4b64deb8b0637aa640c48f19013d16550821507ba395c4dc496d92da0c327a1ca1119562652790cb57178a0f0c0f38f209e8307a479c4c9199222f1279fcb1712f60dec4a14f3d924a0ddc4a04b21964225841b189429e7707041e14f1d8e663c7279cc3f11092293460c8b909e6f1ccc38d4f35832e1682799cd891a5625ea493c927124903e607480f910c9367e50b89ab033a1ccc1688621173a367c420864f149e0f1c1af837d06ca28944c98f318dfe1c6a797c58319562a5459f4f2d90722e7261ec1e907e230f2660c9d71982243a795ca0b1982246a794c937126a2404660c5831981384e44b888f0f7e212470949858976223c44a8a4d101a2612575c62315d53c9e1b082ed0dee28444e688d913f2281c6558897149e1efc3e98d8707862f145ab80d901c20702792c0e701e621ba791c0e701e6210a78cc0e701e621d256ac35f12f20b9c56a4cbb9976340a660c4bb1e312ece38087030ae2305a185c35f1e46247c0ce80df1982264c5d98a2507362574161830a9767037c3758bd90d762eca791cf2315ab28941d7839d12ba264c0f08ad49e470d7c46a89c913ea1bac3858889110e293c41e82bd095602fc0f081e712ba3c8c1cc8992817f1bac1bb870b11121efc43e8aa1061a0c5405f82ef01c21ce43b08587179d3c8e37583770e1622243df8a4f10fa1f341768d8716ae2f141e18f2181b2070256acb5715aa2e12209c03d0aea104a737c2171cde206a78fc55f0ae231c26edc6fb1bb5113e018803b089d3c7637f8af30e353c6e09e80d09e33037c5a34f178ade3c0278ac3a515ad3c0600580151e013c4e32786751a1a1aba788c0f300b606ac09547ff88221ffa787c66500ea09f2786c36d13253c2e24185769e131044783c20b0bcd2b661bb8ad914493c1676b891e9a3703cc68d4b0584022c12781c6770cde305a780c01310cd3bfe16083c29dfb132c1f34efb90163b9277cc00b002600544174ef787361c6a77ac23305520a8c1578d6b0102082c1454ec385a218843a6880b048a336c77241bd923625642b081bd0ce23b0a779c6290a5a1b9a778c12108f93bbe3408ee49ddb03cc775c0e710c92bbe2ea8aef09b93b1e3388ec69dd33ba4288851713ad3ba64fe851513a907060cb81c09dcf018404b4ee585a23172771c52d084a2dec3028607022604842e485cb15ea114c2288693080a12de04884b69dbf06746604e47842e106c7234ad986be0dcc1b0895d15b2264a58dcb1b11cd208e30588230c0534ae1838edf1a560ddc4be4edf9dbe26b276cced906ea0d844834ee1801a001441f4edf86c2265276ec9a106ee281a76dc9a106c2262276cc97d06d62422629c10918a53b5e2b08575182d3b5633685e69da73af42f24ed183aa2d5a767c4cb0da53b361f58b089d97002c009801510853b26009800b002a005a763cea11d87004c005882e9d83002c1074ebd882210342378013002a0f8a75cce950aba305a75ac74b06193ac600a8828924f0d844934eaf8096013c2844eab8ce215843a04ea98d5632a2752c1c704653a8e1d78ad6980319cc6374be18ade31ba308cbe1125e184449e4be18c3e184c4ee4aab82122aaa3d4cbe11802) (ReplayFast.packedGroup 6 0x8fe2558d35139610ec21b823f093e0f246f2859b0e450c2e4bc830b13be2dac50e8b350c3e0fc47a087c3106e226c446821b1a2e1ef43dd881914a630645c94d1791aa27245dc80d901c2318639f87771a6a043a5b5c2eb15ae25747ab86fb1dad2b5e1b98c61092d05fe0bf83ba83b70fc45268f391722135c0ed81eb097e1dc639f877101c50c2e4bc830b13bd1866510861913bd1b7e1058414837b23544e486e90dfe1bf437d87231326305c6c38471033e3d9205fc50f017e269456b852d0a7e3a6419a86df0dc61b94504897313fe12ec4ec89391a2e285409481bd1426187c1f88d4b14322dac1af83af1ea23a5a6a5c2eb0dd60ddc6358dd10b6a1af25b5c71b0c9e2dac7084d1785d6107430c8d6e95af02fc50b48138586204a523c7250e42162435a86b10de60c942ec810b07fa291a4f6c6070c02071c1584611973e1b2c7ab431785f62a72091c85114b6088c5bc8e7715d228d417a82f702f21a3c08787730eee3e7c39c40bf8a1e048c296853f1d320cd436f86e30dca02fc4b189a31342160c4cd89290c2226a40948317134d184620e8bff1a9637aa05fc0bf126a24dc49284bb18fa250475381290c220e741d780c30f521bdc6e185b518d5184649d892f1d8a2b5a0dec6c70dd231aa05fc0bf12de27f42c1895112a618440de8edd140e26566e888971d6d18460618edb1956374444b41bd9dee19e475540bf817e04a43088583037a25a445c89af13a231f464889e101860e7437f8e950e3615844a8894d016219c4009800b105106f60de835f132a25947738dd1104926566f189ed1d16392c68b897b1e4e0e644ca4e4b873a0ebc0618943114a253c64849ed92ea27b44668f2b19220e7406141bd9bc606f44e689c10c3e2b5a0decde30b06052c0de861f15ae0c5c4bd4de38b06261475b43178c3e3d043e1888f111a0c5c3924d179e7e0b9c745895e95af2b5c36386fb19492b5e1f884bb0b061c6c327898509ae2c9c4e1c8170d62392a0dec58312ea27b44668f2b1922030c37f8e950e3606f44a8c3731eb918464b889d71416187c7a087c310c2223410b8eef0c0904a62e18d510c0e00240e389c2817f02fc2c1812912a225a44ee89db1cee088c30881e90f2e1ed441a82451eb629da4a8c5831ace25dc50d86110f6f3d0441b8e1c8253160c0948d671cee25a445c89af13a21f7463e8497192227844a680c307df19d477b41298b0623444e289f112ee2a8c64880c3073a1bfc56b87b712a23d7205fc971141a275c17580bf16f218643e18a5b0f8a3d043ee889114163d5475186e91905048e4d5893f025213bc2a083ef0682048c09381250a1e27d44e48ac51a2e0ba417d8d45132600647978cab021a225c52787cb1f360b3c6f14d17872a23544e4842d0bd60c1c0a58d17143a3e9c7d48fab1f4b264c1798fa49f5702c44328b01063d3e962c18cab112e223c52687cb1f492c0609e80d102d61b245804fa9840e0c7a7d3ca1d0bd60c1c1904a8d951a2e12190c95d0586079446a89c913ea160c0a5861d1a761e6c3e28815152609147d28321167d3e9625d8db707fa135a6dbc323064a086c08587390e7e1fbc3b8842101c636da7cdc323064a042c6ef4d17872a160c3128b9f063e257410681fd058639541e187dd14b608545508deb16761c9420d8323062f1a0410b860482530d040948127024a143c68b82e90d960c5c17d831913ea272455e8d451326277c00c8f9b12ba3c2c7ab84129f371bdc5c283630fba1f9452d87cd154220f41918325069233ac06084ab1bbd104e04084129a2f0fbc1a08123024e049455e8a05141e277c1ca8d17143a3e94745895d0db223544e489f5063e081c0fc8865099636a44c986f719ce3e6a7d2ca05072a3a2c7d0895c9f4702c44324fa18db20c7c10381f910ca132c6d4899306ce3e6e5128ddb1dad345e36c85c31a2d0e561af8395075a0ea44c98a2512ba1bdc5358b849a2f2e7c18f895d041a07f416188651caa0f0c2658da90fba034436989930f9a04b43748d169ecf35a41914f1b87fa1762121c3f1086e10ec2cd83c904863ce2785c08102d600f42a78f0a87df28844d583ef068224fc78d82e905f6264c5bc8a9719553c6e1f7893f09de15041a08f1b1ece10b42c1812513ea23545628a1d05ce184c2db82231cee28943cb87dd108e0eb46c582bd078a0c7c0cf81d50e8e09242ec875907fa01627b3c583024a143c50e8e770f2e20d41af831f03aa2db47adc3bf0b413c6e49f8341024e049478d897e9cef296c5508e769e370d7c5cf831f041a07f472ac35f10ca25741bd8363144a264c09e86ff02d60d641ae848b0556021c04783ba87df28841f78abd13bd0fbe1a08123024e0494287842d0a820fbc4d5897f127d382e1d58b9e87df26ac1af83ef0d8a0c7c0ea8f1b127e33fe30c89f5139223545028a1d07e216dc2ec8847109e296c4288aa10f422de451a881d05ea0bdc59d868f00aa015c7ad43ef885a10a472a893f085a10a41af8f9b0c320d7c4fa89c911aa281450e83f10b6e33fc42383ef0bb133fe11185b714b621445508b7915d228d47b382f716761a3c2c3810f0ee61ddc7058d690eca1e8467f4f9f8eca33fe1678cfe9f3b08340fe88649cab0d7c72a8f9b8da20bec17f82fd0a1a2d044c9816b10ca0d8c040895c9cab0c7c10681fd10ca)) (q (ReplayFast.packedGroup 6 0x15d476b81fd041a1714336864d10ca09a409e8d81077605fc047808702d5110e221803c809b013449f4b878de61c7474344778d8a2d221cacb2b100d01360de80f5017e28141ca804d144a1bac0768a1d0c222f3c2be84770db22fbc2fa86eb11aa27244fa8c0b19ce21f45c089de8beb0d9c1bd899312ba0e4c05885f48c2328944478a67088e1c1a076c0f51922264c1b38c0b1112293c4098ee712b9013650281bd072a03d405f804d143a18442be84770db22fbc07689df084a2e0468b85030f2e1f7418f86cd0d9213240ea8b8713da257430682c30e66289c122871b1d2a085c616867c81db23544e483070a2e187c076857d16920c7c65c8b8795fa17d6103886488ef161c2c0857d143a281446a89c91442088c30985b719fe29843e187c70f8a21243a6880911223d8c2fa85f71c9a1a3420d8b870bae17641228477059e34c2530c5b70c26088c2778b7915d20bdc084810f0a0a1dcc20d8d690bee29843f34cff885a33fc2148b8783aa397a308ca1d140a0e5446a89c913ea13bc07a8611144239e44ef8425170e1f0c3e2884911221c8c37486b10dee264c17d8b93031a0c7c4ae81211dfa183432f8cb09dfb11f401d8450970f0e5407a8b8713261bdc2e087230212225c5818a4f0da2289c7d08dbe970f109450e8a05072a27244fa86ff172606344ae810902420b0c1928b8706521ae417b8897111e293c42483c9032e067c6ef80190fce183423e4e798c3e145c46a89c9060e36a40ed888e9b530e5439186f713262e4c65cce8b12b9184638283070446184c2db8e771cf21f744238611083e1fbc3f987d50fce35a45bc87c70f8a202444885f50e461a3c37b8b2b1a0a0f1416183888fcf07ac78d46118c260c1c28b8cff03aa0c7c1748b7901db076c3e1404d872a235c07a80bf009a15f4648899301da1b64308895d170a1f7452d85c11692042418f850703fa083477e40ed9922264c07a8a210fce296c3ee8b8512ba2bf45cf820901da219468b8d1b0851324607a8c3d05f63e7418f404d872a03d40268a210fce30563e28891085d1f9e1118b7915d22434174810913260c7c6d48f9c809b03d402686111326257437b87e717092e065508a5b17012d2617486d116920c925c0c42518122b560848b86809b170c36c83ad01ea30f417d8317063e07f410683e507ce013460a41bd927e06f44fa89c911aa281450789791e522b546488c7d13262e4c5124b6b8a22160c52d8215154222346f58b810e4906f649f81bd06172dac4bc41bd927e0c2c50289791e52145c1d789df037a2cd465c4f518c262ffc2db87c3147621245dc8f3789aa17620dec3af03790c2e18583af1e5325e44ae8e9985d62b5a185c30b12f22cd41758ad712ba32e664b8b93132518fe111861317fe16dc3e187c70f8a21244048891197217642fb85f5085e18fc1fb8d70970f1b641948325042e1ad459d87210afa1a045c3418d98122c0c5a086d103192e0610b8b80861725e41758ad712ba0c2c0deccf514422ffc52d87c50fba22440de8f5686170c2c5024d1b80be346a72fc31f1a2f1b1472f4c3d81ce345a217c6870e4902fe2178537142e10bc29b89ab085e14dc49f842f0a6e148c29a80bf09a23d844ef8a0f0a1e06742c1898185a2260408b442f817e10bc4d289191e52143c29f8e9913fe14b450484bb187a3cbe19a89729caf079462f8a6d1cad30f64ec893913fe0dd406f8a51187a1ed45098a5b1c962ffc50a4f29885e285a762c2cf03320f2272bc2c306f20f0a217c0bf0a1e10bc48489ab0a5a14fc74c89a30b06395c72cc33512c5395e4cd89a112523d2c06f8f71103610743df89a91772392c4d34bb581be2ed426c84bf1cf510be05f850f085e24fc2968f29168f0cd4492442f817e10bc5a34cc18b063e244208a4f188529be1be8a6e885f3a6429f852d0a1e10bc6604d67866a25c2217c19d1d8a26d44f189fd13aa160c6b38a031c96280430f8f270fba1f7c3f28a5b042a2a84424883d145e2c9c72b8b3b1cb216947cd86b1085e07ac2ec4f27833a310a762cec50fbe1f9451d883d154a160c19a8f6d12e23b6e06f8a509d8b06741e483c506ea0cd43864cc19d3214fc296850f1ec2245c48785831ace2474725833519812cae0cb8b2a9983245c660890494df29bc6054b47817e143c4fa89c9140a247c0ce8ec5141e160c25d8f891b3620d442086b514b608545278b47145e0f2406e82cf1f353b1605f891f140a143c2958d9f9b3e277a5eecbdd0e41265606e80d71bbe3d9a093c043008a0ca205fc0bf0a6e285c05f8537135602fc29b8edb127e14dc28789951d8a160c5128eb7112e223c44a8a4f0f96299c4068813145a25740848efb0752049c4c94efb86ce302a093c0f70a6e0bec1c98207024e3eaa773cbc713260d9c6df49958a6e25e47628537144a36944ca4edb8ae602fa762c5230a6e283a755c3771ba13a9e4448a4f1025392e36a8623025137ee1b08dd096e7010c6bb8b729b87124c1688aa695cf0f741ed84a915cd35be25d85831ace23444e289f10c420b442548d3b1c3a1614525879b102a210421884d91bf637426a5cbff0d0e3bec3e34d178606345a546c2fb1a8a264c1038cab151a257268bc1131b51306653e8946926724cc2104b938dfe3b5c3388f3696d7289424fc6eb06ee375a185c4ef0615) (ReplayFast.packedGroup 6 0x293c51783c91057067c7cd47db854a133c16880b11372282c42181e90c3a298452444cf93ae276c4e888b9135e07a400e42a585a20bac6e18cb90c4226042548aa709762dcc5738d3b032e067c6a486831b061f1440a8f9b0f82038466741cf92a21ea44a488a5129e25644aa801d89760bac168861d14c234ec3cd8a410f8a2a4c64f8bc9177228bc10f821b003a381c6124043817e013401f89510dfe0e7438285cf008614447748dcd12aa346c15288430aea158431f4043873a1bfc02180b1186e15d42b081cf0c7e20a460a862f099d18fe181813d1cd2004a267c3e51b2a20fa0e7c42d084e2bac6b788c51921010e4a882eb060e25244a7895505a230544ad86d51572170c5da8b6b129a1f741e48191032e067c02181cf0022083c38a8ca8839f1b5437f839d1056047e18081f50da631e426781cf1479010e00c80f300be3e6c09581091aed00fe4a8839d187a00fc31f85170fb60b440218517182a047c16886ff073a02c461e86d7117a330467381e90c3a0064594884f112e1c8c3928aa50d621bd43ef85d907920f6c1fb8197033e30c245ecc1505a202c428b8c3d13b63a4c4148e9d13ba07a400c80f316822ca40c8889707922a943ef47db8dfe1ea44ac894d1ea2256c0c681090c3a226c3e187c511222a9231fcc3d007e0e745e984ef19720b4460a811f0c7e010e0218041008a233430e8982823f02c461e86d70dfe0e7445e89f113a2047c3ed463f982a0e7437f84ef197202c461e86d70c7e33046738019149220d44208a5b151a087c4464ce787ca20fc3148ef10319292602f80810b3e12742ba85611492002a660c0b1187a1b5c37f839d105e286c002811f81e6063408f8b408c7f0b440588c3d13b63a4c4148e9d135e07a4079863f14c227745a081910b412d0604086ff073a05ac2ba8561168204ec005867104ca1724147864d1d361a041ab8725152e2d2265cc42d1d3a0b446488043008201144c14bd389de254437f87a912b22f4c4a6863f12b60634084804b05a2226c5b68c058f8e085c3a68c9e97a725444a788a51292187c1f88f410fbe1f0c3fb8837111e2ffc11fc89b111a087c11f403f92a200fc28b8bd3016230dc65c403f89de30140588c37007e324465cc82919ea20fc60acc1517fd32466e18296986f15842ba8081041630b65a7800a852f0b443108981095238745538197033e352441a88370d061d9452d8a4d0eee226c14b80d9021d301636b8951176a2f4e4a68cf5180a256c60a888c976b0b444a88d4b0c4212a44ad8623190a20ec70e4b938c3a3d041f884a90fee218421f86ad086e015c345868713952db636b86291dc50e56594884f112e33443918725154a1ac437a868b0fbe17641e483f707292ca630e82d1149e2a341e4859d1a912a964248a3b0e462cec3588f3706212a361688a4f0f420f245e98bc894c320d442088371542293c42487230e4a0f2437a868b033e337c0cb8760949319c45a78ef700761b8422a4985897e2f32347c6f70e463c8444b404d809a26aa346c0df176a13643be8747097e066c09c85a7013e055a2e8c223186d0c86111890c809b013449f40539a6e0c8a026c04d033a28146608053143a01340ce80bf037a28145378a2511aa272450783210a2e277c79387dd14b617442be85871702298451045d19542296c73b87231676288437486f7064a264c084839703190c865078a05033a29bc51281bd11aa272479387dd0fbe1f941908a5b149a20f44ae8aa5075615f42c3847714c228845c089df0c3e3ce45248b9080a701345028f270fca20f402980878b063e22029c04d140a067479387dd1542296c3f188d5139227d450780870a2e277c67a8a211cee2de457485810b0e165c35a82f70e423934087868d0ee61ddc3bc88071ad21d9403882cf00a602b2043ca0f009a02fc502819d14de28940de8f270fca20f43ef8a4d0fba296c552857d08ee0c844ae83ab04122e7c06980f9010e137a190c7e5107a281455285870afa06742d38e1f141e1f744e489f505860de41908a211702367a190c7df149a1f7452d8b7915d21aec17b8abb09ae043c3468473165106f6502897901eb0dd406f826f0789021e1f58f52809b247c49f804d037a03d40438a05064227d44e48a0f144a28742c1851109761bac1738eb71b36225c4478895032e067c1df87cb0f422934533880d09b2135c3838a2d017a009c2e985d11bbe0912190ca0f144a0b9c1b3837b13262f1c4ae4087940a01340de83071392235450785830642021c1748d4500322612043c5110642225c3e58895101a28bc4498809111e21243d080f5010e287446a89c913ea0eb4183831f03aa1a3c51089b3151a2e4c7d24a8d8a223e9a4d9c61f03b51a3e30985b716f228d43478b6d0fce0b3c6d8432181ea14440438a1d075a0c1c05f8cab164e264c37482fb063e07545468c2d0f8e35dc3a68109025601440188fab12ba0b0c4d98b6d064130b61d68cab1326160c59d80f50a22021c50e8b79144236a45c98fa6951b235c134c1ab02c3058458840878b0627244fa83ad010e225c44a8a4f0f96203441e8a2f145a042c134831f05d2351419180191bbe067c2d04985912e1f2c5bc8511130a36da134ca8d03fa0824106895d05860f0c1e481911ca9021e2c183ad19562c9c39289930dd21a0417d8bc7063e))) (q (q (ReplayFast.packedGroup 6 0x280456b895301623c6443a82ad13aa109431483950a050ab630e81e905a212a415687c30f8e21243a6880b19a2327c12686af043e015c6f042ad8102001444d8b4902123c442838959099204ac0188575185907d601f804d066a25bc17589e3136a230405f82d1182a280c15689fd03ea28040f4861d15ae254c058817f1e3221d400c842300be10ec3e187c714b61f14424874d10161f744488d3b19a2327c12683c90e46167410f80a3032e1bd46f086ae8877226c44681090216086c09580e503222c745dc442393fa0b444f189b511823ba44ea8d3b13021f140cb882a83eb1b5419a896f091e170c31184b703ea180c300821716ce254c0bf87fc83eb0cd44b7868103ea119c43a817f12a50ab619a896f182a280c36a82d105d626d44608c3d0252280456b895301623c6443a800500322d040c88a5d07921f743ef8a5b147622345dc824384363c72094c6d50b86188c67a812913aa1ff44a981e1092e3b0c3f1403f809a02fc01f82430846160c6b380c305e61bdc63682d10b0e160424882ad08761f1c52d87c510161f7444883c90e42067c2cd8683066a22a44b289750f82187465a443b9a7e049c2e08109066a15f4282841b12ee302474e896512d225d428b84a907e2272a156c583018634fc4e382d10afa10ec15687c714b61f741e485990b360cd44bb89690c461f52156c0c30dee210c156868115322e1221dccf507130cd44bb42ad8712030c2e081090a0e13243648505108610a42fe8df9066a38945b78693196e250c04182ad051d108e121803f0b06161c248857d009a02fc1ce86ff066a22a44b2897112a225d430e84230f86260c229851703b5108e19a839d0dfe25d430e8971187a1c344b288a9129e114c28b8e8b07e2250c0588857003227440848329064a0bdc6b48ddf0fde067c02b84230792296421d49d187e212a428b861d0a0a106c4e5c43703b61fda4a8c58312e21b5c386857d12a21f1c52d87dd079216642cd898312ee188c67a87d512d1260e3e288910f8e202411186171ec6320a4a8c6d70dfe2d244a789770b86188c67a86d31bf213242ba8c70929f17ac5bc8b430d6a21544488eb2848700fc0268243129b030c37b8dfb1293225c462c83f0e41210e36b85c1121a042410b85050a0e10a43668b68907f0d8437b82eb15ae344464b8c6d0d061f740ec81e714b61f3467681270b820d241a380c1189d0e563668d5084870bac56b85830b0e160424880bf05a2090c46289b912aa02c40bf8f231086006461b8a0b03d2187445e89d700be252416888bd0c3a07a444d888d0212087c0958a8d0322213c1e48cdf0fbe1dcc51d810f01b22ee2121c1cf0dfe0e741758ad70afa013405f86d7187a0e5441f8243084a063431488cd8a060484366847d00123542121c2d105d62b5c2c3858109223a7412189db129a22e44d781e9129230f4058882901023a4c2be889b119a04240188507169e13241f6c5750015090e0e782d10b06161c2c0857d0a2e12a44a787c30f8e296c3e287fb0fba224443883c90d161a0c0cf89cb086e090c1f68d1e929f12a428b8c3d05a21bfc1758ad711362d2408485050a0e013c25c84c9129e02c467d80f31e2225640958ba912a1256637f839d02c1254604080f3025615d40188b4f1df1253e28b8b9312b120fe61e81cf05a20bac56b83070b06161c2c084911d5a256c50d88d1138a3334058883f1dc222f44ee805f119a25263e187c714b61f14424874d0fba22444388cdf17921a2c0518760919b03cc37f839d0afa226c5a481091e22058409548bd8a2e2e4a1cac6d705a215f41ca862319ea392c22e87c714b61f741e4859b0ffa16643ea894c8ffb02c461b83e48fab1884642445d8c46170c36b86ff073a22345a482170c0607d457983e50bc200ec654439592b602c461b883e839f0b445ff86870c2e1f1422e403f809a00fc0e780c287130eb41d78942839f1bdc39188970f96243410b85c102120bcc5bc8999024e225440687fd149e0b4468883c9032e067c19a896512d6047c4b885111bd63e6c62b8c80823f25dc08f8b7b0a2e25a208fc4ef05a225944b58977039e311a01fc705009a02fc1a2839d007e0cd4454896512d61c341528977072a25c428884bb023e25d469d879b0f8a2a4c4258a2d1bd6042c7bf896908421fbc3ea88a512860e24058817f0786215c3f2883d1491229630e81e50cbe075c67085dc823f0e7419a85c3091e12dc08f817f002205141078cb71951047e36a839d0dfe047c42b44b78c462ae420587151611123e2138e4a872b1bfc24784ef12d6259445482d1054a0e54229c977115625a46a08425031a2db4090840588fa114c2288009080a12dc119448f89de25ac4b288a90e1a0a944bb8cf512d20e5628b81ce854b1a1c6ee8724839f18844c084a9154e065c0cf8d490d0e272c2548e1d106a20e455087f90e4610dc021c3ed1bc900fe02680bf12a200fc02181cf0a22145c4f388c51372255450580b102fe07a442182d10c3a00641ca41cf85d6073c267848f02fe0a92417c88d1bd6391c392417f8dfe0e740738303027a36041ae826504be05fc0b580830ac2004a247c48f0926279c6f587db952a1c92267cb7311890a9615284cf05a20bac3ed882f03d2187400e83db07c23d14735482f816227044178019149220d44208a5b042a) (ReplayFast.packedGroup 6 0x226c3e187c5149a224443884d719060b04021411f926a15f42c189370dae2fbc2c38581023e24bc0a382959c7607ce67a8425119a30220a3c307114224c449e81470f8e296c40487dd14660f141e48de91246249c16a80b10e8e20b43f48c37083e251449d4147927a0c1c49b86d7113622340848229044e1414283841b0d9a13240a388971126293c4048a33078a251449181f3124d051e49e8687114224ac6418ca70de6030c62a814705aa357c6f9860d1d5a193c3fe85e3124607544534147914224ac49887471bce1fa43ba878f08e2043c66b80d9028e1f743ef8851147629441b98000828f0e7451983c912460adc05882650ce220b4040828e823f24d42be8583126e0a540a3811e88a730c46f28720823f24d4229811f1129114e36b889b0212141c36685050836223410b84a90a2e0c2430d83f1086e1fe479643098dae24ec720845d0c062fa40614295885a160c49b857d08521414084889b028f1f2408fc83d174501de026801d168e013400e8901126a22844958931023e24f40a38197033e0a5471885170b3a24bc67a830912761f0c52d87c510921f744488a330e4a1c8c233868b0d6219741fb847b0e9e176c3ae802300ed0a56450892b08a60a543e487c5096f20f44488cf708cd0a5649e8e3b125e1b54450892b126222341848217126e12dc41a8cf708ce22544068deb083632043028607052a304a25bc215154237ac6f68420890312ec67b859f093a119c4478895149a203426b8be31bd5119e39287230dea30c2229c8a1125624c42298895107a3872229c7250e461a2c3598d831bc9051e00e80bf009a047c49e8935028e38c428b892f06121f2452d87c5107a1f7444883c90e4a1a842d14309913626dc4464147927a051c71d8d9b0b421ac435986f7106a210441b8df50186296c5508a4f149a2124446872514660f141e484d9042e1a04491869b061218140bf85d703e71ff449d4147860e22844958117106a210441b8df514b62a84527884911361c943918a33078a0f2408486b10d661bd4491835f124e0adc16a8d83016205fc618882d02da001461b80811e22025c49d825f0901047e00e893505d6228449589310d0e1c9444b888f112a224c52787bf0f962124406883d101228cc44d888d0452089c08f8197033e2cac3a387f30eea1e3c1e581f3028e00020f9c5111bd633dc2f78de50f110006087841f000203644a281f316310f2e25d84bf021d0ee645089310e8e1dd40fa8967021e03845f641f581b231ca0a3c6870e4a225441e85171c39047e51989230bd60c1c1e283c9124e1a94058817f105a03cc61b808112763ab42db8b991c7e175449781d507d6017c01e4087912e1f2c44d404b9b3616843598dee803b013405f801d0096021c46089b513c6281c7a381f4810f067407a8a6f0845012e025857d0b06021c4fe81f51e4e1f8c40587df14761f7452d86d706ea226c5ff888d14ee042450182171402302431185c313aa3bbc30140878096160c2be819d01ea08fc19a897712e21c341e487dd0fca2e0441e8ba312d1012e0ce804b1e4e1f743ef8aa11cee28ec59d8a0305a207d41ba8a7d1d2e3e044a98a0103aa323a025c2a50096067416883c90fba1f9452d8aa1107a049c59d8087064a0c8c0848217066a047c4b8404b833a0bac1ba83cb1f0208e43aa403f830a051a00ec04d017e00fc48a801d0096248424f818c8097012c0c6423f930612dc35a8b78809715f42c189170dae2fbc485889d05d62b5c48181cf123a0b441dc891b047e243c3148c091702012c3cb8f831dc50ee633a8ca9041607ec418401d807e013405f801d031b0cd4482401d922a242c488889d05d6127c56b892112060a9448e818d122e14441dc891b113e00721dcc4bb0a221b5431185c30cea2dac2f0881107710636175891515ae240c488890b113a1a3c061849f12420e6c37f82a5123a1b5416884ef08a6246c233890f0c520634084804b1136301477144678a2e32e2229c6230b8619d467a85e30bc204a624186de807f013401f812903ea281c76e8eab1ef504a601f804d0252119c05f87d486531bac28b84530f8620dc25583290e0e220c40a884b1a9d0ca62c185870b02124432b866718ee201c10f877906460ca417b810e8fab161c2c0849105a21cc421186eb096e0a5c19a88a912ca25d430e865b1c9e1c1c34588851016321a25bc6870c2e320c4c18a9f1469119e2c1849f1422127c2c18587017e119a11fc5830922145c1f8861f072a1f7c3e187f7106e223c11f446785a2073c39886d714462ae450f8ef3117a2782094c03f02520132229c517136510ee37b890d152e1c8a211c33512f50e261818a64855b3aac44b8bce825302fc152873102520cd44bd89770dd62f3c4478a6715721c1c32d8974852f2ae41c44129854a0b44094829715723cac0f48e9706ee273446c89f91422144400e429795462832094c2eb054a13bc36b8129052e3bcc74e82ad0fba1f7c5508bcf143e27841cac5171e810ab61688dd50792287c4f0819711790a5e5118e9114361bac6ac41298dae13bc1528ab9171627c446889dd0a2e0a5a01fc04d007e04a406186f7055a225c3908335107e25ba156ca4f1a2207d619a896e825300fc02680bf03ea15f42c085870b0627f461e86d7066a25bc17589e3136a23040e78a030252)) (q (ReplayFast.packedGroup 6 0x28ec41e889b164e1c94085810d0de61bd41508dc714a206fc012873b12ce200c25285a28b3715cc19a89010bde24920e7c1cf01da000430c833512e222a44b285830ae6166c48287dd0fca067452d8aa1107a2cec5938725064a1bcc37a868b021a31542d14619839e03b400080bf129a15cc37f82eb15ae186432b819d06ea309c3aa8dd10fba1f7c022821f0446210444b8a5b1476226c528830d14ee02f40ea855d0ade1a3c33386751d8d1a3e2c38583021e26e444087728ccf1c8c39285a30b421bcc37a86810cce043428a8c55135e27145b189c08ccf3b2c7ac8a0c8caf245c2c182d1054a247436a865707821bfc6d38e710b92376c338864d06061a044188aa71b72243a32bc39b0dfe1b4426284c71ce200fe1ab803f06b918661758ad7060e240c7a78955033a0dd43ee85831cee3e044ad81d50f5218465b1842703e5073e0768335000202fc2b980ed0dae130c0e78905033a166c3ee87e514b62a842fa883d12ee11c44b484a9098615742b785a318e215f45a48dda8beb296c73b8bd715d1166e482819d0e1a0f220e7c0bf000203b4175857315ae073c2f7859b01863b6437b8dd1129117be36b84c3033a0dd41e287dd0fbe296c51d889b14a2042406985090a0e13b42a48499011e06040958033088a01a22cdc5730dae130c481891d0782166c07580fb1061166e26186d7078213b47ba8da7060620c42a8c03700762d3a1e0c5cb06130c0454e40ed80020c2407683c1127e289450789791d6e225c4478a4f14ce154448f819d06fa0f122a8c81312ba0ea477d899287530ea46b28067040e21942b8855f176618fa1e0c3c1127d12061508c54878303b40008a0f0ae6247c0ce858311aa272462187dd0fca296c41e8aa11cda2c9c59d85a30c7a1bd41928323021a087c62a40ed927e0f040008309017e03b2091ca5b15420c946c98bce81db130c51289790dd611ec48f848101da18445e7857d0246264c1b385511816288443e86d914b626c42834123890203b450e80fd11aa27244fa84c309de30f417d85f5150a302c7cc887d11122e043d08a210c26048a240c35f0752302c753895c88f7067453744719606109456a43c1927e000405f83090ae6130c4bc891f033a39b41e08a1d08e2288436c85c91bb60c5c4c986f71a061f7452d8aa11a262d22238c91f033a35ea1e0c4c301fa39b437d84ed0ffe101c6a288c70db2288430c83c11c1625721e0c2c3078234141cb899286130c1c1a041f38c46170c36a89ed194a19b465441db881617a208fc6871f21013628b8bcf111e225452681db107a29fc5c840018002268408f89ad0dd6013405f873103e6268c2c1851109763adc6f18699111e22544cd88151526299c41e84d71bd61c1c2cf83eb0836196c24e89a70c5e112a0f9c9290dae0cd44b1829513522ae44d38ef3133601de03b81f2852b08fc60a411f809a000408f8e58828f1a1c5ac8617112e224c3e588091469047e00089a1023e01344948997133a02fc06f82950afa161c2c189a3047e26a4238899b0a2e12a403b8309134e066c3118e4b0836051c3e387bb102e223458c81f503ce377a238c92919ea2e044d3845d8f6a2ee2184c9a9134224a42168517095201dc2d389a71076188c725841b028d0a56000804d017e11740268001125230544d486d5023e268406f88b3052a266c67a8b6d134e085c5dc88d31119047e0268001121239640268001017e047c184845d934626842888043021a24a44588997182a26a436a8295133618a400e88350b3e12bc24043b98c521b5463c86070d02106c64d87248613000405f804d023e1b5c14a899b134222cc4948c15135218a467a842516da269c10b81e90c3a223421d87c30f8e1f243e2897d0e9a20f44488add193e2a940288d0d149211f214ac9a10a2e10b44948c15095226a40f989a70c46170c725841b028e1f1c449888d19b61c920f9c6210a2e1eda08fc9290afa160c4d186d717de08fc08f89a9133618a40f9411f9342145c2168583134615f4494823f095226a403b89a70c46392c20d81470f8e224c08f41478c421fec40584371e263b3208fc5c30c461b5c446845d042e25f45f4860280ef12a431085170b06161c1ca83f1117a1fdc21b82d31ce9010e6bb889a803b144452d8215154220ba000c04d003a24d4000819d01ea2d1a000c01d126a01340008941168e1bac1bb870b10fa22244418a5b1542293c3df8815113622345e78721078a362c6e382a1033e16640df83b880030074480804d017e01dc5a3857d0b0624dc36b8bef0b0e24d408f85990b36010c49782950b3224f400087c30f8e296c3e28a4d10121f744488a331906329c49186b10d66030c26b80b1105a30dc49d8ead07ee2e1a000c599033e160c2c388a11262226c4468229044e2cac3a383b90fe61dd43c788111036214452787bf14660002021c19f126a1b5c02181470f861f1c52d8a3b149a1fec3ee8a3312460c2420d84710c362bb2238c93b1c82170c3fe867501863b442f14309885a1b5c49a8aeb0a0624ec25c8a36828f0bac18386d7114224ac498889b111a042410b85050a0e106c36684b9028e24ec184845d112e223c0618927149e1efc3e98a4d0dee2d5c1e181f509ae00a40e041478c360fc46508436808710b4450892b126224f421486870c2a141428181090972) (q (ReplayFast.packedGroup 6 0x284c79786d709de1c1449c88cb05d607a456b8957052a28542ef8e970c3a325c1af8375131a246437f8163187a3da400b8081030208fc0c88b4102d615f40a085750a06051c7648d390d9e2d241a8867107e21f0c3e2864d1092224434085d90d621c8211fc3c914ba1f743ef8109164a212458186b1193227620c0c70502c630f400b80811ed21bfc46586d1099209a40a3c6ff119605ac09d85751d9219c4132828f1d360d5a076c067000203b47974129847e0a92076c9a512720bac56b89570cea0a5450a862319ea32a40948b0880cf285c000c0bf0002019c49482cf028e26b437580ed066a258c15e818109da0fac24b89a70513196c30e8707109a38420c0c33512c626b437584c31346160c24b89a70512130c4d682eb11661ed443e8a7b14ee251c48982af1a5503b603382cf1cb2019c49489a9028e26b400082cf017e03b40c042bd869e26b2076c2bd135a26a41a784ed06120fac4d381e90c2616dc2ec80ed108d0d3e06980f712262fe2184c6d709da101c2148d851672142215ec9ad1352130c0c0c9a313ca3ada0a3c2cf00ce396415e8181059e019c00080bf0ae6268c49481470daa0c2406980eb01f621741e0897d1db232ac44b87bf14ee0c544d381d50c210c2649481470daa15cc4d184ed17c20d3c2ae856f07d6269c63781e90c3a0c244be8ed91c2632aa184c3bb06060c2442e41479346051c4d442bd80ce0b3c15e8e58881321242ee43ff8b06145470e42bd8002131403381811346160c1678929057a034c27483ff134e2ee43da82891cee26a21ffc2951352188c584866d18010af603381811346160c1678929000202fc1a789a7057a25f465588970f7e29dc2b98ed8869f24a414a89a91572188c0f984270e2a37da15ec2eb052a26a414487b5057a131c26286c90da215cc2b7890913e6251c43c803e85131b0c3668a5b1542223439282170d020a22184c3eb1b7200ec01b899b169e19ec4a3418180ce24a405f8001059e0cd44b185730dae130c0c080d301d603ec42e830912fa3b6437b8b250f6a29dc18a89a703aa07844a3867507fd0c2626183090782171c4d489a70bea11720c0c067125202fc00082cf066a258c2b986d7098613b42ae856f18de1bec0c0897d1db21bdc59287b514ee269c3ff8407118e19b41a7830503960ffe654829513510d3e0898e8f17dd06062ae856f18de0cd44b1857312121b5c26181810f6a0eec17589f3069e251a1ddc5cd06110d3e276829513522f84181855110b9060626184ed14b617d444d89a902122f841e085070606126442e8181006604aa167c06713550af61af839b1831079e6c98722839f126446740ed898626b417588b314b62a840918bff08e226a2033c067039e2504076847b120103b603381cf128203b400084d10296079c49b8eb7112e1efc3e58335114224ac4928f3d05d60c3444d888d14a206fc0858f6a83cf250437580bf09861b5c19a89251e7a0616592813790fa1c2a033c1cf01da0614033842308f60632033c185039e03b40f3842300ce1f745508eb71acd019e05f80ed039e061400081e708461bac0a5881300ce030c1b382bd0786362c167833505e625c4454896b1966160c3b0889708761dec3d187cb0fa6086c2e083470692042c09b40678dd60cd44b889431d6e223c5338067073222ac07b82af09da15c42af8f1f0e0e1c04132864f0c7e0f8c040803b05210abe033839901ee1b4436484c5098e0abc1f385710102002c132835d069e300c1a641e7817e000407681cf030a130c36b8eaf0ae2157c19a8c7112f6079c3ee8a5b154217d45e789770afa1724238847702461b4c17987010185079e2af857118e21b5c40989431b7e1bac07b84c309da3abc1af8d89187a019c380826507c61024040803b0522193c32287070da621f41748122830b073c0c282eb122603b400084d1017e0ffc3ee87df14b628ec093889b111a29dc10d8bff1f0e0eec0f38f79092f1cc455c43ff984e375449042af80ce0e6436886c9098a131c1f383570ae2099400541858b3600040a581cf01da134405f82eb030a1f743ef8a5b154228ec093889b111a2ffc7a6821704361a041dd82af03cf0bac1868a5103ce3c721ddc9cd0dd633b2157c14b09a20ddc74886d51b921724144cc7912950616175814b092e375446c89f9142206142c180c31a563d0c37b843b057a361c1e18d8b112e086c11c819f0f7e1f2c3e983150eca023444d8347069202f43bf87a7026f04dc22c825a830b1294033839901ee052c26889cd11b227e446d8a11030a13b42b8855f1b920fac71582650c7e0f8c3ff8409010200ec50f89e105160a440f485150c3e0adc3278d3b109617720c2c8db00ce0e6407b86cd0da21b0c36484c5098e0f9c2b88081001609941ab835d030a0d3c1a683bb0516193c33782af03aa18dc1ff82888b370004076855f0ae202fc26186d7039e166c2f780c30dee2c943ee8d108bdf03dc26184ed07d63abc61e839900ce0f8c3ff84090102002c01d8e5304ca0a44145864f0c8a0adc6628e9d0da612645a487c314b621243ee83c306ee384450f459b85d60c1c79f84a50fba1f7c5928a3b0dd629f44af44a5860e3cfc24b83c30f72257a0e7c1cf000203b405f859b126e2d1c2c188a1125624c42b98901033a0dd461387550fba1f7c3f28a5b1542) (ReplayFast.packedGroup 6 0x76502801d135506f62e2866d0bc505fe0df822a803b0004198801c828f06f448f401d803a25e2071c3c9059e169a05fc32301c60c92025c6bb05ea136426b83fd0ee100760258001037a247c0a38a0f0b06144425d804302160434084801d12ba09a450e80bf102220d426c84d70b42034c1f8819113be018c09540bf80022a846558308803b14442c188d5139227d41298a5b042a2a8400e888d1bd61c942f88a210c4e18b450e80bf13bd051e0de800109de08940bf814712b905fe48f88d5139227d4175800104d205fc50e899306c2089c3da87dd1b8e29440e083c3078a362c0ef80d90e72067c2cc8761053210ea113c3610dee0bac52d87cd1542226c1a48ceb0e4603042a28ae0828f23544e489f506e6051c3da87dd14a2362c06c8252828f0dcc28b88d5139227d452d8aa11136051c50e81ef1b8e1ef452088190fc20f0c1e28d8b054a0b2415c859901b212fc39184dd07ee37920a3ca5b111a085c44d8aa106e6277c03188d5139227d42e786331be2051c1138dc714a207b406c87390ee6043c2c3842e844b06f448f804b00020af44ae82690449117607083fd163e07021a7c2eb150e2c92112ca1d12ba13bc0de891f11aa27244fa82eb077608943da87dd102220d40fa8413069e1f0c3e7817f078e264a1a7c89b069e2232209c5871e690f1e37b83611b0e3cec5ab422585d628741dd895d09de06f448f8a5b1542226c4468225108220dc3df8a4d03ea0d3c6758308869f23544e4810f0ee61ce40df8b570611089652d888d11360bac50e83bb069e08921ddc0e107fa070454484de869f25740de891f05d608a41b0830982fe264a167c2991b69089669a8217021213bc46a89c913ea31841128227095628844ef862d16890af627788d513ea0dcc15e8a1d03de371c3da87bd1482296c40c87e1113607d415242bd89de173c14a42af83aa371a14ac37311aa27244fa82eb04520a543ee8d8b04a50a561758373045223544fa8a5b1136223415287df0fca1e7441e80e105290a961e18d8b05920ae4619810e852b085c46a89c913ea34d46308225044e12ac6f8422981b22612112cc61021e089461940ab833e0f2405585a68383038400f418185962e7455783c68097012c566800081c708fc07184d90d660f2c390877705421d92071c23f017a043c3b987770ede1d9407182a1004e2f72025ca051356060417583070a1e00040258541099e27d44e48abd037a010c085891f04d228740bf89930dee0d846558229112e07c452787d3078607046c3417f8e0a058c0bf886503fe02045a78ed684532d5c4458caa80970604183800109de14ac11481bd123e09a450e81df03e20a544ef8a1d07e223544e4850f057a012c52887bd10322e42025c0d90e7e1ddc0878587032e012a14aca1d03e2077c4ef83f1060e06f448f88d5139227d4287889b0f86296c3e28a4d0fba224414a88eb1b160f0c1e280d9033e1cec3a3829b17b90a560ea870506c2264c0b1817f10ca017415741bd833a06f2134ced70df61ccc75142298a56277c277818105d6143c382800104d228741528229111a1f0c51d8a4d06222d5c5ca80d313260a5448f422993be28741f888d513ea143c15e8dc70f7a290440c87e11b160f0c1e28299033e08a215ec70506ea0d8448f899302c605fc432805d03fe0abe0798412854b0bac3828d7d1136247c3e18a3b06222d5c0698993052b058c0bf886500ba07fc209426991aa27d41528295111a09a46e387bd148220643f08d8b07860f1414c819f0e8e1dd40fa810e854b226c14ac7c31476371c134c73315b108fe24984910e490606502800112ba26ac175850f0302150426789f513922af42c18043021a042c1298a5b042a2a8400e888d1bd61c94316823e84a70dcc3da87dd14a2371c1e180e103ba0b2415c873c803b160c52d8215154200744468deb0e4a08fe2f88a20830314ac4ef84ef06e6143c0c089f511aa28740f783f11b8e1ed43de8a4114b620643f0889b111a362c1e182c9053208a63b28777021e0f2c06c84da83030dcc0c08a21146612a416586270b861b643ef87e316ce28ec40582171b8e2a6c0ea86810d56178a0c0ca3309521854165868708c9051e46a83730f6a290452d87e1113622346c583c3042e08a415b82c90e8e094c3ba820503ee043c05d886481db1a1c24640bf83de019e32f82cb103e317a00bc2d113f50006000801712e60cd403340178002269449c8017093e286200bc067017e000449c8295142a24e44d285df1d32255c00b8a131d2e0dd42b98918802f1b5449c86750c46170c0f98ca9165e07540fd820b084e325c00b84c3131a0c0c54e40bf800202fc03380ed1e5e28644d28939060e2e9450a8a19134a24e4168873115723afa076c00100ce3cbc00080ed1412019c38289ff134a24e446588c9137a27a405f82eb15ae255c0a38a1303d20a5450a85df1d2e187464b835f06ea263448c816302fe005c00c8181032206ac1e48a5d0fba1f7c3f0810d14b62a84424879b111a3e6c5e482170436015c52389d912b21a043678c788303020438281631ed205ac0c181410aea04ac7648031169d051e00089a512720bac56b895701da019c33a8295142a1b542e1848f195231fc0ea81fb0416325c00b898d02fe0c0c37f86d30a9615e2076c067000227fc4d280bf01da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e00c8001113223a4477822711ba38bc0ce8c270fba1f7c5508781147629340ae8315061e008c35a86bb05de0bc459d872109ba1d0c2c0868308f2201a113c00101c6006410c829b11f2373c46f41bd954232ac11340e38002006415c80e3057a2372071c8e101c6145c476826903aa07840f788df11f218d40de426994661f7c51d8dc681c7238451987df0f3a238407181d503c207bc46f88f90c6206f62ba8561037a3c020cbc5c50bc5038e070889911d223bc0718197033e0b2c51987df14760c3445f8c891575038e44c88e9078a3e043ef87e50b0228ec526883d061a1aec45f80e282df097413b40e391d223bc2ba85610b4e135c78084730c7a200a00cc2b906be00041ba88dd06e623841b080c30432006414d8c1c803305bc000835f06ea23741b988e105720d84061821911f21bfc3828163113223a447780e3032e067c1df85750ac20a6c31f88df10ce187400c82690a2e16642ce8b2910d6225c16786ae84d30efc0cf8197113223a417a8861111e09a414c846718623822071c16f00020d7c1ba88dd06e6238415c83610186086447c889911d223bc07182950536237a14ac2d10c3a0c241e4865d0ca21f743ef8aa11476212455283110b021ae417782f1100e1f9c3a1416f80020d7c1ba88dd06e6238415c83610186086447c889911d223bc070829b11be187414a8197033e05bc28b84d50b322ca442788970bba0b3e32e8466852b00041af837511ba0dcc47083610186086447c829b11be187416880d901c2226447488ef01c60f2426a87dd0fbe2a844248aa50bba17642c0865d1a65086637f870502c630dc2ba85610c7e219a0b7c3bf033e065c0c886ff0e0a0dd446e837311c2058c1af80d301c203642b0857505363c0431f88df0c7a219c61b808111f205ac096861d113223a4477826902de1bd42c08299097a1e1c44a416f8f82201c0b78743112e08643d08c9e84d30a54251865d0d5e09a4431416f8c3a119c6188783100e160c43887570e8622f43cd80591a31038e00083610186226447482eb02de2c643da87bd1482296c5508819107a1f841918ccf01c505be1b988e106ea23741af889911d223bc14d88df01b2038416882cf02de12bc42085a686130b4430e83c90fbe28ec4248c2885eb28ec73f42cf85a20f243ee87df0fc21f945508a4d0f3620f414c84130b4e2e742518c310e421acc37984d70f06200c3ab87ed00b22f2420042b9800223f2114c2f104510a8645f830c81c7104c071429b8e0a058c37f85750ac218fc78088670ce209945f942998dea1604391429587ee23ca053c025113602f405341cf880e2d8c64584ec81f703ec56141ab80ae377a0b7ca4f0f960f244468197033e377a053c3c3078a223405382991a8d059e3758a5b1542059c44d84f5179d059e1758a5b154221b42f6888c810f05c40438cf082c30dd402ec3c3078a3bfc053819300b9048e34388511542380200ec6f706c2329c649889705aa0b0452787bf0fa60f14187816f02450006000833d003904e62e28ed4803b007450b412381be068a038ce4314f50076000833d135600041988001067a01c400e812312f213444e488d5144a3694507847b1d6e225c3df87cb052a371a091c979003a130c2778071027200041758da5144a235c375847b123e051c52d822702462c9444d899300c61b1435f8109164606ac0b38160828f1bac09b413992f2148c28784d105d6133c6d289c9144a3d7c23d8eb70086225c08587bf0f96371c1878f97111901c6000833d00020cc44bc8001067a00740a381cf13ea272446a8a0f0b0636740ce8cbb184e1d543ee87df14b62a843c08a3b11362c9c392810b021a1bcc37a82a11f0229440df80db0e721cec3b0877d100604e4038815a839f0ae40a3829b003a15cc4e488d511ae247c0ce8c270eaa1f743ef816d94b628ec44d8109098613bc2688dc714a206fc06a80db0e7215743b98827021e14640b6842d039d0a56446889b052a294215cc14705d6007415c84cf1392283c2c18043021a36740ce8c270eaa1f743f28aa1107a2c9c3928a290b4a1bcc24042b989de15cc4e488d5123e06743aa82a5984e1f7452d889b0fca20f43ef8a3b1b8e29440df802501aa1ce43b98413021d051e0a3801c85370074268850f0a463d7c14d82538b06094a14dcd9d00390a5605e8f96828f1c146d1405d8ec21d1c70b896c803b000400e833d14090076000833d00ba007400089ab159a0c1c15c8295144a051c15e82f5054a0e644ae4295860e0a540a382bd07320a9202ec001067a017205fcc0b110e20f42098883102a3494375887d15421c8411f8889149e296c09383c301560a6c05f87610d7635a426c802709ad0af60ce80f484d3212c40a8db309ad017600e800113560af402e85110a2e289448f8a0f13be018c17a895d159a0bac1bb82a517d6302c13481d5059e222217ac37b0593302c43e88891542293c7b98bce80bb01745128a0f18fa2b3202ec4ef144a247c1648acd05d60ddc1528c0b17d609a444481d500ba0b3e0798f0b149e2d7a164c29515990af60ce80f515990ae663e8a24852b0c1c79f8a2505ce0a52152cd2b144a1bac3858993044e21f214ac2eb060e3cfc5128beb12ba07bc14a4269987a3e8a00ec001067a0072129c19d184e1f9441e85a0844b293c3df87d3078d) (ReplayFast.packedGroup 6 0x81c0fc8864818b0dec728409586fa1c2a033c3dd07c217ca026c1e50cbe08d2004c009077a000447b404b94b62a844868cdb0e4100e60fe880080130ef400084d10032002447140238de634a2004c04d0666012c01181d5077a000447f88df00120e5c06283ab01861f7447082f314b607945bc806711f100261de80010666237c02588ff0046075400488dd05a200e40618095063e1b3c17f82fd0302219c1e48b85032223842ba80810ac205247808cc50ce20a4a04ac0c311fe04a447d81d501fe172c0c08b8511c205a42b080951d42098c14841818dee0bcc636812911f61b5447488990fba1f8452d8aa10ff217044868cab19d61c843918109042e08f411d88f50d021a0c2c08b7b0c163154476841b0a2e10f201cc3bd00020ccc46f804b11fe002446e812911f6008c0ea82fb063e03fc0b188e103ca23e4654866d012900261de80010666237c4748899033a002406186f705e60d946818cbb0fba1f9447a8a5b0f9a2a842a3883d0b8226644868b79167a33ac3908109042e23ec3208b7b18aa37644764009833a0ef4000833311be008c0ea84d105f60c7c16883c90fca20f401c8ba31c7223b40c080088073034c0ce83bd0002237c02588ff09a200e447c8329166623b447a80098a520022194c8ad1745012e02583bd09a200641b142b9806e10520cfcc67123d012e1de800111fa1c1401181d5077a0004268833311be11ec02588dd108220dc5278a671026302c4708367018602c407f8392817f25741ad891e809b0ef415c4023877a134415c801906c60ccc00088df0002008c47f86eb00320ae41b1847b11ba012c4208837149e299c409870b0e0e23841b380c3016203fc5e3865b11f1012e000801911fe1cc40258e390a2e0ca2025c47b11ba226447488ef0826013447a858309760b9c75b85a106f60d9c44b888f112a067c47080c30f96293440680b109ae136451680ff004e02f45e38f9b009623e2026c47b11ba226447484ef017e0dec1b388e1018602c407f8bc711f20134194c8ed195e02aa026c3290c3e01321b1c00111c50d6e0588c66861308fc229407980f2055a142c3e107b6176c4e042698c6219d460742138dfe030a062c35f07560f0c16188e08047006415c800111ee238c011850f1c72145c4768333030209a4004c8df0dae04a447d8629084a03143668d510c0e3294004840508c6084a134c26907d60ccc46f812911f618a42128451089602cc1ad42698666237c47c861d04d20eac18488e10fbe197c20442698dae0ccc46f88f90c3a0b4409488fb0c521094134831f0d9e0bf46a842699dfa27b402885b5173609320c0c8df19ea02ae09488fa8047006415c800111c60d8c01180d30572000447b889911d200e447c861d015623b447788e91132034c168818111ea14a436b812911f618a41dc80c50d9a12e43038e6f09b102ae6bf865d0155060625d8d3b102a136201cc00111ee0064471831d0071019e38c8268807308dc069812911f6188c0f985c3083617941f5803909be0ec44088cf5042a37ac47a402380320ae400088f711c606041b188f9113223a4033835f075a0eac1cb830911ba238406187dd0fbe1f940ce85470cbe1bdc55087ab107a28ac63a802280cf23e41688237113223a409488fb00ce0c7c36786cb05f60bf406186f7050a193c32e871b01561b8447683b91aa10a1636a861d05a20a144c588ed0d0218a41dc860080cf04a447d86d511f20b4411b889911d2019c327865f0cba238410380ab11da0ee431489ed0d8e1c6c3718be508fa084e20c80650166112a055c61d1e721f7c41b8861111e02ac209829918623b92033c12911f61b5447c861d05a208dc0338afd040e219c14288ed07720efc31489ed18b6084c2da88f5018612ec66c43bf8daa08dc37086e308fa27b402885b518810a162548f3915a1084e37f800d0e363a5414286710c12004a033c8f911c2019c476861d05a208dc09488fb0daa18a41dc89ed0b6a172c2eb82131096113c4318c7a8773226447488ef0836109447a8deb152634ea0c0c01905720004471818106c70ccc46f418180320ae400088f711c60d8c1af83ad07560e5c46e88e10186067465d8717030223d462588ec86c70d8c18f86cf0d8a0bec17f82fd0252030c43388fb1952188c33a85e511c22e143f1840b1d8623b21b1c2d1046e082410681fd11c2219c09488fb0daa188c0f985c308360d8c1e187dd0fc608547618deb11da33d447a43638b861b5417f836306f2030c46e86ff062e04f46c084b909960d7415588f5091e08cc2c183b886130d7c1d58e370785006600c82cf8002239a14ac67918dd09be3ad880e844f15d452f40238e42008c39140198032000447788e9113223dc47f8b1b0dd6302c43e888914b62a8452787bf0e46161c053ca51014e371a00cc019000223ca00cc001003223da112c26f146506f633882650519038e1fb84de8047161c618401981c6000400c83af0736237411288e48033038c00c82b90002008c4728225037a2372112ce2f1dbd06f60a5822703aa0a5416788f903be08940de8bc4844b226447488ef01c2036439f873b0eee089444b8cab19d633940878747033e0b5452e422585da0892167c6750c62178c2e282bd8aea1584780429583aa237c60e8c630cea09a665488fa844f2d5c0dec1bd0f69)) (q (ReplayFast.packedGroup 6 0x3d619e88fe809b013407a814f80520cf447c40f5805200242ca833d11fe226447788e30dd6196c1bb82eb15a62f6404a40a381be017440d889719061ad435986f30dea0c3c52087e107860f1416a82c103261f041fb84dc80bb293c3df805c809b0ccc014c04d001200a40518363124a084c49888a10e4e165446f853d157224f400e80c30ada0fbc480892301be0892051c04d001200a446f80a304262d1a051c04d001200a439388df0a7a24ec498892b1142165405180c3066a249400e893d189a24bc1f880f50ada240207ac2f30dee03d406f819903262f143da87bb14821f3455087e10692339439083c30266053c229869b0d421d9a051c7270ada240419a892505d6037c1878a410fc2028c519892281473bdc2b486710ab2335a026c02900121c9c0518539189a01345c6862f001202ac127821305a20bac4bf83c315ae256c3ef867514760abc57d404d8052002439380a30a723134216804d0186058c1098f8505dd058e061872703460d942b681628347030c3938539189a10b41568280809b3ab4393856d0346084c177804d0566240c48e8ef705a2193c6cb42b383d2037c18a8a410fc236fa026c2c30566013448e42b383c2084c06f831514821f8415942ef92fe286a159c21305860f0a156cc63066a23ea140cc63055909be0f282c30c3a197c5c287df0fc21f8c3d5879b101631d413e824d0d5e01cc23a805904de12520d1c7270dfe15b4159871b1d2a156417781a3050219c419a8f00850319f4324828085df193c13882c30cfa1924140897503ca187411a82ac85030bec1ae803f000e0044063828085670e5c1cd89750e1a250c30e804d055b35041f48976852f004c0058eb082c70d7c4dd8569052e058c38d42978df61bf443d40a3801200a439384d101460a5c0b9800904261c9c175897f1ba22b5c44b895b07de030c37b88c482e705cc55c4297855a084e1b08213052d0ab616883c30fbe28ec6e38a5101be15b444f42978e4e0d7c1ba83731ce5058e338855910f5028e00480290e4e1344051816301560024127c53d0e4e04a414b41e38fba2a8437b87210d061f7c31082fd03c61994522416396ee123a051c0291d3a028c19a870d12ea25a4004872702c60d7c12781a312c215b47b741a392861bfc77b8e950345093e72b856d1209058e1e18a6d12d622a44b280090e4e08b4061816303ca250c77b8679034719c42ac8c7082c72e5c62f864f1dee250a051ce9d0012226447488ef11c623b447c80a311ca08b41b281118ada2372051c7270dfe0e5c38d8e950ada156446e8f011cae19c4470405b80b602e2043c53d0dcd00a6014894105a227e44e688d9062e1b5400484d1077a23fc29e82ad060e0bbc1af8375162e244c79981af02c63c940438a1f0c46170c6a880a30c061a04127810911361f140d188910c9e1c8465486e9041621bc6b5811105662fea127c1631e4a04ac127820b10de0c0c580424f8b86188c65485e50cee00cc22284148347058c3e3880b0d5218844f08d1b06b621ba051cef5046638ac15482a30cee3a22043c2eb05a200242ca83b90346197432880870dea201c0518c9f1792086c028812b0212226c3e18a3b1772070412740a385d61e5c3cc8a5b147622345dc81c10436093a043c0090b2a068c32e82d1079207a430e82eb010e02240518bc90f2e1e6452d8aa114762124446889b0e462ee40e08bf104360364436873f1a661ddc2c4810e87731f743f08a5b0f36226c6038bc8834707a430e82d107920ee404386b10bae211c52d888d0f16226a043c2eb18da021c0d143b985a20f2430e80a301522c1c5e442ef85a21b546df87dd0fbe1f8c52d8a3b1016373c50f86230b86371c44681d5042e08f464a42ad8052108a116c2f30dee0b441e187dd0fbe1f8c52d87cd154221244058ccb121a26642e0834706921c84391821b19e61514060822d0cba197c3a2422d972e1abc0f584ad09421a120c6c3db07c217520b9c22d15d500a60148491126223bc19a82ad12d500a63758317001216540c688a111be2d1c1bb8029012a2d3432788b7195207546e387b514822a843f087210d360f0a04ac6eb10fa22245508a4f0e422f3c1e183c50d1605cc16a81a280530ddc37580df17b202545378b310d760bbc1788889110606640c987df0f7e20541e1831509ba0b040148966831b0c5c004859501fe0f741af837706f60d9c1be80c3080a063419a894301620d6c20088570c3a18841dc8d1b12d11016327865b0772188c65483351612250c482803b01620d6c42b44018dd61c1c168898b0d1621f444488851542293c3d0880b07921abc67880a903460104022824a87bb0b441e3c6eb14d60f0a1dfc6d5077d03fe1e3835f06ee0dec1b3837d11c6238446e80c3016203fc1c9820706b6219a1e3c2d10dd61b541e187dd0fbe1f845508a670f361c845a686810c9e196c34b88f9077f188c2e18d0719510ee619a897487630fac26e4317862e25040948a22862f0c5c49e83631e7a0eb63758c831b82223a1b1c33511bd0c5e18b833501550d6e2ad856b065318fc3808012862f1bac1de812912ee3a446eb401d85da007217ec6f713161f743f187cd1542202c71387230d5e04cc0bb84ad094230c2131ce2109b907e61658b0e83233bac48f4181893a11320b4c6ff062e00fc2aa835c8293) (ReplayFast.packedGroup 6 0x283c3d284f11a5e1cea03ac0c50fbe28ec03a80df06ea294203ac01d11fa03143f1880b0fc21e6c3ef87810fba2a8452d814b005200244bc82fb072e01341688129144201d41bc895d06b6381450e861d00a602340c9815102aa283c29386d9014a03a407c82610b9605a2046c01d001200a40a5839706b6287430e8e0505a20bec4e4823f0136034c06b80dd063e07540a48245049a377c02880570132277c046853b019616c4095409b803a0024014814b072e0d6c50e861d0252288416883310dfe0ef40a28099033202340968157072e01b404f809b0d5e093432781d507260a4c662876c811b0e5c70282fb11ae1bfc724835d1622098412f80f9012e0c7c0c481d5049a01442d6812a80a72a8452d868b043e014a03ac01d005225e41cb804d0252288416882fb11fa03143ee8aa10fc6202c3f0879b0fbe1e0452d814b001201d44ae835b1c0a287430e808d032605440aa8a0f0a4e1b640ac80d3014b0c7c0ea8149049a044c5f780510b5604aa046c01d001200a40a5839706b6287430e82d119960bec4e488d5047e023406980d701ba0c7c0ea8245049a086c6ef80a1014a026c39d86af0cba200c37a815b0a8a1c8a046c01d001200a40a5839706b6287430e808d02522884168833105f61bfc1de8145033202640ac815d025a01b404f809b06ba1abc126825f0c9e07541728292828b18740a581ea80eb03143ee8a5b003a00a44bc8397009a02340948a2105a20bec4e488d50fc21e6c3ef88490f561e0437f8009028a01d40c9815102aa283c0ac80d301ae037418f81d502de287430e8e57062e3e54126416f8db2170c7678f9c82ab162c086875e82a32a8452d817702ea2cec1924145872e0bec37f819900de0574069831f03aa09d412a835d025a056a03ac9c911aa1f74550823f14b61d844ca8271144223f419887df149a01d430686210c3a277c50e8cf5141e12ec1d885c3072e2c242f28e2d022305147ce40758fc21e6c0eb8074811b0b44345821f15760c8a03ac9c911aa1f74550823f0fbe1eac1a28595011a1e9c03a87dd1542119c11f808d0f4e1f7c42487ab0222054203ac4570cca01d412e827a82a31f74550823f0e8e1fc43b087df149a37941848459097a1624667858d09ba146c3c483f31ad1044632f81e50cb205ba062c11106ea28cc1e183c51b7e028e0c982c105aa0dd406f80090b2a00a400e88d513ea25741758d7d14a23d243b087690f6a1ef43dd87bf0eea1e4c4198a5b1542206452983cb111a028c34f87250e421bd406284f10961028e550893f13ea27240518a210456053c0df81c5143a337c37a86bc82230ca41bc835f029600242ca8029003a23f446a89c913ea25e44ae804d05a23b141e4815102aa0d6c50e861d0222225c447889511261f2c3d08a4d1092202c6658263072a087c3458323048a1aa435d85d309b90e560c98f490fe20e546f287c1097a1e1a131c3f70cba098a1cac3ad0ed220cc1ca87c0822300740048029029623f41ad8a1d0c3a0b44088821f0d161c8435a86b306461f0c3e38a4d0e9a202c67c84dc822300740048029029623f41ad8a1d0c3a064c0948a2113ea272446a86ff0b2a3d243b481eb0fe220cc3e18a4d109204441cd83ad897a162466784dd07e2146a1cdc309072b12c41fb8363897613721adc2fb0dfe2e7c07480f90ab2098401f41eb939223540f5872308ce1ac435983f70cba2bba0f5c2fb13ea272446a85950afa07ac2a18589141e149c36c8bef029200fc1c9826101f107ae3b488330ec20c2425883f70cba12ec26e881714a6337c2ea81eb0d723e6a194c01d07860b4402640a394b61a1c0518c82809b013449f414f8c4e053a18bc2c7114901761ba805c80fb118403e4169872e05a217ec6f30e910bc62888f4a85df14446f5407d811e01f2093c12716a50b0e30f839482d30bec0b442358c1e08d2159c3e11a650abe3078dd284330ebc10c42ad8c261742154c6231bf106f61cd81bc8503011c640424f8a6a36e2112c399065105ce15489ea829f170c58241238d6e1372088c72308ce1ac432e8d2281eb0364178830e818b1acc26c4029803a00a451240a38e4a048c35a86f5064a13e42584029803a27d446a802906ee1bac004859505d62f6404a8c0a8053028c01440bf86f60b2c5ba80c481470074026c979066223f2014c01d144a00a400e849f127d00a600e8a25003a24fc168804d003a0f1c1bd836706fa00a2026c01d001216544fa8a1d088e187400b837d080100a64bc895d132602fc5e3401d803a00a4026800909a2028c19e8727055a23ec2168172814700a407a80090052013400e824f05d618c42ca86eb06ee2f6408885c3067a22644778095018a2b4c470864f171d00761408029009a0024051833d04261c9c2ca84d1113223bc00e80c30ada0fbc46e88e11c5e0892051c28100520ef419e8b1b075a23fa043c5e3137e19dc337800a809b053c140804d0146021c0048029067a0ab639388fb055a23b2043c0090052021c6d6862b02230cf447d40878012084c01480870ada0cf428984d1113223a447788dd1c5e017440d8ae4810f1c9c50689c711ea18ac04340a3801201341408029067a084c44c88e911de028c08842ad8a723132140c029049f0cf456741a38dd6196c569887d154233bc4448377113223a40b1c05d0129))) (q (q (ReplayFast.packedGroup 6 0x2342b28a1e802f007c19e804d003e007400b808d077a000404d85651281027e02a81aa81370ef40008dcf0426159c489408d811a0cf400f408d809a007c00e8017011a127c49d408d809a007c00e801706ee0ef40008595011a24c4450892b116e2b4c0b18888811b3aec00bc975077a000400b856512f5005e19e8925002e01761be85671209010e0948924803b0ef400f80210086000400e808d00ba281c3938ab914060cf4094893480bb007424f805c811b00741de80011402023450382131b9e0172046c01d1d76017619e893480870134004896e804314f4000401f809a238c04688df013e010c47f801f004223d402e88fb0daa053c55c88e10e4e0b2c51988f716ce1f742c1821715423df454d405d804223d405388f7003a23cc64e8b5911da225c2038a4f04d228cc4704021813618c400e88f30dae36b437388f71986008447684290952053c47082cb14662d9c3ef87e3042e28ec4058a9b1b8e1a040ea8ea88043101c2b7855d0e2a2d6c780401f809a238c04688df013e010c47f88f90042007c1af836106e60dd447288e10536237200fc8ff003e23ec315801d11e61b54373872711ee160c277855d11de23a444c856f0ae63c0446e85c9033a01743aa8897042e208c3924021809a010c47f88e3003a23cc010837501810086026804311fe027c04688df11c6007447988f9003e23ec31586d50dce1c9c47b88f509863abc47488990ae623740ce8c270eaa1f743ef816d0549007e00e88f311de23a444c80a711ee02ac47a85830b6e0bac343860f16b2225c44788930f7e1f2c404889b128a28c408684f309ee335417e8789024e1bd46f2801f0042315432e83fb0ec502ae26186d71986106c343894510b621543e588911c05029e00e856511e5010e04f808d11be238c00e88f30dd6010c47c80a311ea029452d8aa102ce223439088fb042e1a0436a8a9a814b1bac1bb813681471b5c052404391c60ddc04f801d11e6068c05188fb0daa029402188f4814b1bac1bb84c30309028e471809f06ee068c37585b7014623d436b834f026d028e471837700870b24021409f91c6027c47f801d11e6143c29888f70a4223d412980c0813f0074479853111ee148447a850f0087238c1bb88ef11d222640218eb7021a225c52787bf0f96029a04dc36106e60dd447288e104322372046c23719b9013e077810110cd0136004804d140a23f455f83bd0002013c50e808d01fa0ef4000809b0ace247a04dc6eb05a227d44e4837d07861f743ef8a5b0f9a2a840298a670e421a0c38786610cc625745e3899305e624341a38c3b0691013e1de8001009e02362b28a24809f0b4400b81cd06ce0df44ae89930752247a026c33511e6023419a80a311ee026c47f833311be031405586d50c4607cc2e18ab9009e01340e7842709861c4c38a86d3063232a2026c04d063a0c6c01c8af70bca19cc38888730da5023619a88f9013623fc0608335013623fc05280a311ee03142ae833311be02ac36a82d1033a0f243ee87cd011a23841d58afd013e13b42b78f011bb619c417482ff05f60c6443388e5006e0d9437b834704aa0a4204fc6d1098e027c18f408d8fbe212430e81e50cbe02344c785dc818b0cd419988df0a1e148429988f511da160c4c0819d018315cc46e40a5866a028c47b809b11fe0ccc46f8103009a0c6c46e819d05a202ac1e486d50b961f7452d8aa1014a139c54e86d311ca1ba465d85c10e462f5c47a408d8fc6202c3f0879b0c3a0b440f2808d03f2091447680af8d02085c63c40a58fca20f4290853311ea0ffc47640a3866a026c2b288fe81370cd419988df013623dc05288f9015e028c47b8705077a0b441e180ab0e621f7455c8aa10a423adc47a40af866a040c23d88dc815b15c42af8224814b23dc3758705077a0b4430e865b01561cc44c388ed09522aa435740a386ce0dec4728bc711c1026e19a83330136237a04fc20710cd026e07f80aa811b197c0f287df0fc21f8c424879b1016177412684330d5d01d664e88f4809b04140788866808f011c02285f68053002c00a8cfa801301340048029003a01d2042c17119e21ad419240758ada247a026c075003a264c46a89c913ea0bcc37b8365010a01343ee87df14b61f345508781121a17041a3834919ca329c39081c30182190411587910f261e8c39c8f4904b601cc06e815c809b021403a899306ca007451383c3078a09c4051804c810b01d44c983650dee007417989f5139223541688c6d07861f743ef87e314b61f3455087ab121a17041a383490e42086c67980c10c8204cc04280dd02a605346ef87430006201c3d384a704b602b4332823b18e9021600e807513261bdc1b282d107861f74550872101360bcc3e68349026604b41a3864104aa296c2e080c1121a31b409488fd077a0edc0148009011a021204dc01d107e25e2046c61d01190216510814b143a170c04d895d0756082433a85e705220a34057808481371bdc3ee8aa10e421a04391857d19e6042410d82170fbe293411b82f313ea272446b88d504e2078c1718df1056a13c40d4818f012e02646ef8c1b07f2137a046c07513261bdc1b282d107861f7455087230afa1c8400e82f30f9a0d1c320834914b61704060890d04361f7c0948a2118da27d44e488d511fa00242ca822d13be09bc29d8b8104b6) (ReplayFast.packedGroup 6 0xb6404b406385da0db43788aff01f62fac43e8a5b0f9a2a8405e401d880e018c00e825303ee081414083e7098603ac276446585361b4a22fc36d147d11663a5831288af0b941858a91007d04a609480f1039d114e0f28c5e889f0c640f144458a3e0c7a20cc419142d076e29a81da88670bb41b5830c885f0ed41ac442b86fe37120d1c2c7034510a629f83b6884b0dac1894423880636ea20cc017134a0cec47b44139aae214a207c383181500fe0088261016200fa0b4c4c305f21b4a002c00502d1059e0028166809b0014026401f800a007a0edc00503b500a60028028803b001400e41cf800a073a204c0051b3110160028cfa8803001446143f9800a2eb21f1c00507c50fa6002846887cf001457a43dd800a11aa1edc00507cd0f2600288ba878f001422f43c5800a22d21e1c005119d0f060028876876b00141da43bf800a2b0a04bc005012d0a8e1518232837f0dbc0df434d85360bf42f242cf86fe3112117c22f059d01f6002839908fe1224040813b175a3084149834d04be0d4c1a8807d012d08862c38cf10b41061629984ec801b186c1f8865b001a1acc35b818483d707ac11041298252088206bc0d70441026e04d82208147028c110404b809608821dcce5b04410ede6268220829f053c11041cf839e08821d9c9ed04410eb6247822087532bac110439b9c96088205ac0b504410e5e6048220872b31e411043938bd63ab21bece3504410dee61a822086f332941104377961208821bac6f904410aa6154822086cf261c1104365997e08821b0cd5104410d6e63f8220869f348411043459952088219fccc704410cce67a8220866332bc110432997060882192cb6304410c8e5be8220863f2c0c110431d95720882118c23104410c6e2ff8220845f08bc1104319884a088218bc69104410c2e2e58220861317f411042fd8c46088217cc6d904410b9636a822085c7189c11042d58c520882169c62504410b463058220859f181411042cb8c060882164c60704410b063008220857317ec11042a58bd61a5214fc5c904410a6e2e18220850317ac21540a78bd610a2007c5eb0c7100361f8851713de270c26b4005801e00140068281001e029c19d88d6852b0dac76d4281802e217213dc81909b909d61c08e508443288447d8017044109be25782d30d5d09a61d28d2c84b30bc440a883907fd094e29a8f8e84971bac0a2423f906a2a8410c422d87062fe2115c2ed06da0c32110c33b1351086637b8722842706542d04207935a07e633181f38dd6126a08ac115025507ae2e18b888003163c00041e7824a047428441e38996044c28441bf8dee0d2459e812f02622dc205ec15d004a17044868b3d0e4202f40df8c5083b700743198f8f16c207dc1f24197832e251a0e6c66b04fa11e42ee417f847605fa0e3ceb514ae2ef20e2c689044217e202bc05705a6092a0d5c6770cde31ba0d4c9471a1a068e0f08244833b0fbc4a3419989fe109a038c2eb070201c20cbc6710529064e010833e831f2bc4189408d8e0202320c2caf90e0d060616982bf0f8105e605888e082ef0d240bb872282e30e44798416f8aba3c5a0b6c2ed03de0da4186416984ca22ec14741678732383c12f83b280331c9c00c416384d60d5a0b0c8831bf905761a3829f0e41056e4d681598aca0b3a0abc33d11cd05562908426818f031c06480b282a70c4c425814d8d72388a0a4c4fd09f60434140414790a2296c343861704462a0a0a2c2eb17b104b644487bf177504a65b181fd041a0f92093c179113500f61cc8081007a103c132828a820b19bc0cb4103840204e207fcd2d1d7103ee57f8a73176d03e66c885d681df127435340e983de2e5a06bc4830ce62c22065c46f002600a2062cf0312b903060288180817f0be412c40b38e0239a2057c487057102ae6ba85e2814f0034002886680cb00e47ce81db10c900be299862f080e114422580b300ca00c40178d62814b1bdc09785871676389a04dc3c10135028e36a862b0dcd026e54e830307c9025608280f110c902363818ebc80bb185430b892e809b2a8452d86f703ce1702021c0eb1f190076203863315ee03ec6b14017802e23f400e83bd000215940468017144a1bac026897906ee007402e804303aa0ef447e80010aae158c6058c1710fa17145508c831442189c2f18f03017e2572046c017127e013400b830a80bb005c47e83bd000200742b28017009a25e450e88fd077a00042ca89f511aa2724512844715a622243df8a4f06ee058404a4043802e23f400e83bd00021594026801712f228941bb82eb17d5007e01d83e2803b005c0048a04802f007c19e8017003a0ef4026801f0042010c000805d011a24f436a8ab90c46170c39389410dd602940518c6b14b62a84213888d015e1c82046c3bd000215941de804300020084046862f080e127c51186d51572170c5b18b090aae158c2d78d1508aa19bc3218031041e071c301408d85a20ef4000856712260f1c46d8a230daa2ae431185c3078616a43ee8a5b111a226c10b81090c0e109c26188ce80bb007c00e83bd0002159402e812912810176026801f003a005c02183bd00420ddc09480a3126e059c0a34043877a00844928001008625dc55c87270e1a25ec02e86eb07861f743f08aa10f361c843408a690c9e1a5c1df4017802e007c00e83bd0002)) (q (ReplayFast.packedGroup 6 0x147c18f45999a020e0c3778e150dda0c822cac3eb08710c7e18c831f0b1e2a2a285c6170a15164614d82c106f20ecc32183448b1f062c24c421d843a2c322c6c2231785162e0aa83b28af70bf41bb457988fa1b9a2bbc8e112ba005c19d89468adb12ec288858306c915ae23483b680df01cc03780bf85e602fa195c32b127d15a61d28e648acf0a7c326456585e2037c58a412f826604bc2a04553802e268a212c2ed084906fe55e8a7513bd02fe05f81be8a7f160c08f452d8086281224fc4c707b5106624f841889fb238c1b688fe89831f6429a410b8982042c27e4179815215642d0404f91ca23740bc804e8a332b04473832b11bd02a605485a0838f0a6c2f140a98152167a0a1c669038d048e181842f0286025a06ec0dd07fa048c3f34513880210ba0e3c1ef038d13de17e829b059512e61758add180e0c9a139c6ad04e61a9a21ac22708d20e6a1d6c3b506ad04c609881330ac50d8e14d804a86530bac5598adc859f1f2c2e0425187062faa113c46908fe109a101c7010e061d020d4c553093105f6047817d1c19055e0ab81591341055e4b181570cea251c26880190352239c563819d1252185c1118d0d03c235ca0d4c1570cda037c1138908833b10a419483ac82af00240ab892902b2268400c871b06be080c18e8617033a037c48483af128e2f7c11187bb0e9a06a20cec1571252056400c8203063a185c004871b033a24241d7839d128e343406181e105da31920cec1590032080c18e89a102ae24a40a5819d0f6a1ef43dd8a5b10321d34128862f0dba266c05382cf13462f9c1b1849518de12e426e84d907d610d409c81d5103912e625c86bb0d6e142423bc1091b5d0d8e16789a30a2e136425c86bb0a12088c5fb42cf8976144c26c42518dce1b0436b85e113460fac1b1420382b200644d081571252143c3728203044e242406f819d0f7a206426c84bb134614b4473419d92120b3c0ce8a708407118c2e280ab0a7e239a004c251002e002419c81568013002412880170406108e19a88e6840700241978250801300241018251060f005c0c9c9a1067623ca004c251002e080c35f80091252258c00c830703261b9a183c25105fa1bec00b86ff0186089c76c890901be13da004c477060e07ec00482510a3213fa004c251001211dc37e86fb0d8e18bc21185e10026007a28cc5190dfe094406182ed08ee075437d86e90a4e149419d82bd113223a422888dc8a4b12542924527867623b228cc4f304a10c1e37f82510186002423b81d50dfa1bec363820d0a32250c49285270c1a0c1c17e451984a2005c28c82510aca005c4a3833b11c1159623b86fb0dfa083400482510dfe030c36384f505fa149a27ac4f5036d108e12880090d8e108a128c25108b3005c4d5418188b206020dfc459037d158e22c8a44813f116404f455b88b23792159c4590565156622c8c108aaf1164346455588b233a22a8c4591bcd151622c8a808a871164643454188b21f0229ec45919bd116e22c845a8a77116439b453988b21e0a29ac459100d14be22c87688643116440142518a6214bc128847703aa1bec37f899306421f0c51d84331e0914c628e89788a5f38a428e897900120d6c128820308ee075437d86ff0dd20bac24a8993140a272446a89df1e0a114628b836b0866037c6ff87b50f7a23ac1148a5b0f9a2064486834909be086c09783f316a10c56186831505da1142008c0070022083a128ce2908ee24fc12880090d8e149e24185e08a3b0cb447e4307858e0bcc1118c3e80131bec37e84770ce6004c005801504061d04004885d060e32dc1978f9c860f11dc37e86fb0ce6004c005801504061d04004885d0cea0c1c10783391c5911de37e86fb002e11dc28e867318de149619d8c1e8a3b080c23b86fd0df61b1c2f385e30c5e120c59040198e52006228dc1e1058e319228cc92909ff0cec46f44fb8f6a2f7a27bca5109eb234c19044779c521b1c37e8e2d08ed13ce19d88e288ef120c2f344519312037c48342038ade1bec37e84510026005400b820310b9114637e86fb0ade002a101c6fb04060cec0b7420d802a3b02101c6fb1cd903f616984770252101c19281cf08a2112c101820d01fa399a278c2d305362cba0aec6f702b905de37b8176803b14d400e41c58c2e071202bc62100ad03a632f80e8889f14ac22744e98b2a1cba0ddc5950375139e2ca857a89b716542bc44cf8b2a15da25ac5950e6512ce2ca84b48933165424c44b18b2a164220cc5b3083112b62ad84188957156420c44a78aae10620dcc1b90831129628e8418894316bc20c449f8966106224dc5a90831125e2b58418892b15a420c44938ace10620d7c1af083106ce0d98418892315b420c448f8b5a1062243c5650831121629e841889031cb420c447f8a4a106223ec531083106d60da841888f71c9c20c44798e56106223bc52f08310f16049808f078911d62448daa88e719b459744718ce60d6a237c2f906320b2222cc45913e911ae10081ea88b3116447744698a721062233ca77197a0ab222cc33b002e26721f3c38116950f263c281a2877f0dfc53c415586ce055437342df85d20bb4369870313250b662038535077d0a8620483c9051909fe32d8484818f031c204810484a728e473d80e1054108161c683c9051507de13f83c881f72efc22c40bd85be) (ReplayFast.packedGroup 6 0xaf620988ae84bf097c2bb426787221bfc180826707590076319801c85170a2c2bb42ab897a0f2c3bc853485430fe46ae41bb874a06ec1e4857684f701a40198d611e110906366824f05b1072615689d310b506ee1af83a514fa15da0b7ca670b31006e00d82f701c905b635f86fb02da05bc479416d801223e40dd85770dfe239437486c701d2197c47e833911be187474582c714c623b44c582d502da1a0416588f5042e16aa0ddc24111be0b7460f8679074a1bfc37d80e90e260af42458c210392024404982ab03760f62120c27b048223b213dc0e90dfe239400488f90df61b1c0b688f5195623f444a8893101a20240b78c8d11e60b54177841b06f105b637f88e511fa05b469f83308483002447c824103d22dfc471424181d2307c37f88e505e61bec374889911d223f42ba832f02de2374471845111e508f6134816e82db1ca40b64225875615da104c2c7161d07f632f8b12833f12a470d854081d323f4074816d802e239a074c47b033e23e40b6839111ca0e8447183a50aee03a423e833901a213d446f419f81d211f4479846911da0fc423f88f50976143c23d819f0a4a135c13488170aee294c22981c58672237a074c47b01d205b447c81c50ad6028c476832f11c630742488487033e149446e88f304d216cc7178b970aee295421541c588f603a40b688f90922121c0cf852511ba09a42bb81c5065e238a0e2c2eb1c5e07bc72e837f174d05b6731819e81d30e942bb83a111c611ec1c888e50672237c27a856b063a23b447c816d0f76294c074848711e5067e25584951e010676104857682d31afc36286c105ca05a4507417d8c2e1a1c25484af0946160c2c385450b7a31dc6b881c482f7082c2f380370ad1059e5508a5b0b0e34d40a8808502f504fe37d86430e35044619784f281a310d418e4029890215e2013c223004e1834068802902221874310811905ca11f4373847b002e108c4d6899b092613cc48982eb0afd044601481110c3a046600b89a6822300a401380d104460b9430682370b22055462c801702b100a601380d104460b9411e8217008a08dc19d88e90c3a188447c88ed09ee13c4203802f06ce14cc3218729025223fc27986eb05d6073c1f38063009e228c01440d18446009c10b82370c3a188408880d102320cec47c411985ca13dc340833b0b22106c47988ed066623d417785830fb50346240833b11f2034418e41118c42187400b8223004e08f447389a7084626844cd819d09e600641758207135a31642bb86eb028a242468d8beb021734ac05884ad092e089442e40fd857a2372068c237044e11a423e839b11da187c47c4027804e025630e8a1c80df005c19689aa80cb12ac24a8c16807301c450e4027802e26ac120823d0c1a088c10b80450b9e0a6c013846108da025438286eb0c4237c44ef84ef022209c4331867f165e281403780fd123e00e41cf8065033e0cb400382ff099a04fc068817d023101be13886eb002e26ac4e4814500de25e408589928223005c4d585770222264c28e89c900c625e2088c017135607f448f88fd016205040b3838d0e063bb468d811102d507f600b89ab0a3a25e40e7c2eb04a1044603f851282170e2c08881c680df0dc4387887d11121f343d8806f04f902562e78a25004e005c4d5823d0446085c3108df1012a073c28e8f93021628120e7c4ab1449042e4bc810b01be158448f410b89762f2c58c4095944a11b473640278446009c04a8621144a277c71684f0812b1bac013823d044618844ef84f11e0615dc04a80fd92f20bac1f340958536183457b84d103fa02540e78ac511f9009e07e85cf1392088c10d8217008a281413d86211be2160c34c84bb1f26205454984d909ae0bbc0858027126509ee5128e2d0c1a088c1bb83eb0b9e03f410b86211be23e4c50284bb0b06292c26b869d0bda204207ec5cf002e26ac11e860d0446085c02280fd140a18846f889df097617e460b85ff12f20a8451284791c5a0ddc0b88e6307d612441af891f062a037c13d87bc85430bac60b80171356272437583e7028a15dc48f8f030746018c4c98265044a0a822ffc0170a3a26aa2fcc017135611c451286eb0a62051424b891e87cf198c1f38b6481fb088c306862113be03f427889791c5a3c0c1758a250aee0e042bf45f188c217c42fc85e483f707ec2bb45fd8c422782014cdcb0da2131c2628489005117ee31088ec8bf3082433f45f7802a002c00983e48beb23d4479856111ba17ce1bf8dfe8be334f4032452d88c20a6c5028ac509e22bdc262867f1b9607ec29645538dae154a2f7c9cf18b9080610085768bdb160c55087248bd713cc4bc45bf85e62cf210ec5bf0439177e78385768b230b9417e8590833b0cf40ce45db8cb62f6a2e9c38d0aed174619d8c5889e713cc00b89628b9b193c32f85cb9dee15da2e4c8531919171e28884d68b87300c59745b38c9e197c38d85b1874a15da252c4a5151516be2c0871e897f135c25f84bd0ac5064e2b98a050ae6064a2d6c157134d16ae2c1843a8b53202c5fe45a583de17722cec6f70095058e380830102c5166e17c85031a2e1b3436482d102e60d5a18fc2f9063d15fe14d8325165e07543278d548a3f15fc0a443c38a460f0a0d4c187035109262e383010da5006e00d802504910bde17b8aac88cb0024232431f8986)))) (q (q (q (ReplayFast.packedGroup 6 0x430785b7022e00cc268801702361bcc37b86f513260cd427980190b9a04dc0ab81e903e2077c08c885310a22154526884910be22440c685d5165a1aa41fb84af0a721ecc16b808b0ac61c942cb81f48233000400b86870231055e343860f0b6e38fc11a8847109621445508863008e019c70c8b2d095e128c2a841378d0e183c72e82bd091a0abc423804505760b3425188511542019c2a8411b8d0e005c64188931012046619d833d055a24a208bc00102de1bac32d870710fa2a8464180330002001c0b7800d0676005c0108c59076e266a085c017040e24a2073c61d041217b442f4087824e021408b4007802e04dc04380330002196c3758485066a13cc00b833d067624a40a2861d00d609fc25f835f1a5606bc0858081000e03cc0d284ad092e1c1c1448c6f10fa22241f8829f14b61e844cd84b905aa017c10b812b08de046a043c001066a13cc0f7816f070204b46fe400180020cec0104069995a167a000c001067604640438017006601a462c89ad0dd618bc19a89631162265c36d833d1252051410384bf086a042c07a80f712fa0bdc07340f79a7e0d8a073c0e70e021c0c24b8c6e81eb1ed443e80f481cf02c442e813d06060d7425683c0810f005c03489ad0dd60cd44b1833d063a267c4944069866a055a00fc2f110222a845ac4001839200cc0c486eb0e0a134400b800106760cd408c896305fa0cf41d4829b1252109c1038145097e06bc25681ab010e03dc2bd81fb0416024400f80690226039c09540f785360bf417280170356021c0558ea508c61a4c27b40018312072400080170676269a000c001002e0cec4cd4001814e005c000833b0aa603dc20e81e280030cec19e87050066005c19a892912c6081c00041e38d0e1bac0f14001802e0cd44b1833d12521a1c37581451a7e12fc4be8001134610740f1c50b10aa2244390400181620bdc00081e303562174105808105220f0624b83c08393062437587050066005c19d899b023231642548517063a029c3438c9d067a2adc4d189290afa141408484ee831305bc00b833b066a16b20b7c017026f0cec4d640338b3200cc19d813682b7088c1b981a30f3228ec5ef4137802e056a066c18306ba0d540c480cc823b1a1c0e4404b866a13ca019c017006614dc2c44033802e00cc19d89a10926005c19a89630e0a244c02589a704fe005c07b404b802e012c07bc33d1251012e00b833512c61c1448986eb01ee25f408e82e505fa0a6c0258136823b005c19a84e112c503de00b833512c61c1411b8913097e03dc45889970dd605bc3e18853111e105c17282fd0b220bac2bf84270936130c3ff850717de04741f284ed011a092220bc017066a258c669857d082e163427c850a882f005c2a989a309ae129207bc017066a258c45889970dd61c1419e892901ee09fc08c831d092612fc0b787c310a6223c2c6850b19a6106c27c857d1b0a268a07bc493122500ce2bc80330b3100f61c081e117d500ce3758705002e0cf429f82e5063a0d9c19a833b0dce266c4b189a712521834103865b04fe3984695891310c2223c07b85db056e3adc4d184c309da105c7cc8033007914fe19e86eb002e15dc19d89a71252185c11185b30dce1b042a985ab0b8614fc43e45b3802e1b7431780a7133632742778aab134516ae00b899b193a154a2ccc0170b130cec4d045798e0a17422bbc65b0dd61c1c2b4cd8d10f9040607b84be807b040401e4545862a12fa263cdbd10f90dce1b9854483b7101c0ed80eb098e363a2a2c37f032612fa29ac493097d149653380f481f70e0c06f80fa82df0e0c51d816e8a270b1c0f08f0e836b06d425f4433932607a421944bf897e247a27ac5d31a3a0984180808d075a0b841464445893e363a129c4c3088903d607a86ef1a021bb4129832089df1bac4c844e9939e091225fc8dd067612fa26bc41b0a151336240856a897f005c484441387b20cec27443a384ca0a3a17fc303027a02cc0b5807f01060ed41d18c1681e30bfc0788412897b33b44088d24833b06741ab85e688ff266c39489e088fb33442ee85d90cba16ec25f446b8a42139c24184ec84d31bec1344423802e0cbc21143658b120d92204c4090bc50b6616c857685430a842bb427b84f615da11ec23d0aed05ee0bd85768217042c2bb44698ad215da22bcf090aed031e063857684e3115c2bb403f807e15da102c2050aed02f605e857683ef07dc2bb420d84e20832008c27100211146235857684d309a42bb407d80fa15da002c0050aed06ae0d5857681ff03fc2bb403d807a15da056c0ad0aed040e0818576820b04142bb40b3816615da1f7c3ef0aed021e0438576829f053c2bb41bd837a15da21acd1b0aed02c6058857688272e7c2bb44099d3e15da1fccc230aed0f2e1388d78879310242bb43c190f215da1d7c92d0aed0eae1fc8576874b09c45ea43a3878215da1d0cafd0aed01fe03f857685070a0c2bb42db85b615da132c2650aed0e7e138867e850f0a1c2bb43998ce215da1c6c66f0aed0206040857684c309842bb438b875e15da16ec2dd0aed083e138820e85230a442bb428f851e15da041c0830aed0dc633b8576842309c4108428d851a15da149c2930aed0d5e33a857683ff07fc2bb420b841615da170c2e10aed0c561d1857685ef0e642bb42f38dfe0d5a16cc0091e29) (ReplayFast.packedGroup 6 0x185c14d8237015a03342f580c7097e02c42388491074e23544e485110b0610ec4c98005010e0ed44468d7701321f243e2810d096d021e0048d811cfa0bcc60b8e2d04d609940438864818f031c085899302321f0c44640b1835a0bac46a89c9144a00f418a84350252264c0588eed05fe2192094c90d06da296c07a411981be28ec52689f705e211e41f7410b921a234c14a40cd812601ba063c24b144902b61998a0e8127024c051c017014300044734093812600a41834093846e185c19984cd05ca000414d8029065e17ac47a809311fe006416c8471063a164422082eb0af617d433685f681271bac30685110b0615b441a887d0b3e1a8c38340298c2e024c05180290c1a187450e84f10142191c47e84f109a214b42448c168143024c014861d143a183405084f10c9e028c5128017135602b406288fd065a0332056c4f1064a0a6c2038a2508c211b4262839f0be21b4c10585eb05d21004786857e8147024c014860d0c3a287414d80a28143005c04980290c1a185c04a86c11356028451280a388e639b2050c4f1064a147432781d50bd6028c0e7806d0189024e01482370002024c2c982e5005e0e4a049c60d005214cc3738001002e08dc30b861d01260cbc39485eb11f202840fc88fe8143101c017829b064a13c40fd820b06e20e3424f83e50bee0614064854d1521024e0008533134e0564017812909e231644b184a7021606aa014c0170c1a028407382e5012600a4310899a81273a7404980a101ce0b9414d86eb0e0a005c30682370c4222e44d7899b065e16444b482eb02aa109c1ea84c300fa018c08c8993015a12fc2358251018e075476940ad816202b42b88829052e0e3422b41198986018c4c987030da61004208820b0bc9039e31089de819b07cc2f540bd8f7e2f7a051c5eb07022d745dd40938142024c2fe40a1846e0172049c0170c1a0a6c04981c70cda18844ef847f05ca05541bc40938536005c30682370c42277c23f82e50b15022e2b084be80db157c25f40378816177a016c3470692096c099818880170ee411782f9084d001e1a38e2704ae04ba002c303060200140008864800b022c2488017000226ac19b803700be0004045839d0146158407985750016005c4d582fb12f200140c984d1005a1b2c36286cf127e07840038715058e024c0958109014203340c18a0f04aa05ac2c18f9300da021c59f8a1d104a197c3d882788143345c20d83190a1635b42c64093927e2af42c18087143a298c07386810c9a05cc1be40878816178430682d30446047c3cb81a2800f24fc003839d06020bec36586c50d9e1c6c731813f07b2192450e821105460d54531816505a2110c16540378002005c4d58337000a005c04581930002277c28b80f3014615841ce8575001626ac00382fb12f2052c49f803706a202f43e3883b1126021c7318118810f078446a80a110be21ac25482c70c42014c04387a10b4e024c126403781e6028c0458561073a15d40058017000226ac003800503261b3c0b58355006a00dc32485e702333a2c50e40bd9016294c3a682fb12f224fc0f089df073a1b2c362835101421c6c731813f07b2193c50e863b1d3a0adc5fe833e81431b2c36787150c9a12a416386211819024e05085588117000451286eb002e26ac0028337144a0bec4bc82e9127e01f60f083e6805b005c0c6800105f600b419b800505d2124403e4007871e001c1da407d80fa25e2016c18d066e000400280bd0116000407980a3031a0cdc1c7800506021b1436785610aea002c0d48499096205ac04983c5031600b401a80370466192c09581390a020b4449f8a63143902f600082fb12f1022e174807d927e00f4512407b87022faa003c34b00f5001600082f70102001c03e818f073200142e584b50921001e17b80f3010206940038097032e00c410580a302d60d4417d80bd0da2124c12785711f3212cc29b834103ee02e203ec2f7010203cc0d280a302d6001c04b81970696005c0008031010201f44d581f70542128405c407d8a9e133c03e89aa800f0bdc04080f3014605ac2a78007001601f40454007814603cc17b808102d60d4408c8399000d046636586cf02321932003c2fb05ee03cc04081a5014605ac0cb800100620d4405e834b05d2193c1438643056a085c0d780070542123c0958109144a1bac383887d14b60c9a0d7c00108260d020cbc2f7010203cc051816b06a208140454007800e116205ec0bd03fe0a2a0c7c56107d9063600089aa82df196c3dd8a4114a6220c6c88e2282330a9c14741179b2e2502051c1ad0117000422c404b8002237a019c47b0ad5008619b893e800300cc268811700020064025400180960cec08b808b085200cc0008119002e00844cd80a300ee24a208cc2e5002e121423d83b7066a1b9c05184f3067618341758929132e266c0f483f102ae04644c986f702de0d7c1c5830d097e1ed43dd80df14b61f34529818f133216fc1a48b9719a216ec12d81330cba062622d87a682df12542558d0f032e1c6a0abc453109e1efc1df811b892212fa045c04b0236264c08b808b0002124425f836b06761a1c00b833d08ce24a208dc117011611ec00080170b9a046408d884f0f7e000419a84f30066124425f80df0855046e30785b71c7e07bc658851909e5046623d85cb09560cec0cb408b8d0e)) (q (ReplayFast.packedGroup 6 0x251403385af04e2107c52b8d5a8067016400c82050cbe00cc3758385175621f44448883110a2a843d887a11096202c03982d505ca01c40f282c70c3a353463a8d530cb205cc14281cd0bba12742da86810d160fac1ca82c1042e091c020805108aa01a4113407180661bac02c80170142081419c807080e71bac1028019070a2eac441884b00b2005c0508f771cba17ac19c80b68067016400088f300b2005c050811100320164019820514c6197c163861d05aa0b941bf81e501be04b443186a90d0207945ef81c90f7500ce02c8019002e028410280730672250405b8935006617ac0f7837f1cba037c585407380b2005c050832f00b2005c05080730002006410285eb03de0dfc1758e2f06261ef4025881905e20ce44a089370a5206c2039c01900e617ac211805880e70dfc08b40598bfe018446a89c9003210b42f5805909a2001e1bf82050c3a0b1c0f2865f17be0bac00381f303be1eec06d80d50f5a1d340c181d70e69016600c85eb00c223544e4842d140a037c003c2050cbe07941bf82c7025a1eb413e807304ee31d43e8861d17be0bac5fa8a5703be1eec10f821b0e9a294c5e48659000e09743d2875900b104b65208152822f0bac384820480e302dc08b85ea803300643758205002e028403881218222045e0f78381025a2eaa038c019040a005c05080710a620e0413f40718032005c050832b00e1006600b80a10032048408d8111002e028419c84cd040a2504163865f022d048600c811b144904565318204820f005c49f8ac711f902461bd8207194611ba00cc0170142006419780170142147400cc019002e028410280910002041c53183670e5223fa083c019002e028404885eb040a04dc060c36706721ca44a04091840a17ac0f7801909a2197c4e488d5144a0dcc03082c70c3a295c0f98863112205d40b9826f1996128c345806998ee1c8a030c01704b6028200cc0170142006419780170142147400c405f81121552025c339126900662f5842d040a09e4143828b0096017c47e889911d223fc479801903620cc4287806111e9017e13c842d040a0a1c145804b0bd600044e488d5144a281402f8a0f1f26018625d8583058e08140f782eb08ba018406c80691792075c39c87ef0eae108402c82ef10420b12034c4bb0b061e5c3cf821500a620f4054814880c30bac0f78bb917ea1ed43de87bb043e085441e874d058a052202fc2050bd60c642958017014200040cf80c103e21bfc175812f05f2064c50288d5139207bc048808b1e0a18f402f81150256041c24c81091a2e3a0c0fe809903ce081432f8cb10bba1ac41f583f718da113463b849d00d205d202fc52b0242017c030850907b60ed40b141078a56067c102865f0256042408385a503cf211c52d889a820f0fac26a844d1772127411787ba81231bfc29582f90632005c05081930002064408381e7060202441cb84c903fa023c24c40c185d60b1c0f7865f17be077c0f987bb07d6218c3a6817501822f22145c01701420814531825a850f1874025c04b127d09e600b8ae284e31fbc3f985390a5e1bcc2c38cd284cf005c5634007800e0812119c06d063d01c610280710bd5057e0af835481f3299c42480f88247151417083ab05b604ec091823302d5096e1278adf11bd090e44682431135009e1b581e9111a2664013821b03be175c52b83f70b7200b212bc0df17721ed452d8bfe84ab022c3a0424f866e2b6a125c3dd046b0c0c059419181e6064208ac52b022908ce0408864845f202c0ba4049812e012405c42139d2a389207dc1e90c3a196c07d4211884617fa0d6c1ad083103a607488fe8413005c050c0a1135502b6056816b06b2122c0408401099d081e322864306f5025614c809483b70c040ed41278aae049c1094205943a000447c41ff827a05aa0fec42f0276025a0fbca1d0c36277a05fc0011449001e05f83fb000d07ce520884b185507c64c983690bd5078e1e583a50595074618581d082c329040b041df83d22cdc70841db815a098401f814106b907263a68a53067d071e2c7850880af12a428b822311e21a1c3758c6d0cc2194c55b8c771d1a17bc02b40b3827a02ca0d9c4bb0b8d06c600c83b68297052c26d41af8296139a0b5c16b097d06b60d984be8357125c25f41a9895a12fa0d3c1a7097d01fe03f84be8103020425f40f381e612fa0d2c1b1097d067e0d684be832f15cc25f4193874e12fa041c083097d063e2b884be831b15d425f4141828212fa0b2c165097d04ee09d84be82bf057c25f413d827a12fa003c36f000d03de37b80f6817f0dbc05f418b87c221120bdc35702f506261808270830b07ec27a418386fe144a0bac61d03f905ce30e820882bb0f7c155415983f610220a1c38102850556381838881271c04049403f860200fa09fc59302a904ce2e28472821b1bec08640918122099a097c2f9089d04a600b8e448233108c037410d8cda3e2a058c617140a17ac06f80b081cf09040ed40cd84022eba063ca3b0a49029628b80df06fe0b1c0f082ed084a1ed43de87bb0f9a2a842a3883d0f5e202c052815d0a8634242898655033d02c6175851a815b0bdc25f409582ea3122049c2650acd021e1788b95037d00160028095000a0004014c61d11f100160028029000217ea014c0e7000b024c47e8093004e00a450280171356) (ReplayFast.packedGroup 6 0x6446a80011131006600382110bd6003402486eb040a07a40318019005a008c000844702420a2473083f50f86090a016c6eb000e08442f5800d040a23cc47e88f5009e148426184ed07d60a22011c00d004e00e400089df0466283a00cc049004e081437585830cb639844478bce801b008c21184f3005a037c0138061040a18740f4801701420034394805f13260bac37b836b084a15943da87bd0f7621442a3881914a6010467e8b950a7a143c3f7841f128a0edc00c88ec8083081401380610046108c27981e90c3a00b406f805f132610943dd8a5319a21ed45508ce505d60dac3e681770f7a20f440c85470dee12f407184d91a1215040ae8041008a0ca202fc0170142008c0068729084613cc01680df004e081403081e9067617346bf8257177223b419887bd11ea20641784049817e23fa016c0070046005c050800d0e5209a419d80fc801b008c0068029800223fa011c007042217ac01180df004e018459a88d5139208145dc87b50f7a1eec0298751103220f4529880b0c3a0374668826300521bd429d875d005a02240ca815100f100b637a82050c3a009c2ad818118aa066c356871d0b4500a60068a25000e08442f5802700c2008c4e4820501be2ee43da87cd0f7a206400b80a104ae18743dd8a5304c62cd4668802d1326235402489df05e2283c18c88fd010e202c41e8053154216c4014853d00be081430e8237004e338c0c08c550132066c35683b50b461a042be859a80532a8414c80268047009c268800d00c2272446a8007042217ac02482050c3a0bac59a8a25002e02840148f93141e008c51d884903822ee418680d917e2135470885d90cba1ac42dd82b30e761ce42c0876b0fae1dcc1c38219026a225c08782ce8047277c47e819f000e16c410287c310a6223c646812f004608644c986ff03b60644432812301023c141cc83a28093009c10282c30b9201da014c2110bd60bac0138061166a235400b8029061a1ed43de8a5b1542014c41e8bff004616840428178805308442f582eb040a0eec00680610c3a2cd446a89c9002e00a4526884905ea07d423e8bf107ee012437a80668093003400b8205004e001c63687890b760acc39d85810fae1dac1c38219026a225441e8178805308442f582eb004e003403088d51392005c3e18837111e2ffc14c802319ee16840548067010a31b42ac402393be08442f588fd004e15f42c18a0f037e1fac1cb400d840a0184011842309e607a401386eb009200a4006865b051223b438380f907d621f4441886110962d5471182e505aa16d42b688f50a5202d418c868101de112a024c001004723f403080270dd61c1410289c911aa046459a85eb088e05bc30e82890e0e03e41fb83fd11062c64447884b01b2342c14c8022804f036c01388f301b6009c01cc0011409009e01380010229009e0038115023217ac00b80a10372081401385d300722cd4032811b144a1bac0768289088e1874035812107e203e406989df0f861e6456581ab0352128425c8c17042e1c04132803f02460f441aa813b02ca02dc02440ed804e001c08a8017014206e4032811b144a1bac08c8039166a174c2f582050cb61874090828901f2034c1f8888f13be06ac0d48acb182e1c0401f812307b20ed45e7857d0359019608a8119007217ac10280fb000e005c0508a2508f209a40324027822a04644c98039166a17ac1028027144a0db40b0822a804f046c08a8119132600e42f5820508661ed43dd8a5b0f9a294c01c8007022a04642f582ed139208140768026807300e408ac01701d223f40508481022a0ce446f81a90356108c27982eb040a07a4375865b05120484035870707ee0ff41f880d909aa134c172887d11da2264780886d06620b5414f82b306ca23d2090c6eb040a196c383888911061efc425814d0621045e11a8864822b03a437588fd0846051427940ed840a1974328802d85da0dac37b8007021616fc14e802c8047008c2b140db841214d4076800100c2045406d402d838600b208ac32d0bd60e0c13f820482230e0c53b40ed81da041e10885ea81db14d40748383040a018413f80e881b7121c512403f8e0200fa060cbe700e7071c2814067800e1bcc37b84c080b3063412a4039802e2b2200cc0a10676277a003c007040a016430e8039002e02840a18110800f001c0338038800f005c05080390222081402c861d03ca00e432f80c109a2000400384a902ea01cc47f40078182134402c801913c222e44d78007032d030602c82050c3a079432f80c109523a2c0ba8a0700e701cc43140c18072006400b85270141019e00080e880b3005c0508039067213fa01cc0670072016205bc3170569016602c8a25090e005c0508531040a197c00c89df095207dc08382c70d5e218c0f28059144a1344039c37303e501c613388fc80d32c9c55a83fe80b300644ef82050cbe281402c86eb020e1394229405980b2019e2ff85ea80b328140838a25040a00644ef8e8b05d6055a023c93f00670cdc47e4019802e0284102805900321bac0904019808e0454023803309a2016400c842d002e02841b38729065e23644e680070bd5011e02c8033002e02840238339090e2502023c017014200cc02c80c1065e081430785b70d0e0064216865f0bd607bc1bf8e5d055e03b442384af09460aec4288aa1008e))) (q (q (ReplayFast.packedGroup 6 0x4bc0ac808303fe0f1a011c5450e060504056802302d500ee17c84a90c42145c3758145181603d406384c711121fdc41b8861042e059c01d85a680c3272449f88d50006281403189930dd6051417580fb085a03b40308a0f097614442c1869918da20545498149036612bc1f5887f0c9e0162037c0330685018607d80ed01ba0dec06d81db04622f42010c10f099d005608480ed0326045404585f7002a0082026c065016900ee07d82c90596106c3408bc118ba0afc2ac401989960c0c08e400b8032002a01bc2f902a2132c089811d0a1a033c184816b05060432012c0090e36000c07d804f015e0f5c090401b8272002a00cc0fb01da0242005c2f901f603b418c83b301dd000e00d8001001600640018486803301bc00d4003804a277c00585eb000613441b98037127e006450783ff017a210200cc003001600942f584d106e6006c29184c30032264c02684fa806f018422c40258036039c001800b01da038c08481110aba083200cc01b01f6148c17c84c3006e024c03c400388b2002c0a78119029a006c2688487032e157400c88d5139224fc4ef8e6d05d60014254863d00f6264c37b8c6d00d2283c13681690a4601cc026841b0f6a1fd41b582eb01f6371c18781d5004a076406a804f0006313c1f587950b7e10e43e887c5007501ee005856f0aba053c2d8814301f604d40b0886507a20eba03cc01b01f6148c17c809b00e5006607d80190bd5018619b801a807726640bf888c806f13140aa803701260fa2010c0fb05920ac4160400b9392002a00dc2090036002447e82e5017e03ec19c87290dce04fc1d983610592025c0e8401b91fa108c27980a305d623fc375803b0c9e0ce446f807d0036019403c89931e021c0c010403b91fa108c47f84f305d603640ea807b11fa04b403080d90076075405f82e50846028c47f88e9113213cc07d8339025e0ecc433813f039e018c1ea83d1132601b41d7405f8672028a010c02106720b9405f80fb0ba606241b083e502aa17da010c05f02b202da00dc2e5017e03ec22f859d10f900660a7813502be089407883e309d60e82005c209144a23f4005810705d6006401e802080330bac29a8383003207545f5401991aa03ec25380c501d604d4027808d00c6264c2e9803f00320c0c432400b91fa041c17588d5001607540e7807b00c6151409781591326045c020400b820e0bac46a80fb09a2038c00d83810cc600f403d8b4d127e07740f6888901fe01fc07e87bf00d62944030839f08da190c0058865017606bc072401b81c6277c25482eb09a2006c1c182511816222444188870f7e1fe441e8a5107fe034c1368a0f02d2093c29180c1000a131c276841b0476165200dc101033e0cdc2a2801b06da264c02082650e0201e40ed81230519006e49f800501c6277c25482eb11aa1bac268808f169a2ec443e888914b61efc3d0830d14a2076411c801a811f067c055893f031e038c4ef84a911aa03ec268864f026a013c1f581290a1e1454036826d141e05a460b8073011e38cc03188651992264a094c00505d623542688c0b10fa22244418a5b0f7e1e843fc830d14a210fc0ec823b003502ae055804081d701ac055808c811f03ac29182f902262fbc036812b0932023c0ae40378e0604a2003c037000d04360868006819b03340034161830a001a078c0f1000d039e0738006801b00340c5415f833a001a07bc0f7000d057613d800682b3082c00341038206001a0abc201000d054e120800682a30f24003414f86ae001a0a6c14f000d050e16c8006818b0314003413988a2001a09bc17b000d04d622b800682670564003412f83f6001a096c57b000d0346068800682530924003412188d2001a08ec465000d04662788006822b398c00340098012001a088c133000d007600e8006821f11d4003410988e2001a082c39b000d03fe171800681fb07ac00340fb8536001a07cc377000d035e06b800681df0d3c00340ed85a6001a071c325000d03761ba800681b70c8c00340d9868a001a05fc2fd000d02de1a68006816b0d6c00340ab820a001a054c0ab000d00be0178006814326fc00340998272001a04bc4e3000d024e3ff8006811b3af400340899c5a001a043c2a9000d02166258006810330bc003407f96c2001a03cc38d000d01de336800680d7179400340678816001a032c371000d0186206800680bf104400340598bc2001a027c5e7000d01262f480068073171400340298806001a013c407000d0066003829b08ae0614049808d093e0ae4369400d8b9e001e006800711e6003401c4007840a001c10885eb023a0182003c2110bd6082400380490032000417280290e5216c42ae8269004e05b41094027800e082439480010dfe08f200cc2110bd6018400c800d004e081447e804f0866264c3da86f714b62a8444d8b270e4604241368a0f0afa094c1e1404f842217ac0248a25000e08242d886ff0ade03fc1eb83d107f215747368715075e09940de8c69051d012610282090032103c44487bf0222096a00cc2090032272400088e8808b3a044354041831e01b460b402d8a8a069c0d283ab076a025c12f815f051d00660168019008a010447f4045803200041088049004217ac0358204808315dc1024019803200b60cb8705001a001c502812904d2016200cc01904b5008e03f83b48033) (ReplayFast.packedGroup 6 0xcb4001800d000a008c08d801b006602c449f400591fa0cb400185eb1392235434380050066005449f4005800617ac0028a0505d623f40068009029e0cdc2d8893f1a7e264c003801f01be283c55e80190f6a204458c81d50042052c014848b009e048436686cf05c20eac00e8187085d008600182eb0a96152400e83eb09ba1acc4cf401d80060124040804f089216d423b4005800623f400684d1004e00740a9893f0aba0014044804f02b6056409780208047121c0064007801a064c004814f03b63c1401c8007022d008602184448033000c111861710a2051c08f8c530a15005e19c802e8027088c263840e801b0034000800d065e004a00ac2eb044607841638617048a1e5c3cc879b10a2047c51d886302fa09cc53e401391fe00342798013038a0032009c4e10005004669f8002801b23f419685eb11fa002e19b893f0006138451240038016028c001800b001a000417280bf01f60ce4394832f0dce03440a180d709e6143c0098087020a12cc0cc85f70046047416f801506fe38bc18787bd1032137c1f580b70022072c1f2830503c600d401883910a9e0d541da83cf079a02e200ac00d001602fc06b80030026021c19c8105011617da009c00b05ca0034394832f09e6050c001833901a2000400a8331002623d417585f28027002c0018306801b002c051800b065e002c279800d002623fc00180131c5e08b2006c00d04120cbc005400d8016000c0518013001a120419c80d080270004005400d801a004c00c88ff0016028c00b84f3017e0e0417388e911320ce447a88ed0076237a009c00d0016000c27980a30672041420d802311fe23a444c88df0bf623b437585170952018c4c9801302b202dc06c83eb0c9e008421b40138a8a002c0098065090604b2011c00311e5003600584f3001a008c47f81f911bd008e02f800a8033002c05184f30006281c175803d0095003600580a309e602fc07d804d001a151400c80130186008c47f88e91132237c27e800b05ca02fc07b80f480470ce40054013801602fc07d801306060c041f183e50049004e00582e501f6008c05981550025008e00580bf01f6008c3808703026617dc1f18025819a0d82011c00b05ca076c202401981f6002c05f800d009a000c4da88c1140e006403180c28033002c172800301f6080c0ed8875060602cc0aa80ca801b019c0ac806a8017272446a800d000603ec22c8019001211e400d811b092a008c2f582eb06fe002c4ef80250112305c38d8171015218f44c9860d01fe1bdc49f82c703c229f40dd87b50f76086c3e6874d0f5e389c126818300aa04c2012c00d09560062005c00d08b2006401188fd0036046c2f5837f0006281406f82eb01da0cdc49f8a7d00161ef42558a0f1032022425d83b101f1008e23c800909560224521401988b2147451289c911aa17ac1758071127e009401185eb127e0bac375845900062814006803d17b2174c06281b5068606ac60b82650e0200fc0c8812300320a32012c993007a018a011c5eb05d61bac0018a05001a2f640d4401b88f2050a00cc23502a1003622c851d000628144e488d50bd60bac00c801b13be00344c981f10dee01c449f81b70c421ed40528a5b0f9a2a842e0834919560252006c003140a006c4ef8517003217ac175800d08b2272447e8337127e078416386210046037c1bf8bf505ea08a45e68799106e223c359824d0442027a011c9df08b20cdc49f8621058e17ac0f084a90006281428b819f004605c4782818d096600940c88037005a283c25d858307fe1614525884108623a02016c391031a12cc045802d02e2067c31084a905f2014404c80350089014617c8391031a12cc045802d02e2067c31084a9000602bc022c16b0276126402286d106a2043434083090d5a1434558885e808b067c1c880091d0607f41eb805a806f10541078098804b0e44004826b0602058c742810d075a0f4c0b2868101721ab402880448047022c044401b801a03b421680190bd60bac0018a0513922354038893f0016283c25d85110b0617cc782863d00ee03e41f581b31496204425184af042a014c28f4019800617ac0068459140a27240a7814d0b6224fc00d89df0a2e1884254802d0032264c37b8069141e0be447e802503aa04bc0ac802310ca15f42c380bb0996044c286841b006e037c08582f5013e1fdc21e4037825e056443282f90996047406485b11e0a067c01b4023847e387200cc0030bd6003400d89df08b22814011801904b2283a00cc5b1029e0be4012812f02b20064432402d800603ec07c84830151008e00684590b62053c00480fb1e0a076c01688fd0322048c09b824a803700340a6893f029e000c502842d01da006c07c8a0f07d612ec28885830366292c40884af042a014c0a4400d801a1162010cd430e0d00361088033127e17ac1758a2500de00f45128033127e000c50286eb028a0bac4e488d500c6264c03089df004200340118a0e801b12a431085170dd612ec2c186991c7a2014525887f0b0a1e6c40a83f30ca610c40fa8d190019008e011812f02b2064443284cb027a0c0c5d0402385f2067c00180fb0046064409281db060209840e986c90e060c6c03940238a8a008c06284cf01060a44149816b06a609840914021833e000c07d802101e6064409780a0804315140118021099e)) (q (ReplayFast.packedGroup 4 0x169c0068e7b034201541f980e1013a00aa004c729028500160018005000e029c00480750015003e00186eb1a4e19842d48884801b000c3438851154208742d785628017001447640098dae130c29080c0800f000c00388fd000a277c2f580090c2a002c0068a25008e056c26880b0801b000c2f586eb0ad209d2005c00300362894375899f049d002608d800a800f001c00485eb11fa000c00289df001a12a430a8687049e000c16382230d5a273c0d1400d8006134400680df029e00144ef84a90c2a1a1c28b89c911aa093c11b800f002216d4547885b10a6216442887bf0f961d4c526883d10be333c61c8d3f024d0046054848300b10036001814f000a3c140c680390152003c16e8157020602bc0904009800e28942f588fd000600144ef89c911aa0bac19b8057127d001e5028003000e23f42f58337000a029c02e89df127e327469f815b141e09b44c985b10a46030473686c504ca3a0c152810c800f000c0198007144a17ac009893e800f000c0378033000a28942f589df140a24fc0fc8545193a0044507826d1326148c020806d012608d401f83dc800b00141978003000a13cc0068729010a0a0419d80170286001c46f81e1058e185c0048e2f1b42000a004c005001a1ca419d80090326045474a808b1e01001e19c800591fa) (q (ReplayFast.packedGroup 2 0x400340038006001c00284f3067203a427088de800b000c00384f30d0e002c30a80050672237c16381e1044613a462e40058006002c30a84a90d0e001400384f3077a0024474889911fe23cc375800f0a2e23c419c8ab70ca6237c2c385811d1a14e41908c5d0f1a217c4308869149a299c41e81f5081e) (ReplayFast.packedGroup 0 0x10482110006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h31 h56 h58 h60 h63 h64 h92 h110 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z903,Z4134,Z903,Z903⟩,Z1735,Z2641⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,Z1107,(R u101 Z1934 101),Z2806⟩,⟨⟨Z484,Z3960,Z484,Z484⟩,(R u121 Z1279 121),Z2201,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z740 71),Z4052,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1518,(R u63 Z2385 63),Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R Z4159 u60 60),Z924,Z924⟩,Z1788,(R u56 Z2666 56)⟩,⟨⟨(R u7 Z339 7),Z3899,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),(R u56 Z2023 56),(R u56 Z2869 56)⟩,⟨⟨(R u92 Z580 92),Z3978,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u27 Z1355 27),Z2252,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R Z779 u12 12),Z4070,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1539,(R (R Z2458 u46 46) u64 64),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3764,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z977,Z1846,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),Z3921,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u56 Z1191 56),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨⟨Z635,Z3997,Z635,Z635⟩,(R u92 (R Z1442 u91 91) 92),Z2270,Z3325⟩,⟨⟨(R u1 Z817 1),Z4091,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1627 u28 28) u31 31),Z2511,Z3572⟩⟩,⟨⟨⟨Z185,Z3827,Z185,Z185⟩,Z1054,(R u101 Z1891 101),(R u56 Z2767 56)⟩,⟨⟨Z460,(R Z3941 u12 12),Z460,Z460⟩,Z1222,(R u110 Z2144 110),(R u92 Z3096 92)⟩,⟨⟨(R u110 Z682 110),Z4018,(R u110 Z682 110),(R u110 Z682 110)⟩,Z1501,(R u110 Z2365 110),Z3384⟩,⟨⟨Z875,Z4112,Z875,Z875⟩,(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z4140,Z908,Z908⟩,Z1753,Z2645⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1121,(R u110 (R u101 Z1939 101) 110),(R u56 Z2813 56)⟩,⟨⟨Z493,Z3965,Z493,Z493⟩,Z1305,Z2220,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4056,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1525,(R u63 Z2394 63),Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3727,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z935 27),Z1814,Z2681⟩,⟨⟨(R u7 Z343 7),Z3903,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R u56 Z2028 56),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u92 Z592 92),Z3984,(R u92 Z592 92),(R u92 Z592 92)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2257,Z3303⟩,⟨⟨Z791,Z4074,Z791,Z791⟩,Z1543,(R u110 Z2464 110),Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z994 u28 28),Z1852,(R u101 Z2736 101)⟩,⟨⟨(R u65 Z421 65),Z3925,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1196,(R u121 Z2102 121),(R u121 Z2940 121)⟩,⟨⟨(R Z651 u69 69),Z4003,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1470 u31 31),(R u110 (R u101 Z2304 101) 110),Z3331⟩,⟨⟨(R u65 Z843 65),(R Z4097 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u121 Z2525 121),Z3578⟩⟩,⟨⟨⟨Z190,Z3831,Z190,Z190⟩,Z1064,(R u101 Z1898 101),Z2771⟩,⟨⟨Z469,(R Z3946 u12 12),Z469,Z469⟩,Z1235,Z2152,Z3105⟩,⟨⟨(R u110 Z696 110),Z4022,(R u110 Z696 110),(R u110 Z696 110)⟩,Z1505,(R u110 Z2369 110),Z3390⟩,⟨⟨Z879,Z4118,Z879,Z879⟩,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z912,Z4145,Z912,Z912⟩,Z1758,Z2650⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1127,(R u37 (R u7 Z1973 7) 37),Z2845⟩,⟨⟨Z520,Z3969,Z520,Z520⟩,(R (R Z1312 u28 28) u58 58),Z2224,Z3186⟩,⟨⟨Z758,Z4060,Z758,Z758⟩,Z1530,(R Z2429 u127 127),Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,Z956,Z1822,Z2688⟩,⟨⟨(R u71 Z366 71),Z3909,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),Z2033,(R u57 Z2923 57)⟩,⟨⟨Z605,Z3988,Z605,Z605⟩,(R u92 Z1434 92),Z2261,(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z798,Z4080,Z798,Z798⟩,Z1547,(R u110 Z2477 110),Z3534⟩⟩,⟨⟨⟨Z141,Z3784,Z141,Z141⟩,(R u92 Z1011 92),Z1868,(R u56 Z2754 56)⟩,⟨⟨Z436,Z3929,Z436,Z436⟩,(R u56 Z1200 56),Z2117,(R u121 Z2944 121)⟩,⟨⟨Z655,Z4007,Z655,Z655⟩,Z1490,(R u101 Z2313 101),Z3337⟩,⟨⟨(R u65 Z851 65),Z4103,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u92 Z1639 92),Z2553,Z3593⟩⟩,⟨⟨⟨Z262,Z3837,Z262,Z262⟩,Z1076,Z1905,Z2788⟩,⟨⟨Z476,(R Z3950 u12 12),Z476,Z476⟩,(R u57 Z1245 57),Z2177,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z710 7),Z4026,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1509,(R u110 Z2373 110),Z3417⟩,⟨⟨Z884,Z4122,Z884,Z884⟩,Z1726,Z2613,Z3645⟩⟩⟩,⟨⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z918,Z4151,Z918,Z918⟩,Z1763,Z2657⟩,⟨⟨Z334,(R Z3895 u12 12),Z334,Z334⟩,(R u7 Z1135 7),(R u101 (R u71 Z1999 71) 101),(R u56 Z2862 56)⟩,⟨⟨(R Z544 u91 91),Z3973,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u92 Z1316 92),(R (R Z2247 u12 12) u60 60),(R u110 Z3204 110)⟩,⟨⟨Z772,Z4066,Z772,Z772⟩,Z1534,Z2442,Z3509⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,Z1841,(R Z2698 u120 120)⟩,⟨⟨Z386,Z3915,Z386,Z386⟩,Z1184,Z2064,(R u57 Z2927 57)⟩,⟨⟨(R Z625 u5 5),Z3992,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u92 Z1438 92),Z2266,Z3319⟩,⟨⟨Z803,Z4087,Z803,Z803⟩,(R (R Z1602 u91 91) u127 127),(R u57 Z2493 57),Z3566⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3791,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1028,(R u37 Z1885 37),Z2760⟩,⟨⟨Z450,Z3935,Z450,Z450⟩,Z1209,(R (R Z2140 u46 46) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R Z675 u46 46),Z4011,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1496,(R u110 Z2358 110),Z3353⟩,⟨⟨Z866,Z4107,Z866,Z866⟩,Z1656,(R Z2565 u58 58),Z3604⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3866,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1099,(R u37 Z1912 37),Z2799⟩,⟨⟨Z480,(R Z3954 u12 12),Z480,Z480⟩,(R u57 Z1253 57),Z2188,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z723 7),(R Z4031 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1514,(R u110 Z2377 110),Z3430⟩,⟨⟨Z895,Z4128,Z895,Z895⟩,Z1730,(R Z2619 u59 59),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3665,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4135,Z905,Z905⟩,Z1750,Z2642⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,Z1108,(R u110 (R u101 Z1936 101) 110),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z485,Z3961,Z485,Z485⟩,(R u121 Z1280 121),Z2217,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z742 71),Z4053,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1519,(R u63 Z2388 63),Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z926 27),Z4160,(R u27 Z926 27),(R u27 Z926 27)⟩,Z1791,Z2675⟩,⟨⟨(R u7 Z340 7),Z3900,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R u56 Z2025 56),(R u56 Z2871 56)⟩,⟨⟨(R u92 Z582 92),Z3980,(R u92 Z582 92),(R u92 Z582 92)⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2253,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R Z780 u12 12),Z4071,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1540,(R (R Z2459 u46 46) u64 64),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3769,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z982,Z1847,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z402 1),Z3922,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1193,(R u121 Z2093 121),(R u121 Z2937 121)⟩,⟨⟨Z637,Z3999,Z637,Z637⟩,(R u92 (R Z1444 u91 91) 92),Z2276,Z3327⟩,⟨⟨(R u1 Z823 1),Z4092,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u121 Z2516 121),Z3574⟩⟩,⟨⟨⟨Z187,Z3828,Z187,Z187⟩,Z1056,(R u101 Z1892 101),(R u56 Z2768 56)⟩,⟨⟨(R Z461 u12 12),(R Z3942 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,(R Z1230 u120 120),Z2145,(R u92 Z3097 92)⟩,⟨⟨(R u110 Z685 110),Z4019,(R u110 Z685 110),(R u110 Z685 110)⟩,Z1502,(R u110 Z2366 110),Z3385⟩,⟨⟨Z876,Z4114,Z876,Z876⟩,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z4141,Z909,Z909⟩,Z1754,Z2646⟩,⟨⟨(R u7 Z312 7),Z3880,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1123,(R u110 (R u101 Z1940 101) 110),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u27 Z509 27),Z3966,(R u27 Z509 27),(R u27 Z509 27)⟩,(R Z1309 u28 28),Z2221,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4057,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1527,(R u63 Z2401 63),Z3469⟩⟩,⟨⟨⟨Z61,Z3733,Z61,Z61⟩,Z940,Z1817,Z2682⟩,⟨⟨(R u7 Z344 7),Z3904,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),Z2029,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z594,Z3985,Z594,Z594⟩,(R u92 Z1431 92),Z2258,Z3306⟩,⟨⟨Z795,(R Z4076 u60 60),Z795,Z795⟩,Z1544,Z2471,Z3528⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z995 u28 28),Z1865,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z424 65),Z3926,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u56 Z1197 56),(R u121 Z2106 121),(R u121 Z2941 121)⟩,⟨⟨Z652,Z4004,Z652,Z652⟩,Z1485,(R u110 (R u101 Z2307 101) 110),Z3333⟩,⟨⟨(R u65 Z845 65),(R Z4098 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1632 u28 28) u64 64),(R u121 Z2529 121),Z3579⟩⟩,⟨⟨⟨Z191,Z3832,Z191,Z191⟩,Z1067,(R u101 Z1899 101),Z2772⟩,⟨⟨Z470,(R Z3947 u12 12),Z470,Z470⟩,(R u57 (R u27 Z1239 27) 57),(R u110 Z2161 110),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z699,Z4023,Z699,Z699⟩,Z1506,(R u110 Z2370 110),Z3395⟩,⟨⟨Z880,Z4119,Z880,Z880⟩,Z1712,Z2594,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4147,Z913,Z913⟩,Z1759,Z2651⟩,⟨⟨(R u71 Z330 71),Z3884,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1128,(R u37 (R u7 Z1974 7) 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z523,Z3970,Z523,Z523⟩,(R Z1313 u58 58),Z2225,(R u110 Z3187 110)⟩,⟨⟨Z761,(R Z4062 u60 60),Z761,Z761⟩,Z1531,(R Z2432 u127 127),Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z964 u91 91),Z1831,Z2689⟩,⟨⟨(R u71 Z367 71),Z3910,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),Z2055,(R u57 Z2924 57)⟩,⟨⟨Z609,Z3989,Z609,Z609⟩,(R u92 Z1435 92),Z2263,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z799,Z4083,Z799,Z799⟩,Z1581,Z2486,Z3546⟩⟩,⟨⟨⟨Z153,Z3786,Z153,Z153⟩,Z1019,Z1869,(R u56 Z2755 56)⟩,⟨⟨Z440,Z3930,Z440,Z440⟩,(R u56 Z1201 56),Z2126,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z657,Z4008,Z657,Z657⟩,Z1493,(R u101 Z2317 101),Z3339⟩,⟨⟨Z859,Z4104,Z859,Z859⟩,Z1641,Z2560,Z3596⟩⟩,⟨⟨⟨Z264,Z3841,Z264,Z264⟩,Z1091,(R u37 Z1906 37),Z2796⟩,⟨⟨Z477,(R Z3951 u12 12),Z477,Z477⟩,(R u57 (R u27 Z1248 27) 57),Z2179,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u7 Z714 7),Z4027,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1511,(R u110 Z2374 110),Z3424⟩,⟨⟨Z887,Z4123,Z887,Z887⟩,Z1727,(R Z2615 u59 59),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z919 27),Z4153,(R u27 Z919 27),(R u27 Z919 27)⟩,Z1765,(R u56 Z2659 56)⟩,⟨⟨(R u7 Z335 7),(R Z3896 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),(R u56 Z2863 56)⟩,⟨⟨(R Z545 u91 91),Z3974,(R Z545 u91 91),(R Z545 u91 91)⟩,(R u92 Z1317 92),(R (R Z2248 u12 12) u60 60),(R Z3206 u122 122)⟩,⟨⟨Z773,Z4067,Z773,Z773⟩,Z1535,Z2444,Z3510⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,Z973,Z1842,(R Z2699 u120 120)⟩,⟨⟨Z387,Z3916,Z387,Z387⟩,(R u56 Z1186 56),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨Z628,Z3993,Z628,Z628⟩,(R u92 Z1439 92),Z2267,Z3321⟩,⟨⟨Z806,Z4088,Z806,Z806⟩,(R (R Z1604 u91 91) u127 127),(R u57 Z2497 57),Z3568⟩⟩,⟨⟨⟨Z178,Z3792,Z178,Z178⟩,(R Z1046 u5 5),(R u37 (R Z1888 u5 5) 37),(R u56 Z2764 56)⟩,⟨⟨Z457,Z3936,Z457,Z457⟩,Z1210,(R Z2141 u58 58),(R u92 Z3085 92)⟩,⟨⟨(R Z676 u46 46),Z4012,(R Z676 u46 46),(R Z676 u46 46)⟩,Z1497,(R u110 Z2359 110),Z3359⟩,⟨⟨Z868,Z4108,Z868,Z868⟩,(R u37 (R u1 Z1666 1) 37),(R Z2566 u58 58),Z3613⟩⟩,⟨⟨⟨Z284,Z3868,Z284,Z284⟩,Z1100,(R Z1931 u46 46),(R Z2800 u120 120)⟩,⟨⟨Z481,(R Z3955 u12 12),Z481,Z481⟩,(R u121 Z1268 121),(R Z2191 u59 59),(R u121 Z3136 121)⟩,⟨⟨(R Z728 u31 31),Z4032,(R Z728 u31 31),(R Z728 u31 31)⟩,Z1515,(R u110 Z2379 110),Z3443⟩,⟨⟨Z897,Z4129,Z897,Z897⟩,Z1731,Z2625,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z906,(R Z4137 u60 60),Z906,Z906⟩,Z1751,Z2643⟩,⟨⟨(R Z295 u69 69),Z3877,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1109,(R u101 Z1937 101),(R u56 Z2810 56)⟩,⟨⟨Z486,Z3962,Z486,Z486⟩,(R Z1282 u91 91),Z2218,Z3158⟩,⟨⟨(R u71 Z745 71),Z4054,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1520,Z2389,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z928 27),(R Z4165 u60 60),(R u27 Z928 27),(R u27 Z928 27)⟩,Z1799,Z2676⟩,⟨⟨(R u7 Z341 7),Z3901,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),Z2026,(R u56 Z2875 56)⟩,⟨⟨(R u92 Z588 92),Z3981,(R u92 Z588 92),(R u92 Z588 92)⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2255,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z785,Z4072,Z785,Z785⟩,Z1541,(R Z2460 u64 64),Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3774,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z992 u28 28),Z1848,(R u101 Z2732 101)⟩,⟨⟨(R u65 Z415 65),Z3923,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1194,(R u121 Z2096 121),(R u121 Z2938 121)⟩,⟨⟨Z644,Z4001,Z644,Z644⟩,Z1447,(R u37 Z2291 37),Z3328⟩,⟨⟨(R u1 Z827 1),Z4093,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u121 Z2519 121),Z3575⟩⟩,⟨⟨⟨Z188,Z3829,Z188,Z188⟩,Z1058,(R u101 Z1895 101),(R u56 Z2769 56)⟩,⟨⟨(R Z462 u12 12),(R Z3944 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1233 u120 120),(R u110 Z2148 110),(R u92 Z3098 92)⟩,⟨⟨(R u110 Z687 110),Z4020,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1503,(R u110 Z2367 110),Z3386⟩,⟨⟨Z877,Z4115,Z877,Z877⟩,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z910,Z4142,Z910,Z910⟩,Z1755,Z2647⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3881,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1124,(R u37 (R u7 Z1962 7) 37),(R u63 Z2817 63)⟩,⟨⟨(R u27 Z512 27),Z3967,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R Z1310 u28 28) u58 58),Z2222,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u71 Z751 71),Z4058,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1528,Z2404,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,Z1818,Z2683⟩,⟨⟨Z360,Z3907,Z360,Z360⟩,(R u71 Z1171 71),(R u56 Z2030 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z599,Z3986,Z599,Z599⟩,(R u92 Z1432 92),Z2259,Z3309⟩,⟨⟨Z796,Z4077,Z796,Z796⟩,Z1545,(R u110 Z2473 110),Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z996 u28 28),Z1866,Z2748⟩,⟨⟨(R u65 Z427 65),Z3927,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u56 Z1198 56),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨Z653,Z4005,Z653,Z653⟩,Z1487,(R u110 (R u101 Z2310 101) 110),Z3335⟩,⟨⟨(R u65 Z847 65),Z4099,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u92 Z1637 92),(R u121 Z2532 121),Z3589⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,(R Z1072 u69 69),(R u101 Z1901 101),Z2784⟩,⟨⟨Z472,(R Z3948 u12 12),Z472,Z472⟩,(R u57 Z1242 57),(R Z2167 u122 122),(R u57 Z3110 57)⟩,⟨⟨Z705,Z4024,Z705,Z705⟩,Z1507,(R u110 Z2371 110),Z3412⟩,⟨⟨Z881,Z4120,Z881,Z881⟩,Z1723,Z2607,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z4148,Z916,Z916⟩,Z1760,(R u56 Z2653 56)⟩,⟨⟨(R u71 Z332 71),Z3885,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1129,(R u101 (R u71 Z1988 71) 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z526,Z3971,Z526,Z526⟩,(R (R Z1314 u28 28) u58 58),Z2228,(R u110 Z3198 110)⟩,⟨⟨Z762,Z4063,Z762,Z762⟩,Z1532,Z2435,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z968 u91 91),Z1833,Z2693⟩,⟨⟨(R u71 Z368 71),Z3912,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,(R Z2058 u120 120),(R u57 Z2925 57)⟩,⟨⟨Z615,Z3990,Z615,Z615⟩,(R u92 Z1436 92),Z2264,Z3317⟩,⟨⟨Z800,Z4085,Z800,Z800⟩,Z1582,Z2488,Z3563⟩⟩,⟨⟨⟨Z157,Z3787,Z157,Z157⟩,Z1023,Z1870,(R u56 Z2757 56)⟩,⟨⟨Z446,(R Z3933 u60 60),Z446,Z446⟩,(R u56 Z1202 56),Z2132,(R u121 Z3027 121)⟩,⟨⟨Z664,Z4009,Z664,Z664⟩,Z1494,(R u101 Z2320 101),Z3341⟩,⟨⟨Z864,Z4105,Z864,Z864⟩,(R u92 Z1645 92),(R Z2562 u58 58),Z3599⟩⟩,⟨⟨⟨Z267,Z3854,Z267,Z267⟩,Z1097,(R u37 Z1909 37),Z2797⟩,⟨⟨Z478,(R Z3952 u12 12),Z478,Z478⟩,(R u57 (R u27 Z1250 27) 57),Z2183,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u7 Z716 7),Z4028,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1512,(R u110 Z2375 110),Z3425⟩,⟨⟨Z891,(R Z4126 u60 60),Z891,Z891⟩,Z1728,(R Z2616 u59 59),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,(R Z4155 u60 60),Z921,Z921⟩,Z1773,(R u56 Z2660 56)⟩,⟨⟨(R u7 Z336 7),Z3897,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1141 7),Z2011,(R u56 Z2865 56)⟩,⟨⟨(R u92 Z575 92),Z3975,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u92 Z1328 92),Z2250,(R u63 Z3225 63)⟩,⟨⟨Z774,Z4068,Z774,Z774⟩,Z1536,Z2453,Z3512⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,Z974,Z1843,Z2700⟩,⟨⟨(R u1 Z389 1),Z3919,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1187,(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z631,Z3994,Z631,Z631⟩,(R u92 Z1440 92),Z2268,Z3322⟩,⟨⟨Z811,Z4089,Z811,Z811⟩,Z1606,(R u57 Z2499 57),Z3569⟩⟩,⟨⟨⟨Z181,Z3823,Z181,Z181⟩,(R Z1049 u5 5),(R u101 Z1889 101),(R u56 Z2765 56)⟩,⟨⟨Z458,(R Z3939 u12 12),Z458,Z458⟩,Z1219,(R (R Z2142 u46 46) u58 58),(R u92 Z3087 92)⟩,⟨⟨(R Z678 u46 46),(R Z4014 u60 60),(R Z678 u46 46),(R Z678 u46 46)⟩,Z1498,(R u110 Z2361 110),Z3372⟩,⟨⟨Z869,Z4109,Z869,Z869⟩,(R u37 (R u1 Z1672 1) 37),(R Z2567 u58 58),Z3614⟩⟩,⟨⟨⟨Z285,Z3873,Z285,Z285⟩,Z1102,(R u101 Z1932 101),(R Z2802 u120 120)⟩,⟨⟨Z482,(R (R Z3957 u12 12) u60 60),Z482,Z482⟩,(R u121 Z1270 121),(R Z2193 u59 59),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z736 71),Z4050,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1516,Z2382,Z3445⟩,⟨⟨Z899,Z4132,Z899,Z899⟩,Z1732,Z2626,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z4138,Z907,Z907⟩,Z1752,Z2644⟩,⟨⟨(R Z296 u69 69),Z3878,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1115,(R u101 Z1938 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z490,Z3964,Z490,Z490⟩,Z1288,Z2219,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4055,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1524,(R u63 Z2392 63),Z3460⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z932 27),Z1813,Z2677⟩,⟨⟨(R u7 Z342 7),Z3902,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),(R u56 Z2027 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u92 Z591 92),Z3983,(R u92 Z591 92),(R u92 Z591 92)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2256,Z3302⟩,⟨⟨Z787,Z4073,Z787,Z787⟩,Z1542,(R (R Z2461 u46 46) u64 64),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z993,Z1850,(R u101 Z2734 101)⟩,⟨⟨(R u65 Z418 65),Z3924,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u56 Z1195 56),(R u121 Z2100 121),(R u121 Z2939 121)⟩,⟨⟨(R Z647 u69 69),Z4002,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1469 u31 31),(R Z2299 u46 46),Z3330⟩,⟨⟨(R u65 Z840 65),Z4094,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1630 u31 31) u64 64),(R u121 Z2523 121),Z3577⟩⟩,⟨⟨⟨Z189,Z3830,Z189,Z189⟩,Z1060,(R u101 Z1896 101),Z2770⟩,⟨⟨Z467,(R Z3945 u12 12),Z467,Z467⟩,(R Z1234 u120 120),(R u110 Z2150 110),(R Z3099 u122 122)⟩,⟨⟨(R u110 Z694 110),Z4021,(R u110 Z694 110),(R u110 Z694 110)⟩,Z1504,(R u110 Z2368 110),Z3388⟩,⟨⟨Z878,Z4116,Z878,Z878⟩,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,(R Z4144 u60 60),Z911,Z911⟩,Z1756,(R u56 Z2648 56)⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1126,(R u37 (R u7 Z1971 7) 37),(R u63 Z2824 63)⟩,⟨⟨(R Z515 u12 12),Z3968,(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R Z1311 u28 28) u58 58),Z2223,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z754,Z4059,Z754,Z754⟩,Z1529,Z2409,Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,Z1819,Z2687⟩,⟨⟨(R u71 Z363 71),Z3908,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1172 71),(R u56 Z2031 56),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z602,Z3987,Z602,Z602⟩,(R u92 Z1433 92),Z2260,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z797,Z4079,Z797,Z797⟩,Z1546,(R u110 Z2475 110),Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 Z1001 92),Z1867,Z2753⟩,⟨⟨(R u65 Z430 65),Z3928,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1199,Z2112,(R u121 Z2943 121)⟩,⟨⟨Z654,Z4006,Z654,Z654⟩,Z1489,(R u110 (R u101 Z2311 101) 110),Z3336⟩,⟨⟨(R u65 Z849 65),Z4100,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u92 Z1638 92),Z2541,Z3591⟩⟩,⟨⟨⟨Z261,Z3835,Z261,Z261⟩,(R Z1075 u69 69),(R u101 (R Z1904 u69 69) 101),Z2786⟩,⟨⟨Z473,(R Z3949 u12 12),Z473,Z473⟩,(R u57 Z1244 57),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z707 7),Z4025,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1508,(R u110 Z2372 110),Z3413⟩,⟨⟨Z882,Z4121,Z882,Z882⟩,Z1724,Z2610,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3712,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z917,(R Z4150 u60 60),Z917,Z917⟩,Z1761,(R u56 Z2654 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3886,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1132 7),(R u101 (R u71 Z1997 71) 101),(R u56 Z2860 56)⟩,⟨⟨(R Z540 u91 91),Z3972,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u92 Z1315 92),Z2234,(R u110 Z3200 110)⟩,⟨⟨Z768,Z4065,Z768,Z768⟩,Z1533,Z2440,Z3508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,Z1839,(R Z2696 u120 120)⟩,⟨⟨(R u71 Z370 71),Z3914,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,(R Z2061 u120 120),(R u57 Z2926 57)⟩,⟨⟨(R Z621 u5 5),Z3991,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1437 92),Z2265,Z3318⟩,⟨⟨Z802,Z4086,Z802,Z802⟩,(R (R Z1601 u91 91) u127 127),(R u57 Z2490 57),Z3564⟩⟩,⟨⟨⟨Z160,Z3789,Z160,Z160⟩,Z1025,(R u37 Z1876 37),Z2758⟩,⟨⟨Z447,(R Z3934 u60 60),Z447,Z447⟩,Z1203,(R (R Z2138 u46 46) u58 58),(R u121 Z3028 121)⟩,⟨⟨(R Z674 u46 46),Z4010,(R Z674 u46 46),(R Z674 u46 46)⟩,Z1495,(R u110 Z2356 110),Z3352⟩,⟨⟨Z865,Z4106,Z865,Z865⟩,(R u92 Z1650 92),(R Z2563 u58 58),Z3601⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3861,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1098,(R u37 Z1911 37),Z2798⟩,⟨⟨Z479,(R Z3953 u12 12),Z479,Z479⟩,(R u57 (R u27 Z1251 27) 57),Z2185,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u7 Z720 7),Z4029,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1513,(R u110 Z2376 110),Z3427⟩,⟨⟨Z894,(R Z4127 u60 60),Z894,Z894⟩,Z1729,(R Z2618 u59 59),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3718,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u27 Z922 27),Z4156,(R u27 Z922 27),(R u27 Z922 27)⟩,Z1787,Z2663⟩,⟨⟨(R u7 Z338 7),Z3898,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1145 7),Z2022,(R u56 Z2866 56)⟩,⟨⟨(R u92 Z578 92),(R Z3977 u60 60),(R u92 Z578 92),(R u92 Z578 92)⟩,(R Z1339 u122 122),Z2251,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z778,Z4069,Z778,Z778⟩,Z1538,(R (R Z2456 u46 46) u64 64),Z3514⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,Z976,Z1844,(R u37 Z2703 37)⟩,⟨⟨(R u1 Z395 1),Z3920,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u56 Z1189 56),(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨Z632,(R Z3996 u60 60),Z632,Z632⟩,(R u92 (R Z1441 u91 91) 92),Z2269,Z3323⟩,⟨⟨(R u1 Z814 1),Z4090,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1620,(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨Z182,Z3826,Z182,Z182⟩,Z1051,(R u101 Z1890 101),(R u56 Z2766 56)⟩,⟨⟨Z459,(R Z3940 u12 12),Z459,Z459⟩,Z1220,(R (R Z2143 u46 46) u58 58),(R u92 Z3088 92)⟩,⟨⟨Z680,Z4015,Z680,Z680⟩,Z1500,(R u110 Z2362 110),Z3382⟩,⟨⟨Z873,(R Z4111 u60 60),Z873,Z873⟩,(R u37 (R u1 Z1677 1) 37),Z2580,Z3615⟩⟩,⟨⟨⟨Z287,Z3874,Z287,Z287⟩,Z1103,(R u110 (R u101 Z1933 101) 110),(R Z2803 u120 120)⟩,⟨⟨Z483,(R Z3958 u12 12),Z483,Z483⟩,(R u121 Z1271 121),Z2198,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z739 71),Z4051,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1517,Z2383,Z3446⟩,⟨⟨Z902,Z4133,Z902,Z902⟩,Z1734,Z2630,Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
