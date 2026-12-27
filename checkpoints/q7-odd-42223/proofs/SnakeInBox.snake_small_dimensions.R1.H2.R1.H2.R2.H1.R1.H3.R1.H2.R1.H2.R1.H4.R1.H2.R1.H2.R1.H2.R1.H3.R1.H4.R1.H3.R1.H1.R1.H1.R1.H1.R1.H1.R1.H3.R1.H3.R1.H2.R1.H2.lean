import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2475663 : Store4 := (node (node (node (node (node (lf 286739) (lf 12953460911) (lf 68725718556749) (lf 3219847)) (node (lf 14026940557) (lf 140200686117039) (lf 6913024035) (lf 3244399)) (node (lf 990879889489084556) (lf 8560262138234951729288) (lf 68726792429613) (lf 139649520484396)) (node (lf 30239724199971) (lf 14698602707) (lf 1728691) (lf 126458199326806))) (node (node (lf 1237127) (lf 4161200166) (lf 121510330736797) (lf 3326223)) (node (lf 696339) (lf 17248559295) (lf 1099005867797004484) (lf 14228185172)) (node (lf 10671579287) (lf 1925315) (lf 130307497500845) (lf 13893107776)) (node (lf 101166882275464) (lf 52232641470487) (lf 8523833451) (lf 101166882275464))) (node (node (lf 13490135177) (lf 4161093658) (lf 140202833862871) (lf 3326247)) (node (lf 118208171548823) (lf 125907840344261) (lf 9076870068535266164902) (lf 117657945423896)) (node (lf 106113677910173) (lf 14832738445) (lf 16040927441) (lf 17047249022)) (node (lf 59926672416811) (lf 119311441764553) (lf 8389492828) (lf 59926672416811))) (node (node (lf 1187975) (lf 8523358271) (lf 123710025212113) (lf 3162451)) (node (lf 119307280507017) (lf 7896134315035445444742) (lf 1908937) (lf 15302099044)) (node (lf 8265006124671624773776) (lf 15101206733) (lf 811091) (lf 15301640271)) (node (lf 11879702699) (lf 6241869851) (lf 9445881521099733975230) (lf 11879702699)))) (node (node (node (lf 1335429) (lf 1450157) (lf 139103322218715) (lf 3285391)) (node (lf 11879587985) (lf 864796144030826654) (lf 15369789603) (lf 3252619)) (node (lf 4228128799) (lf 745549) (lf 16980484331) (lf 12214460470)) (node (lf 1324114368627269666) (lf 50583239802948) (lf 16443547861) (lf 126458870415456))) (node (node (lf 40133852274697) (lf 105015642742935) (lf 1826911) (lf 3227927)) (node (lf 30238247673875) (lf 1614019) (lf 57731273252903) (lf 15436144742)) (node (lf 14966579351) (lf 6241787981) (lf 13503516619794991923246) (lf 125357211287616)) (node (lf 1044936280432230536) (lf 47834259308566) (lf 1007707) (lf 1044936280432230536))) (node (node (lf 95118293082253) (lf 12953428125) (lf 140202699612319) (lf 3309873)) (node (lf 118209782210711) (lf 125907571875973) (lf 57731273498697) (lf 138548666662936)) (node (lf 123708011454623) (lf 778319) (lf 17248919785) (lf 117661166649416)) (node (lf 11879686315) (lf 119311441666201) (lf 9445872513900345131228) (lf 11879686315))) (node (node (lf 1433735) (lf 69823350956079) (lf 123709622460577) (lf 3178845)) (node (lf 972878684850667656) (lf 468418346611163204) (lf 7315742763) (lf 100067101294636)) (node (lf 811043) (lf 14027399313) (lf 2007267) (lf 16912449615)) (node (lf 12819226795) (lf 16846135515) (lf 17249067261) (lf 12819226795)))) (node (node (node (lf 1335443) (lf 1581233) (lf 139103053766813) (lf 3178761)) (node (lf 1204243) (lf 35738356162593) (lf 8634112179769926238370) (lf 1278087)) (node (lf 6375596059) (lf 1486246157188972620) (lf 16980484325) (lf 123157516910646)) (node (lf 12282355879) (lf 9003002018649834406084) (lf 16577781975) (lf 138553766936676))) (node (node (lf 9731907717) (lf 9076626847213796245654) (lf 69825498701855) (lf 3326235)) (node (lf 47832447049751) (lf 1613893) (lf 495453140528414758) (lf 94568200896536)) (node (lf 53328528793625) (lf 7315628109) (lf 16040943791) (lf 13423370312)) (node (lf 7181017131) (lf 122609976533143) (lf 17114816747) (lf 7181017131))) (node (node (lf 918820095555379332) (lf 12886311068) (lf 9371950412022486253726) (lf 3211591)) (node (lf 7896026205551422750854) (lf 7822338331541218279556) (lf 128108608659657) (lf 12886179904)) (node (lf 106113677893777) (lf 1827023) (lf 1153052362330144976) (lf 138551887888456)) (node (lf 3288719399) (lf 123709622395033) (lf 69827176546366) (lf 3288719399))) (node (node (lf 2214731785) (lf 8523341879) (lf 9445746397716005126304) (lf 3211615)) (node (lf 1270064574955216914) (lf 114912455614661) (lf 16040960235) (lf 11543371820)) (node (lf 15235113123) (lf 5839167571) (lf 2023651) (lf 117661971955796)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 17249067201) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 12282388627) (lf 139103322218701) (lf 3211535)) (node (lf 1812127763) (lf 35738289045536) (lf 130307497681093) (lf 1597575)) (node (lf 10805829787) (lf 1925325) (lf 16980484269) (lf 139650191573046)) (node (lf 127005875364007) (lf 1098999269653364932) (lf 8523849851) (lf 139654889193596))) (node (node (lf 13490004101) (lf 106115288719513) (lf 105785658228184424664121374) (lf 3227941)) (node (lf 87421443301523) (lf 55531042086981) (lf 9076870068535266394310) (lf 109961363914776)) (node (lf 53330676293657) (lf 14832738501) (lf 140203773485287) (lf 15033983072)) (node (lf 128654538801323) (lf 9076770979996205891734) (lf 68727664902236) (lf 128654538801323))) (node (node (lf 385055) (lf 1564735) (lf 53332622934048) (lf 3244363)) (node (lf 2214797321) (lf 56630687899719) (lf 15638257865) (lf 1695900)) (node (lf 123705863905425) (lf 53331750395921) (lf 1153052362061512880) (lf 14362001487)) (node (lf 7449468971) (lf 1008925627905540248) (lf 140204310388927) (lf 7449468971))) (node (node (lf 5436088337) (lf 69823216672799) (lf 6913040483) (lf 3309923)) (node (lf 120407194820755) (lf 128107668906181) (lf 1941613) (lf 123156845821996)) (node (lf 827427) (lf 12470404365078758055954) (lf 2056403) (lf 138552693194836)) (node (lf 1369121227842879504) (lf 68725718605909) (lf 17248821441) (lf 1369121227842879504))))) (node (node (node (node (lf 17314365458) (lf 1450159) (lf 12839366271999406669900) (lf 3227907)) (node (lf 10805715081) (lf 140200686117023) (lf 13060772241828668530722) (lf 3285391)) (node (lf 1302559) (lf 8560262142083443769480) (lf 68726792233005) (lf 105565330604086)) (node (lf 56628540137507) (lf 14430134419) (lf 9224480056518695862450) (lf 138552827412566))) (node (node (lf 1368199) (lf 4161200150) (lf 139103053717661) (lf 3178773)) (node (lf 696345) (lf 141300197744817) (lf 1099008066820260036) (lf 14362402902)) (node (lf 12819095707) (lf 1053962173398220994) (lf 9298226494919463764140) (lf 116561118134336)) (node (lf 127555698294950) (lf 52232641372183) (lf 8523833435) (lf 127555698294950))) (node (node (lf 7379382255801213173892) (lf 8187789354) (lf 123710025162911) (lf 3309867)) (node (lf 118209782161559) (lf 112713432342661) (lf 9076870067985174806694) (lf 123155503644696)) (node (lf 123705863954589) (lf 1695823) (lf 16040927409) (lf 13422420040)) (node (lf 3020251149) (lf 119311441764505) (lf 17249050861) (lf 3020251149))) (node (node (lf 1302673) (lf 35738356211759) (lf 123710025179345) (lf 3195219)) (node (lf 828750302635278472) (lf 8486430125394151096454) (lf 1925227) (lf 15436316774)) (node (lf 1335331) (lf 14027432081) (lf 8188084306) (lf 15302516836)) (node (lf 11879702695) (lf 6376087579) (lf 9445881521099197104318) (lf 11879702695)))) (node (node (node (lf 1597573) (lf 12953460909) (lf 123709890977949) (lf 3293443)) (node (lf 14027071633) (lf 1144019871287591070) (lf 15772475619) (lf 3187075)) (node (lf 6375612447) (lf 745551) (lf 15906726061) (lf 13893025846)) (node (lf 11745419427) (lf 119311307530437) (lf 17114783975) (lf 138553498501216))) (node (node (lf 145137145610249) (lf 7010591510958326464662) (lf 53332690034775) (lf 3277079)) (node (lf 30238650343447) (lf 1630403) (lf 61029808365639) (lf 16912539772)) (node (lf 14966841503) (lf 7315529805) (lf 13503584176538449985582) (lf 126456722931776)) (node (lf 127555698294920) (lf 51682885550102) (lf 17114833147) (lf 127555698294920))) (node (node (lf 112711552868493) (lf 16980123821) (lf 140202699579551) (lf 3326257)) (node (lf 6715326495144419672198) (lf 125908377247941) (lf 7047274569) (lf 139648178307096)) (node (lf 88521223381137) (lf 909391) (lf 15906709713) (lf 123158724870216)) (node (lf 1062946280693907596) (lf 123709622493385) (lf 2089087) (lf 1062946280693907596))) (node (node (lf 1433759) (lf 69823350956063) (lf 9445746397716005191888) (lf 3244381)) (node (lf 7969822190145161576584) (lf 468414498119122952) (lf 7449960547) (lf 105564659515436)) (node (lf 2886000675) (lf 15101206673) (lf 2007251) (lf 16913129596)) (node (lf 16040452267) (lf 14967070931) (lf 141304359002337) (lf 16040452267)))) (node (node (node (lf 1597587) (lf 1450129) (lf 123709890928845) (lf 3211529)) (node (lf 188435) (lf 35738289045536) (lf 1876069) (lf 11543830572)) (node (lf 4228112407) (lf 1695949) (lf 15906676941) (lf 125356540198966)) (node (lf 15503581351) (lf 990910679573217476) (lf 16577781943) (lf 139653278580836))) (node (node (lf 110510650499205) (lf 9076653869361651826838) (lf 69825364451415) (lf 3178785)) (node (lf 10256632915856673923090) (lf 46734412161093) (lf 468430992672604198) (lf 100065759117336)) (node (lf 53330676293663) (lf 14027432133) (lf 17114718439) (lf 1597519)) (node (lf 10994736874783114616866) (lf 9076798002144061571270) (lf 17114816731) (lf 10994736874783114616866))) (node (node (lf 918828891648401540) (lf 16913006764) (lf 1843297) (lf 3227975)) (node (lf 1253401) (lf 8412634141899923931268) (lf 15638257893) (lf 1597596)) (node (lf 123705863938193) (lf 1958095) (lf 1153052362330144944) (lf 139651399532616)) (node (lf 4228259887) (lf 1008925627905638600) (lf 69827176415294) (lf 4228259887))) (node (node (lf 3288473609) (lf 8523341871) (lf 9445746397715736690848) (lf 3244383)) (node (lf 87421711769747) (lf 119310502125765) (lf 16846266603) (lf 13892943916)) (node (lf 1017911383730471075) (lf 6107603027) (lf 2023635) (lf 123159530176596)) (node (lf 1450033) (lf 1810525) (lf 141304358772929) (lf 1450033)))) (node (node (node (lf 13221601413) (lf 100067571941522) (lf 123709890863261) (lf 3244303)) (node (lf 10403111059) (lf 35738289045536) (lf 9003074085041039229124) (lf 13422878792)) (node (lf 10805829783) (lf 1794255) (lf 15906480301) (lf 13087801408)) (node (lf 8486322024707295297670) (lf 1098999269854716100) (lf 8389615723) (lf 8486322024707295297670))) (node (node (lf 10268844169) (lf 12416639129) (lf 105785658223678075989245982) (lf 3211559)) (node (lf 100615582834835) (lf 1459212463857270853) (lf 9076870068535266394278) (lf 10201194520)) (node (lf 53330676293649) (lf 15906480325) (lf 140203773452463) (lf 15302418532)) (node (lf 128654538793122) (lf 9076798002144061472918) (lf 8389607532) (lf 128654538793122))) (node (node (lf 647199) (lf 4362592311) (lf 53332622835744) (lf 3260747)) (node (lf 17593863946248) (lf 1468220762757857351) (lf 15638241481) (lf 14228357204)) (node (lf 123708011454617) (lf 53331750363153) (lf 1153051262549885104) (lf 14362992726)) (node (lf 4228243495) (lf 1794139) (lf 140203773386943) (lf 4228243495))) (node (node (lf 5436219409) (lf 106115691372719) (lf 7181475939) (lf 3178861)) (node (lf 119857371906203) (lf 8560262142083443769540) (lf 68726792478821) (lf 125355869110316)) (node (lf 827437) (lf 14430150867) (lf 2056371) (lf 139652204838996)) (node (lf 11215908654132681342992) (lf 53332555767885) (lf 1157564759124213952) (lf 11215908654132681342992))))) (node (node (node (node (lf 1106053) (lf 12953460911) (lf 12839492372788973043788) (lf 3252619)) (node (lf 11879456905) (lf 140200551833775) (lf 15504023779) (lf 3309935)) (node (lf 2214846491) (lf 8560262142083443753096) (lf 13429720636300764741676) (lf 13087719478)) (node (lf 56628540203047) (lf 1744981) (lf 16980549861) (lf 139652339056726))) (node (node (lf 1630343) (lf 3691298838) (lf 139103053652125) (lf 3227925)) (node (lf 151738241974290) (lf 17248559281) (lf 1099008067021611204) (lf 15033491552)) (node (lf 14966579355) (lf 1679437) (lf 1957999) (lf 117660629778496)) (node (lf 127555161342088) (lf 51682885648454) (lf 1040507) (lf 127555161342088))) (node (node (lf 86321394720901) (lf 8187789338) (lf 140202833862815) (lf 3178801)) (node (lf 100615985488019) (lf 125908377215173) (lf 1908841) (lf 125354526933016)) (node (lf 106113677910169) (lf 663631) (lf 17248936145) (lf 13893173320)) (node (lf 7315234859) (lf 123709622509769) (lf 17249050845) (lf 7315234859))) (node (node (lf 1433745) (lf 35738356211743) (lf 123710025179297) (lf 3227987)) (node (lf 972865490711134344) (lf 8486466157489704943750) (lf 7449976939) (lf 16912711804)) (node (lf 319523) (lf 15101206729) (lf 2023669) (lf 15435874383)) (node (lf 12819243183) (lf 14967087323) (lf 9445881518900173848766) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 11879686289) (lf 139103053766869) (lf 3326211)) (node (lf 14027202705) (lf 1144019320927797406) (lf 15504007331) (lf 3219847)) (node (lf 2080595991) (lf 876623) (lf 139104127639781) (lf 116560447045686)) (node (lf 12282290339) (lf 121510599237829) (lf 17114783959) (lf 139653010145376))) (node (node (lf 145140366835721) (lf 9076653869361651925158) (lf 69825498701911) (lf 3195163)) (node (lf 47832447000599) (lf 1728707) (lf 61029808136231) (lf 17046757502)) (node (lf 1318945) (lf 6241755205) (lf 16040943847) (lf 138551351017536)) (node (lf 1400875) (lf 122610110881991) (lf 16980599019) (lf 1400875))) (node (node (lf 95118293049477) (lf 16980123805) (lf 8265145767599913156766) (lf 3350935)) (node (lf 7895918115861830975622) (lf 117111747289221) (lf 7047258185) (lf 11544002604)) (node (lf 106113677893785) (lf 1712335) (lf 15906513073) (lf 125357748158536)) (node (lf 1433647) (lf 123709622493337) (lf 69826438225983) (lf 1433647))) (node (node (lf 927837191354318982) (lf 4228309039) (lf 8302034753247350751392) (lf 3277149)) (node (lf 972878685320454280) (lf 468418346611163144) (lf 7449960491) (lf 13087637548)) (node (lf 11476983971) (lf 8265082710607389065360) (lf 2007219) (lf 17046683727)) (node (lf 12819226791) (lf 16846151899) (lf 141304359002305) (lf 12819226791)))) (node (node (node (lf 1597603) (lf 12953460881) (lf 139103322218709) (lf 3227913)) (node (lf 221203) (lf 4362584112) (lf 7315693667) (lf 12214919222)) (node (lf 6375596055) (lf 1679555) (lf 15906676909) (lf 126456051843126)) (node (lf 15503646887) (lf 1098999269854716114) (lf 16577650871) (lf 138553901154406))) (node (node (lf 10268778629) (lf 9076653868811560468630) (lf 69825364418591) (lf 3244321)) (node (lf 10256777031044749778962) (lf 55530505183301) (lf 495453140528185382) (lf 105563317338136)) (node (lf 35736342700049) (lf 14832771277) (lf 16040911023) (lf 14228676692)) (node (lf 96218878664867) (lf 8191327264458147414166) (lf 2072701) (lf 96218878664867))) (node (node (lf 253969) (lf 16912842908) (lf 53332690051105) (lf 3162443)) (node (lf 2214797335) (lf 8412670172895966150788) (lf 15638257865) (lf 13423050824)) (node (lf 123708011454621) (lf 1712209) (lf 1071986469257216176) (lf 14227767375)) (node (lf 7449485359) (lf 1008925627905638552) (lf 69826371108926) (lf 7449485359))) (node (node (lf 5435957257) (lf 8523341855) (lf 9445746396616225063072) (lf 3277151)) (node (lf 120407194837147) (lf 128107668906183) (lf 15772442795) (lf 116559775957036)) (node (lf 368675) (lf 6107619411) (lf 2023603) (lf 125358553464916)) (node (lf 35737416622125) (lf 53332555817045) (lf 17249050849) (lf 35737416622125)))) (node (node (node (lf 107761535877253) (lf 1499191) (lf 139103322218653) (lf 3260687)) (node (lf 945853788618670227) (lf 4362469408) (lf 1099008067021611234) (lf 1105999)) (node (lf 12819112095) (lf 1925327) (lf 139104127590605) (lf 109964048269376)) (node (lf 11879637129) (lf 1761367) (lf 8389615707) (lf 11879637129))) (node (node (lf 110511187435657) (lf 12953526425) (lf 123710025195735) (lf 3227943)) (node (lf 118207768879251) (lf 1459221260487196741) (lf 8781695141208057757862) (lf 13892780056)) (node (lf 10625756950164884619280) (lf 13758931085) (lf 9372022478413690945710) (lf 15436636262)) (node (lf 1417261) (lf 9076798001593970114710) (lf 8389607516) (lf 1417261))) (node (node (lf 647215) (lf 4362592303) (lf 53332488618016) (lf 3293515)) (node (lf 88520954929289) (lf 1468229558850879559) (lf 1908965) (lf 14362574934)) (node (lf 123708011454609) (lf 14027432137) (lf 1007715) (lf 15033172047)) (node (lf 7449468967) (lf 6376104027) (lf 9445881521099734106334) (lf 7449468967))) (node (node (lf 2951695242168969035784) (lf 106115691372703) (lf 6778806307) (lf 3244397)) (node (lf 119857371898002) (lf 7969930299079227113608) (lf 68726792478765) (lf 126455380754476)) (node (lf 160535408902178) (lf 14698586323) (lf 1859795) (lf 123159664394326)) (node (lf 11879702701) (lf 68725987057749) (lf 3162371) (lf 11879702701))))) (node (node (node (node (lf 1204357) (lf 11879686289) (lf 123709890978005) (lf 3260675)) (node (lf 14026940553) (lf 140200551833759) (lf 15772459235) (lf 3342703)) (node (lf 2214846487) (lf 647245) (lf 15906726117) (lf 109963377180726)) (node (lf 1324087980348203042) (lf 6241820755) (lf 16980549845) (lf 125359358771296))) (node (node (lf 1122313) (lf 100617327796375) (lf 9298167940976811278492) (lf 3211543)) (node (lf 1237015) (lf 9445602264933327044768) (lf 1892455) (lf 15301927012)) (node (lf 12819095703) (lf 5436448837) (lf 69826438291503) (lf 123158187999296)) (node (lf 127555698213000) (lf 51682885648406) (lf 1007723) (lf 127555698213000))) (node (node (lf 95117487743109) (lf 8187625498) (lf 140202699612375) (lf 3244337)) (node (lf 118209782145171) (lf 117111478853765) (lf 7047274597) (lf 126454038577176)) (node (lf 123705863954585) (lf 647239) (lf 17248936113) (lf 116561655005256)) (node (lf 7315267629) (lf 123709622509721) (lf 16980484317) (lf 7315267629))) (node (node (lf 1302663) (lf 69823350956087) (lf 123709890961617) (lf 3277139)) (node (lf 972878685320454294) (lf 1646665) (lf 7315742819) (lf 17046929534)) (node (lf 352291) (lf 123709085524113) (lf 2056437) (lf 15436734566)) (node (lf 11745452199) (lf 14832853203) (lf 9408965512754617893054) (lf 11745452199)))) (node (node (node (lf 1335431) (lf 12953460881) (lf 121510733455517) (lf 3350935)) (node (lf 7674638256168252833928) (lf 1581121) (lf 15772442787) (lf 10201653272)) (node (lf 4228112411) (lf 876635) (lf 130307900350637) (lf 117659958689846)) (node (lf 15503515811) (lf 134704738771141) (lf 17114783927) (lf 126459138850916))) (node (node (lf 84122371432581) (lf 9076653869361651925142) (lf 53332690001951) (lf 3244315)) (node (lf 47832446984211) (lf 1859779) (lf 495453140528414790) (lf 10470227992)) (node (lf 35736342749209) (lf 7315497029) (lf 17114718443) (lf 139650862661696)) (node (lf 3020251171) (lf 122610110881943) (lf 16980599003) (lf 3020251171))) (node (node (lf 112711552966797) (lf 16979959965) (lf 9371954918371161129118) (lf 3227973)) (node (lf 7896026205551489900678) (lf 125908377182341) (lf 15638257893) (lf 12215091254)) (node (lf 123705863938201) (lf 1695943) (lf 17248886993) (lf 126457259802696)) (node (lf 3288719403) (lf 119311307448473) (lf 69827176546398) (lf 3288719403))) (node (node (lf 1187857) (lf 4228309023) (lf 9445746397716005191840) (lf 3342685)) (node (lf 1269787) (lf 468418346611146760) (lf 7181459499) (lf 109962706092076)) (node (lf 12013854883) (lf 1728595) (lf 2056439) (lf 17047347326)) (node (lf 16040452263) (lf 14967070875) (lf 17249067233) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 12282388643) (lf 123709890928797) (lf 3162383)) (node (lf 679955) (lf 4362584096) (lf 486445941139456068) (lf 12886007872)) (node (lf 6375858207) (lf 1794253) (lf 16980484301) (lf 138550679928886)) (node (lf 127005875298467) (lf 1098997070630109380) (lf 2056315) (lf 139653412798566))) (node (node (lf 110511187370117) (lf 12953526455) (lf 105784551419033653416149022) (lf 3178789)) (node (lf 10256777044239291965458) (lf 55531042054213) (lf 495452590436827174) (lf 13087473688)) (node (lf 53328528744465) (lf 15906513101) (lf 17114718383) (lf 14362894422)) (node (lf 129204227498147) (lf 9076798002144061571222) (lf 68727732019293) (lf 129204227498147))) (node (node (lf 647185) (lf 138551351410844) (lf 53332622934096) (lf 3195211)) (node (lf 18143619768329) (lf 1630279) (lf 1908967) (lf 1278031)) (node (lf 106113677861009) (lf 53331750395977) (lf 1153052362329948336) (lf 14228774996)) (node (lf 3154468903) (lf 977398781112287384) (lf 140204310388959) (lf 3154468903))) (node (node (lf 3288604689) (lf 69823216672815) (lf 1859683) (lf 3318163)) (node (lf 120407060603027) (lf 119311039013061) (lf 9224444023324234498218) (lf 117659287601196)) (node (lf 6778363939) (lf 5839151123) (lf 2056419) (lf 126458065109076)) (node (lf 35737416605713) (lf 68725987057755) (lf 17249050817) (lf 35737416605713)))) (node (node (node (lf 1122439) (lf 34638307581975) (lf 139103053717709) (lf 3293455)) (node (lf 204819) (lf 12953575601) (lf 1062977070778040516) (lf 1695879)) (node (lf 14966595743) (lf 1794243) (lf 139104127590573) (lf 12885549120)) (node (lf 12416508041) (lf 52232641470535) (lf 1024123) (lf 12416508041))) (node (node (lf 13490069641) (lf 105565532897432) (lf 140202833862875) (lf 3309863)) (node (lf 100615985504407) (lf 117111747322053) (lf 9076843046387410583718) (lf 116558433779736)) (node (lf 88521357631641) (lf 15906611405) (lf 16040960209) (lf 16913031292)) (node (lf 3288703019) (lf 123709622509781) (lf 68727664902236) (lf 3288703019))) (node (node (lf 1216014783430770704) (lf 4362592287) (lf 123710025212121) (lf 3342667)) (node (lf 119307817394327) (lf 127008023060679) (lf 15638241481) (lf 15033663584)) (node (lf 7084274890716363292816) (lf 114912724066449) (lf 1007699) (lf 15034081376)) (node (lf 7449600047) (lf 6241869907) (lf 9445881521099734106302) (lf 7449600047))) (node (node (lf 9731940489) (lf 140200686117047) (lf 7181492323) (lf 3211631)) (node (lf 10805813403) (lf 8560226109437932765320) (lf 68726792429645) (lf 138550008840236)) (node (lf 1368103) (lf 14295916691) (lf 1859763) (lf 125358687682646)) (node (lf 11879702701) (lf 68725987057741) (lf 3195139) (lf 11879702701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x88a3cdc2c50721 0xc8a3cec0b104ca 0xea23cfc411084a 0xc8400b47a1815a) (w 0x1e8e15b83888643 0x1e9626b81950351 0x1e9e0a9814300d9 0x14bc27b85710bb9)) (q (w 0x18042ff80028f53 0x1eae02f86190c03 0x6140c180af0162 0x1bc3a182210446) (w 0x1eb6383874904b2 0x7e430b868b0c89 0x61403b87af80be 0x1ec61108295052e))) (q (q (w 0x1ec23d9c2090aa5 0xa0c38e87b58e86 0x1d143d6806d0206 0x178c12c858d0d36) (w 0x1d3c2c78707037a 0x88a3d6c5dd0b16 0xa0438e87b10162 0x178c12c87430f5a)) (q (w 0x162c3a7858d0e92 0x17742c78707037a 0x1eb62cf85ba8163 0x1eb23dbc0870349) (w 0x183c30647b989f2 0x2bc32f87bb8006 0x167419682230622 0x16ec2e081770b36)))) (q (q (q (w 0x140423c84c7092e 0x13743dc855282ef 0x5dc3a6829503e6 0x162c3a780b10dde) (w 0x16343a4858f0e0e 0x1d0c2ee85e304b2 0xdac109855882ef 0x1efe27c85ba8f7b)) (q (w 0x1ea41f883630645 0x3bc27c83f30aae 0x9142dd85bd035a 0x1b410a859f0486) (w 0x5dc38e82830502 0x15cc34d87450e62 0x5de2ee85e304b2 0x8f40ab803b01c5))) (q (q (w 0x29c05686b906c7 0xa0c140806d0446 0x178c12c869b0e8a 0x163c383858d0e92) (w 0x10542e447a98bba 0x1f0e20e82508f83 0x1d443d480b10b92 0x1f162ee856502ee)) (q (w 0xc4430186890cb1 0x5ec3a647c78006 0x1f143e5c5110f93 0x5dc3a880b10dde) (w 0x18c03282888f8b 0x7cc2ab833506da 0x9643a285c9052a 0x1ea43e287cb0e3a))))) (q (q (q (q (w 0x17742c785e30aca 0x5dc3a880b10dde 0x5de288849c8163 0xcd620484190645) (w 0x1e7e2e4879f0da9 0x146428887c90ddd 0x14bc3a287310f3e 0x1814301479f8162)) (q (w 0x156a3d4c0030c0b 0x137410981ab010e 0x1bbc12786d48f8b 0x16143a687c982f6) (w 0x1240e5479f8f3e 0x13e40f986ef0daa 0x1f361b584708f97 0xa540d681bf0f95))) (q (q (w 0x1b412c82430b76 0x167c3a2869b050e 0xa5a0d6c27f0e3a 0x104c19147cb8272) (w 0x6b42f047cf880e 0x1d4405885370b1e 0xec0d441ad8f3e 0x145424e47d18426)) (q (w 0x1b401d81aa8fa7 0x1f5e14182110fab 0x90c2dd81c10529 0x1c7414481030f62) (w 0x9642cf87070e86 0x1f5e11e87d68207 0x1d243a3837b0779 0x88c05380ad0146)))) (q (q (q (w 0x1cc417187d70d72 0x1d1434d82590e0e 0x1d3c29b85e10206 0x1d440d680b10a66) (w 0x3d436a41038f3e 0x11c41b0832307e2 0x1f3e3a287310f9e 0x14fc191840b08e1)) (q (w 0x11e43a6849d0a26 0x1d1c1b886d50ac6 0x1f3e3a287310f9e 0x5fc108823d0345) (w 0xe5423c83d90962 0xff424e87470e9a 0x16ec2de84f907e6 0x13e42df47d98e96))) (q (q (w 0xdac3e6855b07e6 0x1d143e7806d042a 0x57403647cd8d36 0x1d143ec87cd0292) (w 0x1f363a485250d36 0x16ec08681c50f69 0x96c1118243048a 0x15cc2c687cd0e3a)) (q (w 0x167c08185650ae2 0x14cc3a7852f0a6e 0x1c1c3cf87510162 0x5fc0d24103835a) (w 0x1f360b6819a8f6b 0x1b523e7c049011d 0x1d340bd86ef0492 0x55c03647d989ba)))))) (q (q (q (q (q (w 0x41c0e287b08fb7 0x16ec1118243052e 0x167c3ec871d04b6 0x1d44299874f0e86) (w 0x40c0d687070f3e 0x41c3d841038162 0x18820d6c223052e 0x1702307c05f0c1e)) (q (w 0x1842310c4f907e6 0x17c01686170d16 0x8440a282a68f3f 0x1ec43ed82a68f63) (w 0x1d14108823d0fae 0x1eaa3ecc4c50d36 0x41c0c2818303ee 0x88414a82970126))) (q (q (w 0x1b20d6c1ad0446 0x96c0d647db82b2 0x1d0c11d87dd8e0e 0x40c3ec871d0e9e) (w 0x1f7e05885370a66 0x1d3c3a1858f0fb9 0xa1c3ea47dd8a66 0x6b414a870703e6)) (q (w 0x96434d87450e86 0x1f7c26287dd0bc2 0x1d3c29b87d90e3a 0x2c608180b10a66) (w 0xeca081c37f0729 0x26c06541ad86f6 0x134c25d47d58242 0x137424e47d9890a)))) (q (q (q (w 0x1f7e1bd83b88fbb 0x12823f0c2670529 0x195a1c5c57d0716 0x17c18886190d1a) (w 0x1f9613885d28fc7 0x1d323f3c2110ab1 0x8442a947e989ba 0x1fb61bf809c8fd7)) (q (w 0x1fbe350875700d9 0xc0a3f8c57d0721 0x1cd400b47f386ca 0x1fd61e780e88e6b) (w 0x1fde10482110dd5 0x18b6313868d0c59 0xe5a3fcc58d076d 0xdf41ca47fb8afa))) (q (q (w 0x1ffe100806c8ffb 0x1b2400c27b0455 0x20160f28803823a 0x201e0c682170455) (w 0x9ec404c5750465 0xc02400c1911002 0x202e00b82a90556 0x203613f858f0bbd)) (q (w 0x8c2407c7f70355 0x692408c18d042e 0xb14250418b8316 0x167c2de48138b12) (w 0x166428085ba902b 0xb7c2c883b88a03 0x206629985de902f 0x69a40dc5ab0b91))))) (q (q (q (q (w 0xce42e4481d832a 0xa1c11743398676 0x14642ad481f8b1e 0x147c24e48218412) (w 0x209610481aa9047 0x1b2413c19100d9 0x6aa414c2810506 0x16bc191482b89c2)) (q (w 0x15f41ca482d8b5a 0x20c621685d2905f 0xe52419c14f01c9 0x20d6211858706f6) (w 0xc4241bc58f045d 0xb1424d48398cae 0x20f61f983989077 0x156241fc2710445))) (q (q (w 0x90a420c5370406 0x1d417448438b4a 0xdc41d3484585d6 0x4941f7844e908f) (w 0x139427584969093 0x212e2cc85ba89d7 0x213617284d905c1 0xee22ffc68d0bfd)) (q (w 0xa9a427c0c305be 0x8543ff4851847a 0x1ffe270855a842b 0x177a40cc5ab1031) (w 0x65425d48538aee 0x121c24d48558a66 0x80c03648578a0e 0x216e096829690b3)))) (q (q (q (w 0x21762fc815b08e9 0x217e21e83810765 0x2186296848b0971 0x218e29785090aa1) (w 0x21962c285110b91 0x1282433c0c1076d 0x1282434c589059e 0x21ae24282c509a2)) (q (w 0xe42436c37d0731 0x1a2c311486f8596 0x188e00180a50bfa 0x21c608f808900d9) (w 0x21460ab820f10a1 0x68a436c40d10d9 0x134425f487389a6 0x21d6242859105be))) (q (q (w 0x1f6a43bc0c30461 0x6416847db828e 0x69c24e84a10676 0xb24250401990d2) (w 0x121c19a85c890f3 0x3f219ac5850aee 0x5b40dd487b8242 0x182432d416d83ce)) (q (w 0x196e33686098622 0x8b243ec5f50f19 0x3740d0487f831a 0x1dbc28b882c9103) (w 0x1e4a441c5ab0e82 0x15dc2b3817b0fba 0x16ac37348858e02 0x1e4c15b8496910f))))))) (q (q (q (q (q (q (w 0x1dbc41684f90a3a 0x1272444c5ab0e82 0x5ec3c9888b89a6 0x159c441824f0e02) (w 0x220e44385ab0aee 0x147444484790f25 0x16ac3a0876f105a 0x222412788849113)) (q (w 0x1d4c44187970996 0x1272441c5ab110e 0x159c0bd879309be 0x93c38048858aee) (w 0x221c2d588851113 0x1dbc41685171106 0x8ba441c5ab0e82 0x26c43d48858186))) (q (q (w 0x1c0412786e690f7 0x223606183b8910f 0xe22447c479092d 0x1964188489186e2) (w 0x224e06382308cb3 0x88244ac1950459 0x96c110489782fe 0x49609280fc9133)) (q (w 0x12ba443c17b110d 0xb2c251489b88f2 0x20b42bb85670a3a 0x1dbc3a088830ef6) (w 0x221c3c9482d8b56 0x17a416c5ab105a 0xb6425946198c32 0x22760568222910f)))) (q (q (q (w 0x1eaa447c2b7111d 0x1f1a054c0ab0152 0x8b2055c47f0902 0x15ac1cd489f8ade) (w 0x7b440143938726 0xe4a1cdc231045e 0xfc2401c4170796 0x67c11a48a1881a)) (q (w 0x108c1ca48a3845e 0x229e32f8310914b 0xe641c9837b07b1 0xd061a080509153) (w 0xee41dd8381089d 0x200611b88009157 0x15bc2b285170b91 0x162c29984b8915b))) (q (q (w 0x18563448614915f 0x6a2458c0a70751 0x96411048b38082 0x193e344864e916b) (w 0x22de34585fd0005 0xe9245cc5990ba5 0x6a2215c3750856 0x121c29e48bb807e)) (q (w 0x10a41db48bd890a 0x127438948bf814e 0x23062b885650b1e 0x22ba461c211054d) (w 0x16642de48c5890a 0x232601c81a6918f 0x12ea465c4db0935 0xea2466c1930a76))))) (q (q (q (q (w 0x15a424f48cf86e2 0x157c1c4449f894a 0xfcc40a44a58b7a 0xd4c1a6855891a3) (w 0x17942b785e291a7 0x17960bd86c48bc7 0x1b246ac03b011d 0xbea143c285050e)) (q (w 0x1b246bc2a90556 0xeca46cc27d04f6 0xc8a1f3c3e707ca 0x15642ad833f09e2) (w 0x8b405f882691b7 0x5fc45a4827845e 0x237e05e83b691bb 0x1562470c55f0b71))) (q (q (w 0xb52471c4d50a66 0x235c46d42d58552 0x1f3e1b487ce91af 0x236e2998853115d) (w 0xea2472c3a30965 0x1a0c30e48e7843e 0x164416f83ba8c3b 0xed42b983ba91d3)) (q (w 0xd441a68472876b 0x23ae29c85de8777 0x1f62476c515093d 0x1a2c31948ef8b22) (w 0x154a319c05f0c2e 0x392478c5f10a66 0x13742ad487b90f6 0x5be0b7858291e7)))) (q (q (q (w 0x3b247ac52f0bbd 0x30c1da48f78082 0x23ee29b855691f3 0x8c356858f0469) (w 0xf942f042358042 0x32411743e987d2 0x1a3433f40c98b2a 0x195e18885290cae)) (q (w 0x3c400186050c5d 0x59c04c810d0c0b 0x167c1118243048a 0x23fe1fe881491fb) (w 0x91a3e7c03d0f9d 0xc4413784ef01e2 0x167c1fc840111fa 0x18bc306864d0cbe))) (q (q (w 0x5a400186030d12 0x7fc03644ef8142 0x13bc2b141ff841a 0x13be2cf8815070e) (w 0x11041b283c508d5 0x5a427387c68c07 0xe1c2cf85630b76 0x183620083f90142)) (q (w 0x1954345867b0a09 0x1c7c30646558622 0x1a2c31b465f902a 0x17f6001817d0bfa) (w 0x16e233dc0c7045d 0x15dc25d48fd8b32 0x183630688c69203 0x2012481c48902e5)))))) (q (q (q (q (q (w 0xadc17440898112 0x2416124865e900b 0x189a483c0310341 0x17a2ffc0030bfe) (w 0x2b41d3461d8c3a 0xb7c25c490986e2 0x8e4357490b8b22 0x9fc2f982a70146)) (q (w 0xff436786e70dbe 0x1b5c40a84ef0c1a 0x1836220846e89df 0x243613f85f1054d) (w 0x13ba487c36700d9 0x1f52277c65f120a 0xd44424465f8042 0xb8e15582e28fab))) (q (q (w 0xb8229ec3530a79 0xaac17242e18556 0x11361a8844c85cb 0x1242228c35108a1) (w 0xaa41694491855e 0x113e1a8844e85a7 0x1f320cdc0230335 0x8406741e783ce)) (q (w 0x32e01080ca819f 0x332068c02101a1 0xd341b640cd8042 0x10e00f804286db) (w 0x21b2168c2a905a1 0xd4443847cd8b0e 0x21ae2c4886a9093 0x10e2436c3531179)))) (q (q (q (w 0xd2421b44398692 0x10ee1a4843a886f 0x14aa294c34b0a51 0x1374412452b8696) (w 0x2136155884c904b 0x2282431c5e910c5 0x162c466487186fa 0x1ec611e87b09143)) (q (w 0x195a19ac2af0669 0x2c00c46578696 0x22f646988d68033 0xa413c23b104d) (w 0x182c00146078c0e 0x182e30d805e8007 0x17a30bc61700bd 0x1974188405f8c3e))) (q (q (w 0x186e33183788623 0xde230fc66706f1 0x19941bc465d8cc2 0x120e33c848286f3) (w 0x197230bc68b0c2d 0x1a3441c465d8d16 0x186e346861a8cc3 0x1892329c6890ca5)) (q (w 0x1a2431446258d12 0x18e634486388c53 0xde231ec6890c79 0x1a0c30343798d12) (w 0xe33b80028c0f 0xc4202fc67700bd 0x193431843118cee 0x190632686408c63))))) (q (q (q (q (w 0x5a325c64d0c95 0xaa400b42af855e 0xc5618a80168553 0x5a156c2ad002d) (w 0xc7c00b42ab8556 0x19363998016863f 0x5a331c731002d 0x1d0400b46658dda)) (q (w 0x19de39d80168ccf 0x5a33cc6d3002d 0x1cdc00b46838e7a 0x1a2e38d80168d13) (w 0x5a346c705002d 0x1cfc00b46b78d6e 0x5e39c80168da7 0xc8a009c0130645))) (q (q (w 0x54191400b8016 0xc8e34c8322802b 0xb7216dc34705b5 0xd3c17142dd868e) (w 0xb861a782e085c7 0x79a172c34f05c9 0x9415541e78046 0x193634e864c8557)) (q (w 0x2132191c69f0645 0x16bc4384699869e 0x198e34d86628d3f 0x199a332c6930cc9) (w 0x1a9c33b46678d5a 0x19e634886788cef 0x1a22341c6a90d05 0x1a8439a46898d46)))) (q (q (q (w 0x1a2e34b868a8d23 0x1ada346c6950d19 0x1aac36946a18d1e 0x5e35280168d6f) (w 0x5f2369c2810fad 0x1ea431b865909fe 0xaa41cc4637916e 0x1c1600986908ddb)) (q (w 0x12f625e85710981 0x158a260c5890945 0xcec1cc471b88f6 0x16243cd4731867e) (w 0x162424385828e67 0xedc2c882e28e6b 0x15a44174737876a 0x1cee32687aa8e73))) (q (q (w 0x29c072819f01cd 0x156a0cfc17f044a 0x11d239ec36b0bde 0xe5239fc36b0bde) (w 0x3423a0c5670af2 0x12e204dc1210136 0xb42068c58b0a72 0x486250849d0676)) (q (w 0x10da3cdc4290bc1 0x5438244378cea 0x5400986788e0b 0x5400986a08faf) (w 0x4c00a8664905f 0xc32181b29073 0x20fa321c4ed0367 0x1a14294484d814e)))))))) (q (q (q (q (q (q (q (w 0x2c345487180be 0x19da466c0150026 0x2c41c48d38026 0x235e37985171073) (w 0x229a482c4790965 0x20c21fac3f507f6 0x4c34649118b4a 0x1a3638580150016)) (q (w 0x244e2d282611061 0x23323ebc00b0fad 0x2c38248cd8e42 0xb04268849a8e0b) (w 0x232e16088ca922b 0x174a48bc2750ba5 0x149425d491984c2 0x169421889169237))) (q (q (w 0xd2c1a485ce922f 0x42408585d2923b 0x24862ff80b6923f 0x248e2fb85e90e5d) (w 0x2496097825f052d 0x249e1a2834908b5 0x24a615682af0b05 0x20ba43ec5e910f9)) (q (w 0x20be35e85ad0b5e 0x9de13c82770c31 0x1b8213cc1390539 0x144437d492b8a22) (w 0x5400588d2925b 0x2332469c7630a2e 0x1444469492f8a2e 0x1af4005882e91a7)))) (q (q (q (w 0x1c12417c5af0b5a 0x4c35b47058eae 0x24c63b580150016 0x182a499c12f052d) (w 0x1bc43f14935826a 0xd141a48456926f 0x24ee08682449273 0x100a41bc27f106d)) (q (w 0x17bc3c9465b8cb6 0xdcc1c4493d8f0e 0x24fe272884a86e7 0x164c24681970975) (w 0x82c277494189aa 0x196423e87a89287 0x14bc2d885dc88fb 0x251e2b084b2928b))) (q (q (w 0x9124a4c1d50cad 0x41612f8297020a 0x252e083811508b1 0x173a4a6c4291171) (w 0xff42de494f8a4a 0x254e2b5849a92a3 0x9be137826d0c15 0x205a4aac2711221)) (q (w 0x16f240bc0c70706 0x18c4453495787f2 0x90c12284e901e2 0x256e122809912b3) (w 0x257624b85610711 0x12ba4afc42d0b9d 0x99c2e949618a4a 0x25962b487fa92c7))))) (q (q (q (q (w 0x12824b3c4410359 0x25a62c482c512ca 0x25ae10b82190551 0x25b61ba83770f8d) (w 0x25be203843f08dd 0x11bc23a8445121d 0x25c61b28304921f 0x88a329c6530cb1)) (q (w 0x84c42c497384ce 0x25d6099829690b3 0x167c38b497784ca 0x25ee1e7839692f3) (w 0x21920bbc4dd02ed 0x16041ca497d905a 0x29c214873692ff 0x260624284be8e6f))) (q (q (w 0x12ba4b0c9610bb9 0xb1c1cb498385b2 0x261e2068394930b 0xbb24c4c561095d) (w 0x168c3f1498b804e 0x263e1b883a4931b 0x3224c6c5a11319 0xee445585810256)) (q (w 0x214c26140c9876a 0x214e2c585330bde 0x2ca455c55d0b71 0x5fc25a49918126) (w 0x264e162849e896b 0x1802455c8ab092d 0xe524cac619013e 0x157424b499787e6)))) (q (q (q (w 0x258621489609333 0xa724cdc12d01c5 0x4ec3f1499d8276 0xa5414e897704c6) (w 0x26861fb8658933f 0x268e2de85bb0662 0x26961fb859d0b79 0x19824cbc9970b79)) (q (w 0x10e24d3c3f707fe 0xb641d549a98ce2 0x1f8c28181f89357 0x16f42e0859b0b3a) (w 0x16ea4d6c6170c8a 0x7e44d7c59b09fa 0x26b41fb83ff114e 0x99430786170c8a))) (q (q (w 0x5d44ca464584c6 0x23864708388935b 0x15624d8c03f05fd 0x3d41f849b389c2) (w 0x26de4a383a4936b 0x1c603a807108b5 0x162c2ee812b0bbd 0x162441d49b98a66)) (q (w 0x11042f785dc9077 0x26664cc85ba9377 0x1b2462c4cf1189 0x122c25d49bd8282) (w 0x122c48549bf8a5a 0x5444de49c18a5a 0x12142c2849a937b 0x5ec0fc49c3899e)))))) (q (q (q (q (q (w 0x271e0bc87a8938b 0x20662f4858b1031 0x12c24e4c4d7115d 0x1f024e5c1d503a2) (w 0x18f430547c18b0e 0x1ec08b860a939b 0x273e0e9845d08b2 0x3b4074811b10b1)) (q (w 0x274611d81950352 0x274e076811b01d1 0x1ed24eac23b0f49 0x8ec40e49d789c2) (w 0x2766297880c903b 0x30c2ca83c30fbd 0x1fd605d87f493b7 0x236403680bf0465))) (q (q (w 0x83e11e820f0402 0x16ea119c47b08f9 0x24a223dc59b09f6 0x4c00583230436) (w 0x2024115447d802a 0x1b6636c87d68457 0x69a3ebc2191125 0xaaa404c1a3010a)) (q (w 0x65c1184893842e 0x16cc2f049dd842e 0xf3c1c949df887e 0x12ec17a84c293c3) (w 0x59c0e787aa85eb 0xa4609d82910486 0x6aa4f1c03f0355 0x10c42e949e58082)))) (q (q (q (w 0x177a13bc2770c32 0xc02218c2810a6e 0xcec16a49e785be 0x27ae01c81aa93d3) (w 0x27b613485270ba1 0xbfa4f7c1750f51 0xea24f8c0390592 0x15f41cc4947928e)) (q (w 0x21fa4fac86913e7 0xa14116487f842e 0x8c11849f78322 0x103c00549f98042) (w 0xb3c4fa84870842 0x16642e749f590d2 0x27f609583bc93f7 0x27fe11881270459))) (q (q (w 0x10b4418855f0749 0x280e15a87c69403 0x268a502c35b05dd 0x11e44434a0788f6) (w 0x31c1de48878992 0x151c0d14a098706 0x24122a3c195097a 0x63c25d49058992)) (q (w 0x10c0d34a0b891a 0x9417048099012 0x64410081a285c3 0x160411383bc941b) (w 0x26062698980941f 0x2602464c4df1191 0x1272508c1950b26 0xea2509c5710aca))))) (q (q (q (q (w 0x4c33349899312 0x5250ac76f002a 0x285250bc4070826 0x182a50ac76f0016) (w 0xa5414e825d0276 0x7a40f884f69433 0xb8a50dc56f0ae2 0x9417242e3804a)) (q (w 0x1a66012869885cb 0x34241cc6f31071 0x146449640d18916 0x270e28889c2925b) (w 0x28224e0c4d51381 0x16543eb4a098b2a 0x235e28c88d68faf 0x2452465c5131195))) (q (q (w 0x16140bb4915890a 0x222e242888a82ef 0x26ea446c5951119 0x163c4fb49bb8b1a) (w 0x10c62f8843093ef 0x27c24f5c4df13d5 0x132444749f189be 0x223e2ba8a0e8993)) (q (w 0x255a483c207120d 0x162c46d49578b3a 0x283611b8a0c91b7 0x213a4fac58913e9) (w 0x232400c484f8792 0xe6e4fc839a8033 0x27421ddc3bb121d 0x249c4e748c989ae)))) (q (q (q (w 0x273e1fe88c6921f 0x274601180250979 0x1c02427c595109d 0x1722507c51902f6) (w 0x28764168587081a 0x24c24a9c57d12a5 0x246a50fc51b0a16 0x16c42ef491b82fe)) (q (w 0x18ce319813c9443 0x288e28985071261 0x8b40b981e90515 0xffc2e04a2593fe) (w 0xe0c46f4a2789fe 0x28a6283849c91bf 0x1a1247ac5b111e9 0x140c32c4a2b80be))) (q (q (w 0x13740d24a2d8f52 0x91c0e285ba945f 0x22a426d8952838b 0x254e2c488a98732) (w 0xcde2ac83370aa5 0xe4a518c57b0861 0x9c41104a338666 0x28de2cc8830946b)) (q (w 0x17fe05085ff1321 0x4f245fc8bf0ba5 0x96414a413d8c6a 0x28e60bd88d28c6b) (w 0x186251dc31b063a 0x28f633081f503ee 0x1bcc51d87b90ed5 0x28fe13382209477))))))) (q (q (q (q (q (q (w 0xa52520c25b0529 0x13e44254a4384c2 0x291e0fb87e2948b 0x287a524c0930449) (w 0x28ec18d85190f72 0x5e404b86369477 0x5ec23d85bb0ac6 0x292e1fb84790686)) (q (w 0x1d7c3b58599118e 0x17c42fc85f70ede 0x8443b187670aae 0xd4c39084dd09ae) (w 0x1d8a526ca3b069a 0xadc2524a4f89ba 0x294e09d860e94a3 0x178c31ac1f30c69))) (q (q (w 0xd441a985ef0aae 0x1d9a52aca3b069a 0x136c26787451306 0x139c27284fb0ec6) (w 0x1dc3f14745898a 0x75419883dd123e 0x212c463829709ca 0x99c3f085d30ba2)) (q (w 0xd0c52a876f0b32 0x1d8c52587668fc3 0x1d7c40a84dd09ae 0x1d8e12c87ca8ebf) (w 0x158a3afc59f0ebd 0x19a427387450cba 0xd0c04f84030cb6 0x1d1432d465d8662)))) (q (q (q (w 0x197435e89db0eb6 0xe14198834f0686 0x98445c434f8b32 0x114c1a7865d87ba) (w 0x1dbc42587e10e16 0x271c32a434f94aa 0x1d6c3a286698cb2 0x1af40a7846d078e)) (q (w 0x28405183f90db2 0xd44189834f0eae 0xd0c18d831d069a 0x212c19883f3037a) (w 0x20543af8a550ede 0x5ec5274343949a 0xd0e1a1834f8de6 0xa421a8c1f71339))) (q (q (w 0x91414a8297012a 0x1af648b82610b4a 0xc74189824f0db1 0xd0c3b5834f0636) (w 0xc6e2ca88848627 0x1c8418ec1f31485 0x15442fb85e90ede 0x28ec1a683530aaa)) (q (w 0x2ec11843438626 0xa941048252869f 0x28ec18985510aaa 0xc4e1a18353069a) (w 0x1eaa1a1c0a70755 0xb641d2434d82ca 0x1bce04f87ba86a7 0xa5a004c0090375))))) (q (q (q (q (w 0x107c36c470b84c2 0x24c2390c423081a 0x1de43728421081e 0x24b428a86fe8e8b) (w 0x3c431680b68eaf 0xf04399462d8132 0x1d7e1f685828eb7 0x1d9e043808d0351)) (q (w 0x134c24280191011 0x1dbe0bc86368ed7 0xcc161835f0609 0xe416189e68067) (w 0xd7e18987a68587 0x1b4a036c31300d9 0xc4c3ed46d38626 0xcd618983348f4f))) (q (q (w 0xe6a10ac3130429 0xc4c0ff439b8626 0x1eae189882683ff 0xa1a3edc3131051) (w 0xc4c04442878626 0x1f8618988d88113 0x4a00ac3130029 0xc4c00540138626)) (q (w 0x209e18988588017 0x2322414c3131379 0xc4c06448598626 0x221618989f48193) (w 0x83a23ec31308f9 0xc4c50b420f8626 0x1d6e1bd875a8627 0x10ea3e9c4850fa5)))) (q (q (q (w 0x2332464c45d07ba 0x93c36d48d9883e 0x26763bc86f5125b 0x8aa4dec5330975) (w 0x36a4f3c17f04b2 0x107437349f58226 0x107436d4a178f1a 0x8c1154a3b8ee6)) (q (w 0xd7c1dd4a438042 0x292e29b806c86bf 0x293601080250771 0x24ba527c5e910c9) (w 0x54331492f8a12 0x1dc416f88c494ab 0x14cc26a855094af 0x295e52b877694b3))) (q (q (w 0x26ea52dc36514b1 0x148424f4a5d8a66 0x147440d45218596 0x1a0a52fc589083e) (w 0x298600980150016 0x298e2f885331019 0x299600980150551 0x299e16782cb0646)) (q (w 0x15e42b3883d1029 0x2c00a801694d3 0x543444a6b8026 0x11ca536c00b0026) (w 0x28cc23a4a6f878a 0x4c15581ac9467 0x104c1df83130016 0x224e10c88928627)))))) (q (q (q (q (q (w 0x1282538c4471411 0x29d62d98a7394ce 0x1d1253bc19100d9 0x260253cc3850e42) (w 0xba253dc1951126 0x107c5354a7d865a 0x21a453d858294ff 0x1cd2540c4d3090a)) (q (w 0x6540d147358b62 0x2a1628684a29507 0x130a086c10d0c59 0x26ea316c5390916) (w 0x14cc25e49019202 0x101c18949bb89ae 0x130c34c84ba8627 0x14cc26b89008d33))) (q (q (w 0x16ac2f585dc9203 0x25262728948950f 0x62544c03501d1 0x2240714a8b89a6) (w 0x8ec0ca822b1506 0xf40364a8d806a 0xa460998290807b 0x8bc0cc80bf00d9)) (q (w 0x2a3e4fc8287045a 0x178a017c02f01d9 0x2a4612c85250852 0x1eaa549c18d034d) (w 0x299a54ac9f9050e 0x147c2514a978b66 0xb841788a589533 0xbc646285111386)))) (q (q (q (w 0x154454dc08d0aa5 0x8340a587ce953b 0x1f3e29d8698841b 0x299a54fc8270f49) (w 0x5433b4aa1881e 0x188a551c00b0026 0x52c0364aa5812a 0x30401d806c954f)) (q (w 0x1a82554c0e701da 0xf0c41a4aab8026 0x208e2c28822955b 0x1b2557c259052d) (w 0x2341b64ab18326 0x242c2a885530672 0xce624284cf1386 0x1b23d9c4d70f65))) (q (q (w 0x179a0a2c157028a 0x23aa559c5b3088e 0xb0418048eb8b62 0x83a55ac4d105be) (w 0xb3c1cb4ab7832a 0x8ec0ca822a9573 0x2ae62c48ab89577 0xbc219cc5110671)) (q (w 0xcc00542f18bd2 0x65c22582ad00da 0x3441c080230332 0x205c268887511d2) (w 0xce06182df109e 0x2aaa0ccc0870aa9 0xce240bc00b002a 0xf0c07343398b0a))))) (q (q (q (q (w 0x924372484f8186 0xf2401948e98dfe 0x6545458a7a8067 0x2a3253dc56d0afe) (w 0x2a2e345800509ae 0x2a3617588450055 0x15e40f6886700d9 0x297448087bd0bc6)) (q (w 0x110429984d70bde 0x93c37e4867878e 0x2aae02080e894bb 0x30c1e189db05c6) (w 0x24ec4ad4abd8476 0x2743ea8a089277 0xe6a3eac383018e 0x2a7a4adc0df0296))) (q (q (w 0x15fc11889ff01c2 0x6542c984d7097e 0x144444544bf8476 0x27762c989dc957f) (w 0x168c16e83270ca5 0x280444884570b42 0x263a329c42d1062 0x9ac4ba4a01885a)) (q (w 0xa5403b86329583 0x2a0e26b8a829587 0x2aec12c829503e6 0x2072562c23b0186) (w 0x2a92563c04109b2 0x1694130824502f2 0x15fc34c4ac98efe 0x173c12c8525045a)))) (q (q (q (w 0x10b40ca85931062 0x26044898ac89597 0x2b141e982e1070a 0x2b1c0ca859301a6) (w 0x244c35684be9227 0x244e5628ac705c2 0x5c14b80351335 0x1f5c55d89dd04b2)) (q (w 0x2b1611d81950186 0x2b1c56282e1097d 0x2a2a489c9130d4a 0x65406187d713ba) (w 0x16945654a8b8476 0x8ec5458ac58e4a 0x244e48987270e5e 0xf2545c1f10d31))) (q (q (w 0x7dc14e403d803e 0x2b2616c86d4958f 0xa5a565c4251429 0x27f40364acd88aa) (w 0x38c01a803b055a 0x256c3ea818d03da 0x8ec4fc822f0462 0x24624adc0c30b2a)) (q (w 0x2abc11549198b4a 0x52c09f806d0322 0x1401a80e3025a 0x216e42d80e293fb) (w 0x2b4601a8acf84c2 0x29de5218a770455 0x2a9a3eac2190fa9 0x2b4e0718aa7827e))))))))) (q (q (q (q (q (q (q (q (w 0x2b5601d814b01c5 0xbaa376c2ad0dd9 0x16942e94ad785b2 0x2b6e096870a95b3) (w 0x2b7648c83490d79 0x2b4a56fc13f00d9 0x1a2c3688ae1806a 0x8ac11781910432)) (q (w 0x204456c82591486 0x2b4a521c23b0b2a 0x96411581910d2e 0x1c941e980411222) (w 0x2b7411d83851486 0x8ac0bf89b69487 0x132c16c891104b2 0xf0c1e787250e3a))) (q (q (w 0x1cac11d8a430e46 0x12ca4dbcadd1226 0x157c2b085d313ce 0x26dc36849e7874a) (w 0x211c39249b795ba 0xf3c4d5871c9487 0x30c3928a430e46 0x244c39589b7014e)) (q (w 0x256c36849ab95ba 0xf2417183bd0b02 0x10b439285950186 0x244c56e89ab0852) (w 0x1f54568801692b7 0xb8c11d85951022 0x59c55249ab8792 0x169413082450486)))) (q (q (q (w 0x61a4dbc38501a6 0x8aa521c6010c76 0x12d612c85cd096a 0x2b7a568c9b707a5) (w 0x1045674ad395aa 0x26ae4d5823b15a2 0x5fc567c8270341 0xb641d485610966)) (q (w 0x1df4352874b0996 0x1dc0fa863295a3 0x2b0a56cc297052a 0x1694130870b13da) (w 0x10d4393875d01a6 0x2b441e78773108e 0x30c05f80e10efa 0x1e2411d89ab014e))) (q (q (w 0x256e4ad87271226 0x29da4d5c1910341 0x1ac0968aaf955e 0x199c01a8ae101c6) (w 0x204435687d515aa 0x1b9c11d85950186 0x2aba3eac3c905c6 0x2b54071812d027e)) (q (w 0x209c0d54aaf8476 0x2fc020823b1587 0x10455786ad09c2 0x7fc0d04ad18e5e) (w 0xf4c56886e695bf 0x1cbc48987d5070a 0x5942594ad192b6 0x2b960558ae38c46))))) (q (q (q (q (w 0x2b9e1bb80930751 0xbac176832715ca 0x1db40698aaf004e 0x10ac26586e705b2) (w 0x1ab4567432785b2 0xea42b084b302fe 0x8ec05380bf01c2 0xf3c3a982d90996)) (q (w 0x1d4c19387970ef6 0x1e5c568877b079e 0x1e3448987d50f0a 0x2232215c95b0e5e) (w 0x116a3eac5811126 0x20c1cd491380f6 0x165406180e901ce 0xde01b88928107))) (q (q (w 0x224e16284db05f5 0x20c074803705c5 0xde2ca80c30192 0x23624adc113074d) (w 0x30c06448d9881a 0x2b461b483028193 0xb424f3c34313cd 0xb644f34ae58016)) (q (w 0x2ba621689e78996 0x1af201bc23b006d 0x13845684aeb8ec2 0x2bb600f80e895a3) (w 0x10416284df0601 0x1042708ac28603 0x204454482aa9587 0x8ec06180c90fae)))) (q (q (q (w 0xa2a064c1950b26 0x1a644ff822d03e2 0x3240ca85690ada 0x2a2a116c23b0b26) (w 0x134c40e428b891a 0x2bbe11d80e89517 0x2442452c5871149 0x52c09f8a7704b2)) (q (w 0x279c38e804101d6 0x2b12578c23b085a 0x25ac1cb4ac58192 0xd41cd856d0b02) (w 0x8ec07480e715aa 0x2fc561871c95e7 0x1c942168af113ce 0x1a5c11d842b006e))) (q (q (w 0x2b7456286d10e56 0x2aaa562c23b0856 0x279c423874b014e 0x18a409e4aab8476) (w 0xbb414b899100f2 0x29c25a8aef004e 0x1d2c26582d90752 0xdc411d821d01a6)) (q (w 0x1c9c3b98aab086a 0x3b203cc42b158a 0x1c9c020823b15b6 0x2b143be878900f2) (w 0x1c9c4db842b006e 0x86400b4079958a 0x4f62c989dd0462 0x5c036828b10fd)))))) (q (q (q (q (q (w 0xec09e80bb017e 0x164c352823b006a 0x1a9442c413d832a 0x2b1403c80c9027a) (w 0x8ec4f340798856 0x6a40f9829c827b 0xb640c8875309c2 0x4b40a583a900da)) (q (w 0x2abc07689d3014e 0xdc43cb823b0d5a 0x1cbc37380370f0a 0x1872145c0790856) (w 0x39c3158ad3039a 0x10bc053835b1322 0xb641d288cf05da 0x9c02087530996))) (q (q (w 0xdc3c283710516 0x10ac10e80d30f2e 0x1b9c11d86ad0eda 0x2162145c0790f1a) (w 0xa2c21580790d5a 0x135c2a385c8886b 0x1e645078883045a 0xadc44883f307fa)) (q (w 0x1d4c17089810f26 0x3243c284350082 0x10ac1458593032a 0x1dec11d80790f1a) (w 0x269c30c40c980f2 0xa2e0b28622845b 0xea42b0837715c5 0x132c16c8327014e)))) (q (q (q (w 0x274c561432781a6 0x1e1419387530082 0xe143568797006e 0x2a7a01bc78d0476) (w 0x2892193c23b0d5a 0xd43338217091a 0x2bcc05d80bf064e 0x1ab401b8593032a)) (q (w 0x1cbc21580c90476 0xde03c86e700f2 0x17542d0834b10e1 0xfec330407992c6) (w 0x16842d186530ca2 0x2804418834705ba 0xb7603b89128193 0xc9e19883dd0465))) (q (q (w 0x294a215c01b05a5 0x103453f44358266 0x12d628488d6881b 0xa622a3c0c10769) (w 0xb2424f4299825a 0x231c56689628ca7 0x183a3a5c59904ce 0x14a432b868706b2)) (q (w 0x175422d81dd095a 0x168c110879d074a 0x99c4b1855f0b42 0x1cdc2e94359885a) (w 0x1cde45f82228b47 0xd4630083510c31 0x1c0c3bec7090d79 0x1bc435e4859806e))))) (q (q (q (q (w 0x22fe0ba862290e3 0x235e1a583490ba9 0x252c13b85a107e9 0x18ac05a805900aa) (w 0x9de3dd86070c02 0x28042ea84ad0441 0x326133842d0192 0x4ec14d807b08b9)) (q (w 0x9dc31581810c3a 0x25cc050894b016a 0x2d613388d7147e 0x4ec16c81dd00f1) (w 0x3243ce8a010baa 0x99c46b842d06b2 0x1e605a82670442 0x235c2ea81dd1319))) (q (q (w 0x4ec22a8963147e 0xfec13382970266 0x1e642c80d300f2 0x9da05ac4c71135) (w 0x5d4138883f1222 0x1b44050824f0dd6 0x1e438f885901a6 0x3263aa86bc80f3)) (q (w 0x1af203cc0790e46 0x1cb20c0c9cf0ed2 0x1e40c08277939e 0x1c8c3a587788303) (w 0xdc03c81810e1a 0x60601b877c80f3 0x28fc4b980930515 0x60403c838501a6)))) (q (q (q (w 0xf0c41a86d08303 0x188a145c18100f2 0x8841118165015e 0x1e41c280d304e2) (w 0xdc381828b0e4a 0xdf44c3428b8302 0x9c451b429b8b0e 0x1cb41e1872506b3)) (q (w 0xdec468839487f7 0x1cda2d0c72d0e4a 0x1cb42cc85a10aca 0xfec138872506f6) (w 0x1e4145872d06b2 0x1e601b81810e06 0x74403b81070c65 0x2a120c0c295052e))) (q (q (w 0x60451f428b890e 0x99c3ae80d30446 0xdc03c87110e4e 0x75448f863280f3) (w 0xd320c0c29700ee 0xa5c110807703a2 0x5d41a8434d852a 0x88c049834c86a3)) (q (w 0x26bc523899e869b 0x96c1a6435992ee 0x1e343b683fb92ee 0x1e439780370e32) (w 0x25dc51e899e806f 0xdc35d86bc80f3 0x1dca064c0c90146 0xdc06486c30146))))))) (q (q (q (q (q (q (w 0x1804309802c8193 0x1756243849c8b43 0x1cde0bf80270349 0x36a1bcc3790ac5) (w 0x26bc523407180e2 0x1df605186b48e97 0x216601b88358e46 0x14942aa40c98192)) (q (w 0x24460ed84b09137 0x156a489c9ff159d 0xe14064494b8a2a 0xb42064c5cb051e) (w 0x246c2e849638036 0x4d430c491b946a 0x1d2e0fa874a92e7 0x262244ac5931129))) (q (q (w 0xcd40bb49878b9a 0xdc41a943358a22 0x26461e388f8931b 0x3b23f9c4e10fe5) (w 0x17d419a49a78076 0x1fce17287f2866b 0x1b24dbc4190b91 0x2776270882713c6)) (q (w 0x31606280f30139 0x209c4ee81910345 0x5ac0c449e389c2 0x24d24f3c24302d7) (w 0x42c3194935825e 0x4c0058a548217 0x280628e88388c67 0x13224b9c12f12e5)))) (q (q (q (w 0x165443b4a0f89f2 0x28f601d81a0944b 0x10aa411c4851045 0x1444511442b867a) (w 0x287e28c8a1e9447 0x18b23abc4930ead 0x162c475462d8b16 0x28fe2c68ab291d7)) (q (w 0x1032145c5850515 0x17bc52d440d882a 0x1f4e26787d2948f 0xe2a529c57514f5) (w 0xfc568438b8b12 0x26161e78984807f 0xb0a062c2190189 0x163448042c389b2))) (q (q (w 0x28ce2098a329203 0x2ada52ac593151d 0x8ec54a4a5b8b26 0x29fe0078ade94f7) (w 0x219a542c00515c1 0x164c54048678b1a 0x2a3e2c383949503 0x29ea489c9f91225)) (q (w 0x162454049f98b1e 0x7162cf81c494f7 0x42a193c349064d 0x42e14b829500ee) (w 0x15dc2bd88770d31 0x1a660ca85930476 0x28d2269c4d31045 0xbf2411c5a513ce))))) (q (q (q (q (w 0x5c4248403d807a 0x30c364417189ea 0x13fc24b42fd8f06 0x14a432086868923) (w 0x17440ee84ed1046 0x1d3227aca351086 0xe42294c4cb098e 0x17d4432482394ce)) (q (w 0x279e26f896890ef 0x10ac169833b0395 0x28a62438a289503 0xf7454ac3750749) (w 0x16942d1883e953f 0x2aae16e87ae8b47 0x2abe272847f095d 0x402559c5130935))) (q (q (w 0x13f44534ab780fe 0xcc432d4ac38a06 0x2b1642588c7135e 0xe62566c3f71585) (w 0xf744a44acf8842 0x252642588c70662 0xfc2568c513093d 0x208a32fc3bd0cbe)) (q (w 0x208e2bc85ad0b5e 0x88c0c281830151 0x32435f40a98442 0x2b4e2e5828f006e) (w 0x2b6e00680050d41 0xa542d281810ba1 0x984569845311ae 0x93c0bd86b08303)))) (q (q (q (w 0xdca46bc6c50d5e 0xcc41c4437387f2 0x14043ba4ad3892e 0x2b860bd877495bf) (w 0x258a160c2c115a1 0x6bc421433d867a 0x24742cc8768835f 0x2b4628185c092c7)) (q (w 0x4e44934ae38802 0x177c2228a4a95df 0x1f8a525c5ef0bc2 0x255c3e34af18eb2) (w 0x2bd629985e695e7 0x2bde372841b0f15 0x1e7a57cc2d90ea1 0x109440d4afb80e6))) (q (q (w 0x96c38b4afd8a2e 0x2c0612d871095ff 0x1dfa581c5ef0e21 0x45421c4a0f941e) (w 0x2c1e33a8438960b 0x17bc1b2844114dd 0x2c2617c855a94df 0x1782301c5ef0c05)) (q (w 0x4741444b0b8892 0x234e28488d2961b 0x197e1c084470cbd 0x218a4dbc517136d) (w 0xa1c5254b0f89c2 0xda43ff4a4b8b1e 0x209c3b385588fff 0x1b7a3b3c53309ae)))))) (q (q (q (q (q (w 0x1cfc5254b11849e 0x2c4e1f584508e7f 0x721f6c3ed08a1 0x11244da40318062) (w 0xd7e420835e936b 0x17f24b3c3bf12cd 0x27c4f74b1582ca 0x17041ff8659162f)) (q (w 0x2c6e2ce8b19935e 0x16ea527c5ab149d 0x16744d14b1b9636 0x103c5354b1d8cb2) (w 0x15dc53a44218842 0x15cc1cc4a758b12 0x2c860538222963f 0x2c6e58d81c704f1))) (q (q (w 0x2aca4ddc1951375 0x10a41d54ab394ce 0x299c2514b23814e 0x127c16780428947) (w 0x145426e88250f8a 0x138416288ec8f8b 0xf2c20b835e964b 0x18321afc4e106ca)) (q (w 0xf84302460d877e 0x10ea594c167164f 0x117431483dd0ce6 0x18a603d80b705ba) (w 0x175233dc2190cf5 0x2a841ca450f8a1e 0x49423745d5872e 0xa403e4aa18202)))) (q (q (q (w 0x864434831e80fb 0x144c2ad4b2b8afe 0xf84281865a965b 0x167c0e288150b76) (w 0x1d542298b2f935e 0x1dca598c0a30dea 0x1bd43aa8b311636 0x2402598c0a30ef2)) (q (w 0x46c171836b1562 0xc4c306860308d6 0x16345268967128a 0xefc220837b0ff2) (w 0x180e0fa82948627 0x10e41d3460d84c6 0xe9a3fcc55f0b3a 0x16ec561837507ba))) (q (q (w 0x183c33a87f90b7a 0x9943d7460f8c3a 0xa7414b807304c6 0x96c44e47f981b6) (w 0xa5c13289ac9203 0x293614e81f703ea 0xd241d54ab18eb2 0x994307c60f068e)) (q (w 0xa740fb81f5052e 0x114c2e58ab1015a 0x1d6430689ac9563 0x2b4306860e9667) (w 0x2ac409781351666 0x2cba307c4530b96 0x114c051860f0e12 0x265409a87f88c1f))))) (q (q (q (q (w 0x894131826502ca 0x1ba437b80ad113a 0x2cc4189860f0de2 0xea41bb87a88c1f) (w 0x214c3ca82d90306 0xb9c11282e102fe 0x964132860b15f6 0x36c14b81f703ea)) (q (w 0x1e0c0568769053a 0x227413189ac8ff3 0x1e0c3fc812f026a 0x1da437f87170626) (w 0x158a307cb310c1e 0x96c3e547f9812e 0x1d7452648538df2 0x29344938644949b))) (q (q (w 0x26b2526c29d03ee 0x293409a81390eba 0x24d2526c60d04ca 0x1f2c14b875d162e) (w 0x214c526ca4d0c1a 0x4d45634ab18c1e 0x24ce1328932958f 0x1c243748b1b0e21)) (q (w 0xd42558c60f1562 0xa740fa809f1266 0x1c5c3c581390ed2 0x183e3078ab10dfe) (w 0x24ce1a58a2b0a55 0x28ae30785ef1499 0x183c51585ef10a5 0x1c2458d8b0290a7)))) (q (q (q (w 0x183e30788530dd2 0x12ca084c10913e9 0xda429c2d90996 0x1eba4fac159028a) (w 0x41414a81cf0382 0x7062cf85bb0486 0x28ae1bf837d01f9 0xaa2526c5b307e1)) (q (w 0x332558c067018a 0xf941cc40cd8236 0x1a0c263867695f7 0x11ec4d786fa9607) (w 0x1cd454b85829667 0x64c3e747358732 0x2a5e0108aec8f9f 0x21562c784d710a9))) (q (q (w 0x29fa4a5c4dd1295 0x26bc4d14a7f831a 0x261e4c383aa95db 0x135c4dec58b1379) (w 0x90c0ec85d0966b 0x12543fc41d984e6 0x16ec0bc862304e7 0x1ea23fcc59f11fe)) (q (w 0x2cde50385bb04e6 0x1b0a260c9f30981 0x10fc543487790ee 0x2ce61ff8658950f) (w 0x174a59dc9af0b82 0x44613a82450222 0x16f41988aaf0ca9 0x10b41d542758b76)))))))) (q (q (q (q (q (q (q (w 0x17444a48294955f 0x9844a4c5991172 0x2cfe1b48558967b 0x22744c48a910755) (w 0x5ec4074a91815a 0xeb61d682e0901f 0x2d062ef81e909ed 0x8c22d1c2710b45)) (q (w 0x22c62c0836f1162 0x4c15482ad0721 0x2d0e19180150016 0x1f044db85090536) (w 0xf2c41685870bea 0xafc53249b7882a 0x5943214a65858e 0x28d442185d10126))) (q (q (w 0x190e0ec8271107e 0x13b40b380950365 0x76442182450ba2 0x25b450184908367) (w 0x12462b1837706ea 0x2f61c180bd0771 0x194a092c3ef0249 0x111c01b44ed89be)) (q (w 0x194e1c083b310be 0x217e27089930e51 0x26bc57189570cb1 0x8ec06180e89327) (w 0x158a501c0410786 0x196c24a8a3587be 0x205423d85bb0662 0x2d1e0518b458b3e)))) (q (q (q (w 0x2d2602084d9034d 0x200a579c0a115e5 0x139c2b14803858a 0xe6417b8b089697) (w 0xb6454842f7872a 0x145412a4a918996 0x16644e38a069613 0x16f456685ba969b)) (q (w 0x141c289800a959b 0x2bcc1c38b4a969f 0x1efa579c5bd0662 0x159c2bb849d0b2e) (w 0x4141a64b4b89ba 0x1dc4e6816a96a3 0x884121810503a2 0x167c12d8a41052e))) (q (q (w 0x27e20e8c76502d7 0x8ec05d821915aa 0x63451e89f8939b 0x60251ec23b042e) (w 0x16b45304b538146 0x13e447e4b558b5e 0xd941e5889291fb 0x1f962d287e496af)) (q (w 0x2d662ce83f70b71 0x1e225adc5e91035 0x1d941fd4b5d8bea 0x2d860bd878e96bf) (w 0x93c4328b638dfa 0x2d962d585e90846 0x3c405286250c5d 0x13a42b18247012e))))) (q (q (q (q (w 0xfdc0e3865509ce 0x16f42dd87f907fe 0xe145b287950b3e 0x2d9e37180d30eca) (w 0x182c43289c70f1d 0x10a422c82dd07e6 0x1e542d585e90bc2 0x2d9c3bb80a111fe)) (q (w 0xa5c12c81d304be 0x2d7c38a858f0eca 0x2984158828a96d3 0x2bf41f984110712) (w 0xa2e2f4858510ca 0xa2c3c7817b14b9 0xa443ca85970abe 0x2d9c3bb80a111fe))) (q (q (w 0x1b8c3b28b690266 0x1e540ba8a5c8517 0xa4605088ff0f52 0x1fe42b184e70905) (w 0x25c3ca859f0b76 0x1ddc0528b650002 0x286402f86250522 0xa54099813b04ba)) (q (w 0x34c3b2828b053a 0xc9c32a405f8dc6 0x18a41d0856309ce 0x1ebc16e807301b6) (w 0x20542dd83ff07ee 0x2d943ca859f1636 0xa740e986e3124a 0x4e404f8777052e)))) (q (q (q (w 0x1e5c02f86c70146 0x1d9435e8b5f0eca 0x2961b887a280bf 0x2bb2145c3cf12d1) (w 0x1bf42cf8291962e 0x1e5436387650492 0x17c39586e3049a 0x1e0455e8714864f)) (q (w 0x167c3cb8a3709ea 0x1aa415382590da6 0x1cac11e8211029a 0x24fc32b438980be) (w 0x231c0ef83ff07ee 0x120e2cc883112be 0xdec1e18a290ba9 0x17c43cb84830f02))) (q (q (w 0x1e5426e85890712 0xe2602f872b049a 0x120e1bd83c30729 0x1b8c3c78389064d) (w 0x93447f8794864f 0xc9c3bb805f0e56 0x6340d143278dc6 0x175601a81aa8713)) (q (w 0xc9c124817b0df9 0x17e371805f0e56 0x1e54193c24d0dc5 0x10411e81aa8c4b) (w 0x1e8e4f789928caf 0xec341828710fd 0x163c11d86a9006a 0xc061e783008d07)))))) (q (q (q (q (q (w 0x37e0a280df1001 0x97c12e822d1029 0x1a0c10c89f8845b 0x16940d946838076) (w 0x190e2d28642927f 0x16ac13f85ed0bc1 0x28c36345ed8b1e 0x1e524c9c7770d8f)) (q (w 0x1bf4371824d165e 0x264c1c2805f0eca 0x297412486e294bb 0x2986130893e94bb) (w 0x1b8c127833516c5 0x1e3a576c05f0f12 0x1b8c1af8b450f8a 0xe143b286a90bde))) (q (q (w 0x1e2459e87970dfa 0x2bb43ca899300be 0x1cf21afca5d0e56 0x1e5c52582130f7e) (w 0x1aa45a584dd167a 0x2d8439ec05f0f12 0x7442cf871506be 0x29743958aed0f2a)) (q (w 0x1f160f8853c86bf 0x1b1c02f87651689 0x1e3c2cf873c8d8f 0x1cac1af823f0d8e) (w 0x2bb43ca435f94ba 0x93c371435f86be 0x1f0c40d46c78dfa 0x14fc3d384708e7b)))) (q (q (q (w 0x102421f8a870a6e 0x1b1c2888b608f87 0x1f040c087969327 0x34c02f87890e7a) (w 0x1b1c0de828f06be 0x10641e688228e7b 0x1cf44168b550302 0x34c02f87890b0a)) (q (w 0x264c3638b6106be 0x1b1c02f8b5c8d8f 0x1b1c59e87948d8f 0x2d2c20b873e8e7b) (w 0xd7c0a786a9079a 0x74438a805f0f12 0x1e8a39fc6c70f2a 0x1cfc3bb87a38142))) (q (q (w 0x1e5c36387950eca 0x1b8e5b086e30e7a 0x167c2dd817915e5 0x1e543b287770e7b) (w 0x280c3f9473f8d8e 0x1e5402081d10e2a 0x1e2439f83cd0d8e 0x12423e0c35f00be)) (q (w 0x13ec3c08179092a 0x133438a85bb157a 0x167c1af876503a2 0x1d3c39f86c70f2a) (w 0x209437e473f8f82 0x74438a823b0dc6 0x1b1c3ca873f0f1e 0x2cf43cb46e386be))))) (q (q (q (q (w 0x74438a86e30d06 0x746363879506be 0x1d943d189430df9 0x1ddc0e8872b02b6) (w 0xd7c02f8789079a 0x18960e8872b0c4a 0x1f6c38a84f50f2d 0x8f415382590fc2)) (q (w 0x744395815b0d52 0x13d602f878906be 0x1a0e1f988150f29 0x1e54108859f09e9) (w 0x1a0c312885d06d6 0x1e240e8872b0bf2 0x1cac193835f00be 0x2534356405f83a2))) (q (q (w 0xc9e11b869483a3 0x5a1afcb530d21 0x97455544f5946e 0xa4408287cb04f2) (w 0x1a5a312c59f0d3a 0xa4433286250492 0xef400b84290cf2 0x276c1bd83bf15b6)) (q (w 0x14010800d0fbe 0x1a54012869d001e 0x28c34846258b3e 0x3400286250d07) (w 0x7441de46c7801e 0x8ac2c0825904fe 0x1b1c34782390462 0x1a5401280230042)))) (q (q (q (w 0x1a94220899083a3 0x1a3c0c0866712a2 0x1a440e8868b0146 0x3c002800d0c4a) (w 0x1aac2cf8695004a 0x68431a822a83a3 0x8400f823b0463 0x12ba312c0230d2a)) (q (w 0x2a7c32d80ab09ca 0x17c34d82d90996 0x2d1c3538a111006 0x1a54012869d08a6) (w 0x18403480670fde 0x3400786790662 0xf644cb4635800a 0x6942b6858109c2))) (q (q (w 0x9e412c81f3046a 0x18d400b86bd0f96 0x8c00f869d013e 0x19c05187ef0d2a) (w 0x16f42dd806100d2 0x3c56d800d000a 0x1aac312859f0d46 0x444594423583a2)) (q (w 0x231c04f8243048a 0x18962cf800f15b6 0x14006815b09e9 0x8431280e3001e) (w 0x9fc35686a3003e 0x84193822b04b2 0x1a5c0e886950046 0xc8a0e8c6ab046a))))))) (q (q (q (q (q (q (w 0x7dc4ca423586fa 0xa5c349825d02ea 0xa7433c824f124a 0x1a7411d8adb0272) (w 0x1434581d10d2a 0x1a9a27ac00f001a 0x93c349817b066a 0x3c002800d0cf2)) (q (w 0x8c427a86a503a2 0x1a54011801f0042 0x3c00680050d16 0xa540df81b28463) (w 0x6ce13085a51086 0x14006824d0cf1 0x8c40e88335801e 0x34007867883a3))) (q (q (w 0x12ac4674231800a 0x2b141b8893b0ac6 0x16ec46386930662 0x174441884330492) (w 0xc9c11582591172 0x8411883350d56 0x164c02f80230d3a 0x1ab42d285950d46)) (q (w 0x8c634a81d10b1e 0x1411881b30d15 0x163c356800f001a 0x1a2a0e8c69503a2) (w 0x1a740a6823187f6 0x3c002800d002e 0x74400f802101ca 0xc9c11e8160864f)))) (q (q (q (w 0x39454b806700c2 0xe520b0c01f0042 0x841bd87df0aca 0x1f943564327804a) (w 0x7443ef83358b1a 0x9401083b50852 0x3c002800d0d06 0x167c0b28b3687f7)) (q (w 0x17c42f044ab8d3a 0x1a9c255822489eb 0x1fbc2c385890d56 0x1a403380610146) (w 0x199a034c1d1015a 0x96c41f869709ea 0x7440078005001a 0x2b4033844d04b2))) (q (q (w 0x2b6c0e883fb0d46 0x1a0a255c00f02c2 0x1a41f984ab0ffa 0x58456d83fb0d46) (w 0x3c002800d002e 0x1aac21688828957 0x1d0434883fd1212 0x7440078005001a)) (q (w 0x22740e844f587e6 0xe5434146258d46 0x13d431284ab0ae6 0xfcc1fd86a300d2) (w 0x2b6c002800d002e 0x1aaa034c00f02c2 0x1a5c33c824d102a 0x1a4002800d07f7))))) (q (q (q (q (w 0x96c0e84069801e 0x2b6c05680690446 0x1a60e8800f02c2 0x8400687df0d05) (w 0xcd4012800f000a 0x1a435183b50852 0x58456d80250042 0x1ab2034c1d1001e)) (q (w 0x5860e885b112aa 0xc8c15f8acf0cf1 0x3c002800d0b66 0x89215fc5790ace) (w 0x149417a805f095a 0xafc356895f155e 0x15dc2b7859702c2 0x5860e880ad0046))) (q (q (w 0x149435484d913a1 0x157c112895f095a 0x2b42168aaf074e 0x15a457d42bf83a2) (w 0x274417a844d05f2 0x162c03380230bce 0x1a435480678a66 0x4dc03842f584b2)) (q (w 0x1cec2d0810880e3 0xe7417a818300e2 0x58415f866705ce 0x14006801700d2) (w 0x76c1bb836f001e 0x74444e80ad044a 0x4e422a83fa80e3 0xbd60078005001a)))) (q (q (q (w 0x184417a802d01b5 0xb60ed869d0c2e 0x25b2033c06700d1 0x1a9c27584970662) (w 0x15941cc82b1058a 0x1a744c485250bce 0xbe61f9856106de 0x2c0c2c482c50731)) (q (w 0x19c02f818305f2 0x36c03a845d07e6 0x10bc1cf802d026e 0x89412c80710852) (w 0x2b41ce836f113a 0x58415f866705ce 0x14006801700d2 0x892016c1d1001e))) (q (q (w 0x742033c1d10952 0xd7411a4071844a 0xfcc4a983990a0e 0xbfc09b807508ba) (w 0x1c40ed84df0f3e 0x7c34e8589058a 0xe9c21782e7004a 0x140068017005a)) (q (w 0x1a41ce83d907aa 0x3c56d81d1015a 0x17842a285e680e3 0x8d42b28b1e846b) (w 0x8d6012801f05fe 0x13e42db8b5b0d55 0x8d4158838f092e 0x1d422e83f309c2)))))) (q (q (q (q (q (w 0x76c3cf8563026e 0x11e412c82e70d3a 0x19c03886a7044a 0x1e840b082bf0cce) (w 0xb41d3842f0852 0x1a41ce83d907aa 0x5c0e88adb015a 0x19e0078005001a)) (q (w 0x19c354858b15e9 0x58415f866704b2 0xf5401683a70852 0x2b4034839d07b2) (w 0x3400b81d115b6 0x2b6c44e800f000a 0x36a033c00f03a2 0xb41d3806705ea))) (q (q (w 0xe741ec83d5015a 0x74400b8adb00d2 0xb60078005001a 0x4dc04f81650e75) (w 0x88c11281db0262 0x3400b8adb03a2 0x2b6c06a800f000a 0x8440d04067801e)) (q (w 0x1c62c6865e80d3 0x271c3538209145d 0x166c1ff86650cb2 0x2d642dd85c11632) (w 0x1a740078005001a 0x1d604f8023003e 0x10a4333858d0779 0x840068459118e)))) (q (q (q (w 0x4c6012800f000a 0x14006824d0461 0x5860e8869d001e 0xa4433282490461) (w 0x1aac09880750b6e 0x1a741bd867902c2 0x2b6c002800d002e 0xb435181d1001e)) (q (w 0x3456d868300ce 0x8c2016c00f000a 0x1400680170d3a 0x1a2033c1d1001e) (w 0xb4011801f047a 0x8f4071402d80ce 0x7c010883280cf 0x2a84124805280d3))) (q (q (w 0x5542f98a3312de 0x240441f86970cce 0x1a8c0348adb015a 0x105c0e88061064e) (w 0x14006800f0cf2 0x12142514061805a 0x13e435389df0b12 0x16ec5a2862d0b16)) (q (w 0x1aac548859f0d52 0x964333824d0be6 0x240444e883f0d2e 0x2b6c34d86a3015a) (w 0x1a741e683cb077e 0xb422980250046 0x3c33c838503a2 0x8e0308005001a))))) (q (q (q (q (w 0x8405180670d1d 0x140118691003e 0xb40aa800f001a 0x88c0838296803f) (w 0x1a7412d8021869a 0x7c33c402383a2 0x1400680230d2e 0x8444794005801e)) (q (w 0x3e2838550801b 0x17a00fc4cf00bd 0x129c17140238f4a 0xb6253853c804b) (w 0x17a030c4a705c9 0x122c02f4067890a 0x1d6299805e80d3 0x17a083c4b900bd))) (q (q (w 0x12f402f41318976 0x746261805e82c3 0x79a0cdc4a70335 0x135402f41e7894e) (w 0x8d6268805e8463 0x17a15fc59300bd 0x164402f42e389ae 0xbd62c5805e85cb)) (q (w 0x17a0cac19500bd 0x14b402f42f9891a 0xc9e29c805e8647 0x17a19ac53b00bd) (w 0xb7c02f434d8a6a 0x65e0cb805e85bf 0x17a0c7c18f00bd 0x21d402f41938326)))) (q (q (q (w 0xe3e435805e86bb 0x17a1cfc8af00bd 0x228402f43b591c6 0x346068805e87ab) (w 0x17a1fdc94100bd 0x245402f448591e2 0x1236462805e8917 0x17a251c9b900bd)) (q (w 0x270c02f44a9903a 0x12b640c805e8957 0x17a25cc88b00bd 0x270402f44bb937e) (w 0x130e46d805e897b 0x17a267c90b00bd 0x1dac02f44d19302 0x135e439805e89ab))) (q (q (w 0x17a161c2c300bd 0x219c02f44d994c6 0xbc6178805e89eb 0x17a296ca7b00bd) (w 0x296402f4533948e 0x14e6475805e8a6b 0x17a29dcabb00bd 0x1ecc02f453d8fa6)) (q (w 0xce619c805e8a8b 0x17a2b7ca5300bd 0x2ad402f458b8fb2 0xce019805e8b23) (w 0x17a2c9ca5500bd 0x2a2c02f45a194b6 0x12fe25f805e8c2f 0x17a312cabf00bd)))))))))) (q (q (q (q (w 0x284402f44d389a6 0x18d644a805e8c5b 0x17a32fc69900bd 0x218402f46839416) (w 0x1a4e4ea805e8d1f 0x17a34ac91b00bd 0x26ec02f469791de 0x1a6e3b3805e8d33)) (q (w 0x17a34ec9bd00bd 0x215402f46a3966a 0x1a9e541805e8d4b 0x17a354cb4900bd) (w 0x272402f46ab8f9e 0x5c6253817080bf 0x178a253c4a70f89 0xa42356c5370502))) (q (q (w 0xda44d846c78b32 0x29e4376436989c2 0x28c34880050642 0x10345a146e38b6a) (w 0x1bb2206c453079a 0x28c34888c707e6 0x196a37ec0050d6e 0x231c04f8b4d0cba)) (q (w 0x19dc425847b09fe 0x193435b86fd0b12 0x1b8a32ec0a30d22 0x1b8e05186910b0e) (w 0x16743b7465d8cba 0x27c0bd85bd0b82 0x13fc4cc46fd88f6 0x198c266865b056a)))) (q (q (w 0xe4c32680170796 0x162433b847b0552 0x28c34883f30dda 0x11ec3268b39000a) (w 0x1bb42c48677138e 0x27c051869107e6 0x118c2ab4715800a 0x1d425185dd03fe)) (q (w 0x1a243318a9f05b2 0x13e44b383cb0bde 0x16741fb85bb002e 0x19dc0bd86650e2a) (w 0xe4c2b285670b12 0xaac32e86670dda 0xfcc05186910552 0xbc815000a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27179368466),(2,135),(4,128654538793093),(5,128657491853445),(6,1153051262348558529),(7,9445804951658792001744),(9,128657491853459),(10,128657491853475),(11,5977402678003647389721),(12,73753035317191152720199813),(15,15638241382),(16,42885316067383),(17,828762948562387046),(18,13423403111),(22,1144045712696524903),(23,7969822190145161535621),(24,107761871454341),(25,77077470577602801947582566),(27,139653010686105),(30,534852968530387177594783252633),(31,118760746303633),(33,900803498022609028),(47,140202900766822),(48,14362927207),(51,15369789542),(52,15772442726),(54,95668115996806),(56,631424986016823653483358371992),(58,17114718310),(60,262472608100391528860559532077),(62,24181209833117721066348556),(65,7969961814929763090585),(68,105015240040582),(77,117659959255191),(82,454914145738465353),(84,3800380594043654184976),(85,3800475185030535675922),(88,77380661420835825108852808),(90,60480052568134),(94,9076770979995400216723),(98,945856537733341331),(100,123153825833025),(101,819742003801809042),(102,963858841145106578),(103,963870386419859607),(104,1148547113166618726),(111,8006756223334147629190),(129,1098999269854716051),(130,8187813919),(131,9076870068534930620518),(132,34636696854536),(133,29017724903441614231683096),(134,405371249087438871),(136,8523825183),(144,73753035317191154599526532),(146,14966546578),(152,9076870068534930358374),(158,55314001523069623699431497),(162,869290396399902854),(176,1071984267951915110),(181,563006033749352503),(182,15704875175),(183,75566940623001156505100451),(184,125359560679527),(187,16980418786),(192,116556755902488),(197,1044931882318585992),(199,11208515686),(201,11745419366),(202,12282290278),(203,100616522457190),(204,8781713156152967176329),(205,819750800901554279),(207,972869339471618103),(214,9076798002144061595846),(215,69823149482019),(217,1040449),(224,562992838737379344),(226,8388976666),(232,9076870065234516426854),(236,8523825199),(243,100067035111527),(255,97318390186118),(262,905318643394617489),(263,74356059173768195860537478),(266,106114751643782),(277,855785096552431766),(278,37782843009592837305524240),(280,15638012006),(281,3726688208735697469458),(282,128108474212454),(311,1783468337620508688),(313,67077524987923),(314,2535603289261916225449470502420524),(315,9298023774103567769664),(316,53330676416537),(323,1148522920622030982),(325,1044961021927170201),(328,4612235510913475911705),(332,88515048620080),(333,139102919524565),(340,887298196832829572),(341,109412279795844),(342,950348591616016516),(343,1022406185653944452),(351,16577388646),(352,127558718431433),(353,7969961826475842773094),(360,954875284611965060),(361,1026932878649892996),(362,1026937276964839556),(365,179226167279687),(366,53332622581777),(367,118210990497894),(368,14362935495),(369,1908838),(370,16577650790),(376,1148557008570073190),(378,17114783846),(379,633899053296965304949021417648),(380,15235047526),(382,9297983254902872915992),(384,1031441426146705561),(392,1824016129241759820),(393,1153061707440644309),(394,923326993851793540),(397,7932955736791659724953),(398,11879309377),(399,986377388634980484),(400,1058434982672908420),(401,16040943718),(403,140203773485158),(410,140203772993638),(411,1153052362061488304),(412,633901773896649345518857281638),(414,116561655931021),(416,995381289220677764),(417,83019436843078),(422,16040452198),(423,74355727132375418844422291),(424,29319329110489523743342610),(425,463922444504809545),(428,2535541388027789142480701461217325),(430,1031442525658071142),(431,7822149150665692143681),(433,106113140965521),(436,110514207752337),(438,1008921229187940496),(441,68725584339012),(444,119990389043708177997791250),(452,1044936280902074531),(453,1044961022195704019),(455,125908377215078),(457,120960776315076),(461,74355727132375418508853392),(463,1148545463496523878),(470,122610110759111),(474,9445881498006969516134),(477,5192928275965058066074050271379590),(490,1148545463496335462),(499,9076793500193768792262),(500,9445881518899032973502),(502,1144052309028421790),(506,15053020599040051159118),(509,1071967224515027046),(518,626471412987488567751905738905),(528,8634085154322931490912),(533,125357748953229),(536,1148555360443310255),(538,15089873544343584096289),(539,14757827656764711682078),(540,12913288357932669026334),(541,12913288357382577635358),(550,1008928926708973726),(551,1144037465621479582),(552,1144036915530088606),(573,8389484645),(574,75566940623005555088785590),(577,1098999269787607193),(578,9408902454660233035878),(581,9003074083390160969830),(582,140203102093414),(584,20771662150585680144408009005496606754),(591,129757943210180),(593,1153061709117907046),(594,68725651447876),(595,1144045712696664167),(596,1044935729132666982),(597,139103590449254),(598,140204712640614),(602,139104127500332),(604,134156258156646),(605,1108014716520022118),(606,129207046316134),(607,8006778741331747455078),(608,9003074083391167701188),(609,9445881511200907837542),(612,486445391383535689),(615,8781695138458540515430),(616,1108011415703437414),(617,139103590260838),(618,73752924506099230316888166),(619,1031425481550119014),(620,1148555356886458470),(629,499958389490360388),(630,129757741654149),(631,6494033124650616791104),(634,9408852905715798425702),(640,69827377799213),(647,1099007517265797293),(656,1044961021927202989),(660,125357748199527),(661,1648386740300103726),(662,9224403478281526370406),(665,1148547662452695142),(666,9445881513400602271846),(668,1153061708111528038),(669,855784544783220838),(670,134155787935846),(674,1153052362329661542),(675,8191327264457341788313),(695,1031425482019987558),(709,1108016365586137190),(712,69218973134763996094726246),(713,77075810226508333615022182),(720,7121267468500743536742),(721,65289927305007552445538359),(746,1044936280432124037),(753,1153061708313116862),(754,125354526482456),(758,1148557008100139191),(766,54978534457362),(767,3136189705604212916247),(768,26374062098),(769,35738289037357),(770,405342660174503954),(771,26910933010),(772,1806001730732277836),(773,1783468336479453200),(774,35737819275309),(775,77078318979195458072092697),(778,3252489),(779,1031424930250555494),(780,1765453937969971216),(781,14499546213186808733714),(782,1805986334616305680),(783,14757800630218742456338),(784,15906611325),(785,46181770264594),(786,139104597352550),(788,20937308540285988273841339765128052753),(790,125907370434662),(792,3350811),(793,1053962173263970376),(794,855785096552530022),(795,309517956961044677846586638354),(796,3252517),(798,3252519),(800,3350823),(801,8523276332),(802,309514329150455567595044478992),(805,3350833),(806,89070240825423),(807,3252549),(809,74357018553099709329178777),(810,32947139744651717431099436),(811,1044945627421999257),(812,1783483732595425356),(813,32040076413534074370113612),(815,1130534360635875430),(816,1769972933713313868),(817,900808995714924616),(818,774708206148550700),(819,1144003375592931454),(820,32947139699609123953147922),(827,1026909785281298532),(828,89070912028804),(829,9076766462650938220691),(833,1108016365787439206),(836,963859390498111574),(837,864780198695960640),(838,1053962173263822902),(839,1108014716520284262),(840,954852191243370580),(841,824255499100815462),(842,609136625364445089288950366263),(843,1071982619825324134),(844,140201021595750),(845,633902375924264636892648095846),(846,1148545463496261734),(847,1139532766214004890),(848,729666712316706840),(849,140202900504678),(850,140202900643942),(851,101167352119398),(852,905324691312549990),(853,9408947487359381135462),(854,1153061707239137455),(859,1134996176338190460),(862,69825498562625),(867,4686035998007196229657),(873,9408884418821112406150),(876,128657491853468),(881,1139499775965560857),(886,73752592523240602730545284),(889,27447803929),(894,563005484933169177),(898,1053962173800874068),(901,8523358240),(909,67077390770258),(912,139103926198485),(920,1099008615502201037),(921,8449599696438547857609),(922,5172623589183428988414414439465138),(923,127555160301577),(924,124809335472341),(926,68726255427662),(928,138003475005653),(930,1135035763789889620),(933,309512213530320782688998760478),(939,130307496837164),(941,1031445275377049801),(943,74357940935343790536409266),(945,105009870544921),(958,105563317510208),(973,9445881521099733712991),(974,47833118335007),(977,68725181628461),(979,1013405584475758726),(980,26642497554),(981,74355948493304302486552710),(982,1024108),(983,2877912777172151681040),(984,1153027620230914201),(986,127555161096231),(987,1044950024327577745),(988,1941629),(989,27447803922),(990,1153052362061652113),(991,15905824890),(993,5192928284428498128657076725162118),(995,3911115110478942322706),(996,139101643513928),(997,53330676531225),(998,139102919499972),(1000,1044936279761035409),(1002,7969961814379738636420),(1003,968375087236694163),(1005,1148524020670529670),(1006,134156258156770),(1007,9076770979996407218326),(1008,869299743725060230),(1009,32039854985043496313012240),(1011,1153052362061512897),(1012,128106527227976),(1013,1153052362330144961),(1014,959364587500781715),(1016,9003033546046450606276),(1018,64382716314359581811826824),(1019,11878793260),(1020,68726255525912),(1021,1099003118145413316),(1022,1098999270056067285),(1023,1153051260469248145),(1024,106115154436246),(1026,3837377677628564643910),(1027,855785096552407190),(1028,8560190071292917121156),(1029,574469467638996418572978274436),(1030,9445881521099196866743),(1031,1044936277747343424),(1032,1107986675685154966),(1033,1044961022799683785),(1034,1024092),(1035,1053962173263577112),(1037,9445881522748867313884),(1039,9408668240540568117398),(1040,1153060608398721197),(1042,125906430828680),(1043,11879563398),(1044,869290396399935622),(1045,110513268064392),(1046,16980598910),(1047,1139548708125474840),(1050,116561118691392),(1051,9408708773487305965718),(1052,1053962173263740972),(1053,8707908163813708046537),(1054,1098995421161226333),(1055,8523276310),(1056,1153061707910348975),(1058,468414498119122961),(1059,51682885672982),(1060,1004400035360940166),(1061,8523849836),(1062,10134478903),(1063,7933059319583089098905),(1064,1153027620230865041),(1065,463924643527991334),(1067,1099007517265797316),(1068,1144037464883068992),(1069,6789090952340602101822),(1071,8707822580025342591040),(1073,1148557008972873936),(1074,1153060609606852828),(1076,1044961022799683717),(1078,1144045712361414830),(1079,73752924596188818204934349),(1080,774688961406181420),(1083,76473782494107421224206360),(1084,9003056068993060774021),(1085,8043753281628209881224),(1086,141304223744096),(1087,1107989974287311011),(1088,6789194543929803088023),(1089,139105066270805),(1090,1044961021926809733),(1091,463926292795432998),(1092,1144053404110143532),(1094,7969961829224420925593),(1095,8191322751510859112615),(1096,50583374045252),(1097,8449581680390435315910),(1099,11207688247),(1100,4362526758),(1101,1062977069368344687),(1102,47832917008409),(1103,9261121310098747441318),(1105,9076653868811560337545),(1106,1139529467276443805),(1107,1837526928123871308),(1108,604186074244240550308160766104),(1109,4612172464368527310916),(1110,1153060609405452493),(1112,74356723261061747566108742),(1113,8560194574893215695001),(1114,12818243622),(1115,26105626642),(1116,69827377741886),(1117,8560194574893215694993),(1118,633895425966095133300089233584),(1119,46182508462098),(1120,9408951996457773989942),(1121,1153027620231119008),(1123,8523849820),(1124,866596112242180292797012377630),(1125,1099004218328064201),(1126,1053962173263904832),(1127,47834460635158),(1128,1810557),(1129,139104127500388),(1130,7674638256168789745804),(1131,139103522979864),(1132,9335106465120168443968),(1134,12819161143),(1135,9076798002144061104275),(1136,563009333223923780),(1138,31435871780664538833403927),(1139,3210102802482041643047),(1140,138551418126380),(1142,127558718357677),(1146,1153061708850094270),(1147,972888032779960473),(1148,8191327264457341984921),(1149,9445881513400602067119),(1150,130300651741276),(1151,8389402709),(1152,47833118335001),(1153,1031422182612582563),(1154,463926291855884326),(1155,828757450333233285),(1158,9408708773487305949344),(1159,14610258206123582955552),(1160,4058752127208773902383),(1161,9076626847213796245640),(1163,8523620383),(1164,8523595841),(1166,8523825231),(1167,69827175915551),(1168,3173083193751632011282),(1169,141304223744064),(1170,4362330137),(1171,6510207008),(1172,619044377583409274917980520580),(1173,139104126992484),(1174,139102449410132),(1175,1139541012483932224),(1176,1135035763589218428),(1177,4649079464410648657936),(1178,14610172622886114959385),(1179,425883413369146834369548369936),(1180,6510313551),(1181,36876259293821111028400151),(1182,1157550457016320096),(1183,8523333676),(1185,7121222423156741546048),(1186,1153061708850094302),(1187,3837386685926659637270),(1188,572025878998425662),(1189,1153047412648313005),(1191,131400163344478),(1192,68727664812117),(1193,71335072974976157388144792),(1194,69825498636343),(1195,8389353557),(1196,302090316134982541544654094354),(1197,423386199232077855),(1198,3984965149814021595204),(1199,572024230268117079),(1200,5192928283521803164900276073914438),(1201,16912474191),(1202,124809067012292),(1203,9408947486809692741830),(1204,1044961022128595145),(1205,887309743919513732),(1208,8560302678878136598664),(1209,14462598670296438546457),(1210,53330676531231),(1211,53330676473887),(1212,138550679920694),(1213,9002970490153102508185),(1214,1153060608197492862),(1215,1098999269854716083),(1217,4058752127208774099017),(1218,9002970490153102155909),(1219,38387232159450402956763158),(1220,4058752127208035762198),(1221,617050328923709510),(1222,463922444504834121),(1223,51682885673030),(1226,2877899259775260237840),(1227,9002984002601855459450),(1229,828746454143139873),(1230,116556554731564),(1231,262472608100391528860559532080),(1232,119688268305301608740798540),(1233,14610384323408709820494),(1234,8389402715),(1235,972878685320454289),(1236,14462814860124271362078),(1237,828762948562706568),(1238,2877899265822574190608),(1239,8389484589),(1241,1153052360450842800),(1242,77078245363381793302241437),(1243,1139534415078695038),(1250,1369149815346544656),(1251,26643046418),(1253,468430992672432175),(1254,1148518520830763155),(1255,69827377766485),(1257,972878685253345416),(1259,110512730865703),(1260,9445881521098995540151),(1261,968391031162069145),(1262,905324691849461894),(1264,990909029500354713),(1265,905324692453441670),(1266,1044945626818019481),(1267,125908578640073),(1268,1067478470241067140),(1269,1031434827935907973),(1270,572024229798092847),(1271,26642587666),(1272,1031438677367636101),(1273,1099003118413848772),(1274,9371729704300569567366),(1275,1148519072331612335),(1276,1148518522240049296),(1277,69827377872990),(1278,55617339917753183936487489),(1279,9076626847213796245663),(1280,76473302901284455144849452),(1281,968391031363395737),(1282,3837359656632179630088),(1283,14610384323408374276174),(1284,999917328065290387),(1286,127556302332079),(1287,71637267491291341035053129),(1289,135805525623013),(1290,1144042962843959422),(1291,1144053408405110880),(1292,14610258198427135770654),(1293,1112518866104737967),(1294,9445872506202085826686),(1295,130306759041148),(1296,9445881518900173955262),(1297,130307497607292),(1298,7932928714643804045465),(1299,68726255525965),(1300,134156191072485),(1301,117112149622939),(1302,309517956961044677846653747218),(1304,1148553157863170223),(1306,67076786724955),(1308,1139541013557887021),(1309,1139532215987470420),(1310,1148518522105913497),(1311,1148548761561784510),(1312,4362526768),(1313,243219671262969874),(1314,15905841277),(1316,3691298835),(1318,9408839397670125191322),(1319,140204712960220),(1320,563005484933226569),(1323,77077470564091997629104212),(1327,9445881522747860492493),(1328,8523358252),(1330,8634058128326315778182),(1331,1053968221517553861),(1332,138003005079677),(1333,1053965472738410592),(1334,1053962173935091798),(1335,1148541614467653792),(1336,9408825884121054503059),(1337,73753109117679898526957781),(1338,9408970009756772901077),(1339,7010591510956984156304),(1340,128657693253756),(1342,3837341646082565283910),(1343,6789226072975619637384),(1344,68916151302969242005356676),(1346,6789185531782209126533),(1348,972878684850667653),(1350,9740349285416762376216),(1351,1139531666501050578),(1352,77380660758732454326886425),(1353,1044936280901968008),(1354,51683154124870),(1356,9335151505515361108141),(1357,9445804952208547651729),(1358,1153052362330144913),(1359,51133398310982),(1361,1053967671761666148),(1362,46181770289176),(1363,783714856385847430),(1364,65289927187899670227787910),(1366,1139528917520195737),(1368,63475874371180876157657220),(1369,604185469892033728732838142157),(1371,8117288054694580723849),(1372,1031443076219551877),(1376,69825498456095),(1377,15053106174029839581229),(1379,35737148006417),(1380,900805694293991495),(1381,76776124651994073097543806),(1382,15053106181177134923821),(1384,68725651382317),(1385,31435797993682746101833796),(1386,828748653367836817),(1387,3837386685926861209608),(1388,29017097655594662542688280),(1390,8523620417),(1391,8412670130559935741997),(1392,125358553333805),(1393,68725181620269),(1394,8634058127776761315525),(1395,5839044627),(1396,55617339782617703767531593),(1397,1026890540740517953),(1399,53331616079897),(1400,529870376669163829950157144080),(1403,1135028615890567264),(1404,9298059801251721961543),(1407,1135007169977524287),(1408,1008906378532102207),(1410,12913288357932669026327),(1411,14757962765303624187934),(1412,138554371776668),(1413,77380661420849020523757727),(1414,864796144030826657),(1415,1148557008972677321),(1416,139103254716512),(1417,1144036915261628574),(1418,54978534498322),(1419,26642587673),(1421,4612122910476558770201),(1422,14610384314612012662860),(1424,10133946423),(1425,122605680648262),(1426,125908377215149),(1427,418853459056615442),(1429,574473397312222656696186847366),(1430,9445777926760882086064),(1432,1135023665873166361),(1433,125355869315179),(1437,119688268314308807794212909),(1438,69827377807425),(1439,9445804950007443751057),(1440,5192928283521803768455752859795631),(1442,563005485201653838),(1443,563005485201604633),(1446,4686036000207494823954),(1447,130307497607301),(1448,549482039855267895),(1449,116556756066369),(1451,1031448024021803206),(1453,1148557009576886492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475663,get4 s2475663 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475663 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e00b86e30d6d 0xdc1af85870819 0xc5418f83210b96 0x1400b86a1051e) (w 0x10361e083b286bf 0x24944ca825d0c05 0xf84561460382ea 0x167c2dd8815038a)) (q (w 0x180e56386028cbb 0x852371c18f02c1 0x140364215800a 0x1b4e00286d280db) (w 0x212238ac0050f4d 0x140ff472b800a 0x1cee00287aa83ff 0xa1a39fc0050fb5))) (q (q (w 0x140444287800a 0x1d3e00287e08113 0xab218ac0050629 0x1419042ad800a) (w 0x1d96002880a8643 0xaba18fc005063d 0x1415442af800a 0x1d9e00289288553)) (q (w 0xeea3b5c005104d 0x144b543bb800a 0x1dde00288288edf 0x13d2107c005041d) (w 0x1455444f5800a 0x51600281448f03 0x1bb22d0c0050b41 0x1425f46ed800a)))) (q (q (q (w 0x1e2600289e2897f 0x2caa3c7c00513b9 0x1434d4795800a 0x168e00285a28d37) (w 0x29923cbc005154d 0x144fa479f800a 0x37e00280de8f43 0x160a002c0050f85)) (q (w 0x8ca3d2c37b05ca 0x2b441f47a78142 0x1ece05f806c8f57 0x65435447c1950a) (w 0x32443e46a98476 0x8aa3e1c7730f16 0x8f41518215017e 0x1f0c2fb87268547))) (q (q (w 0x8e448647c38f16 0x1f1612686de8473 0x1e2a3e7c74f054d 0xce417847d38f8a) (w 0xa1c144433980ea 0x154c54e812b03ca 0x1be23ecc5df0bba 0x14443c3817b0a32)) (q (w 0x121c0bb47db8f16 0x10942088a6b0fc3 0x1e340bd87871036 0x1dcc36f87270192) (w 0xb8c3ec40c98df2 0x5ec3c3478d80ea 0x1be406485850fcb 0x1f0c36f87db049e))))) (q (q (q (q (w 0x180a064c7d30f16 0xbd43c647c38eba 0x1f923e9c5e90b56 0x1b0a3edc423149e) (w 0x1b7c3ed80370f86 0x3243c58b110df2 0x944ed40c9851e 0xf3c4f347c39406)) (q (w 0x1f963a7873a8fb7 0x1b23f7c03b01d5 0x65426b47f38a62 0x1a419184f689af) (w 0x1f1439348038b5a 0x1b2064c0c90f16 0x5823c5c73f1616 0x1d42ee47c585c6))) (q (q (w 0x16ac2f483389017 0xbd403a85de8673 0x25a41c583989033 0x1a721c5c589058a) (w 0x22ca40ec01f00ce 0x10c40364823847a 0x20a624482ae904f 0x20c611e814d054d)) (q (w 0x188a419c1df0a55 0x844353484395ce 0x5d45164849846e 0x26bc3d6809507c2) (w 0x3243ae81c5102a 0x1e5c07146f98df2 0x255c571893a90ab 0x1664138883f1096)))) (q (q (q (w 0x55e0ab89a690bb 0xe2a430c4df10f1 0x136c409438b89b6 0x219e13389489027) (w 0xf643f683af07e1 0x1224154839501ee 0x299c2bb857d0afe 0x23b424e88850842)) (q (w 0x13745148b250a2a 0x1dcc06985890df2 0x2d1a1d7c6df0146 0xebc3c380c90eba) (w 0xd3e10c834e875f 0x2792210c16d0395 0x1cf45a2477389c2 0x27e40f7819a8e7b))) (q (q (w 0xdb42bf84890aaa 0x162429084b9093a 0x10820cdc4dd0412 0xb42027c319009e) (w 0x68c02780370336 0x137401a803b11da 0x1dcc39e8787104a 0x1be43ae82090dbe)) (q (w 0x1b0c2dd84f9051e 0x13e064859f075e 0x8ec3888b0116a1 0xebc361875d009e) (w 0x1c9a027c0c90b3e 0x1b7c37c804f0492 0x3262d9878a809f 0x21c0e5816d0349)))))) (q (q (q (q (q (w 0x220440040818102 0x7ea0cdc1450322 0x16402a8109052e 0xdb20fdc0db1242) (w 0x13744a585210102 0x138c23d872910be 0xcc427c87f70cd2 0x27c463884b07ee)) (q (w 0x1ad42cc82910dd6 0x1cbc42c871f009e 0xa4601b85b50bf6 0x13c148825f0f95) (w 0x139c1d08562875f 0x96c3d686690c52 0x11741fb83ff0b3e 0xb74039807b01b6))) (q (q (w 0xa743e581d30f5e 0xa4409c8927013e 0x249c58d83af009e 0xebe02782910272) (w 0x2dc313861b0ac5 0x1cc273842d01b6 0xffc3d7865505ba 0x1b1c4258b4d07ee)) (q (w 0x1664463826704d6 0x1f2c0e980a3075e 0x4e4493809f053a 0x1d2a1d7c04f0522) (w 0x231c1fb83ff1582 0x1aec35e804e8c37 0xdc14883af0d96 0x1aec35e86ca8523)))) (q (q (q (w 0x26b21d7c04f006e 0x4e414e81f7124e 0x93c438804e8c53 0xa740e986288d7b) (w 0x4e435e8ac10f96 0x180a314c04f075e 0xebc0278139124e 0x1e62314c6291112)) (q (w 0x13c1d781390e16 0x1c2a314c2910c52 0x1b9c02783af0272 0x147445443af8c52) (w 0x18a62c388cd14ce 0x6fc0e1835b00f9 0x181416282470e3a 0x1f609b83db0f9a))) (q (q (w 0x265403e87e10c51 0x1bac0bd81750e52 0x245c2d281d9049e 0x1c7c04f86d10846) (w 0x1cbc42c82910e5a 0xdc02783af0d6a 0x6fe138869480fb 0x70e1ab83ff08b9)) (q (w 0x12dc06d83a30875 0x14ac02a807305ba 0x1924342816503f2 0x1f1c0558b170cea) (w 0xfdc58e86090622 0xa743e581d307fe 0x76609c8927013e 0x16741958b170ca9))))) (q (q (q (q (w 0x16f422e890f0dfa 0xa743e581d90b82 0x26820ecc139124e 0x7e6493890f07fe) (w 0xa461a3834b095d 0xf2c030837b072d 0xc462c482c516ae 0x1d521abc24d0dad)) (q (w 0x29ba188c0a30622 0xd942f788410e2a 0xebe5a9875486b7 0xebc38f82110cad) (w 0xc0c030835b0eda 0xf444f3804106ca 0x844411435b89ba 0x18a602081a48877))) (q (q (w 0x7cc11d8a410e11 0x10ec38f8629034e 0x254a314c4dd0082 0x1d543d682c509f2) (w 0xfcc4be876907fa 0x1db42f8804f1272 0x18a435d8aef0e3e 0x28c3aa4629809e)) (q (w 0xd6c18886ba8c93 0x1f2314c6290ceb 0xc4635d83570622 0xc441ad843b006d) (w 0x1d0c31485cb12c6 0xa4425b84cb02fe 0xde26e834b068e 0xdc3b084c70521)))) (q (q (q (w 0x1d8423b8176806f 0x2472188c03708f2 0xaa1adc0370aba 0x28417686010c26) (w 0x16344b387550146 0x1d0c26583530eb2 0xd241a38345004a 0x1db4240856100ae)) (q (w 0x1d8433a803706b6 0x204a015c03708f2 0xdc23c876108ee 0x1da41fe845685db) (w 0xd1417687550622 0xbb6015804f0692 0x1d542c4837b0731 0xd1422b83f307fa))) (q (q (w 0xc4615887610692 0x1da422b83f3149d 0xd4c3ac82e90622 0x13c17687430996) (w 0x1d841ad876d0056 0xd1401b856108f2 0xa42015c349068e 0xbb61d280378ac2)) (q (w 0xf0c22b83f30725 0x115a188c349068a 0xd6e1a48345107a 0x1da221dc3fd1271) (w 0x12ae015843b0956 0x1d8425bc4cd1009 0x12ae1a383450956 0x93424287b90ed1))))))) (q (q (q (q (q (q (w 0x184e01582e30422 0xe7c1b7856906b5 0xc443ac82e1074a 0x184c38f8aef0d76) (w 0x1d5417383470dae 0xac171876d0956 0x22d451f43118692 0x1c2421d875514ce)) (q (w 0x1a94170876902fe 0x123419c881d0a0e 0xc4422982e700ce 0xd6e3b6802b00ea) (w 0xac41a3834505d1 0x162425c43118622 0x1da421d8755074b 0x13343b0833906b6))) (q (q (w 0x1db4229802b0622 0xce62d2891c8623 0x192435d43118622 0xc4e2f784f50626) (w 0x15dc0c984a300d9 0xc4c170839f02c2 0x1db403a85ef0f7a 0xb9c01582e30672)) (q (w 0x27a2188c311009e 0x142400285170016 0xf44020853312e2 0xbd411880a30d76) (w 0x1d543b685eb0056 0xce41888743136e 0x1aec02084a8800b 0xc443a1823115de)))) (q (q (q (w 0x14027871f0056 0x882189c02b1092 0x96c52081f30f6a 0x1c7c57786bb0082) (w 0x8c4189870906ae 0x13c01583110e86 0x263c3aa4005800a 0xf141e587590627)) (q (w 0xc443a18349068e 0x4c005864c86b7 0x107436b44ab802a 0x28c35d87150776) (w 0x172c1ea89b70eaa 0x19c18887430462 0xd6e002802b06b6 0xebe3b6838f075d))) (q (q (w 0x14188874306b6 0x17ac1d7435b8056 0x14188874306b6 0x34423e435b8056) (w 0xcc1e485910ca6 0x1d544c7875905be 0x8c41a48347071e 0xac17a80050b0a)) (q (w 0x1aec020807d0b56 0x1c7c1ad804f15de 0x161ab83110e86 0xce2f485f500f9) (w 0x13a03ec3cb009d 0x17cc027415582aa 0xd6e2fa804e86af 0x13a1d7c415009d))))) (q (q (q (q (w 0x17e402743bb879a 0xf3622f804e8797 0x13a1eac41d009d 0x53c027415382a6) (w 0x105620b804e829f 0x13a20bc5ef009d 0x106c02744198832 0x104e209804e8837)) (q (w 0x13a1b0c361009d 0x10fc027441d8882 0x1106222804e887f 0x13a221c443009d) (w 0xd94027444588c2 0xd9e1b3804e86cb 0x13a1b5c36b009d 0x119c027445f88d2))) (q (q (w 0x118e231804e88c3 0x13a1e8c3d1009d 0xf1c02743c5878a 0xefe1df804e878f) (w 0x13a232c465009d 0x101c027415b82b6 0x1026204804e880f 0x13a205c40b009d)) (q (w 0x524027443d887a 0x51e0a3804e8293 0x13a0a1c143009d 0x564027415d82ba) (w 0x119e23a804e82b3 0x13a234c46b009d 0x11c4027446b88de 0x11b6236804e88df)))) (q (q (q (w 0x1132027c473009d 0x114c227444d88a6 0xdb6229836c889f 0x109a1ecc45307b1) (w 0x114c1e9442788a6 0x114e22985fa87a7 0x28ea019c5f70065 0x13744764471875e)) (q (w 0x11d603287a088e7 0x55a23ec5f10d59 0x8f43534157847a 0x66e11e819a89eb) (w 0x1a6a299c3171565 0xa3c4a1459180c6 0x4462d281108bd7 0x1b410a834d0ab1))) (q (q (w 0x11a4233811f02ba 0x17ce20e85dc8bdf 0x17d61a38345096d 0xde1a4803706a5) (w 0xbb22fcc3650ab5 0xda176c349068e 0x15cc2ee40378996 0xebc234853f151e)) (q (w 0x163420e89448bf7 0x11ac04584688c27 0x8d4033883a8117 0x19264b1876c8c53) (w 0xde01b8005091a 0x1c22176c4cd05d9 0x258c056876d0d32 0xdc3b082ed0756)))))) (q (q (q (q (q (w 0x1d6435d874305c2 0xd1c1df83bb00fa 0x1cfa01bc0050692 0x104c23442ed86d6) (w 0xc443a1465386c2 0x2242f186488ceb 0x101c25588bd0646 0x8c41b28469009e)) (q (w 0x1401b86530cea 0x131c23c82908d2b 0x12aa148c7610d2a 0x136c2348857080e) (w 0xdc3298365058a 0xde33a82910b12 0xa461f283eb0721 0x12ac20987f11195))) (q (q (w 0xb1426d88570522 0xdc33a858900fa 0xe460ad80e68523 0xb7c25e879f05f5) (w 0x12f61b2807d087a 0x1dac22085010ed9 0x82437880050ed2 0x194c1da86488ca7)) (q (w 0xc44015874306ca 0x141488761006e 0xce420b876c806f 0x24e401bc0370523) (w 0x1a561f989e08ca7 0x2b43848a6909b1 0x2bbc38f80050ed2 0x1d641d5869b806e)))) (q (q (q (w 0xd1c1188075099e 0xac19c876d0692 0x1aec34a86528d5b 0x1a0a329c6750d5a) (w 0xdf4156879f0646 0x1a56163857306fe 0x1d64056819f0d75 0xbcc0bf8709044a)) (q (w 0xe7c34e86a5099e 0x249c3b6812d00ea 0x1da41a4834b13f6 0x1d0c1188037000a) (w 0xde329802b0622 0xb7c39c83e70f3d 0xdc2b8802b00d2 0xf043fd42f38782))) (q (q (w 0xbce01b82f30ad2 0xeac4fd869b0ed9 0x1da41a4834b068e 0x1aea188c02b000a) (w 0x15f42b4831112f6 0xc461798759006e 0x1b5c07b83430fd9 0xbe4034864d0f3e)) (q (w 0x15fc1a483470056 0xb1c1798759006e 0x1d5201bc6750622 0x143b480370876) (w 0xc4a148c29100d3 0xb1e1a38349006e 0xe0c15682c30955 0x34420e83b30702))))) (q (q (q (q (w 0x1a41e283390eda 0xb9416f835d031e 0x16c02b82c715e2 0xc34185830700ba) (w 0x178a02bc675046a 0x17d43aa405b8882 0x17602b8761006e 0x13e425185970b75)) (q (w 0x1da41da85350ed6 0x1d0c3248291000a 0xd92002c00500ba 0x1d0a002c00500d2) (w 0xd1c1a28005096e 0x15c3b080370eaa 0xd9c0ae804e800b 0x160158004806f))) (q (q (w 0x1ac2015c14900d9 0xfac3af40578146 0x54005835e80bb 0x5da034c8cd0026) (w 0x28c35740d18aee 0x6542c542358db6 0xb0e1b084668523 0x18da055c0050155)) (q (w 0x1430542c7800a 0xc1e002865885e7 0x1872185c0050c31 0x14453430d800a) (w 0xc4e00286608623 0x196a19cc0050c11 0x1432a4343800a 0xd1e00287e2868b)))) (q (q (q (w 0x2562137c00504dd 0x143224349800a 0xd76002899e8697 0x268a1afc0051329) (w 0x141fa4381800a 0xed60028a06873f 0x10d21e0c0051431 0x1411943eb800a)) (q (w 0xfd60028ad88467 0x1e21acc00506b1 0x143d74079800a 0xd460028350886b) (w 0x24d2085c0050215 0x144b9443b800a 0x2a600280a88957 0x2b0a25bc0050f8d))) (q (q (w 0x140e044cf800a 0x14d60028b468383 0x124213ac00504e9 0x1459d4491800a) (w 0x8b6002822c8beb 0x1b1a301c0050c05 0x1432e4609800a 0x5ae002816a8c17)) (q (w 0x1e9a30cc0051599 0x143d1461d800a 0x1916002885c8c6f 0x82324c0050e79) (w 0x143344021800a 0x186e002861a8c9b 0xc1a002c0051639 0x202a15dc2bb0c9e)))))))) (q (q (q (q (q (q (q (w 0xc8c007465385ea 0x103411884bc801f 0xb7e1bd82e505be 0x215c20984071429) (w 0x1cca206c2c50eb6 0x29ca25ec37d080e 0x154a32ac5891452 0x114232cc06d0a62)) (q (w 0x1b232dc0e7017e 0x1064034465d839a 0x247c21a46618812 0xa5414b807703aa) (w 0x13941a246698b32 0x98433446758662 0xafc1484669837a 0x9ce13989c68523))) (q (q (w 0x176c34dc76b0ab1 0x7643fc469d8882 0x1374171877509f6 0xa1c10c873a8d5b) (w 0x6ac01a803b0d22 0x1aee2c78a3d0476 0x158c086c3a10219 0x36c27484e7048e)) (q (w 0x10d432682dd00e6 0x97c1fb83ff013e 0x1f2c2de829d04ba 0x167c35d86bf0272) (w 0x172c10481bd0d5a 0x10742f046ad8e1a 0x13842fc46bd8b1a 0xa5c03b81c08bf3)))) (q (q (q (w 0x1c120e0c25b1482 0x11ba361c51b0a16 0x155a363c1550816 0x1941b646d786d6) (w 0xdac02746df805a 0x14c428485528de3 0xd841b5806d0e0a 0x1be61b283028a63)) (q (w 0xd1a37ec5e90ef1 0x174448f84e503aa 0x166414b829500ee 0x1c8c42585bd0662) (w 0x34443243478b32 0x93c30186f48e13 0x1c463bc86db0302 0x1b6c12785350ef1))) (q (q (w 0x36c47281fa8e2b 0x96c03982dd1486 0x249414b84350c8e 0x27c0bc89cb138e) (w 0x11e438a8139053a 0x10fa0fdc6f5098e 0x16cc32988190ec6 0x1eb412d86ac8e2b)) (q (w 0x1bd409c899d052e 0x137446085e08d5b 0xcc41a4825904b6 0x26742cf85bd0f5a) (w 0x1dd428a8925013e 0x7ec356843f0dea 0xf6c3bd85b30e2a 0x9841a3871083f7))))) (q (q (q (q (w 0x7ee1ed828f03f6 0x5260a4815d00d9 0x15121a3c1ff0aad 0x10741d9434980ea) (w 0x97e12f89748e3f 0x177a393c53700d9 0x2bc1d44733905a 0x1d0e03780a88e7b)) (q (w 0x1d2e27082111179 0x13a3aac4e11081 0x107401b847d0056 0x1064382402b86ca) (w 0x1dac29840378812 0x194c251843f0d3a 0x14c617185ab095a 0x16e10a829f00b5))) (q (q (w 0x148c1b5873f0a71 0x121403a83370ab2 0x1a7621f8652890b 0x12742a981ef10d9) (w 0xae1e2802a83df 0x126e24d83330aa1 0x1de20a9c15300d9 0x180c35f4759925a)) (q (w 0x8ec05f80e28eb7 0x4b40208a410e1a 0x7cc301829d0d7e 0x1d7610486f50ed6) (w 0x15fc2b68a850241 0x1d6c39d823b017e 0x964130877b0b1e 0x1d7452082950e1a)))) (q (q (q (w 0x84c101876b0dea 0x48626e81f30412 0x364297870b0ef5 0xd5419982ef0e0a) (w 0x11cc4a585530562 0x180c37a81fb0a2a 0x24fa0fdc74709ba 0x9840888add07ea)) (q (w 0xfd612d80208223 0x1dec35d870b8e1a 0x132c0fd86bf0222 0x1b6c09084dd0e8e) (w 0x5fc110870c83f7 0x10426e81a50d76 0x1aec386475b8d7e 0x1afc26e875b04b6))) (q (q (w 0x64405d88548d77 0x2a4c2ea81a90d22 0x8438641a98476 0x1aec3bd82610352) (w 0x48426e86bf0082 0x1dea0d4c1fb0db6 0x17e435686bb95ba 0x6a430186f50a2a)) (q (w 0x48636d812103f6 0x158c2cf824f0ef1 0x6a636d8623012e 0x1d64324847b03b1) (w 0x1dd40bd86f50b96 0x29843bd41fb8242 0x5e437a81a903f6 0x4843ba847902f6)))))) (q (q (q (q (q (w 0x6a626589828243 0x1dea0fdc76b0aad 0x14c62da85310e22 0x19a41488adf0de9) (w 0x5ac38685d10a4a 0x14c43bc859f04c2 0x15fc2c885928cd3 0x164635281950476)) (q (w 0x1e3438a86c31661 0x1a942c885770d7e 0x5ac38682f5051e 0x14c43bc86690ef6) (w 0x1bd436183488a63 0x164435f87150c06 0x14c435d83f50e1a 0x59c3d4843a8a63))) (q (q (w 0xa5414b809f039e 0x48429845918486 0x85c10c86668243 0x161c1d785c88a63) (w 0xcc50b897c8b27 0xcbc31b864c8cd3 0x16f425285c10b36 0x27ba252c0a112ae)) (q (w 0x14c43f246ad8142 0x2b54062806c8a63 0x77449940c58176 0x13841b283048d77) (w 0x7742758932860b 0x221c2578845022a 0x11e415b898d119e 0x248c3cc471185b2)))) (q (q (q (w 0x1d6620a86e68e2b 0x6a23adc2d91085 0x16ec3aec4e709ca 0x27fc3b5475f8b36) (w 0xafc0ca84d70ade 0x1d862088aca89af 0xd940a783d108cd 0x1da60bd87928ec7)) (q (w 0x1db628885190e02 0x1e4c3c3c4870fb9 0x20b42e4876102f6 0x1d8612787010eda) (w 0x1c043b085850ed1 0xb423b0c033049e 0xf2c3f5476986c2 0x10de19c84368edb))) (q (q (w 0xa9a133c2670041 0x3b23c5c3cb02b6 0x12723d0c041079e 0xfcc47e47a380ce) (w 0x80610081448f4f 0x68a3d7c4e50b75 0x81411e82e30326 0x1ef61e888f68f6b)) (q (w 0x40e1dd83af0205 0x1f1e03e836508cd 0xf5a3e6c45108dd 0x1f76237846b06ca) (w 0xbca3f0c17f0449 0x2c320fac1f703ea 0x17742f0828703e2 0x1b23f2c5650fc7))))) (q (q (q (q (w 0x6f4128436786ce 0x1ea40fa83c08fd7 0x220a0fac25f02ea 0xf0605183850302) (w 0xab212bc1bd04ad 0x18430b42ad86fe 0xc060208a030602 0x135c0c682d91161)) (q (w 0x1b21bfc5730476 0xba20a3c159028e 0x13023f8c32f0656 0x1c7a3fdc589059e) (w 0x1c7e1df837b0b1a 0x16ec27d82730701 0x16941308590900b 0x66c01d87ce9017))) (q (q (w 0x13d23e7c23b0342 0xff434844f58b42 0x167c34485bd0f86 0x1e2c35b853115d2) (w 0x66c15380330472 0x198c27a85750476 0xd401d874f0082 0x83a1fec219042e)) (q (w 0x83e2ba83fd033a 0x6840cd822701c5 0x83e11d820f0422 0xb6442985610751) (w 0x29c17e875107fb 0x16243fd86ec8a63 0x170c5588b088ac3 0x15942b98a130942)))) (q (q (q (w 0xec036873b0ae2 0xe240d585d50322 0x83c11d84dd0346 0x109a2d0c2a1054a) (w 0x8ec062809d01f2 0x198c5748666884f 0xe6421386ed8d12 0xec036873105a6)) (q (w 0x15241e981ab006a 0xa9427a85c30f16 0x201c40085a10636 0x8bc2b98565106e) (w 0x1526150820f0476 0x109c1a083190841 0xd0611d80c500da 0xb4c54083190375))) (q (q (w 0x31412a83410732 0xd437685f70476 0x13d406f80e306c6 0x201c400831b054a) (w 0x8bc2b98565106e 0xa8411d822b041e 0xf4c3c541bb8776 0xc6c15285490376)) (q (w 0x1684107823b0542 0x221c57487928377 0x1d4c28086ee8683 0x14c436e83410e9a) (w 0x23543768045008e 0x1b411c85f70a9e 0x5fc0c8818d0f16 0x2fc07081a10356))))))) (q (q (q (q (q (q (w 0x34c2d081bb0176 0xc6c15284f501be 0x1dcc107823b0542 0xf2a022c23b054a) (w 0x17dc3a840df95d2 0x17dc17e41bb81be 0x6ee14787150376 0x1eb41ee8641099d)) (q (w 0x251c2de83ab030e 0x5cc0da859f0e02 0x1d4c33382d902c6 0x37a152c1cd0f0a) (w 0x1fa206fc4f50476 0x5cc0da86ef0a02 0x6ec15280df0cc6 0x2ec05f806d01a6))) (q (q (w 0x1cec2b8822b014e 0xd401d89f90e9e 0x68c26281a10082 0x83c11d8a250546) (w 0x1dfa06fc21d09ea 0x6d437b850109ba 0xa9406f868902e6 0x2ec05f806d0376)) (q (w 0x1cec1158571014e 0xd401d89f90e9e 0x28940d084c50082 0x34c10e82a30346) (w 0x37e10784f50476 0x8ec0ab87b301cd 0x11406f8191028a 0x37e100819a808b)))) (q (q (q (w 0xa9c3a7822906c5 0x11411d82110f9e 0xf44075404581be 0x1aec4c440df8082) (w 0x28a40dc4157928e 0x1dac10489ff0aca 0x634481838903c2 0x2720b9c23b042e)) (q (w 0x6744ff81230ae6 0x2ec10c823b0ed6 0x6765a987468337 0x48c0d1819100d9) (w 0x66e01d823b0336 0x29dc2b880f90ca9 0x8ec3f6819b1146 0x67405d82190076))) (q (q (w 0x27e43a980450e3a 0xd40b986630432 0x1dac0d5419b8076 0x1fb40718119036b) (w 0x864262819b0476 0x132c263874d0176 0x1d4c40f81b48233 0x86405d8119033a)) (q (w 0x13140cd80450e3a 0x132c263874d0476 0x66e54286d48233 0x17543b58203017e) (w 0x5cc08c819d8cc6 0x131426584c70e9a 0x5cc0ce41198476 0x5ec377419d8476))))) (q (q (q (q (w 0xe2433141bb8412 0x1d3411d81bb0baa 0x30c0cd419d833a 0x8ec0cd41bb8476) (w 0x105c4a887508337 0x179c2f185971106 0x29c11488470852 0x6442c785cb0336)) (q (w 0x179c2d8816c8337 0xb1c3a841e18b1e 0x1761ed805d0b0e 0x16c4100c4170b25) (w 0xb1c005844d0ea2 0xe9c1bb805d06ea 0x72c0b881e10852 0x125c275817909f2))) (q (q (w 0x11c00e82b1059a 0x2fc113822900da 0x1bbc2c78479014e 0x1cca00ec7490a4a) (w 0xa5c3a882590066 0x38c1dd812d0ff2 0x66c3a3801d01d2 0x14942c785cb01a6)) (q (w 0x1d240bf84790962 0x6840c881190376 0xd40bd86ef0412 0x76022871d0476) (w 0x11e3a9817b14c1 0x6743f484dd003a 0x27e200ec0450e3a 0x85c02eca3d0426)))) (q (q (q (w 0x74331804702e3 0x11438e819d0fd2 0x11e10b89f8803b 0x1b520cdc1fd1355) (w 0x6043a9419d939a 0x11438e80d3033a 0x16941308244833b 0x3bc022871d0377)) (q (w 0x78610c80bb0fda 0xec0fec25910b5 0x1d4c2c789f9045e 0x86411d819d03c2) (w 0x74022871d0176 0x163c0fe822e803b 0x67605d82190476 0x11d407141e18076))) (q (q (w 0xec05d823b03c2 0x182c334879883c3 0x1e4c0ba81f50f76 0x7844fc809102f6) (w 0x12042fe41fd8432 0x312107c853110e 0x8ec51283830322 0x1c44311422f8432)) (q (w 0xa8e10781650bfa 0x7f4373822f0f0a 0x24410c81e113f2 0x78600e811901a6) (w 0x34c16c8ae70545 0x233c08a80b283fb 0x18043118627131a 0xb640fe8ae702ea)))))) (q (q (q (q (q (w 0x199a0fec0d3043a 0x30c2ca881113fa 0x8ec37381fd0f0a 0x8be0b28a4283fb) (w 0xa8e4a3898903ba 0xd401d80470d11 0x1e140698110808f 0x27c2152c0450e4a)) (q (w 0x6aa046c9eb011a 0xd411d821309ba 0x78c1138a84858f 0x15fc11d85d50032) (w 0x8ec3e040198ada 0x1b7426e801883c7 0x6616382a513f2 0x1c9400c81e10d11))) (q (q (w 0x18b415285cb008a 0x11c489401985c2 0x460088217031a 0xa942c7823b0032) (w 0x27dc031878e8033 0x8ec164876f13f2 0x218434442c7854a 0x27e42bf856d0432)) (q (w 0x2a4c03082c706d2 0x6402084df0c2e 0x1dfa00cc2a50476 0x1752163c01902f6) (w 0x8ec16386f70412 0xb3610c82170d12 0xec031823b0369 0x6d616682a513f2)))) (q (q (q (w 0x66c026803103c5 0x78402386890dba 0x172c02287250476 0x1bdc1528171054a) (w 0x6d417184e1058e 0x5b42a78a208063 0x78c542808f0452 0x6ac0cd858f0f2e)) (q (w 0x8240e5823b0342 0x125c29284f90dba 0x46423c817f0962 0x82401187730342) (w 0x643bf82a50476 0x11c018801b0562 0xc415486f7054a 0xcec02584208047))) (q (q (w 0x1fd416a40478632 0x81c023800705a6 0x8641a789f90076 0x163c11d86f70046) (w 0xb1c0188019054a 0xa942c7823b0022 0x48c1f780fa8023 0xe0c062809d1412)) (q (w 0x1b4200cc23b0186 0x11411d80c3150a 0x29dc0f281a08047 0x8c032806b0322) (w 0x8e061823b006a 0x6541e480250031 0x1f5c33d80830322 0x114011868b0432))))) (q (q (q (q (w 0x8ec2ca80c31022 0x5dc37240238022 0x1992018c6e111fe 0x28449881f51532) (w 0xc7c18a867711fe 0xc454282a90642 0x1a4454286da8063 0x19ec4088031008f)) (q (w 0xc6c2b6857f0b2a 0x1f0c11d822b0322 0x8c00880c30a76 0x19ec40880468063) (w 0x8ac3e181910b2a 0x4411d80c30a76 0xec4cd8458808f 0x112c3dd8a77073e))) (q (q (w 0x19ec0fe80a102f2 0x10a406981810b2a 0x11c15b84eb111e 0xb5c44683c9003a) (w 0x12c418d85810966 0x8ac0bf80230f86 0x14ec26384790476 0xc601880110186)) (q (w 0x39c221815914ed 0x160401883c7076e 0x1654061823b0636 0x8ec54440318022) (w 0x11e00883c70186 0x13601d815901d5 0x37c095802511f1 0x654026839b00da)))) (q (q (q (w 0x11c3ea8a250322 0x1654061823b078e 0x39a023c0310022 0x13600880c30476) (w 0x4b412c82970045 0x8a026c04d0062 0xd4018825910b6 0x20442bc87670047)) (q (w 0xe0c2ca823b0186 0x20e00885810ad6 0x44061823b0045 0x19e456a8286811f) (w 0x2044047831f089e 0xef409580470476 0x4406185950106 0x64400c40838062))) (q (q (w 0xc410c823b0fae 0xaaa00cc0110106 0x8ec40887d70046 0xf2400c8025032a) (w 0x440618595009a 0x660e782408023 0x8e02083d10df1 0xa8a018c3131351)) (q (w 0xa1c11580a715ce 0x4411d821d0ef6 0x8ac35587b2809b 0x8ec4fc82870afe) (w 0x65415f8011073a 0xe5c467804c8107 0x7405380e105b2 0x16043b7822b0232))))))))) (q (q (q (q (q (q (q (q (w 0x27e414380830ada 0x104008823b0b96 0x742026c03b006a 0x1024237408f85c2) (w 0x8243b940c3887e 0x8e2708022818b 0x9f43a782151175 0x55412a40df846e)) (q (w 0x1e2402140e1854e 0x57408d80070342 0x8dc11582a7019a 0x156c27884a6819b) (w 0xf2c26e836b0ab2 0x3ee27f864c81d7 0xefc3ef411b89f6 0xa9a0b8c0c702db))) (q (q (w 0x11aa0bbc3cb0292 0x6d60a783bb082a 0x1ac20e7c3bb0721 0x143450041d1808a) (w 0x8a620b86bc83fb 0xb7212ac4891025 0x16ac21a80330f36 0x249414b825904ba)) (q (w 0x2b7414e87010b1e 0x9f612986eb0272 0x164c2f0843f03f9 0x984380858f0bd2) (w 0x1c020fec0d104b2 0x7f437d893f149e 0x9f41d786eb0df6 0x181400c41fd84a6)))) (q (q (q (w 0xa5c14a813506be 0x249404f85910b52 0x178421f84b48033 0x163c2d585e90b26) (w 0x6412c82610e02 0x1bac13e81fd02f2 0x2adc4fc41fd84a6 0x53c2c0812501da)) (q (w 0x17a412888a5036a 0x40c1dd83af0476 0xa6c32d41038b0e 0xeec12881b5029e) (w 0xe7411d81030066 0x1b32081c6b10022 0x27dc01d80ed0f2e 0x1b32092c23b13f2))) (q (q (w 0x6d60928581114a 0x94657382d9097d 0xb9c17081b50c46 0x2b74380839d070a) (w 0x1ac4008810302f2 0x261433241b58dd6 0x6740928581042e 0x6d43778041079e)) (q (w 0x40c56e87010b0e 0x83a081c6eb0d62 0xb645738125962a 0xc0426b86ef036b) (w 0x40c008823b0df6 0x1a4a081c1fd0d62 0x84e26380830426 0x94e2cf88050c91))))) (q (q (q (q (w 0x1bbc17081b50c59 0x1bfc12986fb0602 0x1ac4008839d0206 0x284092410383fa) (w 0xe7437782e10c5a 0x40c37a80570022 0x2340f141b58df6 0x27340d386650322)) (q (w 0x185c54980610d9a 0x1bec0da804109be 0x1bac5a987010476 0x1bd402b8011073a) (w 0xae456941a78206 0x158c2d485a70622 0x1aa405084790f76 0xdc4020821302f2))) (q (q (w 0x1a620dac0570022 0x1bbc17084cd0e22 0x441ce81a7036a 0x1bd45a980570e02) (w 0x20e202bc6eb0206 0xcc2888a5f143a 0x27c11741038e02 0x12cc0ee8186834f)) (q (w 0x75414a41b5895e 0x17220f1c52b03be 0x161c25a8839083e 0x1bbc11b878883fb) (w 0x111c22486f70352 0x40c37d847903fa 0x12b440685250a5e 0x9fc2e585ab0bda)))) (q (q (q (w 0x1bfa081c0570be2 0xf620fec1030f72 0x265c3bb82f70472 0xfa41be859f0d9a) (w 0x1bfc22482150862 0x178421f84470206 0x15c13f85f10b66 0x1bba109c1fd0b1e)) (q (w 0x1bec23c81a90ffe 0x8540fe82130b12 0x112406485250dee 0x2064218880d088e) (w 0x163c13f85b30bc2 0x32637a80570be2 0x25c40a83df0c99 0x167c2dd84fb0ac6))) (q (q (w 0x206423c86ff03fb 0x14bc41c83250be2 0x159c2c4880d0df6 0x40c02b85f104fe) (w 0x1bfc19281fc8427 0x27620fec4790206 0x1a92117c5f10b62 0x15c0fe84d90aee)) (q (w 0x20541f984c083fb 0x1bec53385130473 0x84c08186ff03fa 0x40e02b822f1072) (w 0x17c423e814908dd 0x1bd4064810283fb 0x32442587008193 0xd142198a948207)))))) (q (q (q (q (q (w 0x84e16c875d0fe2 0x8be197832b05dd 0xf2c0aa84150f8d 0x4dc48f893684a7) (w 0x115c22d833107ee 0x1394293855506aa 0x16644af842d0a4a 0xf2c2fc413789f2)) (q (w 0xe440786fa84fb 0x19ec43f866513d6 0x9f409b86f70b2a 0x11435884f909c2) (w 0xa3c3fb82370d4e 0x158437d403980ae 0x4de40a880507e6 0x21fc09b83cb01c1))) (q (q (w 0x8dc2da85950cf6 0x5fc06640e180ae 0x84c57489050796 0x132c07086f705b2) (w 0x8dc35380390dde 0x40c27c80450fee 0x15c37a828f0b32 0x1b3201cc0c90e02)) (q (w 0x1bfc02b80cd849a 0x8c406f40398072 0x96449f40df832a 0xe606480390e02) (w 0x15c01c80a303a1 0x1ec439385528073 0x17c4369821110a2 0x166c2ce830680af)))) (q (q (q (w 0x158c273864c8193 0xfe4200859f0f5a 0x38625283870142 0x40e01c86430dd1) (w 0x5b209bc3870ac5 0x214c37b416d8b1a 0x68c242823e83a3 0x34c30787f705c6)) (q (w 0x594049881d0c46 0x16d4110822302fe 0x84e20b80390dd2 0x1d0402f807d0759) (w 0x96440c85e30aee 0x105c37a80750426 0x1bdc54886b080bf 0xe437483bf0776))) (q (q (w 0x1bdc548875a8427 0x1ba410987410d7a 0x1ac214dc6f50072 0x94c3b186eb0c1e) (w 0x105c20a85b50072 0x5a435e81d084a7 0x84c14d874102ca 0x2a4437b41d18dea)) (q (w 0x29c049816d0c46 0x964110822302ca 0x94c377802503a2 0x1bd420a841700be) (w 0x17e01c86e901c2 0x2b9c3118165041d 0xe43748a9105b2 0x28a453a85de82db))))) (q (q (q (q (w 0x162426e82590a4a 0x5a437d82210962 0xe4374817902ca 0x11fc27284b083a3) (w 0x70c06480050b76 0x89431187a901aa 0x2012109c4cb1492 0x27c2fe829b8b3e)) (q (w 0xc441f584588547 0x167424b84ff0b6e 0x20c437584790ac6 0x30421482590ed6) (w 0x88c37d8b330562 0x16241c987df035a 0x120c1e18093012e 0x61415186b10c46))) (q (q (w 0x1bdc2c681d10426 0x1bd401284cb02da 0xe4374805f01c2 0xeb4329416d8dde) (w 0x1a8c2cb81610e72 0x207437d880505c6 0x201437d418580ea 0x159c2bc85970e6a)) (q (w 0x96440c85770af6 0xbd40c2817f0442 0x17c07086f502da 0xb8202fc0390dd2) (w 0xb8c2f184c3083a 0x1c220b6c41700ea 0x10a41a941858066 0x17e02f86cc83a3)))) (q (q (q (w 0x84e2ef812b0899 0x8e2151c56d12fd 0xa962cf85890f7e 0x1b341fa824d0dd5) (w 0x16f215cc0390dd2 0x38a163c56307be 0xc9c2f342cd9642 0x38607086f485ab)) (q (w 0x13a07ec00701f9 0x70437442d786ca 0xe615c86ff0072 0x184a17bc07d0979) (w 0xefc1ca42fd882e 0x28d4183431586f6 0x13fc4638273092a 0xc6e2cc884b09f6))) (q (q (w 0xfcc15c88150dfd 0xe437585f100be 0xae437f81030e02 0x94c2cf838080bf) (w 0x1ac404f86cd138e 0x2ccc3fb84e10cae 0x1c0401c86eb0df6 0x127a081c05f0206)) (q (w 0xb1426d838b0c42 0x1bfa02fc05f0206 0xe4375805f019a 0x119c22083668073) (w 0x38202fc14908d6 0xe615c86ff0072 0xe2066c37b07b1 0x16940df40e182f6))))))) (q (q (q (q (q (q (w 0xe6406683928207 0x5ec0c28728819b 0x18120dfc24d0846 0x169c1238243021e) (w 0xe2087c30f0362 0xf8c30241bf837e 0x6bc2e989170132 0x2662d2883f048a)) (q (w 0x6be0df824d0e45 0x65c15f83fb011d 0x1e1c46c408f85f2 0x65e06885870b92) (w 0x65a0dfca9b06d9 0x17220cbc5110b8a 0x3442c481970066 0xd943b441978a22))) (q (q (w 0x54e0a18152848b 0x168a129c9ef0be9 0x8542a942b9877e 0xbd403a82e30f1a) (w 0x8543ec42bf8946 0x128c17a80750aa6 0x14bc10989448643 0x76e0ed81868427)) (q (w 0xc2a0efc1df1221 0x116a193c1330276 0x6b2195c45d07ba 0x2d4c38841ad877e) (w 0x1a4416432f870a 0xcee2c985ad0b5e 0x38215cc37b0571 0x92c01c43418496)))) (q (q (q (w 0x7960f285de86c7 0xe21b3c2870bc1 0x25844c6420b8416 0x65426a437585b2) (w 0xe1e47680388707 0xd641c8c3ff15a1 0xe7e4d2839b8c1a 0x11a21e4c147009d)) (q (w 0x214a1efc365082e 0xb642ae855f11ce 0xfa6217895a87c7 0xfee0ad8357054d) (w 0xfea210c56f0c69 0xf5436c43fb847a 0x106457b44279262 0xb643924427884e))) (q (q (w 0xdb404381aa8863 0x112e2ac83370893 0x113636080a30ee1 0xaaa22bc0a30d89) (w 0x116600a800b0026 0x1892127c24f0071 0x102c21344758b0a 0x128e26e8a12890b)) (q (w 0x107e2c3841f16b5 0x9021e4c3650791 0x9b6136822103ae 0xb82253c5150071) (w 0x9561bd82ad04aa 0x164c070c51901c1 0x1b1225ac18106b6 0x6041d784b510ee))))) (q (q (q (q (w 0x11bc0f98298896b 0xebc1ad83610aae 0x14942e98429105e 0x60413085970ba2) (w 0x12d44178517096a 0x27b413489488303 0x42c2e942698b32 0x1b242cc826904c2)) (q (w 0xfac14e410b8302 0x9a42cc861b0c32 0x142428b80688303 0x105c20e86528533) (w 0x12f620c8816896b 0x7c24dc5130935 0x130616c80b4897f 0x1aba261c6490d91))) (q (q (w 0x102425e44d582a6 0x144407086c4897b 0x13661ea86ae89af 0x1ae2273c36103f5) (w 0x1d42a185f906a6 0x107c35f837109ce 0x110436088170a2e 0xd6c214841d087e)) (q (w 0x150426a846e89d7 0x136427585dd0a6e 0x2d6a26ac35b0b56 0x136426a856509ae) (w 0x1b43b586d689ab 0x177c0f4844109af 0x15a42b284f7128a 0x1354284852f1036)))) (q (q (q (w 0x13562d5835b09b2 0xd6c2d5886511ad 0x132c38886c489d7 0x25142b88565093a) (w 0x1b041b284450d72 0x142417e88630642 0x13ac1d784bd0d7e 0xd6c2e585ab09aa)) (q (w 0xe438485e485fb 0x42c35a84d90496 0x42e1ad82fd0d96 0x93a06fc0df0841) (w 0x44435a424b83ea 0xc86464845a8223 0x1dfc3c88aad0dc1 0x1d8c38e44218eea))) (q (q (w 0x1b7222dc8d10da2 0xeda25ec6af015a 0xdec1df858d083a 0x16ac497859289ab) (w 0x92401c44d98e5a 0x13ae2f580388493 0x9c404c44f58c6e 0x182c0ba86f28133)) (q (w 0x1bcc26782528a03 0x133e4d28175013e 0x140c0e283e10685 0x167c3d685bd09fa) (w 0x14361e3846a89fb 0x145628189ef0191 0xe2293c58d0be5 0x81c01c42098412)))))) (q (q (q (q (q (w 0x147e28f8038840f 0xe228cc5190071 0x142c01c451b8a36 0x12e02580388a17) (w 0x6e20e5c1cb0071 0x6f402941b9837a 0x148e0de852280a7 0xe20dbc1b70071)) (q (w 0x12401c41c98392 0x14c641080388093 0xe229dc8250071 0x13bc01c41ff83fe) (w 0x1506483803889df 0xe22a1ca1f0071 0x83401c453d8a7a 0x14862908038841b))) (q (q (w 0xe2269c4d30071 0x11cc01c4549964a 0x143e287803888e7 0xe22a7c94b0071) (w 0x151401c456f94fe 0x20604080388a8b 0xe22c0c1bd1661 0x1b0c01c43498692)) (q (w 0xd1e1a380388b23 0xe2062c0c50071 0x6f40d740398336 0x5e00b86a08337) (w 0x72a0d7c0130016 0x115c3ba405180a2 0x1c3405186b2837b 0x147420c881a88af)))) (q (q (q (w 0x1374514451d8b0a 0x123c0db84f68b2b 0x131c1f18490836f 0x1b5436e86cf08f2) (w 0x6be00a81ae87c7 0x76e41981db0961 0xa5c4e580771389 0x1de2638479052a)) (q (w 0x91a04bc0970c3d 0x2b4112448f89d2 0x1ae405187468923 0x16ac28c859289d3) (w 0x11043f1804e8b43 0x28c3bc45a380da 0x6ba2e1c6c90b5b 0x107e2e58a1d083e))) (q (q (w 0xdb203cc39100f1 0x1484253854f0102 0x4438740818412 0x174e07b81008b8b) (w 0xed61da8a270191 0x10322f2c09f138e 0x144c245440d8b12 0x103442b8a1500c2)) (q (w 0x136c162889305ee 0x103603e83650b12 0x1f4245c7590725 0x1a543ac83948bd7) (w 0x1cba2f5c07d0bd6 0x18ec13e81db00ee 0x82405686870c8e 0x1bcc3d486010a16))))) (q (q (q (q (w 0x5e40bd809f01b6 0xbec013879f09c6 0x18426384790606 0x10343c9807d06ca) (w 0x65438c43038f0a 0x12ee25d817f0922 0x159425d879f0915 0x1e1403e83030bd6)) (q (w 0x103429a87928607 0xcc0708a1c8917 0x1e4c181848b0f32 0xf2c11f4303881a) (w 0x5fc10e85590346 0x12bc25981b50a4a 0x824328863b05b6 0x27c0bc817b0c02))) (q (q (w 0xe7416f84c708f2 0x10343c984e10606 0xb6e06982e706ca 0x1e6216fc2490dcd) (w 0xc0e37387610a6a 0x240425c81a7041d 0xa5c0e9809f094e 0x1b9c20a83150f0a)) (q (w 0x1d4c16f872f053a 0xc0c3c9858905b6 0x5da245c60305bf 0x84426e8237141a) (w 0xdac3f9876c895f 0x1144533846f0a0e 0x62a259c4dd0796 0x199c1b5806d0086)))) (q (q (q (w 0x12cc1f780f70d8e 0x8441e58a2b0732 0xc5426e888502aa 0x195225dc589082a) (w 0x3d407986670912 0x3d626e88850976 0x124225dc3611659 0x14b40d2871902fe)) (q (w 0x2c4c1f68507005a 0x1fc237855b0ab2 0x14c032806306d6 0xc543c280f50202) (w 0x1b9c20a8155110a 0x137425d858901a6 0x122c39783cb0422 0xb6c181879305be))) (q (q (w 0xd340c9858a80ff 0x1fc051877a81eb 0x27bc28a838080ff 0x1b9a129c253135e) (w 0x27bc0fc42db8ec2 0x1edc1b641f9935e 0x153c25382cb03de 0x13740fc854908e6)) (q (w 0x114c0f987930b12 0xa3c14e87cb0bca 0x1e6404f80a30ef6 0x1216fc07f05b6) (w 0x70c12489af13de 0x13ec3c985490ea6 0x1eb440a83ff0c9a 0xb7c39789a504a6)))))))) (q (q (q (q (q (q (w 0x28c373877b013e 0x1fe03f82db0f32 0x70e16d88d10f31 0x12ca16fc18f0349) (w 0xefc1cc810101e6 0x199c15683950ba6 0x1624021805305be 0xf2c10884bb081a)) (q (w 0x1342079c4dd110a 0xb7e3f685750fc2 0x63c481857509a1 0x2b40dc82df0cce) (w 0x11443c280cf07de 0x11bc00783bf075a 0x194031836b08ce 0x1fc09680d301e6))) (q (q (w 0x22141e5821d0386 0x1034373824909ba 0xeaa007c0a30ef6 0x1e1408482d90872) (w 0x19cc18a822307b6 0x27bc06c80d5142a 0x924007809f0b2a 0x84426e84bb0dce)) (q (w 0x1d4c2c481c300fe 0xf2c051877b081a 0x3543f08808801f 0x1b9c26e8885047e) (w 0x103403f821d001e 0x3e06980a30ef6 0x1d7c17580d702ad 0xb8431684cb05b2)))) (q (q (q (w 0x4bc09a87530f0a 0x33e2c482b1062a 0x1e6406789f30941 0x10342c481c305b6) (w 0x137403f80a30ef6 0xe0a067c00f0e32 0x8dc257874f01d6 0x1c64067872f0422)) (q (w 0x1dec2c4840d001e 0x1e4a007c0d30146 0x922007c00f0606 0x1cbc16d87990a02) (w 0x1fc00786e70272 0x5a411985fc801f 0x33e1a086e080ff 0x84402b81ef0345))) (q (q (w 0x8d411e892b09ba 0x33c2c28493070a 0x18dc37240578066 0x8d44a8815b09d6) (w 0x15c37283850b3e 0x2840558136819f 0x16dc06bc3f90802 0xc608a803081d7)) (q (w 0x3ae3d680eb0949 0x454079c4810bfd 0x4641a98375119e 0x163c1e086d51592) (w 0x3ac37286e70bd2 0x1abc367801106e2 0x8c06786d10146 0x1abc008839d00c2))))) (q (q (q (q (w 0xe145a986cf0146 0x3ca084c0cf0da2 0xd4c1ba88cf085e 0xf0405183711592) (w 0x1b3c2c780eb0dca 0x1b441c28b530dce 0x1b542658109019e 0x1b3c05186af0022)) (q (w 0x3ce07586e50066 0xa5c0e983e90615 0xda40364115853a 0x224415880e3017e) (w 0x2cc0e6884708aa 0x4540968133064e 0xdc4020823b0c4e 0x3cc008839d00c2))) (q (q (w 0x1abc36780a10212 0x2fe06786d10146 0x1b8433c851f09d9 0x58c0ba8179033a) (w 0x17a43cd41098082 0x1bc0598287108e 0x180431580bf00aa 0x3cc00881090c0e)) (q (w 0xf0405186af0142 0x1b3c2c780eb0dca 0x1b441c28b530dce 0x33c36883f5019e) (w 0x2ce10485f880ab 0x68205fc5a70e35 0x90a026c04d040e 0x9b40eb80f10b52)))) (q (q (q (w 0x96c110818900b2 0x8ec026808280b3 0x18fc02c86cf032a 0x5e44e380030c5e) (w 0x2d4c35786e70142 0xe1436887eb0146 0x134a026c34100aa 0x13437080570fd6)) (q (w 0x146415f404d80aa 0xd841a340578066 0x1b64220851b01d7 0x206429c85e30b66) (w 0x154a079c41700ea 0x5da084c3cb148a 0x14941a685d104b2 0x42617181090b32))) (q (q (w 0xb8c0ca87d10105 0x105c3dc8348822b 0x2d4c47f86370dce 0x1541c280cf0da2) (w 0x1aba026c04d0dca 0x1eb437240558272 0x1b6c1d284d309f2 0x62452440cf809a)) (q (w 0x14d208cc63d138e 0x15c37281378bca 0x202c37386a50aee 0x68c370823b0d5e) (w 0x65417182090a7a 0x4641da41578da2 0x964131817901e6 0x33c01086e70dc2)))))) (q (q (q (q (q (w 0x1b42067c6d110ce 0x55c36780f387ea 0x1a9459e86e68233 0x161c37280cf0d9e) (w 0x13436d81190ad2 0x16ac02b40cf8da2 0x16240bd86e080af 0x95a08cc04d0db6)) (q (w 0x1b8408c84b91256 0x612067c0cf02f6 0x2c5c179411988e2 0x13408c825682af) (w 0x1b9453c81848233 0x4e414b829d03f2 0x1f6c42b86af013e 0x131426586d5058a))) (q (q (w 0x13436d8589019e 0x95a0c4c1190da2 0x16242ca419d830a 0xc9a0dcc04d0db6) (w 0xc4c14a829d03be 0x17042ae8503038e 0x33c4d789a50b7a 0x6e453c41c38da2)) (q (w 0x6240ce83f30386 0x46602686db0232 0x2a7c1a1832914f9 0xc601883a88313) (w 0x5944298a710db9 0x2440d986e70bfa 0xb3c23b8489055e 0x1b54012849d14ce)))) (q (q (q (w 0x129c26e859508e6 0x162424980cf0a92 0x464368804d0db6 0xea208cc0f30d9e) (w 0xf7433a419d9592 0x212c2cc85d11172 0x1f0c02a82968387 0x29e447a821304b2)) (q (w 0x20b45ad82010b1e 0xcc0d986e7143a 0x161c36880cf0a32 0x1b3c02686db0dca) (w 0x1674163405581e6 0x1b84067847901e7 0x8741f141c78232 0x9640ed86bd0166))) (q (q (w 0x165c03b841702f2 0x1904325867f0dce 0xc4418988c70b7a 0x13427c84ff0686) (w 0x11ec0678479098e 0x71c08c86e10da2 0xcb41a140b380aa 0x71c05984970b82)) (q (w 0x33c23c84c7009a 0x464370805508f6 0xf0c0ce86dc8167 0x157c049839305ce) (w 0x16ec4e382b10576 0x131c02686db092e 0x1b8423d80cf08f2 0x16dc139419d8232))))) (q (q (q (q (w 0x26941da83f3033a 0x1b842f286af144e 0x1ec1a5419d8232 0x76c1f5835d08ba) (w 0x231c0bc807703be 0xc4c325867f033a 0x2694513863d0622 0x15423d80b3076a)) (q (w 0x33c23c84c70da2 0x1563f581190dc2 0x71428081751549 0x1b6c2a480b3809a) (w 0x18e41c040cf809a 0x404a817d091e 0xce2000c7ad0b3e 0x83c258809709ca))) (q (q (w 0x2ac2fe856302ca 0x20544d283310002 0x132c2cf804d0f5a 0x124c02686db074a) (w 0x129c06786d50166 0x13e425c40018166 0x1b6c2c480978f5a 0x2b240c440ab809a)) (q (w 0x132c18a86dd0eba 0x1b6c2c482c50daa 0x212c0558001009a 0x13e411c88c707e6) (w 0x13436d85891096 0x13415286da8167 0x1d7c0c48814819f 0x132c38f86dd1592)))) (q (q (q (w 0x33c16286d5004a 0x13436d80b30dce 0x612000c0ab0002 0x437281b90e42) (w 0x92000c04d0db6 0x152015c71f0056 0x28c44fb40ab8422 0x163c13f823702ee)) (q (w 0xb5a055c0550156 0xac36e8ac900fa 0x5242928075016a 0x13436d847d0bc6) (w 0x1542f880010dc2 0x1d543a5805e8057 0x17e2f8807d06ca 0xeac02f8ac902d9))) (q (q (w 0x10fc20e86dd097a 0x1b6c1fd802b0852 0x84405586cf009a 0x8f43f7402b80aa) (w 0x135425e405f8776 0x52411180a700be 0xac12c82810e7e 0x13436d80ab0d9e)) (q (w 0xd04372402b80aa 0x43708055009b 0x4370802b0536 0xac18d86e68057) (w 0x15402680010dc2 0xc0010dc2 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,156),(1,27179368466),(2,1783494179029786700),(4,128654538793093),(5,128657491853445),(6,1153051262348558529),(7,17046683673),(8,12282175574),(9,128657491853459),(10,128657491853475),(11,729666712316706881),(12,35738288930841),(14,900820541056540744),(15,15638241382),(16,4362584119),(17,110514207400032),(18,13423403111),(22,1144045712696524903),(23,7969822190145161535621),(24,2555846082366163931532538006831174),(25,2105597),(27,9335106465120100548692),(28,828762948495278124),(30,534852968530387177594783252633),(31,118760746303633),(33,900803498022609028),(34,12953510041),(35,100615582384214),(36,86321394720812),(37,112709673787436),(39,9445732883617782431840),(40,584369360253519447494283526188),(41,918813498284212269),(43,140204711919660),(44,88866452164735716338974738),(45,9445881514499107070048),(46,1148518522240131225),(48,14362927207),(51,15369789542),(52,9335106463470297022591),(54,11678236816),(56,631424986016823653483358371992),(58,17114718310),(59,1369150918347989054),(60,37782843009599434375225389),(62,119311307448416),(63,445905846233563154),(64,633896030834882848182382633004),(65,1148518520562253926),(68,12819243169),(69,9445732885817342435424),(70,8449514118148076478597),(71,1071974371340607590),(75,134155787542630),(76,69825498374189),(77,117659959255191),(82,454914145738465353),(84,463904850170814480),(88,77380661420835825108852808),(90,60480052568134),(94,9076770979995400216723),(95,7181475922),(97,77380661434344975260450912),(98,110513267875884),(100,217711691915340),(101,819742003801809042),(102,73752592523261496807063649),(104,16980599013),(107,563017030543581269),(111,8449514115399297720422),(112,16980484197),(117,77380034168477575533035564),(121,8389410907),(122,135255299580006),(125,37782953730602322270453778),(126,119857371897989),(129,9076843043631986950199),(130,8187813919),(131,9076870068534930620518),(132,58337459990928344589582432),(133,139098422247448),(134,3505286743604634804247),(135,58826892263442),(136,105563317854232),(138,1148519072331407462),(141,4612176966318148648978),(144,140751716122689),(146,3800479686980559798290),(152,9076870068534930358374),(155,8389435417),(158,55314001523069623699431497),(161,88521357631584),(162,106114550341785),(163,95668317397088),(164,106114550341728),(167,88521223381088),(169,95668317429856),(170,106113677893728),(171,207190323884138512),(172,88520954880096),(173,106113677860960),(174,106113677795424),(176,1071984267951915110),(181,68726322372663),(182,1148527868893773920),(183,75566940623001156505100451),(184,74356870965626973914816608),(185,1044961019913592985),(192,572025878662881325),(194,16980418780),(196,262474723942004343389129613382),(197,1044931882318585992),(199,11208515686),(201,11745419366),(202,12282290278),(203,1139536614101876800),(204,8781713156152967176329),(205,1139497023025184813),(207,972869339471618103),(211,29689901277209),(212,495452590436966473),(214,9076798001594171441248),(215,1053962173263577153),(217,1040449),(218,88859885128367218314625058),(219,9224444023324233981996),(221,8523358234),(222,125358553890916),(223,633897239908289924001361887329),(224,8389140535),(225,4686035999657470443564),(226,8388976666),(228,11879669804),(229,1062946280492335148),(231,7859182271293690134624),(232,1004359347591594057),(236,38085775481317438251343897),(240,60453043178194001980088385),(241,1648386740300103745),(242,77380661420849021798719663),(243,100067035111527),(250,53330676391954),(253,1153052362329948318),(254,9408839397669386854496),(255,11879563308),(256,9408979025752388968544),(260,1450028),(261,12953460780),(262,905309847033094188),(263,3800421132486876381202),(266,12953460894),(276,1148555358362910816),(277,855785096552431766),(278,4612163453318565715984),(279,490949539156008968),(280,15638012006),(290,954878033189175392),(292,12953296940),(293,1139497023897608210),(295,16979828780),(296,65591531448989671997644819),(297,563003285775425554),(298,1031441426817802372),(303,6510092319),(307,8523358263),(308,69827377504303),(311,217707530608656),(313,218261246287973),(314,309521885896230007989437251628),(315,9298023774103567769664),(316,53330676416537),(318,1062960025931481184),(323,140200551833744),(325,1044961021927170201),(328,130857253134438),(332,1139541012483932287),(333,8389435489),(337,120960776315059),(338,125908377174141),(340,108312768168068),(341,109412279795844),(342,117112149655684),(348,7933059328375423500343),(352,127558718431433),(353,9445723876418326364256),(358,6789122479187261112375),(360,954875284611965060),(361,1026932878649892996),(362,77078245480484180512456806),(365,17047724158),(366,53332622581777),(368,14362935495),(369,1908838),(370,16577650790),(374,1148532816898154592),(376,1148557008570073190),(378,17114783846),(379,1031444725486919776),(380,15235047526),(382,1148557003401723928),(384,1031441426146582681),(386,972888033585070176),(387,217710416576588),(390,220455168622608),(394,1098999269787607136),(397,8523849829),(398,11879309377),(399,120407396073604),(400,105785658232683075817701406),(401,16040943718),(405,53332421509152),(407,31435871794170939535073345),(410,140203772993638),(411,1153052362061488304),(413,77380587570804187953889376),(414,116561655931021),(417,3911142140323983687756),(418,4021867644610805334060),(419,9445804952206936621100),(421,37782510824076075449327632),(422,16040452198),(423,9076626847212990832787),(424,3578961109567219679250),(425,463922444504809545),(427,141304358510688),(428,309514329593226966059486396461),(429,17249050720),(431,207184276570185744),(432,14027432032),(433,16980123692),(434,14027399264),(435,77380661420849020725026960),(437,14026940512),(438,941364485729419361),(441,68725584339012),(444,119990389043708177997791250),(447,69218788523184977957544009),(448,1783494180103602273),(449,73752924506099231457738854),(451,127558718357548),(452,1044936280902074531),(453,125908847075529),(455,125908377215078),(456,68725986926637),(457,120960776315076),(461,4612122917073628618797),(463,563003284097785901),(471,139103053717600),(477,119311307055200),(482,119311441666144),(483,119311441272928),(484,77379443782593026330927200),(485,17248559200),(486,122610379333728),(488,119310501748832),(489,977398781112287329),(490,139103053258848),(492,977398780306587745),(495,9408839397669923790944),(499,9076793500193768792262),(506,532535),(510,463918595274227734),(515,121510733455456),(516,139103053766752),(517,121510732996704),(521,121510330736736),(522,121510330343520),(523,17249067104),(524,139103053652064),(525,121509793472608),(526,140202699579488),(527,633902378470230612824487559233),(528,8412404416530975735892),(531,1053963823470313568),(533,125357748953229),(536,7896071211305891586112),(538,220701673461628944),(539,32040076422541273759055902),(540,12913288357932669026334),(541,1783461189653897241),(542,122610245099616),(543,140202699612256),(544,140202699120736),(545,122609976205408),(546,122610379268192),(548,70125409195515590221365345),(549,77380034150460429989970017),(550,117661972496470),(551,1144036915529629793),(552,1144036915530088606),(553,1157564759123951713),(555,116560447602742),(556,128657491853511),(557,77378336694180040556478528),(559,119311038685280),(560,121510599204960),(561,122610110832736),(562,122610110439520),(563,9445723876418527690848),(564,9445732885817342951520),(565,9445732885817342558304),(566,8191345279406278180960),(567,9445732885816805687392),(569,15369535532),(570,16980418662),(573,8389484645),(577,1098999269787607193),(578,1053963819376672864),(582,140203102093414),(589,77380255538428507475165389),(591,129757943210180),(593,16577822949),(594,8389361749),(595,15906676780),(596,1044935729132666982),(597,1765446791144415257),(598,140204712640614),(599,1031430430292107360),(602,1148555358362189920),(603,477431043625074706),(604,134156258156646),(605,9445777926760680521824),(607,77380255538426858006224998),(608,495452590638293065),(609,1134990675759857688),(612,486445391383535689),(615,68725986664473),(616,1108011415703437414),(619,9445804952204654919776),(620,633902377178854921777672093760),(627,9445804952206735294560),(628,116561655562312),(629,869282697402032172),(631,6493974558611322961964),(634,106113610522709),(638,68725919875117),(640,8388976665),(645,15906725932),(646,77379443800615120482279520),(647,1099007517265797164),(652,16980484140),(654,9445881522747860426848),(656,1044961021927202860),(657,9298226494919463764013),(659,9445881521099197046880),(660,125357748199527),(661,1648386740300103726),(662,9224403478281526370406),(664,1153060608398721068),(665,73753109117679898526916813),(669,125906430525484),(670,134155787354156),(672,828753600633151532),(673,130306758639660),(674,1153052362329079852),(675,8191327264457341788313),(676,125908377215020),(679,1153047412648312876),(688,8707894648066150776978),(695,6789226067477725773868),(704,1135023658692354073),(709,1108016365586137190),(712,1067472972682002476),(713,9445872513899808071776),(714,16376488165),(720,9445881522746785792044),(721,42540468498610615659406663751669252192),(726,138552693194777),(737,138552693424252),(738,117658012532790),(745,8117553768722064367756),(746,1044936280432124037),(753,1153061708313116862),(758,1148557008100139191),(759,633895425929192633554361434208),(764,1153051260469248096),(765,5192928284428645702608016933298272),(766,54978534457362),(767,3136189705604212916247),(768,26374062098),(769,4362444825),(772,572025878662717465),(774,35737819275309),(778,3252489),(782,454917994230489164),(784,15906611325),(785,46181770264594),(786,139104597352550),(788,1062975420436652134),(790,125907370434662),(792,3350811),(793,1053962173263970376),(795,8389304365),(798,3252519),(802,572025877857493037),(804,8389435488),(806,4021867639112307408914),(807,3252549),(809,1153061709118423142),(810,1044961022799724757),(812,77379960377012525682901136),(814,10604380207),(815,1130534360635875430),(816,9335106465118758625376),(819,1144003375592931454),(826,4095668131704727093292),(827,1026909785281298532),(833,1108016365787439206),(836,963859390498111574),(838,1053962173263822902),(839,1108014716520284262),(840,954852191243370580),(843,1071982619825324134),(845,1153052362061512862),(846,9445881521097921052768),(847,1139532766214004890),(848,729666712316706840),(850,140202900643942),(851,101167352119398),(852,110513200767078),(854,26642915373),(859,1134996176338190460),(879,628945781908712744723743039585),(881,1071984267951890534),(888,9445732883614561083488),(894,1157565306194853972),(898,1053962173800874068),(900,140754468774108),(901,116560447045697),(904,38085000704554443385512009),(917,122607426191521),(923,127555160301577),(925,9076653868811560362128),(926,391858252256043027),(927,140200686117008),(928,138003475005653),(929,653078574978752537),(930,1135035763789889620),(935,106115691372688),(938,1153061706299678895),(939,130307496837164),(942,490951190168395849),(946,70125667436400930001584260),(949,1450142),(950,1071986469257093216),(951,108314177724548),(958,105563317510208),(960,7969961814929158963353),(965,7121298997547969486944),(970,70126147132839679772483746),(971,95668317429913),(974,47833118335007),(976,959377233897848985),(977,1099008067021611110),(978,75566866754954021261688934),(979,130306959990909),(980,26642497554),(981,69824827285529),(982,1024108),(983,68727664926827),(985,824254399589310608),(986,106114617385062),(990,905324690909896800),(994,130855172620390),(995,9445723874768790487136),(996,139101643513928),(997,53330676531225),(998,5192925798573748424815567262957664),(1001,1148557009039655014),(1005,125908377215129),(1006,633892403614634591978979000416),(1009,633902378359595177780024975504),(1010,633902378359590674180397605008),(1011,1153052362061512897),(1013,12886179885),(1020,68726255525912),(1022,1098999270056067285),(1025,1139540463868788838),(1029,8523358233),(1033,125909249728713),(1034,1024092),(1035,1053962173263577112),(1037,9445881522748867313884),(1038,140203101831270),(1043,9408965512751597469840),(1044,125909316288644),(1045,110513268064392),(1046,16980598910),(1049,1648386740300103743),(1050,116561118691392),(1060,12953509990),(1061,8523849836),(1062,10134478903),(1063,7933059319583089098905),(1064,1153027620230865041),(1065,463924643527991334),(1067,1099007517265797316),(1072,1099004218328031365),(1074,1153060609606852828),(1076,1044961022799683717),(1079,73752924596188818204934349),(1085,8043753281628209881224),(1090,1044961021926809733),(1091,463926292795432998),(1096,50583374045252),(1097,8449581680390435315910),(1099,11207688247),(1100,4362526758),(1101,1062977069368344687),(1102,47832917008409),(1103,9261121310098747441318),(1109,4612172464368527310916),(1110,1153060609405452493),(1115,26105626642),(1119,46182508462098),(1121,1153027620231119008),(1123,8523849820),(1126,1053962173263904832),(1127,47834460635158),(1128,1810557),(1129,139104127500388),(1130,7674638256168789745804),(1134,12819161143),(1135,9076798002144061104275),(1136,563009333223923780),(1140,138551418126380),(1149,9445881513400602067119),(1151,8389402709),(1159,14610258206123582955552),(1164,8523595841),(1169,141304223744064),(1170,4362330137),(1176,1135035763589218428),(1182,1157550457016320096),(1183,8523333676),(1191,131400163344478),(1194,69825498636343),(1195,8389353557),(1198,3984965149814021595204),(1199,572024230268117079),(1202,124809067012292),(1211,53330676473887),(1212,138550679920694),(1219,38387232159450402956763158),(1220,4058752127208035762198),(1221,617050328923709510),(1222,463922444504834121),(1223,51682885673030),(1234,8389402715),(1235,972878685320454289),(1239,8389484589),(1241,1153052360450842800),(1242,77078245363381793302241437),(1251,26643046418),(1254,1148518520830763155),(1255,69827377766485),(1257,972878685253345416),(1259,110512730865703),(1271,26642587666),(1275,1148519072331612335),(1276,1148518522240049296),(1279,9076626847213796245663),(1282,3837359656632179630088),(1286,127556302332079),(1287,71637267491291341035053129),(1289,135805525623013),(1293,1112518866104737967),(1297,130307497607292),(1300,134156191072485),(1306,67076786724955),(1308,1139541013557887021),(1310,1148518522105913497),(1312,4362526768),(1316,3691298835),(1318,9408839397670125191322),(1320,563005484933226569),(1323,77077470564091997629104212),(1331,1053968221517553861),(1334,1053962173935091798),(1339,7010591510956984156304),(1340,128657693253756),(1350,9740349285416762376216),(1352,77380660758732454326886425),(1361,1053967671761666148),(1368,63475874371180876157657220),(1372,1031443076219551877),(1386,828748653367836817),(1387,3837386685926861209608),(1392,125358553333805),(1394,8634058127776761315525),(1395,5839044627),(1396,55617339782617703767531593),(1397,1026890540740517953),(1404,9298059801251721961543),(1407,1135007169977524287),(1410,12913288357932669026327),(1411,14757962765303624187934),(1414,864796144030826657),(1415,1148557008972677321),(1424,10133946423),(1425,122605680648262),(1427,418853459056615442),(1439,9445804950007443751057),(1440,5192928283521803768455752859795631),(1447,130307497607301),(1449,116556756066369),(1453,1148557009576886492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475663 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e0a015c15d0de1 0x2026c6c9113a 0xb640c4405582aa 0x2ae00786ca80bf) (w 0x1eca059c719008a 0x51c07680e70076 0x7841bf8560819f 0x13e41dd8589072a)) (q (w 0xfcc06b85bb0ef6 0x1d4c170862d0b7a 0x1e4c2cf8047073a 0x1c64022872f0c92) (w 0x53c00040478f32 0x8ec02387bd01af 0x105400040478e32 0xb6c02380aa81db))) (q (q (w 0x14b44348254808f 0x466316801f00ce 0x1e4a0a7c24d0001 0x1e6402383010ff2) (w 0x1c6400786cb05b6 0xb6c14d879882ab 0x2214333415d808e 0x78438c84dd02e6)) (q (w 0xb840ae87930c5a 0x1b2c0088155073a 0x2cc3978719001e 0x23fc3bd400f8002) (w 0x11c16d8799001e 0x14840f38050801f 0x94c29e8249094e 0x68c01d817f1492)))) (q (q (q (w 0x8f410885d50356 0x162426e89a5043a 0x1e4c00788ff0ef6 0x153c36f8552808f) (w 0x14f410484a70a42 0xe6c2c4859509ba 0xa2c023872f08a6 0x269447f84dd0ef6)) (q (w 0xa6c2da800f0f26 0x1460498222808f 0xb32049c24f0001 0xb6c3cc40b38076) (w 0x2c840734047808e 0x8441538259001e 0xfd40074155847a 0x5540aec72f001f))) (q (q (w 0x3c27a872e82ab 0x11c0aa83bb0ef6 0x11c06b82db0f32 0x11c1e5815c801f) (w 0x2007c0ab001e 0xd415540478492 0x55634e800e8157 0x1e420aec2150f15)) (q (w 0x5ec3c84177873e 0x676468872c82fb 0x1b220dcc6370e45 0x79439541c78c6e) (w 0x10642ab82c3115a 0x29b20ebc35b0a2e 0x2d6a0edc4090832 0x77e2d58865141e))))) (q (q (q (q (w 0x77c0f0c3d50001 0x149c32985dd0aca 0x7ea0efc35b0b56 0x14241ad8441088a) (w 0x177c0f484d683df 0x2d6c2b4856509ee 0x16ac220850903de 0x145c27341e986b6)) (q (w 0x16ac29381e914da 0x7a621f844106b6 0x75c0f7c3d10899 0x16ac293843f14da) (w 0xf7a0fcc36506b6 0x149c0ed81f903de 0xd94587835b0b56 0x7a40ef41ef870a))) (q (q (w 0x16ac29381ef0e92 0xf543f541df86b6 0x16c27b881b0392 0x155c2ee85710aca) (w 0x16e2d5835b0a12 0x1b42b485651681 0xd6c222836b16b6 0x7ec22085090b56)) (q (w 0x1424297835b0882 0x7be090872283d3 0x7e60f780a305f9 0xd6c2d585090402) (w 0x132c4c580e4840f 0xb641aa8289024e 0x13c1b282070162 0x77c50d858f161a)))) (q (q (q (w 0x8042f185dd03de 0x7a4329852f0a12 0x1cfa103c5ab06b6 0x7a42f182070056) (w 0x16a015c52f06b6 0x159440d802b08c2 0x14bc28481e90bba 0x2332015c5ab06b6)) (q (w 0x202dc4090832 0x22b44668a4d01fe 0x16c23787e30ae6 0x7a62d5835b0056) (w 0x2a8c18683db160d 0xd4c3ce829303ee 0x14641b8817b0e26 0x22b42ab81cd03be))) (q (q (w 0x1f8c0448b0d0bb2 0x172c432846f025a 0x2c414382590056 0x7a4051810b07a2) (w 0x7362d5835b0ca6 0x7340f4c409084d 0x6ba0e6c02b0b6a 0x57c07f819b0d3e)) (q (w 0x16842378517023a 0x7bc1d782010776 0xac2d5835b039a 0x30c0a987ea81ff) (w 0xac28b8519035e 0x47607f806506b6 0xd6c08e841f03dd 0xdc237411d8056)))))) (q (q (q (q (q (w 0xd6c08e83bb02b2 0x109a01bc0ff0056 0x56408ec46f0186 0x16d401b80a30216) (w 0xde07f835b0056 0x11bc0a9c1530001 0x3fc032803700b6 0x54a01bc35b0056)) (q (w 0xdc1ad85e30a6e 0xd6c01585b5023a 0x7b411f81a2806f 0x178c02dc12300da) (w 0x1a7c29f854d0a96 0xdac22f87dd0402 0x6bc1ad85ab08c2 0x1c401b83610056))) (q (q (w 0x11841b0802b035e 0x194c01b8365004a 0x1c9207fc5ab06b6 0x1c7423c81a900e2) (w 0xac07f8729119a 0x194c1b2802506c2 0x16ac01b846110ca 0x6bc26c407186b6)) (q (w 0x15342a5805b07e2 0x178c3ee85730402 0x1c429285270bba 0xd8422f802b0b6a) (w 0x16ac01b846106d6 0x163c1b3405b86b6 0x159429f881a80e3 0x3fe2d585e10bc6)))) (q (q (q (w 0x12da08ec17b1545 0x2bc0c181b10566 0x88c110824105d2 0x4741ed8a4d01de) (w 0x132438984cb05b2 0x206c0ef84f90a32 0xac2b285730bb2 0xd6c2d588650ca6)) (q (w 0x130455140af84b2 0x15ac09183f114da 0x14fc29b8b5b00da 0x7bc05785dd0a4a) (w 0xeec1e380b101fe 0x1184432807100b6 0xd541b0836b06ca 0x16ac1ad8653006e))) (q (q (w 0x26343e440378056 0x7bc01b83d10852 0x16e1ad85ab0402 0xdc402d83530e99) (w 0xdc1e688650852 0x16ac10081ef07a2 0x7fc46a405b86b6 0x14dc036817b0096)) (q (w 0x16c3bf8a6d03be 0x110420e802b03de 0x21942318465087e 0xdc1e685ab0402) (w 0x8040fc87d306b6 0x1462025c35b0b56 0x21940258517023a 0xd6c01b843f079a))))) (q (q (q (q (w 0x1f8a01bc02b0b56 0x1d341aa8071015e 0x11ac04580ff0eea 0x10242fd83df08d2) (w 0x16ac1ad8aa3087e 0x145c28880370056 0x6bc15580228097 0x16e00a800b0026)) (q (w 0x2d6a025c0e10095 0x1c6235808b0fca 0x16ac1ad843f0812 0x1c2045c04b006e) (w 0x12c01b85ab06b6 0x2be2da842680e3 0x2c6015808b00e2 0x11041ad85d703f5))) (q (q (w 0x38605884450096 0x6c629b81e50aad 0x1074536837103a1 0xf431982010e0a) (w 0x16ac02580e10362 0x2c4220844506b6 0x5400582a90556 0xdc46681af0026)) (q (w 0x12c3e9802b0116 0x73602587d281c3 0xf61b281b10079 0xf4319898d0399) (w 0x29b40708b5b0aca 0x2c4214841d0882 0x6bc38282a90556 0x233400a800b0026)))) (q (q (q (w 0x80401b802b06b6 0xf604585ab0096 0x13a423c81a90899 0x1b4030803f037a) (w 0x10742928075028e 0x1c40eb81b1023e 0x14741b088ad0586 0x12c100803d0832)) (q (w 0xde2d5835b006e 0xf5a01ec20511f5 0xfe0fe8467083a 0x3fc2b28441104d) (w 0x1cfc2d5835b16b6 0x1a32025c03706d6 0x76c2f686331522 0x8a402584450812))) (q (q (w 0xdac1b2873f095a 0xdc015835b06c2 0xac05740718b56 0xdc01e81490186) (w 0x22e17e807106b6 0xfc220821504f9 0xf40a4808b03fa 0x8041ad82fd00e2)) (q (w 0x214201fc0370b56 0x85403685570bb6 0xf401f81fd0882 0xd8a01ec35b006e) (w 0xf420c800d023a 0x56c015835b0186 0x12a01ec037007e 0xac2da803d03d2))))))) (q (q (q (q (q (q (w 0x3fa01fc5c7007b 0xdc1ad81fd05da 0x10fc51c4037807e 0xac01e8519006e) (w 0x1ca45a987748057 0x51c1e38780806f 0xdc0bd8092807b 0xc64284833b007f)) (q (w 0x12e015800f06b6 0xac0078385007d 0x57c3e6403f829e 0xac1ad83950776) (w 0x1940358587029e 0x1fac1048557005a 0x164c2bc831506c2 0x145c01f81ef0b0e))) (q (q (w 0x3c02580690cc2 0x1c61ad814f0056 0x155c29282610ba1 0xd6c28b83610406) (w 0x155a045c02b001e 0x66c045802d063a 0x164c2cb8071049e 0x145c1b0803f03de)) (q (w 0x53c1ad804b00d2 0xda01fc02b001e 0xac025c00f02f6 0xfc0f0870880e3) (w 0x22e23a803f86b6 0x1a0c37182e505c1 0x154c02581c8815f 0xd6c01f83231006)))) (q (q (q (w 0xb8c0a7808b0056 0x5ec298404b807e 0xd8401b803f05c6 0x3c1ad804b00d2) (w 0xde0a7808b0056 0xd8401f82e30ab5 0x53c14c80370676 0x12e1ad802b001e)) (q (w 0x1542034c94f001d 0x11bc214806905c6 0xebc19d8361007e 0xd6c01b85930b2e) (w 0xac007814f0532 0x1a63f58208807f 0x1a4127829d0335 0x12c0f9803f025a))) (q (q (w 0x53c14c8037070a 0x201bc02b001e 0x1c24038403f8286 0x12e1ad80370812) (w 0x10a41f880ef0375 0x16bc1be84091232 0xae015800f006e 0x1464015817b0e51)) (q (w 0x102438483170676 0x24c025835b006e 0x1dfc3d587128057 0xae0a7802a806f) (w 0xc52025c43d0a19 0x104c437406981da 0x103c00040718b12 0x2c601587508117))))) (q (q (q (q (w 0x2061c59912bd 0x19d442540e1890a 0x476208800081ff 0x47e3c189550e2d) (w 0x1d3c14f836b0ab5 0xd340f681608287 0x26e04d80e48293 0xdf41dd84070729)) (q (w 0x5860df855082bf 0x3a0cdc57b113d 0x28d41a141b1883a 0x16f42dd84ff092a) (w 0x15f403841bb88f6 0x224c42b84590a66 0x1f4162836509b6 0x10d2038c58905ee))) (q (q (w 0x2ac4036415782ae 0x8fc0c8818d0afa 0x137429d81a5093a 0x129c23982cf0086) (w 0x44c0ab806f03ee 0xa740e981f30002 0xa5c069828f00e2 0x1cc49281568227)) (q (w 0xa5c0e9811301b6 0x28c27e4113853a 0xc2418785048323 0x1d24265822e837f) (w 0xcc42de855f074e 0x32420185bc8393 0x19ac0df84390392 0xbba0dfc67d0ce6)))) (q (q (q (w 0xe9c3a481c98996 0x32421c832d0652 0x16ec2e0855f0b3a 0x19cc21d8269037e) (w 0x6fe09781370146 0x19720e6c3311029 0x19b4383830d1562 0x174c20183fd0092)) (q (w 0x166c53385bd06f2 0x420a864d09c6 0xab40b2822502d2 0x3cc3d48163059e) (w 0xb3c00b87ad039a 0x1ea4239816302d2 0x3540c8853d037e 0x4b409a812f01b2))) (q (q (w 0x34c03880690226 0x3a00bc09f0146 0x7bc0d980d5882e 0xcc3bc40d9851e) (w 0x16f2019c28f03de 0x482079c5990386 0x172c14780d908a6 0x1dd2019c0330b6a)) (q (w 0x17a40904113826e 0xcc00781130ef2 0x15042b786908227 0x20c1a780630076) (w 0x20e17a823b032a 0x48610482e30ba9 0x3c02b81c10ef1 0x3c041870d0066)))))) (q (q (q (q (q (w 0x15e08986bf0066 0x221c000820d0e8d 0x8641a789f902fe 0x1c3411d858f0022) (w 0x20e019800f07ea 0x63451e89ff03fd 0x4be2c7823b042e 0x3140bf88530e8d)) (q (w 0x4bc34880350342 0x82423c823b0022 0xcc00780830e16 0x1dd408986bf00ae) (w 0x144c3d1405795c2 0x16c42d98705003e 0x15c019800f0ace 0x1de41a582208107))) (q (q (w 0x1c3452081f70c4a 0x207429e86a502fe 0x15c0338033001e 0x123425a82e08227) (w 0xcc00780570226 0xe7452b40838106 0x15c0418033001e 0xbc404b87788107)) (q (w 0x15c019800f0106 0x5ac352870c8107 0x1de4019800f00ce 0x20e02b80830b0a) (w 0xf4c0008797005d 0x441ce8061011a 0x3c4fc823b13ee 0x15c04180d90066)))) (q (q (q (w 0x2ec56a8000805f 0x27e4017805d0d22 0xbe11d8033001e 0x89c0fa81ff0341) (w 0xb6407489d315ce 0xd4430874707a6 0x15b410c82170d22 0x441ce802f0afe)) (q (w 0x36404180570476 0xac40398a04805f 0x132c26e8387086a 0x124c04f85fc80bb) (w 0x10a4526408d80ae 0x1c141b780ef05ba 0x91c27183f3086a 0x76440a82c10ac6))) (q (q (w 0x137c12787790b3e 0x9740b3805d0e8e 0xa74240825f052e 0x20c019800f011a) (w 0x402b80d90272 0x160202bc02f0d7e 0xbc35f80570bd2 0xcc007828f03de)) (q (w 0x15e0f381ca805f 0x1bf401781c10e19 0xa3c0f78033001e 0x2019c8ff005f) (w 0xea202ec0a10496 0x454062837115f2 0x87411d80110bfe 0x1dc02c40838d92))))) (q (q (q (q (w 0x18fc041871704b6 0x271c001862f0c8e 0x1ada02cc0a302f2 0x1c5c4e6823b0baa) (w 0x13740b181651132 0x82402c87910bfa 0x28c02e86c903ea 0x3c050825f0002)) (q (w 0xce019802f16a6 0x1662c483190a65 0xbc05180330215 0x3cc135843480bb) (w 0x202c007407784d2 0x1d44107816c8107 0x1d043aa85a2811b 0x2dc046807d06ca))) (q (q (w 0x1bc03980db082e 0x12ac1af858f053a 0x96c12e81870e2e 0x64313863b04b2) (w 0x27c49281790c02 0x420a8137051e 0x28c01780830126 0x2d42d882d48033)) (q (w 0x2fc19281e3035e 0x10a41d183a1080a 0xb74190832b01b6 0x243c2c7807b00e6) (w 0xd7c33586730d02 0x96c0bc89c70e2e 0x172c05180d304be 0xa5c0e98259013e)))) (q (q (q (w 0x24c09b8139053a 0x10a429b85e6811b 0x163c03782dd00da 0x96c0bc871706be) (w 0xa5c0e9825904be 0x26d409b8139053a 0x2341be840f0b66 0x4051802f0032)) (q (w 0x36a00cc0830126 0xb741238563021a 0x55c0b3816900e6 0x167c12f825b0bfa) (w 0xa743e581d3134a 0x643c8809f0272 0x18c4337406f8126 0x91c1f0840301e2))) (q (q (w 0x1eb42fe833102ce 0x27c2cf8925102a 0x24c00c879100de 0x3a00cc6030146) (w 0x162400b406f887e 0x5e051802f0032 0x764258859b0f5d 0x55c03b8265034e)) (q (w 0x9e43e581d30926 0xbc00c85890a7a 0x27c4d282530146 0x166c0ec4077802e) (w 0x12c433a85cd0b76 0xb742fe845d02ca 0x1f2c249807700f6 0x642c4853d04f2)))))))) (q (q (q (q (q (q (q (w 0x269412980a3005e 0x1de00b809f0272 0x120423f87a90701 0x162429e80770aba) (w 0x94c051802f0032 0x1de00b809f134a 0x114a041c5890a79 0x2041ec83f1088e)) (q (w 0xaa420787fd01ee 0xb3c53385770afa 0x28a424e8163058a 0x1dc26285fd093e) (w 0x124c069828f094e 0x28c01780190b12 0x269412980010b6a 0x200bc017013e))) (q (q (w 0xbc0c280778846 0x14f2040c0190146 0x1d440348783024a 0xbc2c4849300e2) (w 0x5c040809f0146 0xac40e4408d8032 0x11cc03d80730ea2 0x97c21a853d0a92)) (q (w 0x74c051802f0b12 0x6400b8081052e 0x180c0468139053a 0x18b41ce82e0802f) (w 0xac39640198022 0x1ee017872280e7 0x23a2040cb53005d 0x129c251408d86c6)))) (q (q (q (w 0x2de104854e812f 0x5ca05dc21104f9 0x8dc06f40bf89ba 0x36e10b879481b3) (w 0xf2206fc5990ba1 0x19c25f40e987a2 0x33e11d80ce81df 0x50a078c0190705)) (q (w 0x163c00740f38542 0x44e2c6800e821b 0x3a08ac5b1001d 0xbd400741258b66) (w 0x4d62f4800e825f 0x3a09bc5f1001d 0x1d400741398bb6 0x50e297800e80eb))) (q (q (w 0x3a0abc537001d 0xcd4007416784fe 0x5b6223800e82d3 0x3a0b9c285001d) (w 0xa0c007418d8502 0x6861ab800e8323 0x3a0d3c441001d 0x177c00741bf8bc6)) (q (w 0x7262f0800e8387 0x3a0e6c5dd001d 0x172c228400f8bce 0xb62e5802c83a3) (w 0xa320e9c5cb089d 0x172c22941d78b96 0x3de07b800083b3 0x20edc4250001))))) (q (q (q (q (w 0x52c000414d829a 0x5460a880008297 0x2024c0490001 0x4fc00041418282) (w 0x77e2058000827f 0x20f0c41b0001 0x130403a40018202 0x1dac4d941018a4a)) (q (w 0x47608e88cc83c7 0x4720f2c525037d 0x4a40e9411d83b6 0x3b41c941298772) (w 0x76e04587fc83a7 0x156c237803f03fd 0x79e03a87c4807f 0x5ba0f4c231167d))) (q (q (w 0x1164083416f85f2 0x15dc092811503db 0x19143c841ef825e 0xdac016855883e7) (w 0x7e63a7827b053e 0x2a8a0fdc10d0399 0x23320fec125022a 0x3540fd41af835e)) (q (w 0x55409781ec83f7 0x1a6a0f6c0d503de 0x7340e184450256 0x1f9a100c2e3025e) (w 0x81627083650796 0x6360c8818d00d9 0x7c401681ab0076 0x83606a8200840f)))) (q (q (q (w 0x6b60d881130359 0x1ea40c383770e79 0x77429586810c7a 0x221c16c81a902ca) (w 0x9423c81ad0f06 0x35401587510402 0xad4018835282cb 0x18840b2403185b2)) (q (w 0x148c27184f309e2 0x1e420b2c02b067e 0x13e41f981650b82 0x1d410041658056) (w 0x166c2ce84970062 0x16fc2cb855d0abe 0x18cc0d68689099a 0x116400580150026))) (q (q (w 0x59428585431546 0x35419f84f907e6 0x44c0e64031880e 0xadc4ae41658362) (w 0x1d443c88779099a 0x13e41f988aa830f 0x5ec0ef859083bb 0xc40c381dd056e)) (q (w 0x77601583f309f2 0x83e09281150c65 0x77419f81df0c65 0x84c31b850a8427) (w 0xc40c381dd0e8e 0x77601583f309f2 0x14a403a81ef0401 0x35419f81dd098a)))))) (q (q (q (q (q (w 0x1ea406485b883bb 0x96438982210306 0x10a457381bf03f6 0xacc106898d05b2) (w 0xfcc0b2877f1122 0x13e40c380d509f2 0x1dd43a6802b07e6 0xcfc0ee81fd0062)) (q (w 0x13c40ef8aa28063 0xc619f81dd0062 0xc431081df1445 0x6bc0b380ca8063) (w 0xef41e381bf024e 0x11640d881130766 0x6340d740cb8026 0xf341e88085037e))) (q (q (w 0x156415482fb05fe 0x2d3c22c80150026 0x35419f850709b6 0x6ba042c03106ca) (w 0x156417d820b07a2 0x2c154845906ca 0x148c27080150026 0x21401880d5067e)) (q (w 0x5cc0e1400b8056 0x13840184015821a 0x1f42e085c2810b 0x69c0df8089009e) (w 0xac1b280d503c6 0x13e41f980610046 0xc41b280d50ab2 0x21427980d50402)))) (q (q (q (w 0x32a005c1df0016 0x5942bc8125022a 0x2e06a833f0016 0xcfc01588d11261) (w 0x2e0ef800b09e2 0x2a03ec0a3005d 0x3b40c340858f4e 0x21451184f907e6)) (q (w 0x812044c02b03be 0x77c042893109e2 0x226044802b067e 0x22439680ed0101) (w 0x216015800b010a 0xa9c044c12701cd 0x56c1e58211047a 0x13740be808c824f))) (q (q (w 0x1b40f885530056 0xf2c0ad82a706d6 0x4e2046c215010a 0x13c2ab83e503a2) (w 0x854153808d010a 0x75a046c15b0796 0x13c2ab81b103e2 0x8540ad83cb010a)) (q (w 0x286c070415d82ba 0x942b1836f0766 0x154c2d282e308f2 0xdac036818d03e2) (w 0x21405d815d088a 0xf2c11e8211054e 0xac3c8804502b6 0x49c046415d824e))))) (q (q (q (q (w 0x1e0a046c23d02ba 0xeec1e38779014a 0x2ec3a883f3011a 0x2360158791010a) (w 0x6340f8808903ad 0x13741b584610eda 0x8f4153808d001a 0xf2c0428211008a)) (q (w 0x121c53c408982b6 0x70a046c38b1026 0xb82052c075026e 0x1c92093c10702ca) (w 0x1d40e1415d802e 0x1e440e0871282fb 0x7460d881c8830f 0x3a0eec01115fd))) (q (q (w 0x8ec0cd822b1646 0xddc311400f821a 0x1c5c10f81830752 0x5fc05a8525001e) (w 0x774388888705b2 0x131c0d9825901a6 0x3c00b86c8801f 0xf1c0d38546801f)) (q (w 0x6340f780a4816b 0x1c4a0c1c12f00ea 0x19dc01a84a900f2 0x1b144d282530122) (w 0x33a03cc9af002e 0x5ac389865f002a 0x1a0c03c83bb01aa 0x1d431b877505c6)))) (q (q (q (w 0x5600b86c5025e 0x20b446981350b91 0x5460a8806c80f3 0xeac4c4842903c9) (w 0xae401b416b84b2 0x8742da81f30eea 0xcdc1b58182806f 0x1ca20cdc0750ab2)) (q (w 0x4e423741dd8796 0x5d402886228273 0xcc1c28093002e 0x53c394825b0056) (w 0x1d34170825080a3 0x1e40ed83cf03ea 0x1b142108077073a 0x24c2da81b3002e))) (q (q (w 0xac0198587070a 0x144389814f0e52 0x1e6023872880a3 0x79602881c10f21) (w 0x2841fc840100fd 0x441b885630b7a 0x5c36280510f22 0xbc2cf81e50e26)) (q (w 0xbe03c80510f22 0x1443c881c100f1 0x21c43d800080ff 0x1bc0b9806d0092) (w 0x1c4c48c812b01ae 0x11ac214846700fe 0x35c01780ed0776 0x12603c80170d8a))))))) (q (q (q (q (q (q (w 0x2a8c08681430385 0x1fc389891900de 0x1d0421483330092 0xeec0e9846b08ce) (w 0x1b1406b802f01da 0x774017c079002e 0x8ec4d3873a8093 0x6cc49e802e80ff)) (q (w 0x1440c3402f8092 0x5c362823b0093 0x213c3bf408780f2 0x1d343ae83448257) (w 0x8243d086a70f5a 0x1b142de89a507fe 0x1443c8859f002e 0xbc0198049010e))) (q (q (w 0x21c024812b00f2 0x5c362802f0066 0x37401c412b80f2 0x1b4024817314ee) (w 0x1b14095814b027e 0xe60438079002e 0x30c2de89a501fd 0x99c38980110b32)) (q (w 0xbc02887910072 0xbe03c80170d8a 0xe602887910c6e 0x2cc0c640498eea) (w 0x8f410882a704b2 0x26a03cc14d026e 0xb4c0d88001006a 0x1f1c161846b0856)))) (q (q (q (w 0xeec07681d3127a 0x5da043c04901ae 0x1ca4043871300a2 0x1e6389802f00f2) (w 0x14a4043c1a10335 0xb8c043409b898a 0x20cc4c440878422 0x2ce056889d05b2)) (q (w 0x9405981ad0efd 0x27bc08780870d02 0x1d3404d8175013e 0x6f407682110f8e) (w 0x1ca401781a100aa 0x1b1426786c5002e 0x1443c8802f00f2 0x99c39440798e26))) (q (q (w 0x12442681ce8137 0x1e4389809b047a 0xf2c3e380368137 0x1ca402a804901da) (w 0xbc04d86c5002e 0x1e438980510f22 0xbc38980790132 0x59c11b88c2806f)) (q (w 0x1fa03cc1a100aa 0xeec15180cf02e6 0x5c07686c501ae 0x43403c87290092) (w 0x7dc1164049806e 0x26bc096829d052e 0x1e4401780490e52 0x5d4593404980a2))))) (q (q (q (q (w 0x167c08281c515ce 0x1e843a682d9102a 0x4411d80150092 0xbc39480170d8a) (w 0x1dd401b80510f22 0x140436240158072 0x1443c88015008a 0x1b1200ac037005e)) (q (w 0x18dc27e40398c12 0xbc02887910093 0x1fc575801480ff 0x1ca402280388137) (w 0x1e4400a807f0136 0x5601b802f00a2 0x11ba017c1a701d1 0xcdc0c14037834e))) (q (q (w 0xe609b823103d2 0x125a028c12502a9 0x1fe15b84cd0c3a 0x21402d8143068d) (w 0x119c0d3806f03c2 0x13e06a8365009e 0x69c03780fd0001 0xb0c235842b05a6)) (q (w 0x3b406b80d50f8e 0x6fa02dc3bb03a6 0x42c364409b82e6 0xbe035802e8187) (w 0x1ae08a814302c9 0x11a204dc1570135 0x2e005854300de 0x150c06580c101d5)))) (q (q (q (w 0x5942bc8125076e 0x1ac1e381b10226 0x1fc20088e08183 0xdcc08d82b706e6) (w 0x1df422d82b70142 0x1fe06a801500f6 0x6ea065c19503cd 0x1fc1c280150b3e)) (q (w 0x5ec00a407f80e6 0x1d401781e2819f 0x5ec03f40dd86ca 0x1004064407f802a) (w 0x2842e085bb138e 0x28423d895701f6 0x151402885428193 0x13a028c101065e))) (q (q (w 0x142027c0d707a2 0x17e2028c751099a 0x8241e883650016 0x3243c180510017) (w 0x5e425b405180f6 0xfe420080a108f6 0x144064c0c3094a 0x14606a807b0146)) (q (w 0x4402781c10e0d 0x564378404f873a 0x11ac1f98a5081d3 0x6c41e380d7009e) (w 0x13e02880d500f6 0x1d403680250169 0x2c06080e902ae 0x13c06a83c70362)))))) (q (q (q (q (q (w 0x32400a807f00a2 0x2e03d80a3002a 0x13e170801d0195 0x2a028c0d501b9) (w 0x28c0e3400b819e 0x16c015800a816b 0x1fc00b80150986 0x5ec023400b8056)) (q (w 0x2e005805b802a 0x5f203fc11303a1 0x23fc39640c1825e 0x5414d872c8193) (w 0x2ac0d240cb8016 0x244524817f03ce 0x188c09780750d06 0xa6c00a40ab82f2))) (q (q (w 0xcc00540dd8016 0xb8c05540e98196 0x275a055c3850d92 0x188c3a88a490082) (w 0x2ac0108179001e 0x2ae10483850d92 0x654090834f0d6d 0x8ec0868075011e)) (q (w 0x10d2047c011073a 0xa540ea813b0266 0x11e400781a9052e 0x3c0628750801f) (w 0x1c5c11d8011011e 0x37436480e90156 0x5c065800b002a 0x42005c0930196)))) (q (q (q (w 0x3e383804f073a 0xd62005c0cf0015 0xe7c007404f8c1a 0x2ae108882a811f) (w 0xe2054c26f0151 0x32e03a80c58422 0x37635c84cf0ea1 0x2940c882150072)) (q (w 0x1d4201cc075025e 0x542052c075018a 0x16c00540c58282 0x9643a1818c8017) (w 0x4940b681c881d3 0x212c00540eb8226 0x9c415c804c81f7 0x3f60f5802c809b))) (q (q (w 0x3fe1f381290765 0x5206fc52501bd 0x1ca080c00b0636 0x40400581b300b6) (w 0x136026871680e7 0x5427d8273060d 0xffc1fb800b0b32 0x6cc396401580e6)) (q (w 0x5446340738016 0x2e02d80730016 0x2c02d80fb00e5 0x124c005c0cf0126) (w 0x16e041800a802b 0x16403a868f03d9 0x2c0978067003e 0x36411b80f0803f))))) (q (q (q (q (w 0x162406640738016 0x162400540838016 0x33e26f800a819b 0x2a06cc2c50015) (w 0x137400540f18b0a 0x406253800a81f7 0x2a082c4890015 0x1274005410b893e)) (q (w 0x486167800a8237 0x2a094c2cb0015 0x144c005412b8932 0x4ce00a82bc825b) (w 0x2a09dc2c90015 0x141c005413f8942 0x52e29d800a8283 0x2a0a8c8690015))) (q (q (w 0x284c00541558e12 0x596511800a82b3 0x2a0b9c7570015 0x2ae4005417794ce) (w 0x5ee514800a82f3 0x2a0bec5490015 0x36c005417f88e6 0x60e287800a81b7)) (q (w 0x9d205bc0b70015 0x2d3c0054015802a 0x6461c7800a830f 0x2a0cac4d10015) (w 0x12e4005406780ce 0x6ee2c5800a8337 0x2a0dec6970015 0x1f6c00541c388ea)))) (q (q (q (w 0x74632a800a839f 0x2a0e9c2910015 0x34400541d58936 0x776152800a81a3) (w 0x2a0cbc1970015 0x2fc00541e38c52 0x6160c2800a817f 0x2a0f2c53d0015)) (q (w 0x3bc00541e78a42 0x25e04b800a81df 0x2a0f4c4af0015 0x3d400541eb8976) (w 0x46608c800a81eb 0x2a0f8c5950015 0x64005400d801a 0x1c6038800a8033))) (q (q (w 0x2a02cc0590015 0x20a4005408d811a 0x212c27c819a8017 0xb94081419b819a) (w 0xb8c03389550f06 0x7cc038804c83e7 0x2026c19b0e2e 0x2e407c80e7071a)) (q (w 0x514154805300da 0x6ac3da818f0076 0x1640e8813f0346 0x79403382e302a2) (w 0x13411e8211019a 0x1c5c133872c80db 0x2ba036c06d0336 0x54404886a100ea))))))))) (q (q (q (q (q (q (q (w 0x133c4d2825305c6 0x1b4033819100b6 0x3dc0b683f080b7 0x22c0ed831f07b2) (w 0x2be15680cd024a 0x7c0f6806b05c1 0x19c02c807501aa 0x1b402d82e300e2)) (q (w 0x70c026401f8b6a 0x16e0b981e2809b 0x1cb40b281250071 0x78c02d86c9002e) (w 0x5b4170403985ce 0x5840e6810702ca 0x1d417180ef03de 0xe40978067026e))) (q (q (w 0x5c396804d019a 0x1cb4043801f0d92 0x13400f86c9002e 0x1cc088401f8386) (w 0x13609080828073 0x5c0cd80730e59 0x33401c801f019a 0x34408c4039803e)) (q (w 0x74a01cc01f0072 0xe400f805b80ea 0x7c0e78018803f 0x742036c06d0073) (w 0x5bc10d88df02da 0xb841e1837b0f4a 0x164083813103de 0x334033807505c6)))) (q (q (q (w 0x7c0e7812f003e 0x64c0dd401f80da 0x70c01c801e80b3 0x273c04c870c803f) (w 0x1b604c87168073 0x1ce023801f0072 0x9da043c2b10215 0x1cc00f807b0066)) (q (w 0xb8c0814073829e 0x255439282e500ce 0x7c03980330e06 0x94c04a81c480e7) (w 0x2664d28047012b 0x13aa05cc01f0ef2 0x237406040d1818a 0x84419b81ef037a))) (q (q (w 0x3061718075026e 0x166097816900b1 0xb841e9819f0329 0x29436482e7029a) (w 0x30402386370146 0x7c039812f0172 0x1c5c31b80d0814b 0x1cc02c80a50e1a)) (q (w 0x1ea02cc14f003e 0x16400f80330192 0x1eac06140598386 0x17bc1e2884b0f06) (w 0xd9405d84f9010a 0x1ef2039c2e30796 0x115a052c055047a 0x7c02c80a500e6))))) (q (q (q (q (w 0x9c40dc893e80e7 0x2e604087030e5a 0x32c039c01f00e6 0x28c0e086b48183) (w 0x115c2e1801f00f6 0x1cc0608051003e 0x124023405180b2 0x1de405180c28093)) (q (w 0x12600f80590092 0xf617280f50079 0x1ce108823d0211 0x18c09180530001) (w 0xf4170814903ae 0x22415381eb0baa 0x15417183cb0422 0x1240398047047a))) (q (q (w 0x7c05c805100b2 0x1d406a81268003 0x7ba01ec12f00ce 0x19c03a80d503aa) (w 0x144000803d0ace 0x156a000c05905c6 0xf2c1b2820b0202 0x1640158000807b)) (q (w 0x442024c8490003 0x124028c07b0146 0x16c000401f803e 0x1aa400c401f803e) (w 0x12658288ce8033 0x60008019003d 0x6604680d903b9 0x1de435f84cf008d)))) (q (q (q (w 0x1b2200cc019003f 0x18dc02340538146 0x6600c80530032 0x6411e80410155) (w 0xf6067803c8033 0x11bc382884b00dd 0x13e40428141025a 0x1c405d83650796)) (q (w 0x6401e863700aa 0x1b2403885ac807b 0x640528019007a 0x11dc27c811a8033) (w 0x660a78018807b 0x46c048804d0015 0x231c27c862307e6 0x334364884b02ea))) (q (q (w 0x133c03640538032 0x14e07d804700a6 0x56202cc9a50129 0x120c0ed80ff02ca) (w 0x33408f837b0786 0x64012809901f6 0x11a029c0530002 0x53c02987790072)) (q (w 0x10c01681988073 0x52c08081f10242 0x10e00080cd02fe 0x31c00980f70139) (w 0xe64094876f0552 0x4e1bd80cd009a 0x4c1f988150e89 0x1b02009c0cd03e2)))))) (q (q (q (q (q (w 0xe2400987830a02 0x283402180dd15d2 0x11411b80fb0422 0x7c00080390032) (w 0x46a009c039008a 0x53c009401f820a 0x4c05a80468027 0x68c19e80568073)) (q (w 0x3ec108817f0202 0xe140008019047a 0x10e0098039008a 0x10c02289cf00d9) (w 0x4e0a780390026 0xa450282b10105 0x1ea40f880a90e8a 0x64265809f02ea))) (q (q (w 0x43bc80cd0d92 0x11c06e80590e2e 0xa602380b50032 0x8441538a0d0189) (w 0x59c09b823701f6 0xa601480130073 0xa9c2258143040d 0x6411e80fb0422)) (q (w 0x512021c001026e 0x844021844b02ae 0x4dc00c823d01f6 0x4e0a780290026) (w 0x10da014c0cd00d1 0x173c2e883dd022e 0xcc427c85530a4a 0x16642de884b135e)))) (q (q (q (w 0xf2c01585c30087 0x3ca026c21101f6 0x14e00081f90282 0x11c00980290099) (w 0xf2c02981e8809b 0x3ec108804280a7 0xac026805b8f06 0x13602380130796)) (q (w 0x1962021c3cb0085 0x11ac0b289310886 0xf1c01580890096 0x3ec0d5803b03d6) (w 0xf2c0ad8211047a 0x16c07d82110086 0xac1e58047009a 0x18dc1a1403b8026))) (q (q (w 0x154c29285cf0866 0x231c4d784f90a06 0x10e1e585991096 0x132c16c89871139) (w 0x30c0588717015a 0x3ec10880530086 0x4009802b0032 0x154a01dc0470076)) (q (w 0x96442584f901be 0x3ec108823d0f16 0x225c0d140438796 0x8f43c5871704b2) (w 0x10c07d8211008a 0xee009803b0056 0x724237853f02b1 0x18cc0378043837e))))) (q (q (q (q (w 0x3a406680ed03e2 0x7ac10780a30e8e 0x6402a82110342 0xc409c40458002) (w 0x6341b5800d0ab2 0x1ae40228706801b 0xc6009803b0032 0x15dc2b38ae5027d)) (q (w 0x6b403f806b01d6 0x10a022c001004a 0x7c4536806f024a 0x28c3b880cd01da) (w 0x1f72021c0450d82 0xe14468898d0852 0x1a0408780b30c46 0x10c16c8ae713de))) (q (q (w 0x1140ba80550996 0x68407d821103d6 0x6d2021c0010032 0x18ec06685bf007a) (w 0x43c300870d0312 0x25e416c809f0146 0x114021870f0d66 0x3ec0f585b50032)) (q (w 0x5d426582110342 0x64006403d8002 0xf4006c2110342 0x1c1201ec0fb00aa) (w 0x10e0d6806b01d6 0x3ec023803d0061 0x4c03c80130076 0x1a1405940318076)))) (q (q (q (w 0x5d43c1810f0006 0x340f5809f0086 0x11c07d82110146 0x1c5c02a81a1004a) (w 0x643a884cb0076 0x4c01880c3029e 0xec01c40038002 0x3446140038006)) (q (w 0x56c0d080fb047a 0xe00980030076 0x5aa006c049131d 0x132c16c889d015a) (w 0xccc22440138002 0x5f405b817f0412 0x5c38e401981f6 0x182400c40318006))) (q (q (w 0x16d411f811103b2 0xa601480198006 0x52c158802715ad 0x622013c00102fe) (w 0xb6401388c7135e 0xe1411f802902ba 0x6403880310996 0x6600080030222)) (q (w 0x9e00180170e59 0x9c00b8003032d 0xc08880190053 0xb200cc00300a2) (w 0x7c42a9836d00ca 0x5fc104817d0252 0x3ec0668101016e 0x764267802d8002))))))) (q (q (q (q (q (q (w 0xe600185b50222 0x57456b873710a5 0x46c154847702e2 0x82400f82b10242) (w 0x334080817f012e 0x1c401884cb004a 0xee001800101f6 0x57201ec0cd0629)) (q (w 0x26bc1f9803d00be 0x132c01d8385118e 0xc00080710062 0xc08880390032) (w 0xc603b81848033 0xc08880190051 0xa6051807a8033 0x6600181110032))) (q (q (w 0x2bc07b806f07e1 0x15dc2be800b0116 0x7c08d812102ee 0x3ec0bf817d0306) (w 0x7e06681010032 0xa600186b50052 0x17e401f81a703fd 0x35408080cf06ca)) (q (w 0xc26786b48073 0x248c03b81548077 0xf401d872c807b 0xa600180290032) (w 0x80c3b58153006d 0xac417483550ab6 0xb6426580d50216 0x1c7401281ad0e4a)))) (q (q (q (w 0xc00080ed00e2 0x160c0958398806f 0x6bc092837d01b6 0x3ec01b812d0282) (w 0x3b400c810d019a 0x1c9400987030006 0x1c438e8025035a 0x6435a802901aa)) (q (w 0x20d2009c0030002 0x1b22009c0130006 0x16400f4027804e 0x1dc09a81548053) (w 0x9e01480270032 0x1b0416c8ae7117d 0x1c401286b9035a 0xe140098019002e))) (q (q (w 0x5e0008027003e 0x77c0f08143102d 0xd9401c80cf0aa2 0x7e00c80d50202) (w 0x72c0a181570011 0x2dc19e8553048a 0x4040bf820901f6 0x71c00c801f01aa)) (q (w 0x174019807d00f6 0x260018013002e 0x4f4381401381a6 0x120c3928955085a) (w 0x73c38e88c707e6 0xc0008009019a 0x5c0c0802c802f 0x5e00185b503b2))))) (q (q (q (q (w 0x120c2cf84310029 0xf6c0e7871d0116 0x3340c181e7119a 0x24001800101f6) (w 0x40e7871d0996 0x74200ac0090006 0x5e405e81db0016 0x334089837b0786)) (q (w 0x400481cf004a 0xb6457382528017 0x73c38e800b0e4a 0x269400080030012) (w 0x5600b80fb002a 0x5dc0a18115036d 0x2f40ed83970552 0x44c1bd83c302f2))) (q (q (w 0x5f40128101019a 0x1c3a00cc0010012 0x7e004801107ea 0x240be81c1001d) (w 0xd5444d81a8801f 0xac408d82e908ee 0x40407d820902fe 0x9e00082d90996)) (q (w 0x64066801f001e 0x22007c015002e 0x13c2e24019811e 0x4c546401f8012) (w 0x193c30a81330027 0xe4400f82d9000a 0x3ec00580190996 0x26bc4d281cf070a)))) (q (q (q (w 0x3c00b80090002 0xc43964005802a 0x1e0a007c003000a 0x5ec53c80270906) (w 0x334049875101f6 0x5600481cf000a 0x240e780310ea1 0xd4416c8ae6802f)) (q (w 0x25dc00582630f06 0x400282670042 0xb6457381f48017 0x3ec00587170022) (w 0x1400b800f002a 0x1601880090002 0x7c40e8817712c9 0x14066815f0776))) (q (q (w 0x1ea002c0fb0012 0x322005c0050006 0x2c00180050066 0x6c02b81a4801f) (w 0x560048001006a 0xb440e5831901f9 0x5e0028001067a 0xec4040819d08d9)) (q (w 0x62c030814701ca 0x5c02083d10046 0x91405b855501aa 0x5fc00780150552) (w 0x1408080fb0412 0x24c00080090006 0x2fc2ea82a8801f 0x3ec104817f0476)))))) (q (q (q (q (w 0xc12007c00f0012 0x2401a83d10276 0x11a40d88060802b 0x3541b283d10046) (w 0x3a00bc0090002 0xc396800b0c6e 0x10400a87648033 0x2a00ac00907a2)) (q (w 0x384235401b8c6e 0x3541e381b100d6 0x42a00fc00901ae 0x3415883db030e) (w 0x7c3c182d90026 0x28433988b70c22 0x1adc26581750d5a 0x20400a801b0162))) (q (q (w 0x14000800b01f6 0x1dac04285f8802b 0x2406a802f002e 0x4c0b28086802f) (w 0x22dc21c861107b6 0xb643ce83530ce6 0x1e0c35680a106e2 0x1c5c05884cb003e)) (q (w 0x540b180170036 0x2c000808101f6 0x3c00c8033000a 0x6c35b4015800a) (w 0x51c05380e3006a 0xb64214809b119e 0x5c1b8801d06a6 0x354008823b017e)))) (q (q (q (w 0x2c00480330102 0x5400c80050002 0x7c408e400f801e 0xcc00180f1030a) (w 0x1400780118056 0x2c00180c8801f 0x82406b84ee802b 0x2c31b800b0012)) (q (w 0xe001872d002a 0x140bf8245016d 0xf1c08980bc802b 0x35400a40098012) (w 0xcc00780070366 0x42a003c0050006 0x3415883db02ca 0x180430886710026))) (q (w 0x132c16c8175116e 0x6c00480b10f06 0x24407d8017004a 0x14000800b0102) (w 0xc019800f000e 0x28011000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h14 h26 h28 h29 h33 h44 h56 h58 h59 h60 h64 h84 h93 h94 h120
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2475663 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z1213 84),Z2346,Z3320⟩,⟨(R u71 Z364 71),Z1588,(R u57 Z2503 57),Z3821⟩,⟨(R Z700 u74 74),Z1868,Z2771,Z4016⟩,⟨Z928,(R u121 Z2102 121),(R u121 Z2944 121),Z4142⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2373,Z3390⟩,⟨(R u26 (R u10 Z450 10) 26),(R u94 Z1636 94),(R Z2591 u82 82),Z3922⟩,⟨(R u71 Z742 71),(R u101 Z1899 101),Z2798,Z4069⟩,⟨(R u84 (R Z1017 u82 82) 84),Z2183,(R u57 Z3116 57),(R u84 (R Z1017 u82 82) 84)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),Z2414,Z3506⟩,⟨Z526,Z1750,Z2645,Z3952⟩,⟨Z787,(R u101 Z1940 101),(R u120 Z2891 120),Z4102⟩,⟨Z1080,Z2251,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1080⟩⟩,⟨⟨(R u71 Z319 71),(R u29 Z1557 29),Z2463,Z3697⟩,⟨Z581,Z1813,(R u120 (R u84 Z2692 84) 120),(R Z3974 u14 14)⟩,⟨Z808,(R u120 Z2051 120),(R u57 Z2926 57),Z4120⟩,⟨(R u71 Z1158 71),(R u37 Z2285 37),Z3260,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 (R u84 Z1221 84) 120),Z2358,Z3324⟩,⟨(R u71 Z368 71),(R Z1600 u93 93),(R u121 Z2523 121),Z3854⟩,⟨(R u7 Z713 7),(R u37 Z1875 37),(R u120 Z2781 120),Z4039⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2980 121),Z4148⟩⟩,⟨⟨Z159,Z1384,Z2382,Z3425⟩,⟨Z496,(R u101 (R u65 Z1692 65) 101),Z2604,Z3930⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),(R Z2829 u56 56),Z4073⟩,⟨(R u84 Z1021 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 (R u29 Z3124 29) 57),(R u84 Z1021 84)⟩⟩,⟨⟨Z287,(R u94 Z1540 94),Z2424,Z3550⟩,⟨Z538,Z1754,Z2650,Z3958⟩,⟨Z794,(R u37 (R u7 Z1973 7) 37),(R u120 Z2896 120),Z4106⟩,⟨(R u94 Z1104 94),Z2258,Z3205,(R u94 Z1104 94)⟩⟩,⟨⟨(R u71 Z328 71),Z1562,Z2479,Z3742⟩,⟨(R Z596 u74 74),(R (R Z1839 u44 44) u164 164),(R u37 Z2710 37),Z4000⟩,⟨(R u18 (R u1 Z821 1) 18),(R u120 Z2056 120),(R u121 Z2932 121),Z4128⟩,⟨(R u71 Z1169 71),(R u101 Z2310 101),(R u120 Z3292 120),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 (R u84 Z1226 84) 120),Z2365,Z3351⟩,⟨Z387,Z1614,Z2537,(R Z3898 u14 14)⟩,⟨(R u7 Z720 7),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2790 120),Z4043⟩,⟨(R u84 Z948 84),Z2164,(R u121 Z3039 121),Z4156⟩⟩,⟨⟨(R u84 Z179 84),Z1391,Z2392,Z3449⟩,⟨Z512,Z1712,(R (R Z2616 u59 59) u179 179),Z3941⟩,⟨Z765,(R u37 Z1913 37),(R u120 Z2836 120),Z4080⟩,⟨(R u29 Z1032 29),Z2214,(R u121 Z3142 121),(R u29 Z1032 29)⟩⟩,⟨⟨(R Z295 u69 69),(R u94 (R (R Z1547 u90 90) u93 93) 94),Z2434,Z3644⟩,⟨Z545,Z1760,Z2676,(R Z3965 u14 14)⟩,⟨Z798,(R u101 (R u71 Z1999 71) 101),(R u120 Z2906 120),Z4112⟩,⟨(R u7 Z1135 7),Z2267,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z339 7),(R u29 Z1566 29),Z2485,Z3752⟩,⟨(R (R Z621 u5 5) u14 14),Z1845,(R u101 Z2729 101),Z4006⟩,⟨(R u65 Z856 65),(R u57 Z2067 57),(R u121 Z2936 121),Z4132⟩,⟨(R u71 Z1175 71),Z2325,(R u120 Z3299 120),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1277 121),Z2369,Z3384⟩,⟨(R u1 Z398 1),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2573,Z3914⟩,⟨(R u71 Z733 71),(R u101 Z1892 101),(R u120 Z2794 120),Z4049⟩,⟨Z961,(R Z2168 u74 74),(R u57 Z3106 57),Z4167⟩⟩,⟨⟨(R u84 Z183 84),Z1426,Z2406,Z3491⟩,⟨Z520,Z1729,Z2641,Z3948⟩,⟨Z777,(R u101 Z1936 101),Z2843,Z4090⟩,⟨(R (R Z1073 u69 69) u93 93),Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z1073 u69 69) u93 93)⟩⟩,⟨⟨(R u7 Z314 7),Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u10 Z557 10),Z1773,(R u84 Z2683 84),(R Z3970 u14 14)⟩,⟨Z802,Z2026,(R u120 Z2910 120),Z4116⟩,⟨(R u7 Z1145 7),(R Z2274 u124 124),Z3255,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1572,(R u57 Z2490 57),Z3773⟩,⟨Z638,Z1858,Z2753,Z4010⟩,⟨(R u26 (R u18 Z873 18) 26),(R Z2086 u33 33),(R u121 Z2940 121),Z4138⟩,⟨(R (R Z1205 u20 20) u56 56),Z2335,(R u120 Z3310 120),(R (R Z1205 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u120 (R u84 Z1215 84) 120),(R Z2351 u14 14),Z3321⟩,⟨(R u71 Z365 71),Z1589,(R Z2511 u33 33),Z3823⟩,⟨Z705,Z1869,Z2773,Z4035⟩,⟨Z932,(R u121 Z2106 121),(R u121 Z2945 121),Z4145⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2374,Z3412⟩,⟨(R u26 (R u10 Z456 10) 26),Z1641,(R Z2592 u82 82),Z3924⟩,⟨(R u71 Z745 71),(R u101 (R Z1904 u69 69) 101),Z2804,Z4070⟩,⟨(R u84 (R Z1018 u82 82) 84),Z2188,(R u57 Z3117 57),(R u84 (R Z1018 u82 82) 84)⟩⟩,⟨⟨Z189,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2415,Z3524⟩,⟨Z529,Z1751,Z2646,Z3953⟩,⟨Z788,Z1958,(R u120 Z2892 120),Z4103⟩,⟨(R u18 Z1082 18),Z2253,(R u94 Z3199 94),(R u18 Z1082 18)⟩⟩,⟨⟨(R u71 Z320 71),Z1558,Z2466,Z3699⟩,⟨(R Z593 u74 74),Z1814,Z2700,(R Z3975 u14 14)⟩,⟨Z811,(R u120 Z2053 120),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4121⟩,⟨(R u71 Z1161 71),(R u37 Z2291 37),Z3261,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1223 120),Z2359,Z3325⟩,⟨(R u71 Z369 71),(R Z1603 u93 93),(R u121 Z2525 121),Z3866⟩,⟨(R u7 Z714 7),(R u37 Z1879 37),(R u120 Z2783 120),Z4040⟩,⟨(R u84 Z944 84),Z2145,(R u121 Z3036 121),Z4151⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z1388,Z2383,Z3427⟩,⟨Z499,(R u101 (R u65 Z1698 65) 101),Z2606,Z3936⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R Z2830 u56 56),Z4074⟩,⟨(R u84 (R Z1022 u82 82) 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3132 121),(R u84 (R Z1022 u82 82) 84)⟩⟩,⟨⟨Z289,(R u94 Z1541 94),Z2427,Z3551⟩,⟨Z540,Z1755,(R u60 Z2655 60),Z3959⟩,⟨Z795,(R u37 (R u7 Z1974 7) 37),(R u120 Z2897 120),Z4107⟩,⟨(R Z1125 u82 82),Z2260,Z3211,(R Z1125 u82 82)⟩⟩,⟨⟨(R u71 Z330 71),Z1563,Z2482,Z3745⟩,⟨Z597,(R (R Z1842 u44 44) u164 164),(R u37 Z2712 37),Z4002⟩,⟨(R u1 Z823 1),(R u120 Z2057 120),(R u121 Z2933 121),Z4129⟩,⟨(R u71 Z1171 71),(R u101 Z2313 101),Z3293,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 (R u84 Z1227 84) 120),Z2366,Z3352⟩,⟨(R u10 (R u1 Z389 1) 10),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2541,Z3902⟩,⟨(R u7 Z722 7),(R u101 Z1889 101),(R u120 Z2791 120),Z4044⟩,⟨(R u84 Z950 84),(R Z2165 u74 74),(R u121 Z3040 121),Z4157⟩⟩,⟨⟨Z180,Z1392,Z2394,Z3469⟩,⟨(R Z514 u3 3),Z1723,(R (R Z2618 u59 59) u179 179),Z3943⟩,⟨Z768,(R u101 Z1932 101),(R u120 Z2837 120),Z4083⟩,⟨(R Z1046 u5 5),Z2217,(R u121 Z3143 121),(R Z1046 u5 5)⟩⟩,⟨⟨(R Z296 u69 69),(R u94 (R (R Z1548 u90 90) u93 93) 94),Z2435,Z3645⟩,⟨Z546,Z1761,(R u84 Z2677 84),(R Z3967 u14 14)⟩,⟨Z799,(R u101 (R u71 Z2000 71) 101),(R u120 Z2907 120),Z4113⟩,⟨(R u7 Z1137 7),(R Z2270 u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u29 Z1568 29),Z2486,Z3753⟩,⟨Z626,Z1846,(R u101 Z2734 101),Z4007⟩,⟨(R Z859 u82 82),(R u57 Z2070 57),(R u121 Z2937 121),Z4133⟩,⟨Z1182,Z2329,Z3300,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1282 u90 90) u93 93),Z2370,Z3385⟩,⟨(R u65 Z424 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2588,Z3916⟩,⟨(R u71 Z736 71),(R u101 Z1895 101),(R u120 Z2795 120),Z4066⟩,⟨Z969,(R Z2169 u74 74),(R u57 Z3110 57),Z969⟩⟩,⟨⟨(R u84 Z184 84),(R u84 Z1428 84),Z2408,Z3500⟩,⟨Z522,(R (R Z1734 u2 2) u33 33),Z2642,Z3949⟩,⟨Z778,(R u101 Z1937 101),Z2850,Z4092⟩,⟨(R (R Z1075 u69 69) u93 93),Z2221,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u7 Z315 7),(R u29 Z1554 29),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1787 u3 3) u33 33),(R u120 Z2685 120),(R Z3971 u14 14)⟩,⟨Z803,Z2029,(R u120 Z2911 120),Z4117⟩,⟨(R u7 Z1146 7),Z2276,Z3257,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1584,(R u57 Z2493 57),Z3810⟩,⟨(R (R Z649 u69 69) u93 93),Z1865,Z2758,Z4011⟩,⟨(R u26 (R u18 Z882 18) 26),(R u121 Z2093 121),(R u121 Z2941 121),Z4139⟩,⟨(R Z1206 u56 56),Z2340,(R Z3313 u124 124),(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1217 120),(R Z2354 u14 14),Z3322⟩,⟨(R u71 Z366 71),Z1597,(R u121 Z2516 121),Z3824⟩,⟨(R u7 Z707 7),Z1870,(R Z2776 u56 56),Z4037⟩,⟨Z935,Z2117,(R u121 Z2977 121),Z4146⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2375,Z3415⟩,⟨(R (R u10 (R Z462 u2 2) 10) u14 14),(R u94 Z1647 94),(R Z2593 u82 82),Z3926⟩,⟨(R u71 Z746 71),Z1905,Z2806,Z4071⟩,⟨(R u84 (R Z1019 u82 82) 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 (R u29 Z3118 29) 57),(R u84 (R Z1019 u82 82) 84)⟩⟩,⟨⟨Z284,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2418,Z3545⟩,⟨Z531,Z1752,Z2647,Z3954⟩,⟨Z790,(R u37 (R u7 Z1962 7) 37),(R u120 Z2893 120),Z4104⟩,⟨(R u18 Z1083 18),Z2254,(R u94 Z3200 94),(R u18 Z1083 18)⟩⟩,⟨⟨(R u71 Z321 71),Z1559,Z2468,Z3701⟩,⟨(R Z594 u74 74),Z1817,(R u37 Z2703 37),(R Z3978 u14 14)⟩,⟨(R u18 (R u1 Z814 1) 18),(R u120 Z2054 120),(R u121 Z2930 121),Z4122⟩,⟨(R u71 Z1163 71),(R u101 Z2304 101),Z3262,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1224 120),Z2361,Z3327⟩,⟨(R u71 Z370 71),(R Z1605 u93 93),(R u121 Z2529 121),Z3868⟩,⟨(R u7 Z716 7),(R u37 Z1880 37),Z2784,Z4041⟩,⟨(R u84 Z945 84),Z2154,(R u121 Z3037 121),Z4152⟩⟩,⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),Z1389,Z2388,Z3443⟩,⟨Z503,(R u101 (R u65 Z1703 65) 101),Z2613,Z3938⟩,⟨Z758,(R u37 Z1910 37),(R u120 Z2833 120),Z4077⟩,⟨Z1023,Z2201,(R u121 Z3136 121),Z1023⟩⟩,⟨⟨Z290,(R u94 Z1542 94),Z2430,Z3613⟩,⟨Z541,Z1756,(R u60 Z2661 60),(R Z3961 u14 14)⟩,⟨Z796,(R u101 (R u71 Z1988 71) 101),(R u120 Z2901 120),Z4108⟩,⟨Z1129,Z2262,Z3231,Z1129⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u29 Z1564 29),Z2483,Z3746⟩,⟨(R Z598 u74 74),(R (R Z1843 u44 44) u164 164),(R u37 Z2716 37),Z4004⟩,⟨(R u65 Z849 65),Z2059,(R u121 Z2934 121),Z4130⟩,⟨(R u71 Z1172 71),(R u101 Z2316 101),Z3294,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z1228 120),Z2367,Z3353⟩,⟨(R u10 (R u1 Z392 1) 10),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u18 Z2548 18),Z3906⟩,⟨(R u7 Z723 7),(R u101 Z1890 101),(R u120 Z2792 120),Z4045⟩,⟨(R u84 Z952 84),(R Z2166 u74 74),(R u121 Z3041 121),Z4160⟩⟩,⟨⟨(R u84 Z181 84),Z1393,Z2401,Z3471⟩,⟨(R Z515 u3 3),Z1724,(R (R Z2619 u59 59) u179 179),Z3945⟩,⟨Z775,(R u101 Z1933 101),(R u120 Z2839 120),Z4086⟩,⟨Z1050,Z2218,Z3158,Z1050⟩⟩,⟨⟨(R u7 Z304 7),(R u94 (R (R Z1551 u90 90) u93 93) 94),Z2439,Z3661⟩,⟨(R u10 Z547 10),Z1763,(R u120 Z2679 120),(R Z3968 u14 14)⟩,⟨Z800,Z2011,(R u120 Z2908 120),Z4114⟩,⟨(R u7 Z1139 7),(R Z2272 u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u29 Z1569 29),Z2487,Z3754⟩,⟨Z629,Z1852,(R u101 Z2745 101),Z4008⟩,⟨(R u26 (R u18 Z869 18) 26),(R u57 Z2076 57),(R u121 Z2938 121),Z4134⟩,⟨Z1184,Z2330,(R u120 Z3304 120),Z1184⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z1341,Z2371,Z3386⟩,⟨(R Z436 u74 74),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2589 u82 82),Z3919⟩,⟨(R u71 Z739 71),(R u101 Z1896 101),Z2796,Z4067⟩,⟨(R u84 Z1002 84),Z2170,(R u57 Z3111 57),(R u84 Z1002 84)⟩⟩,⟨⟨Z185,(R u84 Z1437 84),Z2409,Z3501⟩,⟨Z523,(R (R Z1737 u2 2) u33 33),Z2643,Z3950⟩,⟨(R Z780 u14 14),(R u101 Z1938 101),Z2858,Z4094⟩,⟨Z1076,Z2222,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1076⟩⟩,⟨⟨(R u7 Z316 7),(R u29 Z1555 29),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨Z577,(R (R Z1788 u3 3) u33 33),(R u120 (R u84 Z2686 84) 120),(R Z3972 u14 14)⟩,⟨Z804,(R u120 Z2049 120),(R u57 Z2923 57),Z4118⟩,⟨(R u7 Z1148 7),(R u37 Z2278 37),Z3258,(R u7 Z1148 7)⟩⟩,⟨⟨(R Z360 u136 136),Z1585,(R u57 Z2497 57),Z3813⟩,⟨(R (R Z651 u69 69) u93 93),Z1866,Z2762,Z4012⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),(R u121 Z2096 121),(R u121 Z2942 121),Z4140⟩,⟨(R u84 Z1209 84),Z2341,Z3317,(R u84 Z1209 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1220 84),Z2356,Z3323⟩,⟨(R u71 Z367 71),Z1598,(R u121 Z2519 121),Z3825⟩,⟨(R u7 Z710 7),(R u37 Z1873 37),(R u120 Z2780 120),Z4038⟩,⟨(R (R Z938 u3 3) u20 20),(R u10 Z2124 10),(R u121 Z2978 121),Z4147⟩⟩,⟨⟨Z141,Z1381,Z2379,Z3424⟩,⟨Z493,Z1657,Z2594,Z3928⟩,⟨(R u71 Z748 71),(R u37 Z1906 37),Z2824,Z4072⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 (R u29 Z3123 29) 57),(R u84 (R Z1020 u82 82) 84)⟩⟩,⟨⟨Z285,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2420,Z3547⟩,⟨Z535,Z1753,(R u60 Z2649 60),Z3955⟩,⟨Z791,(R u37 (R u7 Z1971 7) 37),(R u120 Z2894 120),Z4105⟩,⟨(R u18 Z1089 18),Z2256,(R u94 Z3204 94),(R u18 Z1089 18)⟩⟩,⟨⟨(R u71 Z327 71),Z1560,Z2472,Z3703⟩,⟨(R Z595 u74 74),Z1818,(R u37 Z2706 37),(R Z3979 u14 14)⟩,⟨(R u18 (R u1 Z817 1) 18),Z2055,(R u121 Z2931 121),Z4123⟩,⟨(R u71 Z1167 71),(R u101 Z2307 101),Z3263,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1225 84),Z2362,Z3328⟩,⟨Z386,Z1606,(R u121 Z2532 121),Z3896⟩,⟨(R u7 Z719 7),(R u37 Z1885 37),Z2786,Z4042⟩,⟨(R u84 Z947 84),Z2157,(R u121 Z3038 121),Z4153⟩⟩,⟨⟨Z178,Z1390,Z2389,Z3445⟩,⟨Z509,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u59 59) u179 179),(R Z3939 u14 14)⟩,⟨Z764,(R u37 Z1911 37),(R u120 Z2834 120),Z4078⟩,⟨(R u29 Z1028 29),Z2203,(R u121 Z3137 121),(R u29 Z1028 29)⟩⟩,⟨⟨Z293,(R u94 Z1546 94),Z2432,Z3635⟩,⟨Z544,Z1758,(R u120 Z2674 120),(R Z3963 u14 14)⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),(R u120 Z2902 120),Z4109⟩,⟨(R u7 Z1132 7),Z2264,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z1132 7)⟩⟩,⟨⟨Z334,(R u29 Z1565 29),Z2484,Z3749⟩,⟨Z599,(R (R Z1844 u44 44) u164 164),(R u37 Z2719 37),Z4005⟩,⟨(R u65 Z851 65),Z2064,(R u121 Z2935 121),Z4131⟩,⟨(R u71 Z1174 71),(R u101 Z2317 101),(R u120 Z3298 120),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1276 121),Z2368,Z3382⟩,⟨(R u10 (R u1 Z396 1) 10),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3910⟩,⟨(R u7 Z725 7),(R u101 Z1891 101),(R u120 Z2793 120),Z4048⟩,⟨Z958,(R Z2167 u74 74),Z3105,Z4161⟩⟩,⟨⟨Z182,(R u84 Z1425 84),Z2404,Z3488⟩,⟨(R Z519 u3 3),Z1726,(R (R Z2620 u59 59) u179 179),Z3947⟩,⟨Z776,(R u101 Z1934 101),(R u120 Z2841 120),Z4088⟩,⟨Z1056,Z2219,Z3166,Z1056⟩⟩,⟨⟨(R u7 Z306 7),(R u94 (R Z1552 u90 90) 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z551,Z1765,(R u120 (R u84 Z2680 84) 120),(R Z3969 u14 14)⟩,⟨Z801,Z2022,(R u120 Z2909 120),Z4115⟩,⟨(R u7 Z1141 7),(R Z2273 u124 124),Z3254,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1571,Z2488,Z3756⟩,⟨Z632,Z1855,Z2748,Z4009⟩,⟨(R u18 Z871 18),(R u57 Z2080 57),(R u121 Z2939 121),Z4135⟩,⟨Z1196,Z2332,(R u120 Z3305 120),Z1196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1358,Z2372,Z3388⟩,⟨(R u26 (R u10 Z443 10) 26),(R u94 Z1634 94),(R Z2590 u82 82),Z3920⟩,⟨(R u71 Z740 71),(R u101 Z1898 101),Z2797,Z4068⟩,⟨(R u84 Z1004 84),Z2181,(R u57 (R u29 Z3112 29) 57),(R u84 Z1004 84)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z1443 u90 90) u124 124),Z2411,Z3505⟩,⟨Z525,Z1749,Z2644,Z3951⟩,⟨Z785,(R u101 Z1939 101),(R u120 Z2888 120),Z4100⟩,⟨(R u18 Z1077 18),Z2250,(R (R (R Z3183 u30 30) u58 58) u190 190),(R u18 Z1077 18)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u29 Z1556 29),Z2462,Z3670⟩,⟨Z579,Z1799,(R u84 Z2689 84),(R Z3973 u14 14)⟩,⟨Z805,Z2050,(R u57 Z2924 57),Z4119⟩,⟨(R u7 Z1149 7),(R u37 Z2281 37),Z3259,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1586,(R u57 Z2499 57),Z3820⟩,⟨(R u94 Z681 94),Z1867,Z2770,Z4015⟩,⟨Z917,(R u121 Z2100 121),(R u121 Z2943 121),Z4141⟩,⟨(R u120 Z1212 120),Z2343,Z3319,(R u120 Z1212 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
