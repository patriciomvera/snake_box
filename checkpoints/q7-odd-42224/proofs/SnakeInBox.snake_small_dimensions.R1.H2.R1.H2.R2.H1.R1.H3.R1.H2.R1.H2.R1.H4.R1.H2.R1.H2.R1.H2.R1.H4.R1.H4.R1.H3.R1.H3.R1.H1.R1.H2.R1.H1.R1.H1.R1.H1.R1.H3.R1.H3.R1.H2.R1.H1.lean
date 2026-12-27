import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2305203 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (lf 11476983971) (lf 35738289143840) (lf 486445941139456036)) (node (node (lf 95118293049477) (lf 1409159) (lf 95118293049477) (lf 95118293049477)) (lf 468400752277372964) (lf 8560262142083443769540) (lf 132506789388457)) (node (node (lf 47832447049751) (lf 1409103) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 8855378520966094717072) (lf 508967238281003056)) (node (node (lf 4228128799) (lf 15435874383) (lf 4228128799) (lf 4228128799)) (lf 9076626847213796245654) (lf 6241869851) (lf 17114816731))) (node (node (node (lf 1409359877) (lf 3195197) (lf 1409359877) (lf 1409359877)) (lf 95119098552483) (lf 1153027619828400288) (lf 61029808365639)) (node (node (lf 1695903) (lf 11543969816) (lf 1695903) (lf 1695903)) (lf 8560081976655523119240) (lf 1794255) (lf 16040943787)) (node (node (lf 18143619768329) (lf 125356405981236) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827497320592) (lf 14497235140) (lf 974947)) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (lf 4228358171) (lf 53332690001951) (lf 141304358887615))) (node (node (node (lf 1630343) (lf 3293515) (lf 1630343) (lf 1630343)) (lf 8412526040113757855906) (lf 13490495621) (lf 9076870068535266394278)) (node (node (lf 11879456905) (lf 98966515908636) (lf 11879456905) (lf 11879456905)) (lf 1062946280693858444) (lf 14027432077) (lf 132507057627309)) (node (node (lf 7969822190145161576584) (lf 109964048269376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 819754100241744018) (lf 119311441649815) (lf 1859795)) (node (lf 53330676293657) (lf 8523358271) (lf 53332690051105) (lf 17248952513))) (node (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707747) (lf 40136939708425) (lf 7584161893)) (node (node (lf 29138736029715) (lf 105564391079976) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 62128917192781) (lf 110621361574202983892762670)) (node (node (lf 51129237069845) (lf 16107724912) (lf 51129237069845) (lf 51129237069845)) (lf 65425170161703) (lf 6510288921) (lf 17114783959)) (node (lf 123705863905425) (lf 140200686117039) (lf 7181475939) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (lf 8338730055520019054755) (lf 106115691389105) (lf 130307497681093)) (node (node (lf 253969) (lf 1597575) (lf 253969) (lf 253969)) (lf 97318121824421) (lf 8560262142083443769480) (lf 1080992019110232232)) (node (node (lf 100615582834835) (lf 15302230116) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 5839151123) (lf 141303419363565)) (node (node (lf 4228112407) (lf 17046683727) (lf 4228112407) (lf 4228112407)) (lf 101717107974313) (lf 14967070875) (lf 2097402))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (lf 125905692565667) (lf 1859779) (lf 4353927054535982596134)) (node (node (lf 1140957193) (lf 13087473688) (lf 1140957193) (lf 1140957193)) (lf 1400875) (lf 1925339) (lf 62129722662989)) (node (node (lf 396330512580509704) (lf 105565330604086) (lf 396330512580509704) (lf 396330512580509704)) (lf 3557187619) (lf 52232775720983) (lf 1007667)) (node (node (lf 53328528793629) (lf 139654083887216) (lf 53328528793629) (lf 53328528793629)) (lf 549473243426537498) (lf 105784551419033653416149022) (lf 9445881521099734106302))) (node (node (node (lf 40133852209157) (lf 3227987) (lf 40133852209157) (lf 40133852209157)) (lf 8412526040113757855876) (lf 15369543813) (lf 9076870067985174806694)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (lf 4228259887) (lf 1695823) (lf 15906480301)) (node (node (lf 6107144219) (lf 123158187999296) (lf 6107144219) (lf 6107144219)) (lf 32988906012708) (lf 9076770979996205891734) (lf 2023543)) (node (lf 87046201075363972919820304) (lf 69823350956079) (lf 436900847076180000) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 3162479) (lf 110511187435657) (lf 110511187435657)) (lf 127005875314855) (lf 3246987285079943315464) (lf 7047258153)) (node (node (lf 29138736029701) (lf 13892911144) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715651750) (lf 62127843385361) (lf 140203907735727)) (node (node (lf 51131384569877) (lf 117661166649416) (lf 51131384569877) (lf 51131384569877)) (lf 531454995955236886) (lf 14564384921) (lf 16577650871)) (node (lf 8265006124671624773776) (lf 864796144030826654) (lf 13060772241828668530722) (lf 3211535)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (lf 55528894275619) (lf 141300197695665) (lf 1062977070778040516)) (node (node (lf 1216014783430770704) (lf 14362402902) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 101716168335497) (lf 745551) (lf 7315742819)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833321) (lf 1794259) (lf 141303419314353)) (node (node (lf 10805829787) (lf 126458199326806) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 53332555816989) (lf 69827243663423))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (lf 125905692598437) (lf 55530236715013) (lf 131407277777123)) (node (node (lf 3288604689) (lf 117657945423896) (lf 3288604689) (lf 3288604689)) (lf 128654538801323) (lf 6241787981) (lf 16175177963)) (node (node (lf 119307817394327) (lf 13893025846) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 52232641372183) (lf 549504032302579762)) (node (lf 18143888220177) (lf 4362575901) (lf 140202833862815) (lf 9408965512754617893054))) (node (node (node (lf 40134926016521) (lf 3342685) (lf 40134926016521) (lf 40134926016521)) (lf 30239724216359) (lf 1468220762757857351) (lf 57731273498697)) (node (node (lf 5570207763) (lf 123155772080156) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 909391) (lf 69826572574827)) (node (node (lf 120407194837147) (lf 139650862661696) (lf 120407194837147) (lf 120407194837147)) (lf 101716973740197) (lf 53332287348809) (lf 974903)) (node (lf 123705863954585) (lf 8523341879) (lf 141302345441441) (lf 3260675))) (node (node (node (lf 7379454313395251101828) (lf 3309935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6715398561535624495238) (lf 3837319128084159954952) (lf 7047028777)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 123709085556937) (lf 9372026984762365821102)) (node (node (lf 87971467575436) (lf 131954818023496) (lf 87971467575436) (lf 87971467575436)) (lf 105015642841255) (lf 15101272265) (lf 8523833435)) (node (lf 2885984291) (lf 1144019320927797406) (lf 15772475619) (lf 3326223)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (lf 55528894275589) (lf 1153027620231119024) (lf 1062977070777794724)) (node (node (lf 1695889) (lf 16107233392) (lf 1695889) (lf 1695889)) (lf 128104447385737) (lf 1695949) (lf 4501501009324950700074)) (node (node (lf 7895918115861830975622) (lf 12080242740) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751733905) (lf 14698569875) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 53332690034775) (lf 572024230804963390))) (node (node (node (lf 882795696314450053) (lf 3162443) (lf 882795696314450053) (lf 882795696314450053)) (lf 99517413499013) (lf 13758963909) (lf 131407143526567)) (node (node (lf 10805715085) (lf 131951596797976) (lf 10805715085) (lf 10805715085)) (lf 792728653582860428) (lf 7315497029) (lf 16175177957)) (node (node (lf 828750302635278472) (lf 126456051843126) (lf 828750302635278472) (lf 828750302635278472)) (lf 12148170915) (lf 4353854988144777674774) (lf 2023603)) (node (lf 53328528777233) (lf 1564735) (lf 8265145767599913156766) (lf 141304358904033))) (node (node (node (lf 9740205152083120300036) (lf 3318163) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56628540203047) (lf 7896134315035445444742) (lf 62129454243881)) (node (node (lf 12013756563) (lf 139648446742556) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 1958095) (lf 69826438324327)) (node (node (lf 119857371906203) (lf 14362894422) (lf 119857371906203) (lf 119857371906203)) (lf 12148162724) (lf 48934106505241) (lf 7986798679)) (node (lf 123705863938201) (lf 69823216672799) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (lf 26940786663461) (lf 119311039013061) (lf 132506789404873)) (node (node (lf 30238650343447) (lf 12215222326) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446929) (lf 123709085524113) (lf 62129856946225)) (node (node (lf 10738704524) (lf 15033172047) (lf 10738704524) (lf 10738704524)) (lf 135802505322647) (lf 1008925627905540248) (lf 2089211)) (node (lf 11208532131) (lf 35738356162593) (lf 1876069) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (lf 12013854883) (lf 292768064666468384) (lf 468429893160960036)) (node (node (lf 112710479093893) (lf 12080701492) (lf 112710479093893) (lf 112710479093893)) (lf 468396903785332744) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 10256632915856673923090) (lf 1695916) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 106114751783085) (lf 8855446076609906966672) (lf 4169459615997977296944)) (node (node (lf 6375612447) (lf 15436734566) (lf 6375612447) (lf 6375612447)) (lf 9076653869361651826838) (lf 8255168603) (lf 17249034477))) (node (node (node (lf 2483101701) (lf 3277117) (lf 2483101701) (lf 2483101701)) (lf 99517145063587) (lf 1614019) (lf 56631493189671)) (node (node (lf 1695919) (lf 98966247473176) (lf 1695919) (lf 1695919)) (lf 8560118005452542083208) (lf 1925327) (lf 9224444023324234498218)) (node (node (lf 48929945346057) (lf 126455917625396) (lf 48929945346057) (lf 48929945346057)) (lf 1466419) (lf 1720516) (lf 974899)) (node (node (lf 14966841503) (lf 139653278580836) (lf 14966841503) (lf 14966841503)) (lf 279256165601591322) (lf 69825498701855) (lf 140204578824415))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (lf 8412490009117514285188) (lf 125907571875973) (lf 8781695141208057757862)) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (lf 1433647) (lf 15906480325) (lf 15906676941)) (node (node (lf 972878685320454280) (lf 12885549120) (lf 972878685320454280) (lf 972878685320454280)) (lf 1482805) (lf 9076798002144061571270) (lf 1859763)) (node (lf 53330676293649) (lf 35738356211759) (lf 53332689952801) (lf 17248821441))) (node (node (node (lf 110511187370117) (lf 3244397) (lf 110511187370117) (lf 110511187370117)) (lf 127004935774371) (lf 44535120453641) (lf 62129454227529)) (node (node (lf 29139004465171) (lf 13087604776) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 53331750395921) (lf 132507192090855)) (node (node (lf 33537319477269) (lf 17047249022) (lf 33537319477269) (lf 33537319477269)) (lf 279253416822489110) (lf 5973286937) (lf 17114783927)) (node (lf 123708011454617) (lf 140200686117023) (lf 6778806307) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 141300197744825) (lf 130307766132933)) (node (node (lf 647185) (lf 13422878792) (lf 647185) (lf 647185)) (lf 92919941079177) (lf 647245) (lf 1080992018976014504)) (node (node (lf 118207768879251) (lf 15436447846) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 6107586579) (lf 141303419363561)) (node (node (lf 6375596055) (lf 17047347326) (lf 6375596055) (lf 6375596055)) (lf 101717107974297) (lf 14698569883) (lf 2048236))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (lf 125906229436579) (lf 1613893) (lf 4353900032388126785574)) (node (node (lf 2214731785) (lf 109961363914776) (lf 2214731785) (lf 2214731785)) (lf 1342130966160039970) (lf 1053962173398220994) (lf 1639371844329750604)) (node (node (lf 396334361072549896) (lf 13087719478) (lf 396334361072549896) (lf 396334361072549896)) (lf 3557187603) (lf 52232641470535) (lf 811091)) (node (lf 35736342749209) (lf 549472143243821082) (lf 105785658223678075989245982) (lf 9445881521099733975230))) (node (node (node (lf 40134925950981) (lf 3277139) (lf 40134925950981) (lf 40134925950981)) (lf 1368103) (lf 8412634141899923931268) (lf 1908841)) (node (node (lf 1204243) (lf 10469629980) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 663631) (lf 8855504637150434525356)) (node (node (lf 6107127827) (lf 125357211287616) (lf 6107127827) (lf 6107127827)) (lf 32988906012692) (lf 9076798002144061472918) (lf 1040503)) (node (lf 88521357631641) (lf 69823350956063) (lf 436900847076114464) (lf 3195139))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (lf 100617059360931) (lf 3837283095438648967176) (lf 7584161865)) (node (node (lf 29139004465157) (lf 117659019165736) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 62128917192721) (lf 140203773485287)) (node (node (lf 3394471143134332141588) (lf 123158724870216) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 531458844581478422) (lf 123709622509769) (lf 1144050110474928310)) (node (lf 8265006124671624741008) (lf 1144019871287656622) (lf 15504023779) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 141300197695649) (lf 1062977070778040484)) (node (node (lf 1187975) (lf 15033491552) (lf 1187975) (lf 1187975)) (lf 97318121808009) (lf 876623) (lf 7449960547)) (node (node (lf 118209782145171) (lf 105565196386356) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766673) (lf 1728659) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 106115288703145) (lf 53332555702301) (lf 69826438225983))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (lf 99517145063557) (lf 1459208065542299652) (lf 128108608643239)) (node (node (lf 5436088337) (lf 123155503644696) (lf 5436088337) (lf 5436088337)) (lf 128654538793122) (lf 7315529805) (lf 15906726117)) (node (node (lf 119307280507017) (lf 117659958689846) (lf 119307280507017) (lf 119307280507017)) (lf 417827) (lf 4353854988144777773126) (lf 2056439)) (node (lf 35736342732825) (lf 4094074909) (lf 140202699612375) (lf 17249067249))) (node (node (node (lf 40134926082057) (lf 3244383) (lf 40134926082057) (lf 40134926082057)) (lf 56628003282983) (lf 1468229558850879559) (lf 57731273498665)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 1712335) (lf 69826572574823)) (node (node (lf 120407060603027) (lf 13423370312) (lf 120407060603027) (lf 120407060603027)) (lf 101167217918116) (lf 6510288983) (lf 8523800679)) (node (lf 123708011454623) (lf 8523341871) (lf 1153045214564909264) (lf 3285391))) (node (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (lf 8486285992611741450374) (lf 114912455614661) (lf 132506789404901)) (node (node (lf 17044108140563) (lf 131952670539816) (lf 17044108140563) (lf 17044108140563)) (lf 35737416572945) (lf 132505178579145) (lf 9372022478413690945710)) (node (node (lf 10738704538) (lf 139651399532616) (lf 10738704538) (lf 10738704538)) (lf 105015642841239) (lf 15101272217) (lf 1040507)) (node (lf 3422855203) (lf 1581121) (lf 15504007331) (lf 3178773)))) (node (node (node (node (lf 873787397950718084) (lf 3178801) (lf 873787397950718084) (lf 873787397950718084)) (lf 10773132748219717271556) (lf 1153027620231119008) (lf 1892455)) (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 128104984289417) (lf 1679555) (lf 16040960235)) (node (node (lf 1253401) (lf 13893009460) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 14564352197) (lf 9445818464106941382832)) (node (node (lf 12819095707) (lf 131956428636256) (lf 12819095707) (lf 12819095707)) (lf 864792845495992472) (lf 69825498701915) (lf 572024230268092478))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (lf 125906229502117) (lf 125907840344261) (lf 127008828350631)) (node (node (lf 11879456909) (lf 139648178307096) (lf 11879456909) (lf 11879456909)) (lf 1062946280693907620) (lf 5167947789) (lf 132507057823917)) (node (node (lf 972865490711134344) (lf 131953610063926) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148170899) (lf 4353854987594686316566) (lf 2056419)) (node (lf 53330676293661) (lf 4362592311) (lf 9371954918371161129118) (lf 141304358904001))) (node (node (node (lf 84122371432581) (lf 3342687) (lf 84122371432581) (lf 84122371432581)) (lf 10846928735012546469922) (lf 8486430125394151096454) (lf 7047274569)) (node (node (lf 14161240211) (lf 11544100904) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 1712209) (lf 69826438291503)) (node (node (lf 119857371898002) (lf 15033983072) (lf 119857371898002) (lf 119857371898002)) (lf 12349513892) (lf 5973401625) (lf 7986798647)) (node (lf 106113677893777) (lf 106115691372719) (lf 9445746397715736690848) (lf 3178761))) (node (node (node (lf 112709673787525) (lf 10201653272) (lf 112709673787525) (lf 112709673787525)) (lf 22542605918217) (lf 128107668906181) (lf 132506789404841)) (node (node (lf 47830836387863) (lf 12886310976) (lf 47830836387863) (lf 47830836387863)) (lf 11215908654132681310224) (lf 132505178546321) (lf 62129856716849)) (node (node (lf 1302559) (lf 15034081376) (lf 1302559) (lf 1302559)) (lf 7010591510958326464662) (lf 1794139) (lf 2056427)) (node (lf 11476967587) (lf 35738221944865) (lf 59930162520101) (lf 3277079))))) (node (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (lf 12013887651) (lf 35738289045536) (lf 486444291670442020)) (node (node (lf 112711552966797) (lf 12214919222) (lf 112711552966797) (lf 112711552966797)) (lf 468400752277372936) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 10256777031044749778962) (lf 14362706006) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132503030849709) (lf 1728595) (lf 508967238012370992)) (node (node (lf 2080595991) (lf 16107044943) (lf 2080595991) (lf 2080595991)) (lf 9076653868811560468630) (lf 6376087579) (lf 17181917420))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (lf 125905424130211) (lf 1630403) (lf 61029808136231)) (node (node (lf 927837191354318982) (lf 100065759117336) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123400) (lf 1794243) (lf 1941613)) (node (node (lf 18143619751945) (lf 131953475846196) (lf 18143619751945) (lf 18143619751945)) (lf 3691421747) (lf 1769668) (lf 1007715)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 549473243426603050) (lf 69825364451415) (lf 140203773386943))) (node (node (node (lf 22541129293829) (lf 3178833) (lf 22541129293829) (lf 22541129293829)) (lf 8412526037914533249156) (lf 15369609413) (lf 9076843046387410583718)) (node (node (lf 11879587985) (lf 105563585773596) (lf 11879587985) (lf 11879587985)) (lf 3288719403) (lf 13758931085) (lf 15906676909)) (node (node (lf 1269787) (lf 13893107776) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 8191327264458147414166) (lf 1728691)) (node (lf 87045020344130017658339344) (lf 35738356211743) (lf 53332555735073) (lf 1157564758318907584))) (node (node (node (lf 110512261111941) (lf 3309933) (lf 110512261111941) (lf 110512261111941)) (lf 100617059377319) (lf 44535120437257) (lf 62129454227497)) (node (node (lf 15944596496389) (lf 109962437656616) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 51129505521685) (lf 13422420040) (lf 51129505521685) (lf 51129505521685)) (lf 531458844581576742) (lf 15101272279) (lf 16577781975)) (node (lf 123708011454609) (lf 140200551833775) (lf 7181492323) (lf 3326221)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 141300197744817) (lf 130307766132901)) (node (node (lf 647199) (lf 1105999) (lf 647199) (lf 647199)) (lf 128104447402149) (lf 745549) (lf 1925227)) (node (node (lf 100615985504407) (lf 16107536496) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 1522266157846519826) (lf 141303419363537)) (node (node (lf 6375858207) (lf 123159664394326) (lf 6375858207) (lf 6375858207)) (lf 106115288719529) (lf 16846119067) (lf 2097388))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 55530505183301) (lf 4353927054535982366758)) (node (node (lf 3288473609) (lf 10201194520) (lf 3288473609) (lf 3288473609)) (lf 96218878664867) (lf 1679437) (lf 1639370194860933196)) (node (node (lf 396334361072533512) (lf 109963377180726) (lf 396334361072533512) (lf 396334361072533512)) (lf 450611) (lf 52232641470487) (lf 811059)) (node (lf 53328528793625) (lf 549473242755448858) (lf 140202833862875) (lf 9445881521099197104318))) (node (node (node (lf 22541666230281) (lf 3178845) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546787) (lf 1630279) (lf 62129454243941)) (node (node (lf 1543675923) (lf 13892812828) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 647239) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 126456722931776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140413874196) (lf 9076798001593970114710) (lf 974951)) (node (lf 106113677910173) (lf 4228309039) (lf 436900846807679008) (lf 3227907))) (node (node (node (lf 110512261243017) (lf 3244399) (lf 110512261243017) (lf 110512261243017)) (lf 127005875298467) (lf 3837319124235667931144) (lf 7584161833)) (node (node (lf 10182728842672787832836) (lf 123156577386536) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416622121) (lf 101553310987325458780586000) (lf 140203773452463)) (node (node (lf 3394471143134332141580) (lf 125357748158536) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 105015777091763) (lf 123709622509721) (lf 2056315)) (node (lf 1335331) (lf 1144019871287656606) (lf 15772459235) (lf 3260687)))) (node (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (lf 55528894308389) (lf 141300197630113) (lf 1044961022799544484)) (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (lf 128104984289445) (lf 876635) (lf 8255299691)) (node (node (lf 118209782210711) (lf 13087703092) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607917) (lf 14698602707) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 139652339056726) (lf 12819112095) (lf 12819112095)) (lf 106115288703129) (lf 1567303803656044572) (lf 572024230805094494))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (lf 125906229469349) (lf 11953940561512800755716) (lf 131407277777063)) (node (node (lf 5436219409) (lf 125354526933016) (lf 5436219409) (lf 5436219409)) (lf 130304007577741) (lf 5436448781) (lf 130307900350637)) (node (node (lf 119307817394313) (lf 123157516910646) (lf 119307817394313) (lf 119307817394313)) (lf 417811) (lf 4353854988144777773078) (lf 2023651)) (node (lf 53328528777241) (lf 35738221977629) (lf 140202699612319) (lf 17249067233))) (node (node (node (lf 9740061028098951421956) (lf 3277151) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 56628540153895) (lf 1468229559387799623) (lf 7584161895)) (node (node (lf 5570224147) (lf 126454307012636) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 1695943) (lf 62129856897071)) (node (node (lf 120407194820755) (lf 1597519) (lf 120407194820755) (lf 120407194820755)) (lf 12349513906) (lf 53332287348761) (lf 8523800663)) (node (lf 88521223381137) (lf 8523341855) (lf 1013431976446263456) (lf 3293443))) (node (node (node (lf 1207006482650996740) (lf 3252619) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8486322024707295297670) (lf 119310502125765) (lf 128108608659657)) (node (node (lf 30238247673875) (lf 139649252048936) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446953) (lf 114912724066449) (lf 1974385)) (node (node (lf 87971467575436) (lf 14362001487) (lf 87971467575436) (lf 87971467575436)) (lf 100617327796375) (lf 14564270233) (lf 1007723)) (node (lf 6644080675) (lf 35738356260913) (lf 15772442787) (lf 3227925)))) (node (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (lf 10773348921001831055364) (lf 1153027620231053472) (lf 61029942616103)) (node (node (lf 1433735) (lf 85772107743256) (lf 1433735) (lf 1433735)) (lf 6789194545579406164104) (lf 1794253) (lf 15906726115)) (node (node (lf 18143619768341) (lf 117659824472116) (lf 18143619768341) (lf 18143619768341)) (lf 132503030800529) (lf 14497235140) (lf 9445818463007429755056)) (node (node (lf 14966579355) (lf 139653010145376) (lf 14966579355) (lf 14966579355)) (lf 864792845495894168) (lf 53332690034719) (lf 572022031244836926))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (lf 125905692565637) (lf 112713432342661) (lf 131407143297191)) (node (node (lf 14026940557) (lf 92369446043676) (lf 14026940557) (lf 14026940557)) (lf 8707655931444491223180) (lf 7315628109) (lf 16175177933)) (node (node (lf 972878685320454294) (lf 139650191573046) (lf 972878685320454294) (lf 972878685320454294)) (lf 12282388643) (lf 135804653084887) (lf 2056403)) (node (lf 35736342700049) (lf 4362592303) (lf 1843297) (lf 141304358772929))) (node (node (node (lf 92918464454789) (lf 3309923) (lf 92918464454789) (lf 92918464454789)) (lf 10847144907794660253730) (lf 8486466157489704943750) (lf 7047274537)) (node (node (lf 945853788618670227) (lf 98967321215016) (lf 945853788618670227) (lf 945853788618670227)) (lf 11745452199) (lf 53331750395977) (lf 110620845065368920025317422)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 6510288969) (lf 7986667575)) (node (lf 123708011454621) (lf 106115691372703) (lf 1859683) (lf 3211529))) (node (node (node (lf 95118293082253) (lf 10470088732) (lf 95118293082253) (lf 95118293082253)) (lf 26940786663433) (lf 119310502109321) (lf 128108608430249)) (node (node (lf 47832447000599) (lf 1597612) (lf 47832447000599) (lf 47832447000599)) (lf 11216124826914795094032) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 2214846491) (lf 15301640271) (lf 2214846491) (lf 2214846491)) (lf 9076653869361651925158) (lf 6376104027) (lf 2056411)) (node (lf 12013838499) (lf 292768064666468384) (lf 59930162274341) (lf 3326231))))) (node (node (node (node (node (lf 141839281831940) (lf 3178789) (lf 141839281831940) (lf 141839281831940)) (lf 15235113123) (lf 35738154827808) (lf 486445941139210276)) (node (node (lf 918828891648401540) (lf 12886007872) (lf 918828891648401540) (lf 918828891648401540)) (lf 468400752277356552) (lf 8560262138234951729288) (lf 1080992019110461640)) (node (node (lf 10256777044239291965458) (lf 15033794656) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 106114751783081) (lf 6107619411) (lf 508966138500743216)) (node (node (lf 6375596059) (lf 16107823216) (lf 6375596059) (lf 6375596059)) (lf 106115288719541) (lf 4501428942933745877018) (lf 17181917420))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (lf 99517413499043) (lf 1728707) (lf 4353927054535982596166)) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (lf 8560118009301034107016) (lf 1925315) (lf 62129722712165)) (node (node (lf 396334361072549908) (lf 139650057355316) (lf 396334361072549908) (lf 396334361072549908)) (lf 434227) (lf 1761367) (lf 1007699)) (node (node (lf 35736342749213) (lf 139653412798566) (lf 35736342749213) (lf 35736342749213)) (lf 549473243426603034) (lf 69825364418591) (lf 9445881521099734106334))) (node (node (node (lf 22541666164741) (lf 3342673) (lf 22541666164741) (lf 22541666164741)) (lf 8412526040113556504708) (lf 13758931077) (lf 9076870068535266164902)) (node (node (lf 14027071633) (lf 13087506460) (lf 14027071633) (lf 14027071633)) (lf 3288719399) (lf 15906480269) (lf 130307497500845)) (node (node (lf 1946378259) (lf 117660629778496) (lf 1946378259) (lf 1946378259)) (lf 33538661720085) (lf 9076798002144061571222) (lf 1126035161941164210)) (node (lf 87046200935750735069642768) (lf 69823350956087) (lf 436900847076180048) (lf 3162371))) (node (node (node (lf 92919001391241) (lf 3342701) (lf 92919001391241) (lf 92919001391241)) (lf 127005338443943) (lf 3837319128084159971396) (lf 7047258185)) (node (node (lf 29139004497941) (lf 11274936360) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 53331750363153) (lf 132507192058031)) (node (node (lf 51131384602653) (lf 13893173320) (lf 51131384602653) (lf 51131384602653)) (lf 531458844581576726) (lf 14564384969) (lf 16577781943)) (node (lf 8264866511433774596240) (lf 140200551833759) (lf 6913024035) (lf 3162383)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (lf 55528088969251) (lf 141300197744801) (lf 130307497435301)) (node (node (lf 647215) (lf 1695879) (lf 647215) (lf 647215)) (lf 97318121824393) (lf 876621) (lf 7449976939)) (node (node (lf 118209782161559) (lf 17047060606) (lf 118209782161559) (lf 118209782161559)) (lf 97318390276241) (lf 1761491) (lf 141303419363505)) (node (node (lf 3468267126628559306774) (lf 125358687682646) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115288719513) (lf 1126021967331868826) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 42336097181701) (lf 4353927053985891008550)) (node (node (lf 5435957257) (lf 13892780056) (lf 5435957257) (lf 5435957257)) (lf 129204227498147) (lf 5436448837) (lf 132507057873125)) (node (node (lf 88520954929289) (lf 12214460470) (lf 88520954929289) (lf 88520954929289)) (lf 3691405347) (lf 47834326425623) (lf 679987)) (node (lf 53330676293663) (lf 4362575925) (lf 140202833862871) (lf 9445881518900173848766))) (node (node (node (lf 40133852274697) (lf 3195229) (lf 40133852274697) (lf 40133852274697)) (lf 56627600613411) (lf 56630687899719) (lf 7047274597)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 778319) (lf 62129856929895)) (node (node (lf 87421711769747) (lf 131954281152576) (lf 87421711769747) (lf 87421711769747)) (lf 32988905898004) (lf 1777753) (lf 974935)) (node (lf 106113677910169) (lf 4228309023) (lf 436899747296051232) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 127005875364007) (lf 3837319128084159971336) (lf 62129453998121)) (node (node (lf 10182836931262867980292) (lf 125355600674856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 8855513644349823500462)) (node (node (lf 3394471143134332092428) (lf 126457259802696) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 105015777091735) (lf 119311441666201) (lf 8523833451)) (node (lf 2617548835) (lf 1144019871287591070) (lf 15369789603) (lf 3293455)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 869299194036617376) (lf 1062975421309026468)) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (lf 128105521160357) (lf 1486246157188972620) (lf 7449960491)) (node (node (lf 6715326495144419672198) (lf 109963242962996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 132503030833297) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 14966595743) (lf 125359358771296) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 1826911) (lf 572024230805094462))) (node (node (node (lf 13221798021) (lf 3342663) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 1459221259950268420) (lf 131407143526599)) (node (node (lf 2951695242168969035784) (lf 126454038577176) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 130303739076749) (lf 6241755205) (lf 15906726061)) (node (node (lf 119309428072601) (lf 125356540198966) (lf 119309428072601) (lf 119309428072601)) (lf 12282405043) (lf 4353827965996922093590) (lf 2023635)) (node (lf 35736342732817) (lf 1423172670715232284) (lf 140202699579551) (lf 17249067201))) (node (node (node (lf 9740205143287027277828) (lf 3293535) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56628540137507) (lf 127008023060679) (lf 62129454243913)) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1827023) (lf 69826572574767)) (node (node (lf 86871888846994) (lf 1695939) (lf 86871888846994) (lf 86871888846994)) (lf 101167217918116) (lf 5973401673) (lf 8523800631)) (node (lf 106113677893785) (lf 69823216672815) (lf 1153045214564909216) (lf 3326211))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (lf 1384489) (lf 128107668906183) (lf 128108608659625)) (node (node (lf 47830433718291) (lf 12081004596) (lf 47830433718291) (lf 47830433718291)) (lf 62125695639569) (lf 132506252353737) (lf 62129856946257)) (node (node (lf 10537353356) (lf 14362992726) (lf 10537353356) (lf 10537353356)) (lf 105015642742935) (lf 123709622395033) (lf 1007707)) (node (lf 2886000675) (lf 35738356260897) (lf 8634112179769926238370) (lf 3211543)))) (node (node (node (node (lf 872488965) (lf 3326257) (lf 872488965) (lf 872488965)) (lf 10773348927598900822020) (lf 9445602264933327044768) (lf 57731273252903)) (node (node (lf 1433759) (lf 92369177608216) (lf 1433759) (lf 1433759)) (lf 8560118009301034123428) (lf 1925325) (lf 15906726059)) (node (node (lf 13745439023113) (lf 123157382692916) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607889) (lf 1769682) (lf 1007735)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 864792845361676440) (lf 69825498701911) (lf 141304358887647))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (lf 125906229436549) (lf 15369576645) (lf 9076870068535266394310)) (node (node (lf 10805715081) (lf 11544002588) (lf 10805715081) (lf 10805715081)) (lf 1062946280693907596) (lf 15906513101) (lf 16175177901)) (node (node (lf 972878684850667656) (lf 13087801408) (lf 972878684850667656) (lf 972878684850667656)) (lf 12282388627) (lf 122610110881943) (lf 2056371)) (node (lf 53328528744465) (lf 4362592287) (lf 53332690051153) (lf 17248952545))) (node (node (node (lf 110510650499205) (lf 3178861) (lf 110510650499205) (lf 110510650499205)) (lf 10847144912193109418018) (lf 1646665) (lf 57731273269289)) (node (node (lf 15944596496403) (lf 100066832859176) (lf 15944596496403) (lf 15944596496403)) (lf 12819226795) (lf 62127843418185) (lf 110621361578709332567638062)) (node (node (lf 18143888236565) (lf 15436636262) (lf 18143888236565) (lf 18143888236565)) (lf 34638307581975) (lf 53332287234073) (lf 17114783975)) (node (lf 106113677861009) (lf 140200686117047) (lf 6913040483) (lf 3227913))) (node (node (node (lf 112711552868493) (lf 11275395112) (lf 112711552868493) (lf 112711552868493)) (lf 26940786647049) (lf 128107668906121) (lf 132506789388489)) (node (node (lf 47832446984211) (lf 13423181896) (lf 47832446984211) (lf 47832446984211)) (lf 11216124835161333678096) (lf 8265082710607389065360) (lf 508967238281003088)) (node (node (lf 2214846487) (lf 15302516836) (lf 2214846487) (lf 2214846487)) (lf 9076653869361651925142) (lf 6241869907) (lf 17114816747)) (node (lf 15235063971) (lf 35738289143856) (lf 486445941139456068) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2305203 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151a5c7c5eb16f52e3607885970a8d2e2e03582a49713141c2cc8532970f01f40ea8178970b21dc3e38006905721d44154b83858e1c025c0c26916ff01b41524b7d81e214da3efc8750fbd2dee3af86e50c7d2de63af85f30e8d292e1c68a4a96ef0c3420c4b758d7e0b025b9c5230a4a143c2bc4b7187260d6a421c843092d2dbe10a8665050d2db6352878a96d70c9c1d7834a96d30c941b44b678e6e14725b2c0e716610a461bf829107092d8e2878b618ace147a5afc5710a492d76273846e832b0e041bf82e303292d6e1dd840096b30dec145835696af14845aac74506b12d4e3a0864896a30cdc1ac4b4f86ae1d142904b4d84160a725a5c73306f92d260368486968f17942f389ca9683010c5a04b4581f203d44ea4b43842a27325a0c24b05092cfe1308a12967b03f43ae83669677113c3154b3986260c0c0524b378a6211ba4e2c2fb138a024259ac55f16292c1e2af8b06950b1de44c58963150a1cf4599c4450a452cc61d9834a8fd31fa40484afd8ef2262c4b18a8515fa1e32597c44f165b177c313431f8aea0c7a595c21515752ca639e8522964f06740ad4b2384aa2c8a592c6c915e92c8e19683bb0ea20d92590c2d705612c7e134837c963b06ec2034b1b846a0e4c1a94b1984760d6258bc6730c252c5627285ce962708b44874b1182260e024edc3b113b52c3e3a8893c907b20f424b49db8366100241cc49713b620e2586c10f0a912bae06b8aea9617043c1bf4b0987720df2583c1b5160b014c0964b038e9a269a580c15b02e52bfe33b861295fb1b244874afb825e0a7257cc6c90f190c7e3bc896313162a1439e831e95ef09841be483f888a185a3e9c4970fa620fa57ac08505812bce12883cd06c92bc612a862a95df1cf421c85670a392bb616e820105652bae0cc815a95d3014c2b1812895cf110c30a4ae58e4a18024fcc1d113f12b8e3378ae189ca11ba56fc10f07012b762f5876508ae19d432249ed8eb627b256dc677053d2b663298ad784aa0a02124c2550cbe0a0a120c241001a092256ac1df06320e6420f4ad3846e0a8a568c0c501492b3e00380ed0f8e21dc3f94acd8a22148a565c5eb087e19d430a4ac9919219ac46b4ac7846e112430a4ac5821a0292561c5110a390c2618480a480c7018c220848695831b94134864094cb1de4532431f88721472185c31f0616029255fc4fb01492af606282db01491f263e48839092d2aee19383af06912ae62ef8600956f21e43e54ab585f213ac3834ab388ba19f422c4a838f1a1e2435886bd150526f63ab83c70da619644de4ab1815a02ac2024aaf8d1e1a4c2ff4aad833a16242dd479d88da02bc233479b8f3a1c7c3cd4aab8ee60e92554c7230e521e62553c1d703b22522547c30d151d2a963ab83d106cd297e0f18a5e954710fc3084aa18da61bfa54fc73b0f152a763db8a0c9537115c2a64a998bde184a54bc83b092d2a5619b835495271d8c1bf4a9187a22542547c22105392a36287851e9517076409d4a898b3e1e62543c7410a3d2a163bd8a838efa12aa540c8d111b229fe3da8a6087c70f841f180a494fb0a940fc82a694f709940524a79862208c41534a77844a0a8a53ac50f0ec21522539c5eb0c2129c6113835894df08ec536c6c50c2529ae113835294d31cf43c54a6784d20a8a532c6e50f5120ce437883294c7115c3b285488c7b18f43d84a618ef21e2252fc7c30841297652b894a94b7098419e838094b30f7c3b187a894af177c327860294ab006c2118425090d294e19b83529497099452583db14a31ce41c14a4f84c20cf41bd4a4d85b206560ca80a494970f6c1bd4a49860e09941524a47860e0292522c22306a5290e19c835294831afc3c34a3f8a22147a51ec7410a4128ee3b085469473115c3224a378fee1ffe43c87fe946b28d41868311129d28d647d831b121928ce1558817101d28c63628786945f08c434182a0902f21e440b4a2d8e7e1e2a515c3970732244a514c4f70911289e48b823512d9289628980dc9383254c44589c094471ed44a44a218aea04fa50fc395072e238250ec31b0e35286e39c835494330f443cc4a178daa1b3c50ac091092e1fa443c883a94270df41c0819f023128462158520941f1d0428d8614941b1de43c34a0b8a1e1522504c33b06a9281e2f586770c8128160cc80d7022d280e28785469403095431449ff8ab625a24fec50f0a8527ee289851e93f3078405249f78cba25ba4fac09100b21f9c43b87da93e71d6c314872d06d127c6196836893df0e5c1ad47f1906e1f6604887d90fe109d6100827493db09541b249eb8a1e15324f4c20b0691279e35d823b0c2527963ad89bc93c708541a449e185820afc0fd82b293bf070420049dd80fa0b024edc7c910bf217c35549d9837610024ebc00b002a090a4eac00701221f2c43c87e88f9f001c3e6c7cf0f99274e193834893a314542a649cf864a0d2a4e6c3250699272e00384970f9a21d441e49c989fa0c7438d49c78732108217ec09105fa27163f388771035270e11683529383088c119801a937f19ec13482a4894f129c00d49bd84aa18a4396836493771d7407e85550a6d26e612c86d50c5126de08085a1078a26d629a872f06cd26ce27085930b9d26c62c885990b9126be2a98561116126b621f851c935726ac4cf8655134126ae330864f1349) (ReplayFast.packedGroup 6 0x319631f864505ca1bc2631c42b0c05318616d86ee98bf0f041ff4c5d89ce13746274c5b8da2212a544c75515112fa63a98be898b31f54418845298af1d6c12a865318ab177c3154c5383fe1d1a628c6bf0f19206604887ed1032200c155814d0759313e2cd85a31429313602681bf0259312e029866f050d2d4e5a9854c9893011c1414c479206243435e8a37801e28da622c01710dd310e48d878d0f121ac435e877d1883006400b800f10f930fe00c8017001e231a495c7890efa1e3436486b7128a30c400c892a987b024443886dc9877137c2384c3989c2285261bc44d0a8930d634b8c33800e20641554c318f121e343bd877d0d92003a51bc01700322172069c0d3029a28dc0824c2f8e82150a616c6a50e0d30ae17a84049853006400b88a8984f006400b8874984b014c2af8ae2984309446104c238b2e1eaa610c24d1689307e26687f108a930761d888be98371d5c1b24c198ebe1bac31f4c17932e19a44764c1591ce2752609c73d0a3d30464cb8211181f25e44ea4c0d904a2752605c30d0732105a604c97b0ac222ba600cc0112f5301e454855b10f1301645d85611339300e4ce8553132930062a9897697ff22ec2b1897293ff2ffc4ff88aa97ff155c2b188b097fb2ff4459856312d52ff62b0855d11552ace2a285470eca116a54bc5ed0e8d258e194832b0f9d25864af82bf098a148a4afc4c30a4525762f0873092b7166c2cf88430fa61fac3eb89598bc61cc24abc7450a45255645e821511a5254e19283668c87190c39a8646927f108c291492b802e231a48ac55d1629006e44c801a91fb224c48a48a990f622a2471c88511f9231e44388e290fb220c4634879912221e243bc89710ed21d643e887490df22544374869913621a2430c87f10c12176440885c90b3222c42c488f8efa2ff2444c4d5156512ae44784aa904b2234412442580821092384c2e70e1109d601f827488bb135422e445989aa116222dc4d508b5215e447885688ab133422a4453899a114a228c4cd08a112ae44484aa80330064255400f801e12aa00bc0170955006e4b0801a922b256c00d48a99152006a47ec92b0035238e49f801a918f245400d487992b2006a43bc95f003521d6463801a90df257400d486992c6006a430c8e30035217647e801a90b3254c00d485792ae006a412c95500351296252801a884b109400d4427884e006a24dc49b0035108e211801a885310a400d47d7904a1f5a40fc825103d205641288148ffb20943fe47e5904a1f923f0c8250fc1125e42c849681232164048400790b2001a427c85910ad20d642c88348fa321bc3e8450d90ea1432408c8751021202e43a880a8ff321d43fc47f590ea1fd2418c8751061212e43c8a968f9721e43e5484990f22182420c879109d20a643c8828904321e441047e390f21f8a3f3c8770fcd1fbe43b88688bd321742f4450d909214323f5c84b0a19125e420849681231fbc04847e78fce02423eac7eb0121001e3ea80068fa31f4400347d78fae001a384c7a10d361c243784a7b872229ea4dbc75d136d20ee268883a9507108c54149b98eb626e25fec5110b1d018e2ba80629573193c55c4ab3884a2aca538c33914e12a961968aa494f31a0453c4a49871a292236fc4d10dbd13be26584ee8dbb134436e46e189a21b822d5c4cf0b5516a626785a889db132c2764abd89b22af2535c33914d501c601d807080df00ec037450189a6140227fc4d309fd140e2698502823300f408c4117807a045a13ac2dd04e909ce01f82728ddf13643774271807e09c22ddc4d70b75112e211844a8de3136437845f7885217da2dcc4d70b711176212845c88b3109422c46f389b21bca22dc42508b52ab626b8aac940b00f45024beb89ae134c5f5441f87be1eec20f4bfb8da62fe62ef862897ef16bc2eb4bf58eca115c31f4b4988ae2d223f6c7ed01212ade0038ab70fed2fce195832904261f3a5f8c0fd06d12fbe1548aaa8f971f2c0034bed80ba0a725f5c5d512f52fa6369879697cf09541414be58cd219b44d04be38dfe1c1c36882f714292f8615782ba97bf165c3d84a4d818a29325eec5ef04112f6e39d864090d71cb4300480182260dfa3e3c007043a1f1c43b88068c7b18f41c2456b8c021cb41a643178b5e13dc2b585d2860b0c5c18280a48f9b0abc10443ed829a001c3e6880087d70fb404f83ea9077125c36e883b10f221aa5ecc769022a0dfa5ebc73f0f552f56117829c97a7043c2a24bd1913e085445a4bcf842a26825e6c5a70b4a28525e5c7bb0dca1c525e4c5ef0c2d2f0e5e18090978f1b343244bc58e7215320e2c091038a2f0e3f3887710092f0626b84d30bb5152e12a86d30c5915162a287370a95202643c8808977f1d9422b854a977b1f2441347ed90de1fb25ddc5310c552ee627582f70e092ede35282c0961f1d2c5874bb58496082c1504bb3842a24225d8c32513d92ebe3a7875112652eb61928364975719e4372871a9753069420e4ba7864a278a5d2c04309112e8e10a834c94f70dfc1be810d14f52e8632a866b12dd2e7e0cf80a496071d2c5814b9d87ba0f6c0524b9b89b2135c49888e913061eb41dc89ec97331cf43d349f793ee19c432d88f093ef27dc4724a478632291a5cbc3e507ce02923d7c10f02811eb63d787330f592e56272870697271c8c1a54b9181e2)) (q (ReplayFast.packedGroup 6 0x3f409581811679384e0df812a9c23094412689d49c1f09ec0944e098eb603f42ac844f1c1138362ee85fe9c1735cc3f44e0986d2381e39785369a8f351c0954b5596aa147a702cd7306d1380e1e387571759380617981c3080d37fe0d281389bfb16842cc8a149bf71fa43ea87cb12c603841a54df990d60d225ebc193032e2f5a6fbc0c7090537d610a86069be7199410a82809be310fc2924def87920f2c50a4ded8856148a6f5c6d70da228525f9c34f17e60d2a6f4c031006e0a8a6f3c4e50cae2a826f2c22f01020b046f1c2b90d3e0aca173c7a105ce0fba6f0c24b0c59377e26e8a149bbb03340814ddb8cae113c2374dd98a121fe40814dd78c9a1d4c3698b2c97f719345fd4b2f8eaa1b4c5974dd5885617fa5ebcbd706fd374e19e876704da0e126e8c20b06b1373e3c5873b0c25373627285cc9b970ed42004dc997d21c943134dc7880a1e6c54481af03861b5c3688771142a316c61c84bd0b8d3716227862c9b7f1dbc6df4c918d4e32426e1c50f0a3937063698be90f361dbc6274dbf8ee228526dec42d08cd36ee021846e9b7303c42a24db78e56189a6dac5f10e8d36ce2908031027d36c63b887949b5f11042904c3989d630e26d6c0fd0aaa2cf439785349b57113429c4da9889e189a337c4e50cde1c126d3c1c1080936960ed83190841368e3be8788967f0ce41c48b3e95e3113c5784da18d721e1c541873b0c21367e17a8c4a9b3b17ac3224d9b81e2165c5594d998e8a147a6cbcafd19f9365611a8b709b27148c307878a9b2315d42904d8f878a36360d784009b171f2c6c4c82f08a1361e10c834c9b0b1d5c6c24309863a0c226c2c325078e0d9a6c1c451106220f23f8c6290c4e094c3f84d81824e2e342e447f18fe211426bfc04701ca04b26bec7290f2d2b161c78b9d06fa0dfc1378ac49af70cdc1c583809af3141c28489ca9aef0cf419f84229aeb03ec07b89d49ae70cbc19887ca95e3197c578872d13d92bc63ad8af09ae310fc51e86149adf16bc4fe4d6d84aa0a126b5c3c70eae1e626b4c7550b3e1e526b3c2e504e135961aa835b06760ce411d823f10b9358e089851714c535863498730942f1c1c38084eb09c2285a6afc3d118d1357619683d113d9356e1e783cd0fa9146628c833b0e8d356604381789aaf25e450a49e78bd6279a4eec31313b9355622a846e92b3106c210831307c505f61df817d08010cce19989589aa70b4c16582809aa3087c141417d82fa0e9a6a7c5e10bfd2bce1968af29a0f0cb407c8d069a9b1cac3154d15970a34526a5c83d0bc61f3a6a4c44d0a99351e1af8284992f212c6738c971429351617683c907fd350e40b87e89a831d9c2f9826d0c8134fe16a8a149a37346c20b4d3d841a1f2a69dc3d10f2d34e61e883ac9a6f0d6419d8339003534d61798d33837a101a698c6d10f2d2a4e1ef8a929a5f014c2374d2d823e0a0a695c33b11c534a626584d10dfd33962f18ce49a4f240450a4d2592fa2852691c3b90801348628a87469a3f1e343c486bd0d621df46464d1d983e11ba54dc7651535346e4ee8b9c85ff206c17f4d1986ca30841b34d17970a0a1c68ac807043d344e39f83589a2306f43ea4d0f808e085c1434d0d850e07bc1424d0b836a049a684c25f0509341e1e783669a0b1d8c19b838707be0df2681c3c1075e277a680c3c105ea0ebc1ff4c298efa1dec457800f185133fe215861699fb1ae43c24cf78ef61df461f4c458ef61df467b8c4499f730fc35e894e988f311c67cc6bf0d9233ca67bc6b90d8633ce4c38019001e005c00d4c45934225fc35e8019001e3112661ccc319e533d649286b91241330e35f8cc299e7243435c890899e31dec3be8c40925724ac47d4cef8382101a676c8f70d921adc6204ceb8ea22442674c2f511f5339e1ec83d70fd13396107860099c70cdc1c3835299c306240934c29915e1dec3be8c2899bf06e42e74c5b8e0e316c27587e899bb089c4504cdb8762276266cc22715ea006266bc28100460a1266ac3b11639334e029828299a3179c3154ccf86760d62666c337070e0d522cec59d0b91332e1ac835b066e0e72664c7b70f862672511ca2312a1331e66389a90f7e2672663c7b50f66266a662c4cb09a21c12661c6c5134133060e08cbc997f109c2148746997b132c26785cc997726243db894299731f2c4074cb78f861f044cd4cb5932e08ec4834cb385d60a02658c1ab195f0efc2004cad92f21efc4c24cab85da0ef41ff4ca9994e25443d9894e994f1edc3e089a8994b249c3db891299471b143c54ca185e606f420240b7837e02da64fc59b0b0d32760c081830f3107265e181c8993713442678794816f013417b84eb016d32063b985a31901316e383870109c2316a64cc77307a6325e36b8796953f2a7c30b4c8d91d2323264ac6cd0c812f1e1258bc6992708e41ad4c918d5220f2647c3c10f3132360078019002e2182645c3c118cd32261dc8416990f1b4c3a98794990b1a9c2f0860099071b44353870099030f543cc443b887619d43084c7f8066090a63ec77b0d661e2a63dc3c113b531e6210841b07ba2ce263bc24b01e20e1261fc945187d31d63248982984f003c6134c7387920f2c3ea4c7189de1f244224c6f8ee60f045444c4192363102636c69b0ddd31ae4988019001e005c4714c698ee62a22633c77317d1) (ReplayFast.packedGroup 6 0x171a7a2c66d00a6312c1418ea10c0e339417784310f96203c12f4f4384160d6a79ecf3d06b53a8e39f8ea29e8311244ab4f3d91f208e479e44bf8e3612fc38a46118a462dcc33f86109e7f3c2c47c4f3d9a560d5279dc95706b13ce604082c09a570ce46954f378f320b543ca4f35809a04aa799c09110e13cc618d84209e5f1abc3094f2d819a04aa5cfc33906a9030601d842108360b640608b9e9e571fb43fd81069e53014c0954f27833e0df410482df07dd3c96109820d0f9d3c8e3f088369e430e3c1bf4f1f8b5e15b42eb4bc39786071a78ecaa913d93c6e192875b04aa0da264ac24b192918463a086109e3319843824f178d7e243a78ac39900ce04e264bc757192d3c4e0268e129e1b013c7864b3f80262cfa5ebc76317ad3a162878e849e2300fc02086429d23135426c864292b7133c4ad4dc78b3e371a64bcc9b192d2f8e6948be2998b132c7484a17998a285a724ccbd1c913c3e1da8b1c9e1b157c5ae4c5d899e3172768c7551da137ae2688dea9873132c61c4dfd899e37f24dac75d136936b63ae8dac979b133c5e64c4f899e313a6dbc7591b6d28e61c68a389b07133c6c14da5871a36925d5c673175537960068de486171ecc1854b3f802a2cfa0cacec5032939ee33b8e7a965f19345974bd787ce2f5a717c6c11c5d3bae1938b649a3f1f0468f4be18d6a2f82772c30f1dd53b6639c8ee49d6f1a0c75b4ea38f763a8a760c7631d81389e3b08e26961b1da45864b178bd62c5a21dc5eb08752c463b48b1099f31da476c4a738d7229ca664c6b719f1288e6648a229e171f046284c198be2306251bc903146d2226020888888bb010422e445b8082116a5f0c22917c13c261ff8407077a070c3ea4ef79316003c77b4e0b809a011c7054f078eee1cc2782c23306ad3c0e05f80709e0303f42aa8d0a9dff139432b84669dfb13942334d3d86960d240758d3c9df703ac071820d05e62752704c2551c113be621882190c053bde4c58019002e21a277ac9171dba2472748c6fd1d213bce35b878c9de3195c2278db79b6e14da777c2690ece3672776c6c505812fb618c8bec9dd708bc5f64ee38d4a375251cc67d0ece09a422b8a390c8a0c641838ee288ef153423b85469d4b01945ea4a3984d219f47528a389b07167c2cd8d829d4b1d0c39a82690cfa3a9276fc6830c21369676f8da517393ba62248a9e9b3b19dc6ce4ee78856119a772c74506ea1532771c74317b1284e7628a1288b3010422c4bd9973a2f640524ee19cfa01bc1514edf8832106c1838e2c9dbb195c3698e7898ab17cc13186408ca3194462a4edb8896148a76cc5170226153276bc4e70b992cee32885df16753b5627384709da710b421889ca9da3167c54487270a65067e1c0819f06f93b3e556854c9d9b00c414e4ecb867e0462764c2230466109a763c7b106ee153275dc4491d753b1601e803f07013b0e19d835686430a7c73e83209d8309941f2837c805f0a7c01782a49d7f0c3c02e8ebd845e0a9a57bc33d15ed3aee5638eb98e82148a6a6cd4d0a6d3ade032844309093ad6134838082eb01f40ba419981ae0662752cea506fa0a940358b9c9d671b4c6b44eb18ea60f2436d87969d5f08dc1534ead844608cc4344a4586722912277c84509dd3aae19e833f118d3aa622b84869d4f0f446334ea5807600fc1524ea387c21ba43d44ea18bbe19343004e9f8ea62fea74ec33b10d13a6e19d88c69d33136426b87a69d2f177c32686289d2b01b41534e9380d60a9a748cc390df61a62747c1c307f20e940f882c513a92a0e35c8a830f0e1cec30b4e8d838239da0ccc19902313a2e32084770c913a262ba85249d0f03a4024812c9d0b159428f4e83867a09b41c04e81867a109273fc00b002a091273ec29f01820a8a588c33f162139ee2f58237044a10943224c27919a309a528c2f507fd0dee528837a9cf3113c3aa859f0c4e1c943ca4a1d8f822872568c19115a1191e3b2867d08ae191a73bc0530abe04b273ac6c5153934863c087611a412e6626a84d709b21d845cc854c948708ac5214e73867639c61ca83549cdf2cf445b4e6d8032005c00784ab068232fa707ce0f06d139ae10a832b1cd303841a64e678b22166c2e44e65907a1fac3b787309cc713942e34d4b8bc2352a730c6a51cbf10ac53485229cbb1b4c314438387320c641838b9d014a04341c14e5b8212288272cc10f0ed215a45054a5f87320c3452f4e578d4a1e3272ac16302d2173a562c5910b36171a532c76715890c2e3bc8e250ebe299418583e1157d394e5b686009ca32e1441384329c7f38fc3004a678722299a727c391021a0502726c391137d392e0a18193027d392616485cf0b9202d40c687d49c8f20443ea4e45815a11c2721c2cb058e18a2720c7b30ebe299271fc72d13c538e6108821912c638e271ec0e3069538ee10887ce9c730d2c07187ca9c6f1de471ac7b30f1129ce3398a7293cf19cc4f34e338d7a1e2a716c1db1c5938c637185f10c8138be1888af49c5b07340524bab8bd61aec1188612957f2eac7128abe9c5702b40578706938f075c4e34abd87be1d8c20d841917ae2af2714c025086d2e3e3398b8e9c4f16bc3dc87a69c4b1b943af87a703461ea2711c0af01561732710cd4d0a65387e0a8858e9c3b113c2994e1b864a0d2270cc1ad0255385e22785389c2b))) (q (q (ReplayFast.packedGroup 6 0x147c291847b0af112ee13889451c8e12ec4c180991f2609b418a877913161d2c4578f7d19321ccc39e873f04e2251426a84c90942128c26984d709323bac61389031ed625ec6408bd319f225dc2cf8c6907720dfc0788f130a721f54418851f08a6117c2bc4bd3894202840ad8857130f02040bb44bb862a02643bc898b0e961ccc39e873f04ee1bd426a80a30142135c30d86d318ce0ee41bf837d049609cc74b801503f225fc08c854312061b146e78a9f08f61a2204cc271128a02643b1898b130e12ec45749878ec6262c3b389830ed225dc1388945071e0ad618a86d30ee6319c6b483b912f61f0c0f1841a813309c44a282770942128c26984d709323d9c4c58f51115e0e3c4c38c271ed6075c4bd8903013225dc63483b9082e1e2c15a81788133135425080a10132135c67c810f17a6056c09c856f00e305c40168070930f3d444578271128a3d9c4c58fad12f630247d889871f670c9c5984fb18e960c5426a84c91f06246c19383b301c603ac1a4820d1cb21f2c4bb8c9919021fa42cf8faf89d606e42e64fad84e225147d5c7c31f0b15cc5e04f5184e225147b3898b097712ec723cccd123526f63e1878889770c543a58c9906ba09c44a284a10946134c26b84991dd60c9c61389031ed625ec64083150cda1324651897f042a39ac1a680e916da37d46728f451ca21f3c25d80b70fa918360eb841684e309c44de860d126137ce7a8834e9803391c12f4bd389aa135c5e949bd84e224c44de831505ea134c26b8c2b034a0ffc1d7891b066e17542b889671f0622bc6e88d9e937b0c5417a89bd0c1a0ffc1d789868c1b0ee43068b9b89ae13645cd49bd862a25ec17a84d709b222bc6d383b9137a2e6e3bc87630f6126f618a82f512f622bc6d3860d8782262a138c31507e61bd45cd891b1802262c13887c5078e1d443c48f95065a0d92138c3c706ba0c5417a83f304ee134c26b89bd080a260c0d285d50ae615c42b288af073a259c306897704e20d4a306c31505ea19b413b86f504160a041258f951d221e2c306868a98030eec1ae832d0ef20fcc05180a109ae13644f689830ebe3e125cdc35d04ee0c94600897b1be6262c3da8779173537ce680831498030c543368751064a0bd426485bd1be6262c1e38f8f12ee30046e34df39be625fc1dd83250ea2135426c8bb106ca260c12585eb0ebe19226f9c3150ea20bd42648b431be62dbc01083bb1856254c55880cd035e38427d3c727190d3e86115823f18eb144c21342718e7209dc26a80a309b21d0c19b8339126209c47048c74840308041384f9b81e214e27c4c73d0a993dc626a84d70a9e27f46004c5f82120e024c3cf8312350c5618a8f71130e134c26c87170e261f043d987bf12f6262c4a282eb01460f0462f83af1206246c18888e91b4e22bc5388f83126209c41968e9113da260a7c1c3371f353a66392862896171da45854315862a3e0c2698f7109b2261c3df871905d63e8474c898b09a6135c1e08f889f43134c7b884d9130e1efc38c82eb09ae24c47d08f89880a06942ec4f83930e0c547b889031f063e9c48d8f8913163e2e3bc87b30f0d3e264c389311f5625ec7c58f711f121e1c38880a309460cb463789771f1e29c447482b3045a0aea7c4c4d509ae1cf4399876d151225dc7c48aa49f57135c26c83b9078e262c3d987ac9f530eec66d4fa7862a261c7c5897b1f4a3dc43c549d9876a27627d2c7791f4a262a7c1c9871f1625ec74c898b1f06246c7d2c4c9064e320455d8b6b075e0f043b983a7004e0ffc20080cf1d1d3e0e4c38e991f06262a74cc7631d313e0e19b897b09aa135c637897719f23e0c1ac4f7380ae1f7c3ea4c099ee630227bdc4d509ae15947bd4fa38772277a7d0c4d709b20ee41e3898b0f721eb25cdcf6d173530be61786489f3f0e244818f9d845a0d6a7cdc38b06a93e6612a83629f2f043c2a64f39845e3ce27cac7330e76135426c824b04aa31d27c9c4d509b21cec39986489f233be45674f8f89aa135c26c89ed06ca0d9c4c1824b01e22d4a7c6c7c10f193e0e113823910ad0c5618a89449efb135426b854f0ab63df218acf71130e134c26c87c106293dce26a84d70a9e3e0a18ac3150e312e6626a84d709b21d243a5874d0ea21d3c4c58983126225dc3d68f7317321cec1bb86489f171d243a58e9913153e26078854c9e53134c26b85d30bb215942b9854f034a25dc79488ae9f0f014c0b4812c862b0c544814f8587d21ec27c1cbd318012f060f18bc09f0308541414f7f84162ae27bec9771ef71da44fe4f778e9a1d447bb4f79819a0da27bbc98304d224c274cc7790f663a627bac38915293dce3b18e989ee312842518c469edf0cc407a83689edb1d7c74c4b538eca2d4a60dc32d18353dae3e181dd0bb13da63db87ac9ecf1edc74c4f65872629127b1cbe511e51b0618286c1057d0dae4cf821512450d8e1b5872306c53d863aa891c9ebf1cb43908364971b2e343cc4ab7956e37727aec2bf05721a941058600979f23cc5e78924907f249417a88dc8d8f08a4363883e9eb723b417a899a9e5303f47944f598d921adc00c4f57924a2fa44914f55945a0d625aec05116b93d4e0b981770172021a60dc3d118353d4607589629e9f1b147a6c77d0f153d2e17b82ef189d3d2637b86d70b9e171c0df8c4e9e8f1dc42cd87950dee) (ReplayFast.packedGroup 6 0x25160168a7a860b00b41824195805a0652498c02d13f1029601680a49237019421e8ea892071adc77b48e9888e1492466ce7b15b522be018844a89b319dc26c485788562dca26cc5eb1cf62b1c77044d78186032415244d596da17fa269c413081e0dfa264c567135912ee215847089631c8c5d144a3889a11b2250c98f0d8a241224cc5c90962173206dc6bf0f15028e1e08098814319ec3e2402d805a2e643a5875111d2262c49888af0f6e2e6c3da8945077225ec0e08499123602661d78400805b0264016894501b6246c24c89310776240c11680a105d6028c46689db13de22ba051c099045a028c6678de514e2215a050c0db123602640168945093224c4481822d077612840508bfb080a0ec40d288cd199e2c0224ccf9f0131036e06d83b9005a251425183c1097624c218ac44f1dfd036e0168945075e00b44a283151206026426984d707fe100466f82f905e2069449880db115e06ac0e0897b17d63dec2b885d912ee259c3da866b131612643b68be9130609a47c9449981320c5426a84c909b21e2c65186a512fe2cbc4c182690ece19242ee86011df208446fd40db99be24c40168945080206946e788cd1206026425080a109320e440bc817301023a442ba857312f63e94651844b0a46036c0ad4e91813212640a18c130a4a01b4651844a9b9f0ed420081a5036606ec457897b0ae62faa699c2f91a65337e18a802d128a0ffc17882f91c36373c4e74c0985f210125e0c0af0e092d860e1876b85f2101a25dcb9b1315128e016894516d62aec1d7831507760ffc17c82f11b9d00b6016898b07e31de414dc7b70f1109c62758cde805b00b41dc8099062a135425080a30142135c3c7829b12ee128c48d83f118ce33e44c1815b04d209c47c9810f115e3bac4668789081e05ca251c0a3014233341f8429b81320a6c251893109763dd448d44bb89ae134c7b588cd0f863bac7a844a3814200b43c780a306ba0fc214dc02d077231a44bd402d813200b439c87370976128c4578a5f0f862d844bb8c0912362f04498876b01fa0c941b4824b1d2219f414d4bc18976262c04c838d0ece2f044c14c0981320e4c4e1890296c300b418a84bb13161d944c1865514be1f0c4bd87330e6e1e2c3528aa109ca2d844b34a5f8e661e22251c4bb131600b404c839909461da43b3897713062f0452f890297830c54369865512f630242cf8d690e4a1c9c314853504962cde078837a8977135c26c8f68894724c418a84bb09461dcc5528c6704961e64078898304e225dc2cf8fab12f50a6e2bc851e826b1f5c41b402d9d2e00b4498831509aa135c26c832d097604d44578b3d06ce25dc078854d04e21cf44c187b118ce262a09ac02d126212ec74b8bc11236254c0788099073212ec18a84d509b23adc09a841b082e1edc14d898b0c86319c4c14135862a026403689670cd6010c07884d509ae06940f1813512f63dc42a284e51b9a2cdc4bb4f2183ae302a75bcbc1123602641cc84bb065a135c26c8139027e078c0eb897b119a0ecc1a4820b053a15a420a89770f5a31a44c54bc181320e645e04e97805a24c412584a297833d947398857163708cc1ad44a3865a12ec1b2402d81320c5426a84d309ae2e6c1c6898b15ee3db44c186550da600b439f876d06fa321c1258e970c5a25fc2518b1b115e2f0448d8cf91dd6215c4668eb71ed63b662248b72805b0c545cd898b01320e347b689830da6195457b84d509ae00b41258e970c5218b44bf85dd0e4a321c2518bc11db2143c3a34bc1915e026426a84d309ae25dc2cf844f12f6259c7b58eb7119a215c775833f1636246a251c099071a3db44c18b9b1316128c4bb859f089e25ec4b387c30aee2f02251c4d509ae043c76c8f20805b0c545cd898b01320e347b689830da6195457b84d50146128c269837d05660cfc42b802d12fe3adc11b8967062a3d7417587010e0a1a9427287870f8625ea7aec099071a0dec078829d0832105c02180610f8606944578bfd025500b604c85df12060c341178f5d005a0a727b6c09909aa1364134837d0e8619227b3c0e101d21f5a7a8cf85115d23a604c8f770e9a1d3c3a8898312ee24c40878270813302644744f2980de0a72734c0ab08e1373e01384c90802254c5d680cd02fe27560f789d497f70eec1ff4bd384162d4e2158606856b38441b4427189aa135c26c8b52813309c44a2809912620ad44bd8751065a12ec4f683651f1e260c4bb8c6913161edc7ca8f6c8977135c26c83b907a23da44c542b584e225143e180991262134c26b85d30ae23ca44b3416984aa2fea0b1c16902c6172204cc271128a0c5425084a30932026439f873d0e661db43bc898b0e9612ec1c78dcf12ee39a44bd8c090b3e31a41dc83d307aa0dfc1be80f102123e0c48d8535056a35a428389830da2240c1368c3917a617342e38c2702ca3eca734cfad0975373e26a84d71f2d12ee04c877913161d2c18a873b04e2251413b86f50942028425184d309ae12644578c9909760e1c48d8eeb064e309c4818f6b12f632046e7815b1cd207b47a8834d041608544bf86c50c2e184c21f868904da3e4a7a8c315099203a407087cf0faa05dc03980b69cd3240c24c84a109463bac5e98c269c8f39a43e74dcf92f60c543bc898b0eda1ccc39e873b09aa135c26c8cf912ee35a436989830c7e)) (q (ReplayFast.packedGroup 6 0x36942a18645183216cc3d187430be632fc48d800e820f147c23a852281871d443a7874d014212c41a18749020e25344a389290a1e09a43bc8b15048e253c33d86e51c623c446a080c2848f041c25880a10e921d344a6875112521d3c4a3850f0ef22c544a5826902361c8412389410cd61b9a123c7790a1e159c22b86470a861e7c3c441078e9a02840838247097f1ecc50686bf1215091e05083af0ea2091c49a8fa31c81091e25880a10dfa19ec3728f1106861d241348d411c62190439d85eb01871ecc37487a7063a16cc38d8715097e030c35f800f048e0a8237ec67b0dca3c445d782690ef21ecc72086431c4a0f9422c830914f5041e3a680a1096209dc3a5811b10ae0ebc37e8999134a1de40e08b6317422e4c20380e901c2041c48546fd8a1e1d4405084b102361c843a486fd126a266c13487791ef625ac3358b7308562c5426a8996962b09a433b85eb1b3a3aec74087468dfb1d4405084b104ee1d2c08d872303821bf449d877916c624b4335834b080e03a407088f9020f2dcc651842b020e100237ec1c10e463ddc7be834b080e03a4070840101421de47b884b104ee1d2c08d872116e610ac08384d51341041e16481c10ac232f43a8874f05f21bf40c687ed10aa1fec2d581070afa04ac58a89f48dfb1c846e685cd12da1bf42ff4f719ee2268433389709efb12c413487491ef7159c22b867d150e19127bbc4b104d2028408d87490cee17ac56e8ac70c823d643758d211d522dca7b8c66b0cc225b27acc2691d02367242bc74f0e9a0284258811b0e421d245d78991132609a43bc885708b225a46ce866b0dce263a42bc74f0e9a264425887210cfa215c4c78661120a1e2c35286c90d6e17fc7ac8f6d88562b3242bc5eb087e2a8c56686b30d863d62387c26501491506754861489b316cc67c40a189621d2c58780a1071a1d3c4ca8b0304d21d2426c873b0e7e2bf43bd837d0702304c3e083db0a821bc432444d98e961d3c4ca889b16062c3c25880a1147225cc3a4811b04d20e3458884d91346199c39086e78f161a9442b85fe81431d2c08d874f132a12c45818b0f04d21d247b6873b15fa1dec3be87830f8a028477b8aef16e61904262870f0dce27844874f6d8f121d2c3e28f6b9e2e1e2a740c33f1d0127ae22a8466896312c44f5874b07e223d27b4c73d1ebb3aa42914f59801e005c00c88789ea3005c007801911f93d16338866912d93cfe79f893a9dc33bac4684ed9802e006443b4ea9889211142558e97802e006421144b189620fc44f54e878d4a2a7271ac0170032003c43b4a85887e29cc264899289631d2c258874f132a143c3908a851346148c10a866918c512c64f5874b0962329c3c444b18e9638d44d182150e9e26545b184b112e538d63a58e2d9946243a602c5ef0e8d278e4f1898e93d7301453f89ea971f11644c88b8f1325284e1368a1299f711042924c15983e11b2602c9eb02361de47168c0511c223b447281c10e9a2ff44788cfb11de30544798e4101330ee404c4c1583823a1c6e683af03821c8c203834b08020d245b082f101c206341088c1499f71d3c475850f0ea2237c3a688f10e9217ac3a3833d067e21842248522980b38b44f58779180a33ec3a6894d1c6a266267dcc051c5a27ac3bc874d13ee25344cc8ee11d222692602ce2d13d6301467d8997129225ac10a8e371eb6312c4cd4cfb93d638b4602874f0ef21d2c3a48e971296251c4a08ea91952253c37287a70b6628344a786b119f53aa610a84b18ea212c40708b6d1e893a5e3bc8e359c6a070408d83430e422f947548e8d1db226845e78e969db30bd46cf8347080d3aa608d8be50e4225b410a8e9790ae180a602c11b0ea21d3c3bc87490bd6301449a898d0a1e1d1c19e833f1db223f2602c5eb02361d443a787790e9230144a389290a1e1d1c19e833f1db2231a602c5eb0e9e1de43a48e970a1e1d1c75487b318093aa608d87511d523b8449d833d067e3b6400d4ee185ea3ade3c58ca30d4a2e5447f4ea98ce219b44b84e97838211644b48b8f13260bd46258407068e3a32748c7b319f938b6716874f1cdb2d8c4754e2d93d62d8c3bc87210e9a1d3c4c88e2d131e08543348e529c5b17e433a85eb09422a8a4f5c74b13d623d2602c673149927ae4f5874b0e9e3a144ca49eb8e961d3c4ca87510e9a254408d8749133a30140e08dcf1c5a25cc33880531d1a04ac07380e101e22dcc215847108da1374226845513d620bc41b859710821ff42e48595020e15ec0bd85ba9c5b1d2c3a785671329373e3a5874f151a26526d2c03d00821522374c9670f561ea42db86e901492af655e8a589b4300f401f837a9a371adc4874cdf95fa1e2266cc189025531e61648dfa9863092c5f5c3b906f527462d989d097b31b943204ba39766236a5cec5cf0afa16aa5cdc6a50c251b0617a84068993143c264402d805a1b02060c02d018128e60168a38948f00b45234b99805a3d625cbc02d1a352b460168ad0870700b41c14a83805a2a0a59cc02d1cd92b6e0168bd8957f00b46d24a7b805a2afa532c02d1c590c2e016830a92b300b44ac4a4d805a36824fcc02d14c90c26016830893df00b466c498b805a31e2007c02d001d005e0168016930700b4618497f805a2ce200cc02d003125ee0168b9c92ef00b45264967805a2e5a1f1c02d07c5) (q (ReplayFast.packedGroup 6 0x12547e481af1a45347642882690ece046c6c6849508b236746378d1c9daf167c134876715121e541dc86cd06fa1d0c6a04d1d931e0c9c3b983c115762dac1d382111613009c7d54851872209a43b3806d0cfa299c152820b05d60d241ff8323161112562a7839104d21d9c30d8527021e15bc5888fc907023a0c1dc83ff08020bac0d281c30dce04e433d804300c2006c68e885880e3153c1ae811b00e2244c4a1895111c225244288495118a15a42ba89471282167c6ee8c811a7b38f47f18d3d1e6e1f526eec1b91dad34f671e87290e4e0d2c69e85350fee3772428c0711226246c24ac0711292254447089130a9e250c30d815d0ad215d422c89471282167c3388feb1b9a172424c85cd09ce1dcc6b48f37092a32043ec449590a221cc2ca84950db93fb60988dce9fd725244a889470b3e05744a1876702361dcc6b48f370d9a3fac64081c49fd702c40288287050a0854125894b0bd61922038c0711fc3247c4ce897911da0ebc6a28fe111a238f47f18fe99fca101c2008fe785e631ca7f2c1a7036e1f527f1cf251be538f61958e3c9fc326744768d4512f2046c0ae83270ee60f040518fdf82fa0ffc0588bc2906b20d44094efb875e247a038c57500e136361e58d8c98b3133462c4df39be60d22038c0711df6249c79188c09df73bec47a8f2311793bee1d78fdf1312236466d8abb19562dac58e83bf1df53f7e2b48fdb1fbb06ec0514fdb98de233a7eacfd50f113f667ec89269c7f31bc48240719c7e249c03888f49c7f38fc7ecc5691faf31bc48e4e3f80e215a45d7cc6f11d501c61d78fd71c7e1d9c39f877d175e01c457581729faf04dc71f808382f21dec3be808316523aa4262844a9c7f1e243c587c50d4a1bd435f86b919863d145d98e3e9fab1e2c7e9c6bf0f893a0e3b38e829fa31dcc3cb4fb5875e23da7c7c3af10f9020e3be877b001e020c0bc40718ece2ebc1c0837f027209bc1f78095033601c268ec66b09ca0bc468e4f85872209a43b3867b0c8a1d0c1c0819f02663e5a7b0c95f0d953d666a2883a975f04c45d74f238782336a77cc773064e0ebc1e083a69b9f04dc5d7c1d503292ab628b811301ba2ab467c4a138ef636d237ec5f31f09091e00a8a12818702847b089268143091c3a680a1116e3edc0614247848e29fc6e74247848e02843a888a51f6e2eba123cdcf048e278c37e4ac7821e15a472c8db30849215e3a18ac71eb11bf61238fb70df91c8e2b48dc28dfb091c42b8dcf0e9e1c8438f87230e92251c4ba898d11d61bf44c98f2307720f941d78f8f131e19847da8ef912d13ed6036867d14ce3e561058aba9f1f09a41c885eb0cee36745368321008239ec0848e269e471d3c42b88eb04d20e446e787491f92368457b8109021a21e47ca8ee51209091e6e788570142227c12388a70f6e0f7c1c68b771141091e0508dcf1e460ebc1dc8857113e22cc3a788b1115a1de4390871f0e461d242878247162a22ac45a86671df30d2c1d383ff08020d2477c8e8f819e3a3a791c0a11b9e215c44f83af1c8222e4459874f11621de43a687210e92143c1238b1517fa22ac7b888b509ca2d8477c8ded08ce11c422a8f2300a92a1608785690279278e1ef838f1b4229ea42bcdcf07e2215a498c00f00323ed242bc9e310ae24c42b4827701423f4a4f1c857126215a46e787790142328c45048578e9e1c8c42b89e31b9e1d3c7ea49319b9e1d443a78fd1150a24c44a389290b5e043c2878a3a9e3f1dfc3c080189be31bb41f287b092632a147e88dcf0e921de43da8df10b5e1e9c3768f1f007a24c278fc5af0f6a1514020893192623c7a6f8ca85075e1d3c6f88f8f131d37c66e787b50ef21d3c5188904950b2a143a78df09f1f08547c74a85951a2a1275bc4571cb12a16542874f1656263a542c74f150a37c65468946950b2a345424b8f85ea3c3a542cdcf0e9e1d346f88a85171d37c633682f50e9e26346e787791be23ada7eac779194624127e9cbd101422aec4534fd181421d3c54688b09f9708bc4874dcf8e96028445d874f132a15a46e74e27872209a47138fca9f9f0cf44344fcd872204f27e5cd9d1d020e027e4c39104d20dea1c1c26907053f1e03e81789f8b09a41c182a49f87112411e86169f8315343be85ba9f7f077c0e780a49f7b1b246144fbb8f0216cc3d34fb984ce0292536c23114d93ede2b48a8c9f6b005c4544fb387863ec617883fe9f5b07540524fab819e2b3a7d2c00f002e00644374fa3920e1adc7a84f9f8d9a3aea7cbc309137d3e5613483911efa02943a187138dda3502064c71301921c527c9c6c50c2d3e3e39183489f0b09b43224f7d9d8a259c4a24a7784c229da03bc23700ee00e23d6c3b90d9a165c3d6405b80b6050a7bbc0691eed3a3e0d78e8e9ef701a40524f7783aa050a75dc2f50cdd38c645d87571149389e030839104d20dec1c086e712ee04e2563c677158d3556030813e957b1b9433d8abc9a831924444864097b719ac2334ba18cf61b943214abd97b6389a050cabd14fe02825c9c6eb0be2192255ec74b0e9e265474280a0952f0ebc4a84a7b8f6e1de455e491b875e0ecc46248578e9e0ebc4a347a38d66185a061c74d0e9e2642050c0c307e20282374c8371aa91b9e3a182690c8a00bc74044b18f6e1eaa23ac77f152d091e134850f0ace358c22b867d0c8e) (ReplayFast.packedGroup 6 0x18401d8357044631d428f4fef827e0d5c782803d04463b2421185209fd718a43928c869f4f3e9c29a4b47968e01c47ee4fe984d21d9c33b8e7b14cd3f9e036843f0d06121a7f1c9811d1d3f8603683910d0629dc2448487088629546bb81090282031c0ca4a2180da0e440878a209fbf3f7c48e4c318cb6113c6184fdf92ea3a3a7cdcedd10b130c67cd8c309fbb2c344834b47968e01c458688fa9fa7062429a4fcb9f06247a7cace3d1fc5120621f867f09013bfe3b4810f027e04f405f81949c7f167c29a4bbd98261e2a5a3c07116272a3471f8b0d98263f5255bc7890f163f4c47b4a53816a173250bc441007109ae17987d481331d147408b0c80e3294c135839100e2249c19b8b1306ad01c65298951133a01c41358569132a269c2a7857512e602642a789a70aea25cc2278b890cb6226c1c880f10212043409985390a6e36dc2d0872b0c56092c50b8fcb1f29285e4d38973089e196c44d8989053a0a8c175830913521a1c2728a171dfe1b3c2fc8ddb09722ef47144099889e2e2432d839106ba046c04c88d903760ed471e840107720dec125862b0e5a1cac2f3834b0a6614dc07585a1156d026622789890236057404c804308da11bc55d8b6b095e00ac5a38fad8a12033429b4b47968e2b3c0f7862a9f2b21a448781cb84420a74180830f014902661c881d5027206940e580990e1d3bd677a89249ef70ec41d788c0955b00240308fdb060208bc54ac2650539294e54a826b155a0e44529822d120d2ab654a894900e226641358391123e2ab4078810f021a04cc2ba898d1292247c2a7889312d6196c22785371b6e1cac369862b1336092c1848f9505392ab64cc8aad07223dec0368fac9ef726342a78979072209dc1ae896b0cb6113c7bd88d1076a38f461885a50b4e3f747ef840107fe06940db8139008611bc23684af00562d1c3158e43181f07bc6074fdf87721e4c6f0837a9fbb0ed471e834f069203ac394872d06523ac43158fcf8f96203c12d4f7b82360574584c77307820c9c1d78abb074e2dac1d281f116112ab62b7845b07221da452d8aad1ef623f270bc35b044608cc43c4a959c2e09ac1c88a94944f289c4b78667133d289e32d864f144d385e7e78e170b3e15a44a34e179f9e01c44a6854f1fba03c408789470aea385c4a04c318a661c9c3958799186218aa7eecfcf00e2253413583910a9e15a42ba89471282196c2278c6907720dec1258e209fb701840ea8139039602927e7cc8f0b3e133c2b4891d1d1f0c9c1d7834b0692009c1d7832707821dcc1d380a31d1e0ffa7d6c139034a028a49fc427127d075603381d502713eae0e58fac955b0cfc556470f9b421c3c1bd4f7b875e01841e08dff9bfe1002647c773191d09ae7c1826a9bbf0c141604dcf9c460a1a1e5c7fb020509ae135894912a223842a78071129a19744a18569128e167c2ba8941089e39e429c8b890a662d7436c86db0a0a1c9c2918a89085606246ef846687931e2c3c486b90f8909ae7f083c9021e03c4038854f04d60f2c493898911ea269c4ca88d9076a38f458e82f305da15d44b98fe3089e1f5469ec5a10a710f2e1e4810f01e201c42a783cb11e223ac2cf85751c2e23921e5c3c9021e03c4038854f1b9e0d7403883c9021e09ac2ba8d3d1f5509ae1e48131021a042401e83cb124e23d4487817904d602047e7426b82f22aec040807d0416085443480a5134609ac1568bdc9b9f248c48e859f0a72113c2ba891687970f24098810f079605cc3be8aea87930f247f04d8d876a38f47f18d451fd134fe0558bc28e231dcc19383af014632ac0be8bc3078202c41ff43c980e2153c1e48927131223d44d3871111b206ec1da8e3d1fc6101c20082f305da15a42ba87d5132a25cc2d081891c2d1c461e4892711ea243c69f87430e7e0cfc19e886901022aec105821513461b143888a309a7f373c48747118582184c38887c4879315a41e4873f07973f5471f43c98ad201c42a78f7b079223c446e88e7117a23ac0dd83b50b3e15d44fb88e51bba39e46c684011362126436c8d3e87933dec2b480710a9e0d742ba89f71f56167c7ee83cb079234f448c8923122e230473c844f1bba06ec36c8b890fb212644214d3d8a9e167c7ee83cb02363f6c0dd83b5163a32f41798d3c9fbb167c5448ed10f361dbc3b884cd1b8e3bec0dd88d51fb3113c4644fab923a25d446781bb076a38f458e84011fc63f9a7bdc5691c7e373e2ba8f7b1b9e020c7ea4efb899a101424c8efb05da113c41d4f7b8e663f5277dc405093217341798c709daf00ec7bd4dc785ea19b46e34dfd8d7219fc3094d1d845608fc4634b4d847223f2038cf8300e112562cd883a80e301c41c8849512a225242b489470ee63b5a428c94108b2199c6ce894a892b125448f899d10a2234448d83270ee60f040518b6b02be0e9a428c495133a247c449897900e2046c0ae8efb10a22d3422c8f8513360c9c3b983c1014632647ef4b4d872209a40878b111f923a0c1dc88fd080201846ff449580e23eac7ec839104d21d9c2a7891b092a214422c8d9d1a3a226c46c899512e6268c7c281bb0cce26a42038401136637345b082f105d60ee46fe8fc9190a04cc5a64d1d9fba34727d5cfd902ba01c41d788511a3a226c24a84591f0a1f1466f4d438e620e9c1d585e1077a350c1554495821e))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc2765049807a0454052504785f206de0db84069b9706cc6e54d859ae60d9a430c86106b51bce6c28401139e1bcc70d4c09837a302263bcc7702552b7e3b48ade8bef1a742fb502f835640ba7eec3ff08020be41788fdca08b204412d50438d8628da820c77b0efa309a635c6c918d540fe0c18bc29a2306ac6884d099a1a342281ec3a5207707dc12e471b80a60a12379c17f085d053e38d871d0d621bca088c111029e0372749c68506123a4c052503982b2037281bca0910c140d6033814294531a145144f9d9f3a2422819c22b047e006a818c8bd046621d27f9c2351fe52c7e3b38b1e90c32184116822304662172430c8db0472089c430502f837a1fa264acc1b192a1e5a54cc22b153140b628b81130a8d40ae0298671050d40a625985cea04f0b844f0502584a2382a811c2330446006a234c46908e2196c22a5021866e0e244e1501f8d7a1e3280ec223046622a280dc68f1075406645482391141405e61486c9114140563648c3ea0271b0c3c548478fc2211a808ce23025540262f68612a00f1b243c550058f961f7402c4ead915a3a3a601c7710b361e624eac4b7200910be0138953019a2752038c42f1806249c0388e33872e020e5048ead06b501c62178951133a300c4938071127a38cc04190089f4310fc7d08aca9fbf10fc5ab8fa19f421482719c951200e020e66f8fdf0f8a020c51f8c130f1638cc807c6b11ded402646c81bb16b5401e1d888d8987b01447084c03885e2a5c038893d12a20eec4ce83251312401c5468995180630f41a55007864a26242a785690696265461ec953136e386c07f802713ab0ffc2008bad01620b1c4ea426b880e3e541354c0f9f3a241a217cc3d085e303c7fec91f072e1c444834fdd834e37ca6e4c6d31b91380e11082630541303e61e8071126a25241d78c0f187a3f72607c325078e15a44c689531c0603fc080834b07fe100470d8027058e02c460747a38bda1e8a58dc397163539a673485cc9fdf199c5574c3d987a01c4710cfb7128e357c4944c3d885e3ff47108c3c98eb0e5c63a8fee987b30f47fcc3971b320d5261ec51f1ff21cf428887c50f1638cc61e4ffd885e38842b48c6f1db93fe63c4878d0e7e1cf43be877b12be3bec6204edd9c2e247271cc93b12663b744964df38fd21f5471c8df29fd712d403a46998db21a62596c64f16593d663b987309e3b070c20280b50b9d28ae5158913163729145048b1b118d385e1cb8a091c2d3bee1cb83549c4338841e38e8f1da31344267879a91c708bc11088e29c4301c421788f91c422444731c3971f3938868038928977f0d6c50482230466238a388ca7106b628245a6442f8e2210bc7ee4bbb8aa2197c2278e20971b167c2a88e6296272e344a9471180e22c4c4708929085e2efc4a383d10aa6167c28f87370a0a1d045dd853315521e6c4a6844d0e212efe58988e100e224a421783d1177d366e6cd8798977f143c038888712521dcc1968aa50f3227b40788597129a2efc5594dc7946e31f44844db989861b2a271cc390dba20ec43984e30fb12c4e2178b128dc7298c22b86e2907312cc41c4d7d8da63faa6abcdeb1b7e1e5a61ec6b1188130ee12a865d0c5a27cc2268db8985f09545fc4bef858e0b2c5e3cd7d06c92e4604a808695e31ce4191874517220d9a55bccd700ad1b8e07886e28e232f1c1b246e38eca0d8c1b3824b0e522aa43cb85970d9a30ba217c0710a9e1c442b48575156e24d4476894911a226344b583c70ce22eec78e842f0b4a25241e3890713320f244cb86e31faa1cf43b6877d0a461e5c7a8842b07622fec25682f5155e3d62371c949078e1dec35b85f10f0e1f1437186a3065a0ec45f7442f926a19c41e38bbb12f226d43cc8aa90f3604043b7877106ca3ff41698c3d1aae012c2178c3a956f15a42ba87110a9e01c455b894312522384462894712820f445784baf84aa2cea578c59f1bba26d45448aa90f363bec080836505a6164c6df4ab780e215a42ba871115e22adc8044af18a9e230c45e88cb119e23241e3859f15e2371c4db8ed115122aa43cd876f0ee22ebc1b24f1d85e606dc2024a6f8cea17ac5374efb8f323c74554879b0b8e398c3b7877106ca13747fc4ab7878e336a388cab7129223b44bc815d0236020c7ef8710956f01c455b88e10a9e15d44a08569128e24a408d80831fbe244c338815d0792252c5a183d11df53e467ea88fa9df7167c4da8a89175a03fc392824d1f212ebe1288c3d03863bea55bc56901063f7c55b8bae9fbf0d541ad83c90e7e0ce44ab80371faa090a55bc0710ad215d48048fdf0b3e0f248078d6b0eda2ada807c59f201e1db46b5500f9faa1e2c5d189090d4a35ac7a28ae487930f24806cc7d1ebb1cf43be8f5c810715d409b80830f1605e43c483c9098e1f14358900b159a148c00b80190956003c213500b806a112a804cc6f12651c46388891e826b04d42295007925e3a3a802c4bd0c0d359e322863f03f2359a801c0b317852eee12a865d1e3a3e647af8bba94a702c4529500198ba119a7ffc23906b13ff61b2836701fe384261ecd6b0f361dbc2688c3c9ff737443014ff984a220ea7fbc6250f353fd658c890a9fe708fc11588609a3b34741ac4ecf8a2e3b3c06e4ff18da63aea5a3c5050a3d2c360f78ace80e32d1c4878071161932be0d78cae98eb) (ReplayFast.packedGroup 6 0x2140bc85d108261f1224ac4951e16229a24ac4bd113a3e7437a85130a4610ac667822d113e082c19d88b307e62c6445a8669211218d445d83c10ee61d2c3cb8a570f32354c55784949bbf377c0408987032205e2167c3d3074a0b3c3cb50d39952337a868c67b17b31d7c5ec50cf8df22b62866c78d0f121df45cc50cb8aca370a864c5350a66040462c50c78da6196412a89f2a18b1e543cd82c91b7d430e13081ca95831d8c33d8ac0a1831df40ad50bfa06e338a804c03b00c224fa389c2670e25314e4848a5712152d7e3bc878a8c6b0cdc1218354898f08fc8614273812e0aca121c38b07121d8c19b877906b21e2c6c984c716be1adc34e87470a1e144c5c8811904e600dc121801303f20e141f3863512cd09ce19b8359098e1de43c5838b16be1adc3b1869d0e8e2e44289850f1b261e243da827316e52e460b98179217e00cc5c84b5f8ef21d8c19b8c53197d131e19b87630ef2364c3c487b50f160e2c4af84c3098e143c2898b7302f209ce5af827298a70cdc3b187791b261e243da878b06b238dc666849d0a222b343658c53006e0adc86081789b270d648098c7d2012364a861c22b084d42ae0c8815aa15300dc1ac4ff38cba3fca782c33707123c127f6c8770c9e21ba63fc561116d314e78f8c5296bf2d7c1f38763199a0cdc2928fed03d6148c31ad0bf215509ce31a82730a4918d67ba8b5f0ec60cdc0c98191070a18d439e83590f1605dc0fc82b718fd18d619b90c3215109ce3b183371fda04645af8ccd03d609cc56685b884e7025c19b8763070a3dd431a8273218707e41ac4635818e02fc19b8dd30c6a1cf4861411983260462861cb5f21530cdc3b190c30ef242a43c550c3866e0d541c58359199a1d8c6da87790f16148c4af8037218332fc70f81eb012642ac0a984229b6b1dfc6da50bf8a2614440ad50bd8ae6050a0c5c3cf0316254a7dcc1e11f7e01c2799c74f089e196c3154cd9842a0a1a55ec18119b11b8e28785670dc51b7e2688f330dbd285e19683bb16790c5e2b285af0a1e28ec3b08da51ade285c18b85d30326116c27e8fb9157942ee1348b1f0e8619127d8c3bd1f610196117808100c940262888cbe8d6b1ad480448018e7e1ec20b8c33f1001045e5028117032605c285cc19103d62fde04b830f1bc9285e2b28bf680cb019450b50b78a4615c42254ba184d22e8285ac225053d42ce39b85229d231de474850b183de1f1a6b7c5651add38ee10c8e3a9c3f16d470f50af84262732856c54d112142ae0bb80b902e53b2611690ab1d910c26184831121570044004801310b9311e6648c470d62243231ec7b31481017602e822f007118d63b183850f6218f431a8484a15317dc3a350858a2a16cc8424e078eba381a853c7b50f1142960358484862f1ee418b50a3917a408445f50a1866e3b141c4887ea13f0ebc493509da042243a84dc3bb1269426615b815302ed2f7e38285cd0d9a2f7a84bc6c9010a05e415f8177032203140f54a6f8caa19b4335866111e223944778a6f11b542261ac908906a91bbe8038cbe85c31a8417086ee997f12ac00b8cbe99c306046704207840e1d1a84ac76315ed424e02988c89bbf002404082391bbd398e731890ca123001412e508f87621002846c011001222a2845c36506ce096412b8b44a11308b41ce4dad8b3e36b2277c49909de1732578c59715e141ae39e877b0efa41aa843c32d167942162a68a050b1d420e2bd8ea8a1030cdc58c507f85ba148a83ec5e50c4d41ee0738b6a9c0f03f47034c958eae325283cc24b1d3d366e3b98d9b1549381e7038b3ca0ef1cdc28f4f2f85ba05e22f6c5ed1e5d41d616e844b09860af2839c7bf19f941c62248524a0df0bcc0db506d806e108a1e5c7d1079541ae754851c987b012c61e506997321e2a833c389163d3ad61c487671d6932fe0078019197d1bce1d786f29df73bec1cb833b10c1419648d88c09eab1a941058f54a0c705fc64e872906cd40f61968773207a306a5e3c6d704a22f1a830c187030a2aa41b350578e5a17fa81fd03f11ed29b633b8a6ca07f192c32a866120ad400e1c58337206e0d4a7eec40107fe02c481f442f868e10ba7e2c3b51fb930ee3ad8c3a9c331d9c7e245558aaa3862713c7671c4d194e3ad86529efb1d8c7be42478ece091a5a4c67d169129363e08a4c84d70ed41354d579da2355a7a4c6d11e912c4e0508b1289c713442714f27867a3c9a5ddc759177518f63b1863c9f8b0e347e24e1981f638627edc4cb20053e763df8c509073132c41c4d7d8ea635f26e4c7531b912c563b38b14958f143c5634e278cee389a778c7591de130be1cb8f9c975f00247ed46538ca630ba513c75d175d072e00981ca93ef289c4fb4f7d87223df21c1c7670705091e19e82468dcf1ce4373407780ba01da55ec76115792d262b78b4882d31d4c0b44b6981422da2088c33f0221417e1c58a08a0bb15d46d7505b8eb22cea42bc73910ad37c63b18df09e2b077c78a46c78bde1b1a4a9c0a112a52eb60508baca05b1da48164fbb8ec23eea5c9c75f17251bf63b386fca0b317e4661500b872a0d6a16ec4c52015080616e82009a570cdc6954b818722192c4d58b811ee1415e490892314db17ac53650558cda227a829c067053941466e390131211413e65188bea09b0cac1a5504b8cda0a12276c7010e0a)) (q (ReplayFast.packedGroup 6 0x253476c893907760cb459e8e8513212be640c894d1db224e41dd832d1d0a2644737857313f6147c2928745085631d447886691ba2181a08bc819129a3b6449c83bb19b6045a4fbc33b1449045e46a89f7134e2d7c3bc890b11aa3b6449c8819022e3a2435b900706a2378c71a49f790323b6449c8117041616f41a1878f0792267c6af8991151a143c2b3852313ee2d4a40cc4f710321f044d248199fea13dc1ca8af913323b6449c839311e220643a888b70ac21edc4d38bc71302341c3b983d1154a306c50c879701ea09342cd868f0dee43c42e784bd13961f246bf884d0b29206676c89391fea0e4c478875109ee0e5445b8af9133215843db89a7178e260440c8d070ee60f4450c87970b361b4487884e30b9d206627b87b7134e1dcc76c89391fea0e4c478875109ee0e5445b8af91332158433687b7134e2f1c40c81b5136616446838a190b7e2f8a40cced912723fd41c988f10ea213dc1ca88b715f226643db89a7178e104c4c088d5065a341c1e88aa5183628640bc879701ea09342cd80730da202dc40c50f19836093455280f507a21dcc19681b5037e20625e3c3d7178d42663a88a198ee628626f1c3592132378a57cc7c309ef2be4485448189ee15c42404f358ea227c20d8c1b11e6938162298c59105e094470250ef93321f0c57ccaf90f1243b63be877b1c69439e3b087a89feb28248774ed99fea0e1c19b835314123b6282fc42108360f745234ff59fea439c53f89989feb417c19b8ff4a0bf43c44a6905f0a26002c4d390e71332147c2b88c7b11aa148c22582dd09861e342e88178a0bf43c482f88b6a1cf25342de90ed0e9643c428990e711e21e3c03888b703820cdc1ac83c90a46267c4eb842b0cd23f543b6877d0ef60f043cb87991c6a101465082cb155e12b462750f1866e378c48550ed934e43b466f50ef9db20d6a876c94d21ce23c431a88d503761ecc4d290eb87621b02873d02112153b6676c890aa0a70e4419e826120a63df26f1ced906b1045e1ad835d022e22dc1cb835911e20cec19c88771bc605e4040890a9bc725341dd8751034a07640388c2b1c6e269208bc11b073a0d6487087390e7e1d1419d851f0f12255c43b8441006a116c0bb811702f22c9c2e8854d0af127764bf80a500fa378c4ee4ed98472089c43b4e89941229ac649887698ff02040bc4b998f861e32581cb03133201c463f4663887e3a2213ac9a50f1609d44b7857519f627ec43b8575147e2e64485427592161adc3648ed921d2267c331845f0dea003c566877d147e10ac16e8031006e1e2c2b986a50d96266434384e521ce0bac15c8df511e20a84153839104e943a663e8449159a003a76cd0e918fa3b643be90e4a1d3117c44b844b159a148c39e8513084e41a448550e78efa1e2c352866b0e0d34fe1ff8281050e06041688d3ea1cb328c48550e38f821e1a09ac5350a6603dc09a50e18672088c1ac44958e9a196c2278494a1bf06fc02685cf016a0a1a853cc1f04aa3caa5ddc4391d11012e338874f04aa113c5dd8f33171218b42d0872d0bce17947af836905aa03fc025504d8ebe36d280ac0e120993d66036867d05452bfe2f58afe964f16245934c3381420c9c7ac45498cf61b9c58f44dd85de0bdc3f6410b8a2e042c2a4404b96ba28543f484dd0f96012c237410586d20d940c48104848f091c45b4aab859e009c55583a70f2e1a5c0f880cf18653e9e167802707a22a9460d8aab0f2e03340f78c349d2f110421c8e969a3715c460990a70ae2304c3c585710a3e1d142928c130872346c7034241848207e46a04f998bbe19342ff4f1d9dd622fa756c6fd11f5384e2558019001e005c21184270a39381e51f851f1b371cdc65f4d538e7a1df43bd852312be003c2254d3b8eaa3e9a5bec7450a0a2df41c046d58daa094c3164cdd85ee0a12603c3d11b352d563b98d3a967f013c70947ad8d4a3ce238dc0e71e011bf635b9014856b0cb468382b48de7197c38d46a184aa3e64329836905aa382a24ac0fd1c0e36dc3d68538848f1a8424a86f30a9e0fcc43d8e850a4a27fc2208d77087e301c123839f06b2082c78e46a1892a1a8474289fe8d43301c2a7867d0de609a43b3833d0be6315437e8457167e28fc29284391aa624c435082088de7153c43d874b114a0f1c37989ff0a1e366a379c8a5078e1d2c4568b550de6228a5aac54f180e33745aa4c078a9e147c292850f0a2611046034bfd8b3e14e224ac495116631bc5b188b0892b22cc1f9878f17fa3ab445188a11faa30a41e086c90f1a1f144f3849511693ab675688b2a1bb1a9435b8df51eda24c286dc1811a7d061e1ea83a7030e1e6286cc7010e0e1b547ed50d7890a136c38250d58f822a0a83ec6cf20f93e7636189309e3b22d42158a57116e1d9c19b874b07e60e2444f86690c06177439288a1044e22a428987471e3a30a41e0843918261e5c3668f9d1166125624a8cdb11393e767ce85650d16116431f4f1d8a26153c28f4d5384162aec45144959166229c0ae88ad14e242e445480cb0676333c28984952112082c11685230c6a227c21588bb0cd21dcc1e0874b19021e5c3cc86031e3a354c557859b0e5a178c40c50b98102261c11c81792172332a24ac15d199e144c24a820b045a148c44f842b0cd2181a24ac89d0a26147c50486a5092a2d7c3c6878b1852) (ReplayFast.packedGroup 6 0x253607c81ad024d224e1dd8c2a910b3edc44880130012004447e88851136167c84c809c910b004c00480110a3e28fc3bc885d0e8a1cdc3774709864a2cc2294c5450ec2165c26aca19113512fe38484bf1116155c7428890897f1c242a78529112a135425f866910fd14a62a78041007610fc4d684830a2213c463e84aa89ab1c2468d854f013a1d4426a8891143214a455244d5808200f42878a0b2196298c399842b09aa02c2384c54f0082004c004803d002223f42a9855d1122222c2878a0b14c61ccc0588dc3099210ac44a8fed09ab177c26a44bf8c96010401d8487087e28a444a86611131090e32586b914e618647f980b0813b221404e82430ec6026c25f83ef1b42226c00980110012231c1e087730ed222443b380b10e921cdc6378eb10f2e1e6444986d90e12220c1c58389211a21fc650885d179a147c84084ad216d1c2644282430ec6226c0098011001212fc08b88c6897f2214121876311361dcc3b488910e92004c0048011097e1f0c3e088fd1132167c4a644bf94be090a1cfc7330f822902121c39f0486004c004801108170fc4434439f8486267c441888500260024008877310ba02847858899097e0e7c205894c897f1e243c68ef30efa1b24255440b8b2e010401f8013001200f400887c3081623f41c2859f0e8a42b21cfc041007e00f41c0837b0e861cfc1dc878917d2225c3c587090c91090e442809d013600fc0098009007a004446382430f1e0fbc1c28323066e220c7c7874b12fd090e00980110012231c442803f007a21a4121838106f60cdc1dc8f8f1332100484681c114fe224a121c2431126004c004801114fe21a2121c013001200444348779118e22144468cdf0f662264121887f21420e444418f8f211a0c9c1a58d3303822174070840705e232c455d8ca30faa38ec44a42438026004400488690ef2090c44a8ca310b9090e13b8013002200244638885007e00f41218d7b11063e3c25f4243802600240088869118e221401f803d073e34ac121838510ea0ee466d49a78a2212aa4d2c73f0f11267e44280091a560e1c7624999807600f46ff49918d7e22024c0c20b18c52536020803f007a321c3cc8795112e0ee436687670c921d0c1c249239912254a485cd3f080d13de380870703020b547ed4117875e0f043b9832701422dac5558aba816302c44cc81171246028448584f71299242e48580b121dd13de27b87b5134e0c9c1d7897f96d62aec4b7c3c104e923c6036810f0f5e292c7df48d58ee63e9a45bc5531c7d20ee1c7841705d625fc086813916820dea25fc21513a50dae1a482758ee62aaa0c1c4eb02cb0bdc38340b1907602c43528b5f132102c625f8b331356267c0588ecf0c0d02c608b8923014212fc4d28b331356059446a899f1302082c1b582190422242c47880b107e60fc418689a7164a43b43c586b71c6a15ec566842b12de17fc3b98c9919021384395818318b639144e240b1822e248c599899f042208641b580b1068e12fc4d289ab1302253455a8275116e07044ef8cef202a0b243e58dfb0fba2af40c68dcd00b109d625f85bd022e248c05080710ef209d2058c117124602c44d383f11ad502c605884bf166626ac0b288d5133e1e3c4c8896f1d9f10ac56689570a461cdc39e890b0ddf1bbc35b878a9323059446a84bf0b7a1a94485878d177a1e2c3e2873f0e7a1ccc876877d0a46021421c817902ee116c0eb81cd02b62bac767857892df12fc4d28117124602844c08df50c0e353c2ff88f104320844392872b1216060c27284710e0e1bfc05682cb189e37343cc8c9d07f227120c1c78f0b7a045c49180a112de2d8c4c8859f151204d41dc88b71e4201c2058c1171246028425f89a5166626ac4cf8981095a138435487070dfe0b2c05889d5096e0dac876890b0f161adc71a8a3f16d625341f889a7190227140568a5308e2167c4b78567132102c6599899f097e269435489ab09c21c1c37f82cb091e26042e385cf030602c43ec88730dc2167c4c88c1f0a1e2a3429185670856119c4b74165822e248c0b28eeb116d37566ea8acc82cb045c49183b302c92e362ba8a3e82cb3edc4c88ed90aea05944b741a989ca2b145c6859f0b2617346ee81a91bd6431438241659302045c49184bf134a2ccc4cf80a10aa63da44a684e507e2269c5c6859f0b9a37740b281a91be60d2c3948f369ed3154c0dd8f0f16c2373417885a11be53b666098a3f12161e2c35b86c91c693abe1188f929d473efc0988a4a9d1315d47f34b33a1ca1cf459990ec9cdf31f47a78f69194535ae5b5894c98f301b41cc82a695ab09745d647af8ade1eba25fc4bf129a3c2c485441f871a0c6c3dd841f0ec62b547df8ea31ef92d4e0308eae9607098485a4939864e0eaa43bc6b91f1912fe25f81171fc6248a25fc4bf134d0ca61a58329069e0704093812d0802101c0c480ad004631e241dc553132220662a78a8c822f045c43b8b530dea20644a689990d4a3b6449c875107760cb47c589a700e22c0c3b98d6b116e166c2d181c106ca1e5c169868f1076138c6f1c4bd0b9d19fe33f8aa298eb08d430c4b538d4a206457cc78d15332d7c3e24877822e1a945a988b70ae62ef208bc11713322be44cf887716a622da43bc57313f641c428f852520d628fc43b8745087e41cc7548c750d121acc54c4b539032))) (q (q (ReplayFast.packedGroup 6 0x2c2318c67b0161188e33b80b08c3f19f405846118ece02c22f8c675016117ae33c80b08b731924058453d8c8602c2295c641016114a632280b08a0318fc05844f38c3626aa25fc6e5016112c631d80b0895718c4058445d8c7202c222dc6330161102e2f880b0865f17ac058413b8c36117204ec61b0d0d010630d845a807f26fc058403d8ce602c201dc61b0d11004e2178953002305fc2004009807600240088013013a00fc2b98565211a224407e8a17154a102c443403b807e00240088013008221d404e8a8d112200ec84680fd142e2a94443886903ba1ef42eb8b2702e500ee01d803d1515010604e8041110600fc01d8013001200f40088eeb076621ec2b9813b034a078c5ad88c6808300fc04e803b0026002401e8011065e010443d8573027606940ec88750776423a020c32f013a010450b8890865f0104448803f013a00ec0098887065e423407e87c3137a2a9457e432f83c60e5485e4041807e02743a88041007a143c2b285291b49090e2608500813703f45524093850202b4141403f813a1d4404d84b1007e15a444880130012004447e809d0026002400880930815026e01f809d0ea201c40098011001212c42ba87790f16217465186b70d9212ac2258acc8127167c50c403f813a0cb412188910962159c445850f007e12fc0098009002223f404d86a50126264444c409b8486224425885671116143c25f80130012004447e832f1132026c020803d1f161e2c3998fc0865f010401e8dcd0b2e1e2c399854c8127010401e8dcd0b2e15343b287610162379c44d408780a62f9a01fc2431122004c8468009002223f40498041007a06940da8875007e220c197850f09e614ac0bc8b7302e6021c16e8589178a2c62295c1a500264234004801111fa06d443a809b00222c02279c179098a2dca01fc09d0ea212fc009908d09e604744e681210012004447e8243112212c4020803d0a1e159c445803f0a9a1d943b080b11136196c1e881bf013a22345d6908b005611c423685c31fed00fe12188910962159c445809d0ea212fc009908d09e604744e6820b024203d4004801111fa070444381bf007e00ec29e852b175a16e443f861105420c344404611813a2eb40f7888d0c96184444a8d8721161f5c44b88370cf6115457088988c23192c04e8041007e22346ce80b1211600ac238868109ca22622dcc09d111a084c610452b813a277c1e8889a89e70024008801311fa42340e0809d13be2a9444d432f848622442b384b08487004c0048011013a1d4425f88fd211a12c42938579110a03f41218a290255090e0098009002223f404e8751097e423407e84b10a4e15e429585350b3216844dd85b9110a21a422f84f3167a0d8c396832f0662187c43f86110c46090c5208c0d15620a6c443462388a620d412e461188be0274020803f05a6096444b84530ebe19f441788310c8620a437286111131187e04e888d204913ce0098009002223f404e8751097e423407e84b10a4e15e429585350b3216842cb89bb0b722214434845f077213cc44b84530ebe20bc41887b110521b3437288990c2221fc78980471c09184622f8041007e223433e8d9d0c8a22542ee8661192229042ff86ff095e10ca279c0130012004447e809d0ea212fc84680fd0962149c2bc852b0a6a16842cb89bb0b722214434888d048613cc44a86a10bbe21fc52089f110fe177c1dc845f111a0b4431289f5015a02bc38288990d0a184421585ff0d4a3e2a308c0410076121485987ab0e1a1ec2279c013211a02743a884bf01fa12c429385790012004447e852b1376090c29a85a108be010401d888d087e187c16886250c46095443f8a410d0627d424280ad21ae226430885230d5e13cc4d3461f9e6a0272121c61b013a1d440098009002219547f6861f113210fc1b483250486220a295c09d0ea212fc0098009002223f4442886908be03f4282872f0a122cf41b488150b4214ac52f8f13037e21fc093812b004202b405785cf12fe02c412b8a7f1fda10fc2914a7f8e5614144468db70a4610ac21f8895155e17fc25e8d7892ff12c4020803f0ebe25fc6ce86cd0dca225478c889894bf0b4404e84bf111a1f9c3ed8a29024e04ac0108e1100b128a60098009002221a40e089df87e2221a40ac09d0ea212fc3978b3d01fa0da416885070a121cac28280130012004447e888510d2117c29c88150c3e095412b887f133e277c6068a41025204ac0748027005228a2520c09d097e00840118025024e2734514c6030382220c44a8d95110d277e6708abd004240124cfc1bf2021266655c802b0bfd2056168845f097e12c40098009002223f4020803f111a225c229875f106e20c440a897f0dca22644cc887f04ba36740f788950cc232443004999906220dc168809d111a3c4c12687d50fae011c55e497f9e2211ec291488588be027407e859f1b5a2ff429a83d707b21cbc39383691ad21894366889718b23c44789867d10fd16e604e80fd007e1cec399876d0ef2226c6b4859f17fa1b3429a8e8b0e5e02c431283688a8b03a46c344d5987206fc2e744b1813a1d440098885211a1354609854520ee12c22a2c891210e0272258ca3f00262214846809d0ea2135444880fd013616e41dc809d0026002400883bb154a221c258886889ab010401e85450b2e0274505876109a9) (ReplayFast.packedGroup 6 0x14f24b0c5670c8122be4cd8e3713392246009891f0726303a009c013120d1a26476865d182e10fc344487f96623b3220ac61104d2222c289887e85b325ec4a24131962a0502009c01312923c2c20a88ed05b22244457873f0e7a1df47a886c90a460e6418684c5057e0b044f082211662027c16f89fb082e3c840989038915f2524785841511da0b643c4878b1946288c3648f510a22258456688af11a2147c55385751e5d2586117822111fa27ec2ba8eda915f3c2c4cd8ca3132e19843c586a5082a23b4457893515320c94050877307663e9c4e748af8f161b243528ca307320c34785899b159a265c2158f9904d229cc14e80610895224600988b312c21e2451188af112223424b0c779133a22bc77046d787ae1b5c5c18bac915f004c4a48f0b1336258416c841511da0c345928f510efa3d3c3c589970d4a19844578dd4953f17cc54f48af80260b644a48f0b082a23b41868961164a3d447a789970efa1e2c352899b0cc22a6410882190a2202842ee85df19322be449a838d04d2184414e829f0e8e147c23f88af12ad2be660d8aa504ba03d465c4a9f8c220cf43a34a999eda181a4b0c01305b22524785841511da0c344cd80a1041608c41178221132e23f433080cb0a263bac46883f1133a148c2158a570c06181c39685e30d4a15143c58c990f961df44078f5104ba25840428c1b056605dc49a8aeb14950b6635b82d892f328840208e58882b266c4bc82d90829283610a89e9864e0ecc1a4441584ee0d0c3c5878d0efa0c9c7a889e906920ecc4688f5d010a05e40bb8415039a2c9473f90c093d31e2c3be820b042a265c7548a9e92f319b435286c50d6e1b244cb8f5107d33db46fa401380260ebc4768907064e0d2410a8e6f132d0b663bd878a8027004c48382d911a21afc7c583e891233bac45947a98bbe02840d38df3077a390c1ff43e987e60284038907b11650b6635f83af0f161df43bd8f51064e27a4717401385b20fa4468899b07e60c9c1d7834916d6004c3088269178a265c330890711221a9435b86c90f523d4430f8511159a041e083842b1c1a14a2448c3f315f11ea635b86c91ea21df42888acd1faa387c16e844b02ee2fdc2c4889101490fa616c8bc5064e0ed44cd8979132e2dac7e280e301d6411c0d387a906910b664cd83e91532283416c4a9987d20fcc54c41a7877e069c20047a9877a30421f4c6a51336195448386c50d92265c7d185df1ba90b66645899c819312fc31887a90f4e1c5406481a305b2259c1f445498a92019c4bd441f87be107a5f3c24b0b7110361cc840d148e2f66086837a95371b4c32a844f1bc22a6a5e5c6d301422d525e2c9bf120d2ec61c889e697570e441348a7280270ebc0508979126a426c0094ba1975e2e5e08680a4885f0e447608f7d16823f1a008c011085d2b6612a832501420da45d8818915b23e0416480ad1ee52e4e22f8c5896f718441c24b798a1e18cc3a340098012417a478c00911e120ee004883a96e70024751441f8012107a4eec00913b92d6e0048fb8898f00242634b4980123a5a5a0c0091f552cce0048c06966300248364b2780123a4a4dec00913792c7e0048fde935700244d54b1780123f8253dc00914f50e0e0048382962b00247df48978012225a442c0091109220e0048882805b0024016487b801221ea523c009148d2c060048b9695a300245684adb80122b6a55fc009157d29960048a64861700241854aff801235da4acc00912b119ee004867a931700244c544238012108a214c0090851129600484a494ab002452a44a78012129a213c009084d126e004849a95670024559497b801225ea4bbc00912ed259e004896687c700241f1494580122512182c0090609029600480a495c311446684add8f1231143c64acb9e7e24a2560c5670a852abe0738d0a927f002449f4aab8d0a13ec8524a9b889e196c3698ef101e22fac6e447138c62184413485288c37186c63042e18c360b82058c71301611b8e37180b0848309040584a8b95fe02c253fd04d016129ce7ac80b08a9315240584a6d958202c2533d0d10161298e6da80b094bf186c6294a4197b202c251cc61b18d928a685d80b094332e840584a13992a02c2503ce4d0161053e30d814e93f3315405845f78c3617da4faceb5016127c683380b093cf2c7c05849df9dde02c24dfca6d016126f67d080b09377380c05849ab9f0a02c2428c8510161269e7f480b09323359c058497f9d6e02c2466ce830161226e50980b087070e0c0584899940e02c242bc85701611b9e37380b0912f3e5c05848959f9202c2448cdf1016122365c980b091172c540584887969202c2442ce190161220e71380b091033504058487f919a02c243dca39016120d654d80b0902b186c7ab46478c8e02c23b3ce8b01611d966ce80b08ebf39ec058472f93ce02c2386cbab01611bb65fa80b08dd7319405846e59ba602c2357cb1701611a8672080b08d1329cc058468794ce02c233ece2501610c2e18580b08cf727e405846799ac602c221dc43b016119de5e580b08ceb3064058467396f202c2324cb7b0161191656580b08c872b74058464194c602c2137c26f0161099e13380b084c7098c058426d84da02c222bc457016118fe37680b08c771bac05846378c6e02c22f9c5f3016109a613480b08c731d7c05846338eca)) (q (ReplayFast.packedGroup 6 0xbac5d68bb515751c46343892f0c92004c4be8481062e259430f80a112020c3418585610aa622b44ba806d18f218cc4438beb13762cc2185c3f30e222614185899713111c4626884cb0cc22d5437f8cbb1cad1a1e324801309020c5c4b2861f099a028430882690d0e1c441c6887b135e25d45be851e8d0f1924009894309020c5c4b2861f1576267410588ad00da1a1a4b5c99d1159192605089910c911ee6344892e8e1b18cc22b85288c930c5c68d8964862f1924352898d062d192632489430e1a1c8e5cc80128c930c5c335870d002625ac4738481099a132c69486a5120219244be8abb0bfa3a14233855712e919261188a8a862f1c34009896b11ce117c24089850c621c8c4c484bf0f72272418b84590c9214f439d82670cfa029218bc7b9062d1c8e05089908e1b25ac47380a10b7a1574386878f00e21c8c4c2831b132f3b4465e87c107722ea2391c98d0d4a326c3b6878a8e1b157426684cb0e4610ac3868bdb13091c364b588e70902265c333897d0e1a24024cbc7230856157426684cb08cd26363358d288e4715742678989099a02841f88943133a1c8c456496b899a132c33887bb115a25ac4c6846693231dcc64d498d8856028426784cd0e471c8c4ba85330a0a148a4b5c55d0aae004c74289748f7719c44c8462f8a661cac4814481899e133426580a109021cac3dd80130c5e259432d896b0aba25d4233842b0cff143c291462f8c5e262424085df12fa177426884cb087e19fc4c286550dfe1a9476f88e7131a265c4a147bb890217742ef897d0f7626144cd867f92021aec33f499b890218bc4c4872b099e0284020896512d625d43b08d6e8f7712042ef897d0bce1cb426884cb0caa1eec4a1898d0dfe0ebc249848b06920d2c013821d1016218c35649979cea24023ddc62f131212042ef89011cea25f2317c4810e4a133c26880a10f291206050848112fa193c4814481814212044c28655120512064cb88e70d02134426680a1120618bc32d824b12ca1eec3c78a4d090201c23ddc4810026266c456899d128626243dd8d96933b1584660499b93360c44480499b80da28bc4804689878e3b42240c43f090215c4344499781421974481498d8cba02844c689029323158c697498d9292261405084d10e4a133c3ca8e91131125ae2ab8e1c9293197426884cb05ea1c12481c4cd09a2189a37ec05915790f263c5900712050c161e88a1280e30f244a480a100e21bf439e877b19ee148c48d895f098a1e340bc817711f61f140c8830512d51bf64a48f90879302840388949114e0c9c1a48eeb118a0f244a5821511f623847ea877b0efa33dc37e808512d605e40bb830115a1252600989490382158465e8991131a23641da80e7065126464a4801303820284038898d121e337c3e28fd50d7e1dec3be83af1dee101c175896a931b004c681894892d702144f08097013e07ac0bc49498026028403888ad1d1e22ea385c60308da177422685b90e1614a2124ca570492118462b4935864a08540508e6b18961f2c17b8ce71a31247e1ca8c92920f0c3c18080a48caf2c541328afb149515262a4803e8ca3177c32b907d0ca2189c41e82d32089004619280a11c360d2c008836691fb1a1474a42bd95da0af2476c33f18bd23462f9826314cd22ce36685b8915f1a0c573489183be40d2442c1df07c51e8e19b838b14963c5458a897b16b204e2388c06d11091b8e1c88a19112e01b422c46899b8604ea31ecd211d510d461cc8b7e807b00f41978a4085bf10fc6b88a0f0a4505fe1978746802705fc4a482df0efa1dec7a88013133632dc80f4013912205fc4a48013123e0b7c3bd877d1ea21de44ce876d0e661cf439d86f506a233347ae8523126a10e41e8868b14250d4616f8779112223b40bf89490026247c4ce8d5d199a24d216fc013123e05fc4a4889111da333449a87891446357444888ed02fe25243c48cb70cda004c48f835106b2082c16f85dd065e394c4cb42df82fe25243c48013123e0d4416f88b31446333449a8b79013626321a8c2df116622440bf89490f121f045118013123e333449a87510e860c8c39c8339067623f43b983d10f46284c59e868b0dc6263216fc17f12921e243e08a23112223b4009891f199a24d41ca8e731ce2286c1ad87430e8a0ce459888fd1aba148411f905d0ad21164345899082ff18f4459889111da05fc4b580530ce2004c48f890707e61c446658b4d073a082c1a885130a3e15e4089876913ee40ac1418f5b04960e140cd80db0ef21df43bd801702b20fbc16f90968c7b2244009891f120e0fcc5c189350ea201c43bc863d1eb60eec5e2840511a206948038a71120e1e2c63f81731f46054c47e417f920e224447683f30d122fd408d8b83126a426c3a8832d15e60d9c038878f0ef218f44578f5b080a2f140bf8fdb16da1c1a5fac8910d12004c48f890707e61c446658b4d073a082c1a88cb50a26148c2158a570c0618442ee889b0e8e1df45a44b4d8026247c48383f3112229c45a68cca97d7115c0854bc587622fea5c1c0131f951a26476866d0d12266a3d1c013123e08fc2248acd0f463d4429186c30e82185a357c6b90d5d224644880131ff922464488013123e241c1168b8314e2333c85c88fc970722444a48013123e241c81088b311a2426c4ed4aa785e20f0c2024a738c62) (q (ReplayFast.packedGroup 6 0x2dfc7b589a896ff2e0c46c8b7f124e26a408d873f0e7a40343bd877d15fa304c1ac89a319521ed410586690762148c58e842b16920bcc17689730af2069c029852714ae30525c1cb7f124e26a413b811b19be329c3da8ccb1ed61cf480687830ef61df42918ef7098a05dc0bc819103d6430404b80c513c2275a5bfc9a916fb01c466f4b5b866e18443a34833906621525acd00d18fa404c00b4b5585ee22b25a6c597011f18cc287808e968f10cc415862e855f0abc35b82ba968b2efc4884b3f905210ca57dc6b718d5007e00f8fea926b1b342804033806624d2328c0330ca1004601980108f5300cc3d44ad980662b620d4c03303512b9e0198f68921700cc485432980660ca2025c03300952b060198c0089bb00cc26e4aa38066324215ac03305692a6e01990c4951700cc86d4a7f806631c24e5c033139528560198dee93df00cc61e49c5806640ba4dec0331a2126760198fdc932300cc6f942fd80660bf24c6c0331e5509ae019826a931300cc6df4985806636324bec0331a9525d60198d42838b00cc0e2496b80663a3a4b2c0331fc925260198bc2928700cc705492f8066271248cc0331e11240e0198e6491cf00cc76948cb80663702456c0331c2122660198dfa909700cc6bc4843806635d23f8c0330fe120f60198c5a904b00cc6ad41c9806607223f6c03318e51fa60198ce68fcf00cc50a44978066125a3e4c0330f911f4e01987d28fb300cc42547d58066210a3dcc0330fb11c7e01987ec8d1300cc3f4409180660242343c0330fcd18f60198c208c5f00cc41e458d80661f522c5c033168914ee3c680850795134e134889889a3326464084e508ce11c40288c1e879705dc0bc8aeb09a50b66399873f05b106160c283ca899f1b343e244cd802e0064007893e8997162c2c6874689272f844f74491846a3b0a245c50f14fe0cbc31e448183c604f2185c5711379023e22b8ac0811b175c06385d2806700cc266808b8a1e159428f40338616120448c808b0066250c1c98f65011a2824412408d8616120448c80331286022c1198b7080670234045830b0902246465e899d034a06ec45688cb072e28240bc8a4506b600cc412408d899a15847db88ac8117239c265830b0e9a18bc29d84930922122c047808d0116133c26889030f2a177c4c489491a4a3a444c244cb9286132c4c287c11535132e4a188e70c5e14ec18584cf09a2132c64386ff1d0e2622317c65d061514ee392871f12060c2a266c30b0902246424984910916023c046808b099a192c32e865b0caa193c4738965130a349421f86b918e9133629d89750aa61334185453b92ea14ec4a186490c5d14ee317830b0e2232b44c486550a76153c266453b8616120448c84cd0ab622b428f87370a7518be18587590d0e1e22266c759099e1334317430b932226243bc8789132226243bc830b12ca1ecc4c28b6d131919d63a58794861719d418589188ceb2a2c4a184d109961a2433a85eb0c3e17c44be89848d132a2c4a186390c221ee44c446758cea2a8c4ba8a8b128625ac57388ad0a3e14ee3a584cf099a1d14282853b0d123b44078892f07720e2c1bf4ae78e96133c266855b15f52a8e545894312d62a324bec8e705ea3c644be467593122a2c4a1896b147e19d44ba874f167e154c573467588ae143c33a8aa2967f2a2c4a1896b099e133457dcb470a652b9e388843a95472d24290496b8aea25ac2b84a8b95162a6e3c48afd0e961a1a545c3f3197626463a5899094cf1d5c46a4a4d87a240f2520c753186128be3a98a9a8ab31d7486444958ab2125250cc4cd214d0b3e3b982ce830f1dcc0c3465f8302418a043c65f010d284e3ab8bc6941f1d5c83046578732195a2a4c3990a9127262b8851e834f0ec40d349bb8eb238724cdc1d702f11b5632c86d48eab1d545fe49978abe2cfa480c2771df523c61c390be91230e64448487b8ade2faa3e2c75716a91f0e1c788f080130e3400447bf8ae2304a3dec09716b516f62ba8cfa80e31f0403841e78b7a079a0f4c5bd03d107ae2de81ea8af316f42bc45db8b7a1f1227fc5bd09fd140e2de85028b7716f42dd40138bb6004a2eac5d5002517662ec80128baf175c00945d38ba6004a0f0c1e1002507960f2801283a3074400941d383a6004a0f1c1e3002515962b280128ba31744009456d8ada004a2bbc577002513f627e801289f313e400945b18b62004a2d6c5ad002516be2d7801289e313c400941d983b2004a2b9c57300251ed63df80128e231ed400946c38f7a004a0eec1dd002519263e180128ae315c4009443b802615c418bcc130f110c2e18b896509020c2c4be832f0be221ec21d430b8c92250c1858b2b11cd01c63d987bf00e1192618b89650902028432485f10d85192618b896509021c443bd840b10f619244be487b8d662a8a388c0a108761b0e4be86490d0f133c268876d0ef21e544c446498f120c2c473866907e61244245808f011a132c3e08cbb130a2db45f1443b862e2594240843b087e2b34324443b8d8610ea185c481061626fc48046498032005c00788248617192400980a1062e25943438575115a26744a1854f12fa1204388887b125e2404186830a8e23153c00984cf09a213344ba853307e21c9c6b489888d0f19240098481062e259430f8687125e1c444a1899d115a01b41d783bb17f6) (ReplayFast.packedGroup 6 0x946128809b11390c5e289875e84a3357c18b88c104a222f41cb8a4506b62ffc81842518dd2231418b88c11abe1d4412888bf14e208e449f8bff8ae627ea128c3c717fe0d64191833b06ce0d9449f810101fe0944126877321321f1400e85a507da30d469c4bff94e222fa535c87514d622fa5acc395141222f47b2903116e11ba618b88c1072a1a4e37488be862f0c5c45e811b1abe1a4c46b807116b2078c1cc8f3096b30c941a18d5f0ea223141e39065059e2d62349c3430236357c2b98693118a0f1c8328fb316b3267484c469383c619242eb859721310c5e6af869311a62e9c48d85730c920c5a349d00d209d188631084531ad220bc3b787d88c431e4439886210d252d562cf85530cd6139473489ee8d271a4c2298aa9906218ba306c3950c190c1e1838b14943b249467a90e29433287c4538393113d22be11b88ae82c727340b1834886bf092c1af8dab0a7927be2cf81a9038a37324dac59f0aa6225c6e742ff8d0e0bfa310c59f0e5614cc39286211ad1156645188dd122e3a2449044c580da15d40a140898a26002c0eb851f1336148c0b98575098a054c5ac844a800736b42cf85530ea226d4544879b1552040407f87270ee21dbc36683650a66092c169844d0c4a14f4271864b0b8e022434380910ab226243ed8813096e11c44f7805500060972044c59f0ea2154c54487710f361dbc4da810115520d9416987270a66189427185c70b9a092c366844d0a7a192c0448e23037211c425b884c8dbb1b3429e40898112167c2a98a890f36225c39387710ede14cc27184530b8e20bc41887d910da12f438386dc912f167c52944bb912e12ec45f48978ac6155c44e8fb7119d12ee4629065112e286435f8c510f161ed439e84e707822ac425d85229433196c333872f11a51ba653586e8912f231446b82f909d219ac3c788970bb630b43c64897918a235c1e082f90e0e1a943c5873d1812227438cc5730a3d1c0e1798d6c817f1b34053838d0f82002406380bf0e32287444b86a50d0a177c36d86d9119217fc2168c4e83cb1dcc3a581e51512233c3cc859b0f2e1b346408be904d232643688d57183e138c3238dbd119107962b0855d0aa622744648a21119d074e1c68649001207940e98a4708311ba65048c9310e918f679e8910842f24f407e80f9161e085c4b9805302362ffc33682ef05ee307c3dc863d105a162c141820f08da11bc26f84368c7b085c50c8972842f25cc029811b17fe19b437a827704aa382401d80870de6188c10582ef121e1ba407c863d0f72085c0158837134611a435a84df0df618a42ee85e50c2a420c3ea46e98252009c12a8f6f056918f64b986f504ee00ec12a863d124e046c5ff82ef0b16021c48785e700a619b4105820f134618a437d8471085618543a18b188c7b25cc33686430c7a095404386f316d2188c608463d8cda046c5ff8643064a25cc029863d01fa38540948b6901c222b438182f719b118f6336811b17fe190c4b980530c7a1ba44d180f901ea33645aa8f808c87084c07489cc8c7b19b408d8bff12e6014c37486430c7a0a0c1428c11841a0bbc2c546e980a604a4095895316d203840c0824d115a3d9c05986e88e070c9402980fd1c2a04a40958b6901d20384128824d0f9e1f5c456886d105a0bdc0598471086e123c25c86e10e05286607e899501e23044336804701ea03e460a8251143211b4571842b0a1e159428e4c158cda011c66b828305de00ac60a4ae181fa03e42c6858b10622b82321c0fd132a03d4336804d05ee188c686824b04aa1f5c321883712e6115427487ba9823046c2a78bff0a1e19025bfcd731b0a0d9407a824d0f950d8e58a814282470944334828305020bbc164836302462dfa5bac2171891217e5048c9314d621a242bc23b0d8a3ba458c8a711d391ae6197852a8c47013466e431f863e268c80684d38d721e2a18fc6f5182201c4493808311ea17e418f8b8311763c5c3c5873f0e7a304c1aa8523026e3cba18fcc1100e2249c04188f50dea2e0c45d8bbb063e15d43c58a3f201d10563e4885e864301c42ed42db8c2209a444584d30c46105442b819f0a260b6c18489070ebe0c82041d09d16ea265471988bb0106254450b893c96eb2dd48068e2c96eb022c49e8cdf0106254471988bb0382176c28783bb080a0bac5b1890f0a460b741168b7481070e4c04147af846a10fc1978614832b1ebc08787bd03291b7e16986de8f4704243d14c178212075408880a4869f00ac014834e89230e5c2484c1198a2243a607cd8f1c02163417683c307fd303619e833f10d1301e2d1859b189e1aa441e404585ee0114143476b9c7626f43b5858c874b0ebc19383a507fe100455d8b6b202a0b140f889bd004e1f3a4d3c8830212269a520c3af1481300632d8da894830eec00847a9875e193c3d442cd875e0c9c050817d0e6203441f687cb12720e9c1668688909f155c2cf8a4083cb25ec0f280088b530cb43b98a4d074e204c2c2884f0b51140622c85008b630f9c2d887aa97fb409c15f4b5b8c022ae42ee8b5a97eb095432e80fd13e52fae0e981e501492f868068cfc909b16543e4884c97b71c443c44bc783ba10725e1c557089e416c1258dbb05392ed63b085af0f551c7638e87a10e2d134e30884d2975321b436e4b998b1216ea2a0c5ed0a8128465088a5696ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c4ca8b0d051d0a4e19f839115be145c1328c168523042419f80cb01860e441ae827701d625e45128995051e092c0f7837b1f9e066c16183ee851f3ccc82d85e70f8d0a263a6806702120e4414487bd02710a26033823382120cfc1c8876305120dfa03cc07911fe030c4a09021122e042419f8391046625cc3b18f7d06fe019c144c3af077237fa119c33f021228940a280c31df225020fcc301152901e61198973051207e403c428980c2019c42c81fb867a3df203cc23312e6030c4a081fb12e20e44144826504c22164782891700f23df4052874306ea392c5d78573075e23245b087a912da23fc3628fc280f30a3c224803900f223fa147c09d1d7e23fa144c23312e61d8c0fd8391053a0a8c04e828910b20cf457b8bdd1efa25dc1878b210d3e11d45e4828b8a36050a144c1fb07220a8c04e829d046625cc2248039017702ec4ab8f7c8467030c4a081fb191625c2111c33d20a60c747be41fb83f6245c47f807118a107e62a481f883f727041c8835a83f311f442c41df80c23af20aac3910c96195432d864f12e225b40aa8a7911fd05560aa823111fd0556030812f10b2042419f8067072228940ef82910e1e1cd40aa854083bf019c1c881df03360a7c13280a483bf042419f839106120a3c0cf819b0e6e0372097c391067a09841128bdd16060b5c18885ed0561030e11180c305260e44145812f046504c611788f68187077c0fc822301860e444bc81fb026208bc1c180f1021a291c152824b120a0a6447f41f984460e440fc8a7d148e0f745ec4131826215cc0fd84f3018625e411184a710f20a5418d83190512186c00d82d9081a29641c0429583f60e44152824b09e6030c4bc887910b20a640788382826307ec27980c312f2292458a83910262393c0788a4714fa0a9442c887904960a620fdc0c312f204ec2798a49162a0e442ba80631c9e29545238a7c83bf030c1c883790f861a1409d85bd0aea396c0ef848303f622444bd850309362d9c57b41fb81861f0c09d857509060e4472d84f909e225ec5b38af7094e12947094131872204c20efc3911cb61a0c111828d052a10ac59881fb083e077c1ef909483bf1f0c06182230416221c0ef8b1512f60ba43668a571346263c3b98d68910f0e44262441f87221e8a1bcc0c3044613cc443837912de21a420f809d046221724b7c0c304460884112809d083e243a1bcc88709e6030c0208e5906f2088c4b78879044224124b7c3910f46030c1c8884e910f0de41c887a30186088c11b809d083e08bc443890e8dbf353436f8db6910f030c111822f008239641c8884f12091e8e0f186578ae6050a279c10907050de61118295072213cc39b83830a3e0de45b9841689e7088c146839111da13cc42c8549844223fa296cc690ae513ce111847d845e23fa098ca4b02610e0e1c88a4b162a04e2145c22307220a2c033897b06f50c1e49286811241088e111830700110e067cd886886e7167c6be4307860e195a14cc557089e196c3a68d4c8467019c1b942238466088c1328b1507220a640a08067051e0dce4bd84168533088c1328b15072204341bb8a47082d088e1c8840d053a019c4bd82228483167c69d423396e60e441198a47081a0434147813884672dcc1c8841712f6019c14e83770271088e32b841681870e44134838301860a74033867b12f61d1444a81330a3d030e1c183910186019c14c86e70cf5030e1c1854904d218441c8847d012e030c19b89f10f46088c1198adf07be13ca061c9a704d218441c8837317622b7c1dc83df070208842f980c304810e06134839106e62b7c5d883df0c220e0408483b908fa025c1c18549166213cc117852d01871b340618fd1121d14b613486111d722202279c4a708521bc4440437388fa077c1c884f306e604e2279c47d03be0e0c1c8841688fb0e0c1c8867b12f61d1419f833d1662105c5b9852085430ebc15088b9015a11f4623877d0f12331c217c773085d11f6056878b0f1a1db4663842f87820e92166c77d159a1e2422585d118fd0a860568573015a02841938abb16d628fc6098c470f0a25bc66340ad815a4034651890c815b268415080ad13b23c3c16482eb148224ec775896b034e2cac55d88b913520bf4479820b07222e0482980a7016a3df43a2833f00362b1c82e8061132625c414e8bc304d102b6520893b121a0fcc46b896b16562aec4d488f30416086410887790f16311c51f8511159a387c48380ad15fe37945fb803118fe09940f58137053902b6520893b11ae2dac48687790f16311c51f854f0a2215ec3b18327075e02842178747117217740e090150e620b3420387d10fd602b4529852d02550a861d7876d16da26843948a4112760d2c1a4821104320d0c5e7820b0e4a0fcc15088d701c6221c3eb85910b261dd43ea42a1921a1c943b689a10f161e2462385db147e14445668e1f0856241c2ff864b09e63dc4134847d0541221e49d89a1042208641a18bcf042a028407381bb1e1e276407188b905d60b2471d87d717023f3c72488370bfe15742a98451085625c44c9862b110d0b7e34182de983308dc7744c159dd622e2608c4b90966119a522c1e103a20292510c06d14423a2409d89a6884f144c213475f8b5a311a386c5130882109a35cc5f304c61c3230ec24b0c961b3430e86330d711ba612580f116d1) (ReplayFast.packedGroup 6 0x2b4a05cc391067a089473e8f7c812b0e44184812f16a621f203cc03f00f20174086810907221d8c04a80b9014a259c7be826515ee1d1443e8de90a4502e604a805d017209a40af40b9924200fc02e81090a4e04ec05c891720b6092c0afc07f11ed02e603383910aea018c244887d04c2135a04ac921007e017408681090a4e0e44444809500da15d430f815f0172016c03bc07710f9057e3b1839112ce3df457b874520ba21f205cc57500da031406384830856110452b887d0416414a04ac03f0aa61d3c325878f1242017408680f10a4e0e4448b8095124a1b8c184905b089e092c6db85390d9a165c2d080b9014e019c36f829d0d1e3dfa05cc76312ce20047be4095807e1d8c02e810d0a4e1bd404e88f704d201fc0528f7d0e8602c203fc10d02120e440338ee5218621f203bd0c311ed01761c88077149e0dec132805d007e01dc1c88a4f00fe21f419f837f0ec601e203fc1bb007e01dc44a875907220dec1258061027204fc2a78575122e196c03f876306fe1cfc04a870f0172040c59d89208207112411b8038812b1d8c32d803f089e1d640cb87b10d9a18b203fc03f136222543ac8391124e1ef42cf8e790e1e12646ee86db0db205ec3f3407780ee0994130807f076201761c888c100ba2ebc052887d0a26044203fc39100ee098404a896700ba019c134824b077200fc08d835d00fe21f400e813f0aea245c14c8103028e06142f38f3282073ccc3968725074d01fe1c88077012a259c02e81bb02ba019c05383e7007e09a41b8824b0772046c1ae80cb144a396c09f814502b2245c2a7829900fe168408187fb0e3e100c0aac2c502830e8c39483a880ff396c48b849d0f1e050456687b31b2e01fa0a0cdcd124901de01f807707ca01e203bc07701860e440a0887d067e23b43b18a2503360fba0a0c39114b61d8c04ac03f00f331bc4934077872201e41c88d55077200fc2968926807f00fc2b4807680f3259c77288f680ef02540a0803f034a01e403b8d22828300fc0878fcc81bb019c0f08140812b00fc0878979112901e601f83910ed2043c52d80c3012a231c19f8b1102e23bfc13282690ade010403c4095821e0e440308569027d01e61c8810f0a2e305c06e8cf9033616240ac4077818601dc03c902111f501e603b80c3122601dc1c88769021e296c061891b11f60a4c55688c680ef0e443b4810f14b60ebc4808f7b1f6a0a4c556887c80bb0754460403f8186251c01f83af1db900fe01f833d04c20a24482403f80ba01dc0af87630186251c1c88905007e0cfc4768f7d00ce0c3c03f8079041608b40e5407f8016396c2254079893e130c03f82bc807f241402e815f072207ec5988423007e0a74772890712ce2f6201fc90502be07ec01f805d072207e403b826900f2233c5a0831902863afc23d809c80f324140af81fb007e264c1348077131e030c4a39021123a1ea417c81b70f5100fe02e8035085601dc4c78391062200fc47e81550bbe2edc2ff405d82be1d8c1c8809503be264c3188685120a088c02e828d045e23b443c405d82be088c1c8805d123a0cdc4e1405d82be1e3c0618947072201e414a81fb10f2233c0fc808100ba0c62111c2210445077e482815f0ec60e440ef826911da0a243a1833d016221e47728967014a043444a428982be0e443b188ed03f63df40cf8ee5218621e20efc1df204224720efc1df00ee1bd404a809d00da22240af83910aee120c27c8f7d06460d241058e4b0521077e37a809500ee02742ba86f5012a01dc04e806d11120e4424181df119e2eec7bb850283bf030c4a38077131e2d843d4409582be1e3c061894707220c740ef8f7d012a019c16b890521860c3c75f82a710f208b414442d782be3df4033839105d1077e1c8833f067a21e416b833f067a21e419b891d063a11640af87630186251c1c88967145224140ef830106320b6218ec15f06ea0c747be437580da0e441ba82e984d20ba4152437580da04ec2ba8486863b1d1419f833d20ba21e203bc15f072201dc0368683134e29dc09d837513260c745558f7d0e860cfc4578878863b057c3b1806d134e04ec58b83910d0629dc2218aff08f221e47be8ec10212025418e837f164e183c38e43758186251c0af839100da269c09d86830caa0dd415382eb06f2110c57f82e91ef90de6242861909b630b21bac20b046a072e55d891c80ef057c3b1839100ee005419e826103f6067c0e5890480ef11644ef815f0f1e030c4a3807710f21244144c079123901de03b815f1e0a247411b806108b2277c061894707220a54467828906330e445d042e9861e241203bcf05123a11644ef815f0186251c224807705b30a5446742d79d7e24120afce17123a030c4a383af02be030c4a389950236385c48e82c3864e0f043b9874b12d61e64167899c82bf057c7c1891c82bf030c4a389950147028c77c815f16d50a564bc83270f1e01e41da834904160b0c0fd83910ae6392c14a42c38f1e01e41618f7d067a21e439f874312ce0ed41a4820b03f61d8c1c88b1d05d6241414e82a703f20dd40528139032e2f5c3d8807114723f0c04e42c383f60e4405380950f5224144c790c30d8a306443c429583f615cc14841fb80c2019c0fd887885230e440a181e1014a0a260fc890480f301e408d827701960cfc1448f7d16d62aec148802711b2)) (q (ReplayFast.packedGroup 6 0xa1c109820b14a20a141688d0d0d82060437a8209121209dc1ae845f01561f2c3e7880f0d12259412f81c30166436401d87050d4a189430c842b08d502ae45088fb032e05045288ce90cda015c14282d104963434360818106ba0cac1a580e30156243c3b18125158225242ae8ae30c4a3aea092c45f038602cc2b987051f6e2a1c366890508b216e42ab8dda8157117c12580ab038602cc2b987051f6e147c54386cd0da6116439b85b881572b047f8894880af23ec0cb80a102822944360818119d219b410480ab045626146a287ed0d0e02443ef87f517e620140108125038e258c0768057000a034475d8b950d1e1b4c3c885e90e6108ae47d819702820824674822b0d8202ac52881810cda32ac55d8b6b0b1a1ee41098f25024a038c3ef88731142015c5458ebb172a13942ae868f08ce1b84226844f1cb22412115c6c1015629440c0866d069e08ac2c6868710561f7c7ca8bf3100a04940e380570aba11845ca8c111c5108ae1a782d105aa0a043808705041a12e42328435104e20b45c287e1202a015a104c19702822cac47d41ff84962fe413441ab8cc240546fc8d330ed6086410881ab0f9610043ee86fc837b189c31582d304b5050646d8141114200fc0cb8327068623ec7da81bd1576154c105834b12d6243c3bc820903fe193c3338bab11fd082601388db007e0e440cb80a11212288416d88ff089e3eb4858828e83ff23ec0cb8343114206f47da8caf12d6243c10488ff00da15d411981ff0e8a0cf482e885c8413065c47d88a1007e06f455d821106863ed40508caf12d6243c19385530696009c10585270722117c22c82090456057456780d1019e03347d68535089e16644d5826900ee243403c80a709ca0a744ba82eb0eea1c1c1ff86a9077a349a115c34311f63ed445f8ae703c108266cc81ff8722065c1a188fb1f6a3df476080a700ce050c0d28b41080222fc0fdc3bd132106f645085731826065c47d8bdb121e06f405188be837b065c1a188fb1f6a05741614141832e0c9c1a188fb1f6a07ec0a0834b01c232c455d821102aa0ee41e083bd121e1dac3b187790e221e143af87aa82ab32c4193834b01c203a46e583a50eee10041ff81bd11320fb40aa414183f6065c47d890903fe242419383431f6a02841a580e701d203846588abb0f8e07c41d2840107fe09d40a08777121e05343ff81bd1d221a24178890c83ff40341dc83c1121e1d8c38887850f5616b40ba41fb832e0c9c1a188fb1f6a236c2b081c112d60d2c203890f01ce03843b187791962100455d83b9077a082c0fd82f90ed61a24484884105be23fc3358b3509ca37342cb857d0f62165436684bd0dfd07ee3bc890d05fa01c46118a52832f065c47f88f711f607ec39e8733201a1dec3be8a371eea2424333833711b63e0c450856300a60d64105895f0a46367c141878d085624341258a5f0e1507ee0cb88ff11ee0cdc47d81fb0a2207fc46d8f8311420d641058d9f051507fe289833707123b241ab41fb91ee065c47f81fb0c221da432d89050aae113c7c188a11eea236c0298ded08d907ee47b83370e8e065c47f81fb1b2623dc19b820903fe0d62104c5f70f1507ee19b87470bba05fc48485230cce10ac7fd41df8af2147a0eac2ed1319065e47d8289032e18443b18769121e0754482419791f623dc0cb8f7511b6077c104822b121207fc10588a1066e07ec3a385110cd21e2c3528c470c0e08dc21585710a49082647b88fb032e077c7ba88db114208241128237121a0a241458acd09a6275c598428b988e1e2a144c77b0efa2d24594423791f6243c67483c11b4d08962b882238a3e1c34292420991b607ee31a88bf036643ac0f0ce371219077e5a888f683ab322c63781d1921a072e3da8788836f2a3448241a38c3e1ae20cbcf8311ed061622b8641030a27f20cac6590a9506160d085ba82f740343c441758d66410a0afc2790e01053e08785691cb21da428780411b66151c7408b0b15be065417181a31dad04ce2b9848081ab035407e850c82631f040a7412f94a624ba086c7450e6e144c287811906fd040e0ed817481bb00dc76640c5871a0f744bd8a471715016e2ba84411bee016a05dcfa911ad02e622c85b8816315cc5ff8b310a49025642f890e80f3019c03083911efa259c3a28aff06f604cc290407784d2184401f852707223df44b3874306f602c45cb405d80ba15cc1c8807700ce01e4052810d03a204f203cc07700c201b402e857300f223dc04a89fb10f9025604f890704ca0cf411082ad041241d451e407780ba15cc1c8813f1c96042403b8131072201742b98e4b0286078405281f911ed01fe3a28737128901e602e80790ae641c203cc5f900fe04240868079124a0c1c04a407980f200fc29383911442116448b80b913bd01fe03c85f9007e149c1c8811b04ee220c09d807f0ab202e62ab8a2e80ff17e402e8925060e04bc5ff887c80f301741c8892700f2098443e833f02123df42b980dc80f301741c889270ec623b443e833d1efa019c0f0865680bb00fc293839100ba03c4084810d00f2288422c891713be0a6412580b90d023bd44938763017621f419e82250bde3b047be905317ba019c03f80c505621a7c23a828b0c2d02ee1c88061089208dc08180bb053902e601f852708b2277c1c880951dea249c05c887d00c2) (ReplayFast.packedGroup 6 0x3ed40e088a105b7078447f857505b30b6451f82890f16149428f84c30882144c7a990ab17210b661ac8b5706720cec220885c8067015c47c867105b22284321805300e21edc486890f05b624247c0824d00650b6e63e803c85b30b6c1ca88f70732236c16c81e10a4a304c47f842b087e24245d9866916da181a16dc1d705b2078429288ff088210e47bb8d5885b315d416bc1e111fd0b166be8597187506760ce8b9885871bfc165892e857b06b42ce42b192fa240a12fc05711f207844508667051a265c76a80fd0856097a147c52312be0a3a149c05711f207844508751007a2424146845f1a0e09ec482850f0526243c60d87c521322ccc2b282ad9bda0a6616986671fde31742388467009e0a62153c1e11142015c47c8751121209ec482850f08be2ccc2b28c1b0f8a0b4c84c83d11a0e199c14688fb13b622fc291842b05ba3fbc0bc817718ba06440f58467014e0a663128c1e85272d7c71b8f6084f7015c47c80fd142e2a94487804987e223ea01ec05711f20784450803d065a012448783d104f6097a024c04911ee015c47c83f1148223ea12fc67f1209012601e89570a46144c12f403d9d52012401e890f03c22284399805711f20cb41e8877304f624143198be909a62432024c03d121e144421581e111420a34024900d0e8e18243c5404986461cfc02b88f907a209ec48287730ea20d9c60d87970f3203c430e82d30b2e163c2a68145089a34e43ce846d03ee01242c5427b80ae2cf447c403d947e00f414986390e2209ea149c05711f207844508a3f0aca24143c085ad065a015c47c8b3d142e0ee447d86c30f5500f63c08511089210ac02b81e1051a117c2bc85b30ec2163c842844d0082122c06c885d040600f4486866b1df9097e263835880ab139437f82cb08de38ac13f80550fb61a1c0808d3c83c30a4c48481e1201a097c3c541e18526242480681e1121a19ac22f8fb708b22414146805711f210ac2228dc70f160a9c6af84e5121e119c227863905310a9e2b98a3e85331a943058609126a1bfa149c293121e1de40f0890d0cd63edc482811b051a015c47c87510f121e2c38887b70d4a139447d89b7156a2e5437f8ce905e2163434480910fbe21c414a842b0862148c6b980550a0a376c370869512b90a562ff8d4f0bbe1b82149c5f903c22434335845f1f6e1164482805711f2357c2b98b2f0526192447d83c700ae23e46098a870a4a28fc28f878b0856130c39b86a50bfe28dc7af869b17cd0a4e2b987890f1a1cf43bd8db90a3907867db890500ae23e437a81e1121e357c2b987b5147e0a46623878c851f42a4225428d8aae206448242878ea22cca13dc05711f215942b98905092a2282120c7f9020900860108027050508de1988f788457015c19688f8816b1c0405a86fe82831fdc17b82790d120414080836882531d4432e8a00815719c4669408d8326029202bc08d11ee333402b408d815604a411588ff121e015c4bd83db0772023448680710ee6028402b87990b2e08dc5448905121a01c402b8be1151a15a44508eeb028222fa11bcbeb09fa1762046c05707721dcc4bd80a117d21e642cb82370c9202342b988a11dd622fc0bd81418f122afc5d18140846f0ee402b87730f2e1b443088799193219ac4bd80a707e615745448c81189e31742cd8905183e1a1c233850f1822206c25b842d107a245448482fb034a40340bf8c2506da2a14450422b921e015c3b983b9045608dc5f4827b174605043c48b630482192213dc0a10f2e1b3480685f1065e08cc37682419512241211bc90d00e22f8411b422b921e015c3b9897b07ba0f6c1dc8a47018a2fa448684fb0d0a04c2062c2690c3e0312094c129121a01c402b822b10ee08de5d181410f1108ae486807100ae030c55f8f1d1141061628785670309082625c84b308e1071e2b8856502eb1a2c28040b5816a24ba094c0ab121e071c10481290a2205d43c5412980ae243c0e38233046e08ac10580a104b6090442e844902521d0c30b825f959a05d2094c25b0142015c120885d003a1d1c0bf85dd0caa1b4c314824b03de0df41c2838d071e03c446d88a104f6094c2b0812b02523c4c0d683471131090602b833f0e8e05fc2ee86550da618a4125837d070a0e3c0788113120a26bc120425b867a301211bc23700ad08ae0e38057045608de30887690da624143b98d69046719243c4422b838e08ac2fc878b20264144288852321d2182457f84cb1ea50826055890f038e015c05089090cc2082446d8ba3045605743c4878b0c921a9455c860119ca181c2ee872d0e4a1cac215834d0052255c2928b790a9e24142cf89b50a6a3cdc0668843159d08ae4f488be8413015c48486610142030c1c688a1041218443b486d3120a07fc2ad837b01e234ec2cf81d28413015c06188a1071a24240e386f515ee065c3a2833f10ba3bac45f878b12ae257c01a86cb02f205dc25481cd02b5071e02b873f0e664034484814117460e340cbc9e720f20df20a0c77b0efa28dc399873d0e7e403402b89e9117e0a244af85230f1a0b741e540ab8ef20a6c02bc057121a0824484819720b24034038878680af23ec0cb83431f6a065c47d814119d219b43608a510302015c14282871a1a0b4410980ab024b34d444c40ab8412242445080ab0cc623fa055c197028223ec674866d00ae))) (q (q (ReplayFast.packedGroup 6 0xf7e00c800f002e10921ecc5f308510f2e8068a30846308c401943b58e9a3a621d6c5a11fa50ea62cf8d6906c61e6c39487270c4214ca0c0c6a90d4e19b43a584e500a611c42fe902b0df23d2c17b8dcd0f36060454d43738ab624742b1829996c6245a127cdc30ec216bc38889fd08e6174a0ffc5e7049e39720fbc98b0065079612a875b140227cc2f3858a832b0a5438041718fca1f52098c8310b19034e32c82550eb6431c6be8373032a03c42cb8c37123901be23f806e818f0e4c349400991a6002405fc3f111b100be3db839900660c345bb88850841002601780091186094446783d1065a1d4463387c50d9a0d941258647036d01ae1868032805f002446183d104a21dcc196875104ee00bc44e8b5911822f2c5528bad2132320464c87c50b361b4406983ad03ee28cc81d402f84a2233c1e88773065a1d442b08be900522a941b290990f8a03d412586cd0da2191c4648299086210b44ad400984ee0e3400488c11eca338c50490308013030c44e838d00660c3453d81d311b21dcc0358417017e002401740bf871a030c134861113ce0dec57b833f032621d40f3822f17d901ae33083b912f6029c0f2402f9d3e1b4c6eb8c87049635a42268597053e00bc4678cf9044221d2004c3a30011006e65180328013192c0e983830ea632043b98009071a006c4d088d30da6319c64c8d690772263c3b48af702e221bc1f98277006602d418687ac8037002404e845f0c96074c1c187530ee615841c683f304ee177c61980330a0a0c3405f88d7018e1b6400d89930b3e2a2428383b9082e06940e681db093217343878a7f01e2267a00dc30d071a1da409883b907b60f744bd87991bca01ac2cb90c308ee044c00d41318ed20c341c6841715ee05c4532801b04ca3a92063c5df0c961d4c0ff86271ad21e543cb844d1326165c1dc87690a862c4457b847f17aa006a05fc75319021dcc3698c991bae0d8c6b480b508a220c4551400987061d4c0e9838d14f61f0418d8009157e10641dc83db07ba25ec06381310c961a0477588d30ee61e6405f879687070e3453d8083124e2df41c143a59dd623621c1c38d14f6020c4938327018622ec1c18b6511b10e0e1c68a7b1352020c49383270caa0e8c4d1890f0bbe0e941c0838306990e961c68a7b0746020c493832706920e0e1058382874739bc0194383871a29ec4d1830d164a2afc1c186a50f0617fc7b683c887071e2c79c873d05123b6a1c0c3471cde268c7508e6114ad0de6775892686eb252c4d087c115b90dc628387310b0626ea1b6c5651161012602488a28613229418483971221070e0e185ce86c7166c6d841c38afa17320d7c1af03861a221abc8eb1f6e227a1a7c8b9063b22ec3d98cde86132d1446f40c98cfa18e425f86310192291c38a42d78f6618e43bc86a10192102433b42358caa0d64105823511c233a456b42938d8a00ca12fc13d1e0604fa115c8bb1abe22c20f0c91d194a357c4884187801a21fa097c17b0f1a354c3c440578ee60c12024c52312ae144c7648358807b17440bc4033807a23ec02488ff061200f40f0815d030e00cc1db882111ee0b5c02488ff11f6015c47c83f105260d3c487849f0952236c1158dc700a6097c3f44033809223fc16b856303c200f447d805711f20fc4149890f093e12a43bd80291b8e0c743c587890456199c27286a500660f5c37f87070f2604ba1a8c649178d0b5e16b88a08457012447f803d11f6015c47c875107e20a4c487849f09521dec63e8d5f1b8e0c743c589050cce1bd427286a50d361a74014822b0dfe1c1c6f3836505a618cc125852b0b721a2c2268277060f3c3449742c5809e24ba146c75115e5078645f82c511b60b5c450804911fe0a340c3803d11f60a4c2548307063a06d47c381e085af012416b42c5917e061c1a782c48563214c0da83250ea226cc0f08dcd0b220ac42d5434f807a23ec195c277072640dc5b84319915a0da2162c3b311ed0ab633686d304aa0b12133c26706a100a60d683d9005107860da8914830f0c6402488ff06561394335803d11f60a3402b88f90ea207841498c7d07e222843bd8909121e1e2c6af86a50d3a24142878de70dfe2de4191818721320ab460d433188560a62195c31d09520a4a18ec03d11f624343e082908633012447f803d11f60c2614983078c920ba63bd8788836f143c2b28b328093015c47c8049121e06dc2b885671abe24120dbc04905d2243c02b88f91abe06da0c2ca3f03090ba601e82db11f501a61ca806906c50b7e37a8a350d0a1c52024c03d00910616319818485b7192421d42d98a1e0a9e3198b1284f71a546b04259937209641e18f5e83a32adc825418f87f60fe4008402981f2283c2d1818e804b10cc0148025025900f602b88f903a23ea445f8a4100ae0fcc47b82a704f631f46b2803d073a23fc11a82de84f70a9c45082d904f6241216ccb630a1e23fc291829305ba127c254817902ee112c0c8800b02b50a9e16d88f683a3074439e877b0526272447f41d183a20b8c487877305b2015c47c83bb07e60bd446d82a711fe2fa42b8877300ae23e430f8a8720ee0c12171c77917b50b6602b88f907e62fec7da8c1d05d20b8c48782a711fe15c416c42a7852631f415342fd8e7a1efc806907e85d3015c47c8bc50ef222fc5ed82e380ae23e41dd8bfb080a) (ReplayFast.packedGroup 6 0x1e2a01cc03904d6229c66688a3025e415444f8289032d04be019826b114e04bc18dcccd114504be45583a3116a09ac4538039113e19c45e889e9113a04bc0cb873f0efa30a43c1853a832f401c86e878a8327167c3b98c8681c7307c3dc8dbd0fa900e613588a7199a228c01c83a3116900e613588a7071a29ec45d8039064e038c45c831b00e22afc20c889d07720ecc1b5834a81c709ac453838d14f622ec3b9801b04ee00e43308c81193200cc0718193077225ec3cc8797014e1b444978c0683270c341c68af7032e105c19f895714ca22a4598803103f1038e01c8033061a32646408327071a09dc1ae889d076627a44c8834b04ea009c10880a701c60ee47e784171d3e079c134819306f50c5e5b08caf12320bc42c6426b86a6228c01c826b019e00b445d8317113e415433488b9116a1ecc6cb40cf864e0ebc01688bb0ef2006c1a58caf1576009c18e88b916c200cc803878b1cde1a9435b88b5126208445668acf0856034406785ff0e4a25d2135c35311460c9c1d7802d1176006c01c81bb04d60c5c203840106960ee416483bf01d6038c55d8033069e22e435f8f8a869f00cc13b801b037600b445d877905f226443dc88b50f8e26fc2f381ef0c521b3437d86cf0f62165c2e585910b261f5218bc02d11761de41a788b90caa19ac3308269115622d43228317111509ae00d81bb113e0ebc203840105da0efc135435380363dd444f834f11720bd466a889d005a18d445d434f805a0c7211cc0a30f19006e11c87110c9222ec00d88a684731e3480b878883f71adc01940a9834e07ea03dcf0b006500e63a480a10e961d343a788a3117622c419b8039117212fc3d98fbb0a1e298c49886bd1f1500e63a588bb0e9e22c401c80a111460cdc3a6807a80731d2c45d87490e9a1d3c4588239015200e439d834f0c6e1c443d3434f8e9a1d3c458874b11761d2411c80a900721d041b6854281531d0439d84b108ba3b1a01cc2390e9a0cbc39d874b11761d241a780a906de00e431b87b081531d343a588bb0142228c68288a706a60cdc3a4837d077202a42f98f05115100e605088a30e9622ec68288a7007222ac37a874d0712227c3458f9f0a790d3e05088a30e9622ec68288a7066e1d341a743538142228c3a588bb1a0a229c19b874f11621d34089834f96f627d41dc80a9913e29441d880a884731d343a588bb0e9e22c42d985b70142228c19b823907b2044c31a8159144908e63a6874f11621d2c45d840b0b6624c43a084470a4500e63a788b10e9622ec3a6874908ae08e4006803904de0d4c39d87410816117422d83770b6e16cc052800f00be10f41a74377906a0ddc3d8435386a61d3405088a30e9e22c419b8b7886a71d3411c800d007209bc3a588bb0e9e22c422b877f0f02003c21e83530b6e029402f84f50ace120a1a9c74d0e9e023c458434f89ea121211cc74f1162159c3a680a111461d2c45d874f11620cdc33c83d900f71de45bc403980f6028445188a901b600e203dc74d0e9e22c4089851712c100e605088a30e9622ec3a788b10e9a1d2422b833700f616e439d874100720e143d8853f1b5d00e63a4874d0e9e22c422b80a111461d2c45d888d066e259c01c8931069e274203dc2390e9a0284451874b11761d3c4588457111a0cdc255863f06a601ec4b3403980be00e21a9c0a111460cdc3a48385209201ee02f8d21126200e603d843d007108e63a680a111461d2c45d874f1162115c19b853d047240641ac434f86de0d4a11cc11319f21e945bd40db847200ca054c89d005a22ec1f98635015210141a780330ef22d7c17a86b7211229c4803889f12621d1419d8e1f115231fc5fb81ea8153227401688bb0c6a0fcc0d280330ef22d7c35b908914e2401c63f893106761292016c01b005a0f0405480db113a31a420088b1034a143c0e5cb6320fe05e206dc3c119b6006a054c01b0f1e0fcc054403d8d621af4266402d80361e3c1f98033075e0ec4451889d14e200b42ed878d1f7a1e22016c6bf0f16377c39f873d0ef630a44549089010a04440bc802d04e607aa00dc01b185200f4051c6c9006500f6019801b18521e3401e889d0762028c3da88b8807b1e34042803d1779028e00d83c10e961db43cb86d119322fa405188a30f3230a425683ff0802294417c8c9d113e2f3481085a91149028e0518b088037036c00d88b482e31ed467e40db81b6072c45c40db8066036c3a586610f16401c35286b7099a15ec3b983c119321e643cb85970da2223c0a28ef9114611942b8836d1156169c0b8870705ea0be444f8d57204210b445284670a622a92232c78b0d6e401c123ca3f099905c63a584df09d22f3450a879881b705c445c817b0a9e26bc2ae8dc3115610e461480db006505ee3da842482e3322c123416f88562b0a0b5c9bf006502a6806817b09a6176a00fc1b5025a05bc0b585c90b9e02a400f84b50b0a05c2230c575074a22ea165c70705961bfa21dc6bb006510d63a68b2c884b3144019441f8d7e00ca206c05d12210eb632c86d309ca13ac2708363081a35f43cd879504a61c94393876f1312189c3ec83ad1b11103632c86d309ca13ac270859f0b461fc42f28c4f1b061b5201ac23d0c2e00d4776440388aa307c417805104121f621fdc23b00650fbe1ca8e7320660d6a1f6cca71abe19221f3c5670309)) (q (ReplayFast.packedGroup 6 0x19741dd89e480a31f7c2c640159f6e263a000c2550cba1d444f981290c5a27940c485e7002a0f0c000804b01fe14c402882f505e60fe434384ee80a3335c14287cf1c461632000c65d13ca005409485e70e5a09544f981890ea218b43298087023600041e183c70312095432e87510126014438f87b910aa1fec41b8035020a11440668463139e0fd414240938ea2063c1fb8cd7181e0d2c11b87ce80030f0c1e3825500020fe40d7828119ae202410f400184aa014438f80910f7221543fd880d106e00d408284510002118c6a840518e0602bc02880351066114201acb9d0b99005600a811d025217942f3872b0e4a1cb432e89e504aa27cc0c487510c5a021c08d8033006a082c11d8229047a0a0404984dd0ff6034c08280cb019a273443e40d3831203fc2988166806b034c00a811d025217942f3872b0e4a177432e89e504aa27cc0c487510c5a194c043811b026200ec07f853102ce0a0466b80351a29059e16482f709ba163441183a10f9e00840b38c390b0e164485783b682cf171c2e68167038900ee32e827703c20b2417b87b9106e114422f84e500762e6c37f40358252179432e89e504aa27cc0c487510c5a194c043811b006a03fc0f082c905ee09fc3dc883710ce114427286ff04121ab20f0c66f0e0a114427588370fc2074201ac213025217942f3872d0cba279412a8653010e046c3e58034826300cc6ae81411351034e08e865d13ca09544f981890dea024c1058a831aba32a2049c28101260b2417f4015823a04a42f285e70e5a177412a865d13ca194c3a88087023600544e7823700421f2c3fb810500961d444e782370fee04146af8349041600cc01a80d30262050673a894e826343546fe894081a7254486a89a8806b1d4409882c90281005608e81290e5a177432e89e504aa27cc0c48087006a244c14980d3002a0ce468e40d3a01a1e1c08d82550cba1d4406980cb06762c641ac8235041632a40498d5f07ae09042c640d3a01a1e1c13b88c7047e35744a886130c2e1ecc221803a806b047432e81290bba095404380d305260e545218e73006a3d0c140403585d600cc11d80350846185a069c653023a021c1ae900d143a0a4c54e8787124e07842b480d282e3402c306820b196504c633782850e021c1405784b303a21ab442487dc823b194c08e8d5d1345047632e89e50ca60fc41dd894a81f315a42878761141626b4020408786ee2fd4098856104b2095432e87511ede27cc094862d13ca03e42ee85e7087a0b241ba845100a6021c10581e520b2047467f8ed4823b0b2407c811d1d1a0bfa098c37702e20d442b1813086a305c40f2c65d06ee095431186f504b209dc098812913e6117c02986f3010e17742f280f900760bbc105858d00660794418802b08d2137c30a86b521061f9a098c65d04aa188c3a88f6f025218b44f985e7087a114407c82ef026105c612c900d02e2022c4c9425986ee0d44329825913421ed412a81291836116a1a8c56104b2095432e87511ede27944f981290c5a03f407c85e7087a0b241ba835108a10dd641788370f961ee40108c4c86a3194c4d0803306a20bcc785894a86a309544f9865313ca0474746837484b3095432e875104b215847b789f3025218b431180fd01f2179c21e82ef0b1a0794418804708a20a0c272802b08e1096632e835105ea095412c862319ae07921a8c653129604a412a865d0ea218b42f3872d04aa19743a88f6f06d203f421e875104aa1cb41b480f901fa3d7c1dc85e70c920bac17782f70b1a162c4188351083a114446981a50ac635fa22dc2550cba1d4439685df13463d7c1b4862d077203c407e844d131e2ed43b085af1f1110f63798cd71b15047608f811d0042351c164858a8863008411b8ace86ef0ddc59188a688070cec1c2cb1900650dde1828d5d053622ea115c23f1dd105fe0bf83050f160ddc45a86b31f3905fe18283f10f120ddc3e088b5003600e4452822b117222ec254877307a205fc5f4832f0be2115c375417f8a2a1e2c352849d003622ac33584e515420cbc0bf8519067243a44544377860a1e243db818511750c16399830486df1d8c01c436d832622c21b5c61100710d3e2ef86d30eae375c4dc836308a220dc418881f15461bfc38084eb05f5038e27280e309ca2d7417b84030e0d061600d878f007222941158d5f0eae0c143b9832d07a21e2428787c1117219840c288ab09ca15745f4909919321e5c60185970da20dac44f834f1146254c5d680f10a9a1134233842d08621f644ad880f21210dae6408c9909ca13442168c4f17c6100c5ae418580361e3c01c88a50456143c1e887730ace2c4c0c288a31aba0d4e44f834f8726282480e8b70860b00cc01c88a50ef222ec1e8900d116a30a43bd876d0e7a1cec1f9801b0d923c2c45c8305113e0c341158661069e227457a8085045a0afc5fe88a315da2c4c5e587670a9e16e4455844d0a461394773434f8ef200e4452889f11760cb439f835313860d3a1a9c32d14320d3e45183b30696299c4f44305869e0c14455434f80361de401c88a504561de445d80391c621db439d88a507a2357422b831d98361e5c12588b2860b40343bc88bb00721db439d88a5063a3574182431d88be1bd413b868a84d700b4453419789ca27aa01cc03304d6229c73788b500723c2c45c412f8512) (q (ReplayFast.packedGroup 6 0xbe01788b88273143c2b482a6805f00bc03e413387320a7452381cf0271030603e80c1127609dc09988f1124904ce03e80c3117200c477588d6818301f4060892507260782060c07d0062235c10380e711720e6409980f101821b0c55289a8818301f4103803111ae039c45c81e307321e8c0608132840f00c438488d681770cac03ec94f006201f410380bb1275081e1508925071207820e5c22d0065035e7d4893a80fb253c15089250062235c17189a90782398c4ed88b880df17d43e64031845e08a41f981cb00620774324823a8063035c45c823513521d2c640803112761f1484c8d5f1326306c2b080331cde143c5b189a10a460cc44b8403181ae22e42b083f303962afc1d189a1006628d40188237034a29942078a4b04ca04340788523025610ac0218a57053a2a3c4f3833f166100c601883f301ae22e411a89a9146a00cc55f85610396082c1a3806f082e2c041dc897b07ba0f6c3c18cc918d201f44ee899305720cf43b48515040d01be0d28a65024e03c4525403187e6035c45c823513520e8c4d08a3500661d2c640832703960d2c80a82cf0692082c13a8e3b0772163411b810d014e2994291851f04ca07e414f803100dd08ee51a8420846f0fcc0198a35082e05e403e897a846b0fc4117c94f054208a649281cb03c1082603e8032839708241c9892501420e3449d83f30066434c186877307a2087c1f684131326143c5528c1b0f321f14078824b0b2e1b340e5878b0e761ccc3bd877d16261534679856700822c9414b852a8397143c82c81ca843f368c1484209929e0a8449283891276253c1048033129e0a8449280d7045a34dc069898717ee06440f542098116264c06b8a171171035e06b83970732079649282a1129d035e0f2894f03ae035c32489c7083605cc0cd8a4681af07944a780c31276035c01789a91abe15a44c941e58542079206bc20903b204f407880d70542253c061893b0066254c1dc8f2081af08240ec813d124a0d6c0b980d7204507860f0835a842f3c8401940ad815a2492104c217027a03c410f893b0186082210fc1e50542253c51a8922842f075c104c94f015a0796480892483c3282481141d18b4630e20d7c29d053e01b404e41a385a60b545d6402184aa00845a1410b96ce042a0c7c561114a154c0c4cfb7126505c615c803280c718cc43d845700da187c0d1806314a9026601f88eb11ca143c087897f1b66053c04c8a9282cf08bc0194141925200fc47041318da60002082c76f1a61024e0198a7101620d62043c3731145014651f8eac8097024c3bc829b01261de4043875104aa0144196836901e2306c591804b0aea03fe51f8ead0f15012e02089410aba012c4a385690209024e04382551836024c46c80ff025327a4090c215023b00cc73789a281ff095460d832d13da004c49380af872a0252049c25518360cb44f68013010e19741dc8171124e00cc0eb815d02361d440448c7f1cde21a44d181ed08622d0a043c05104aa306c05788bb0ac21d44196836901fa3dbc04388d90cba27b41e7835d15e600045c18623104a1c7c42a8093006a0484142828305d6085c1058f2508be00cc4938ae1003a2dd466789a310d21b147a784928127095431186fb09ca024a057c0af16460fc445340af84aa306c66f875104aa0cb41b480fd01e227b41dc8b2300021b34057859701fe1d843d8873d147615342b3804081ff1edc4a340af80a215843a882551ede197419689ed06d2306c5798b23015e0002069cc7f14e2333c49f40af84aa09dc1ae87b719520e743118825015e0484141820b1e4a0d6c48940af84aa188c2e68dcd0df6024e66b8ae0810f014419689ed079e0ee43a8825506d2306c5798b2300021b3432e8093114e004c07e8561036a1de44a38d7f21ce021c654409387e21d4432e8051065a27b41e7825506d2306c5798b23000222ec2b081b51afe434c043c1b504aa1b3c31189b315c21f9c27281c280a3095419689ed18362c8c028801314462982028c64919bd004e1dd8a908003024c043811b04aa19743a8800101a60f14028862c8003021c00080af0ada00cc32982ad187616bc4a886490ada078c37a8afd0796268c5da876112b216bc1f183e108121e9c00980bd05c228e415f40af8002194c049865d04aa02bc14282f50252047417782f70506034c04389f3031203fc2c68f250262244c4a0894b0ae62c7a057c0930002021c08d82550cba1d440a0862d015e1c1423181d1108e13b20a0c65301260bd401981311cde252a098c0870002078c17580d30772192420e4129931e251c250900d0c921e1a08ec2550cba1d446e240af85ee2f02028c3c305ea1c1414280af08c601440e84093812604740948b23129d04a6492808707de194c4d0411d9aba26a4150865313420504019409384aa306c000803b8f6a2bf420f8786804308540108ad8800300042a782550cba1d4409486530c5a27cc392844d01e200ec61d85970f2a024c53a89a2820b29d44a8409382521c943a880010a9e00ec61d85970f2a095432e89f30aba18b4078844d14161d8426489728077095432e89f30002154c094872d0ea2021c08d855d0c5a114441b87fd020a033406580d30312177432980930a9e263c4a38969087e047448e89cd041637f401d8992823b0e545a784c70a41034e32e89e48127) (ReplayFast.packedGroup 6 0x148c3c2827d088e07ec0ab8c270b5a223a11dca41118901e603c88c3019f2314023807d9482230203cc195117a082c4628047118209a403c88d70c6201f414f8391113a10bc46c8a6d0e7602ea03cc195117a231402388c102d6234c1d788bd0416028408b88d900f2033c80a8cb11f621daa0cac8c50416011c460827712aa1abc46b82f50c8a23240ca805320962dac1a380e114a21b0479282d113790656462820b008e230413b89550c8a2324197815516d609dc4aa8213041a0d1c56780cb10ea0c34352843b11ae0bd452886c1172a13da0aac8c5008e23040aa88bd16562aec469820b032a1abc46b41959576082c59588d30476340452088d911863c7c136833d0ce601bc2888c2682ab07b446280471182065446b81c511b2419455d820b04b219144698a4111862eac0aa425984b22aec105863904c607b422c87651482234c461833d00f2055644e9015196205541de876a84b32aec5b5802703da149c52088c3007e22746588d3302aa0ef444c41c5822e23020cac5f3118a011c46088d111b20654461871304b2149c22c81cf1756071212cc8c5008e23040ca88c311a2236401f81c5885e22720cac8d111b218c40e284cf13f1011e02388bd21460652023c047084a1ed4349841f118a1ecc46c83c10ee60fd4464855d18de1d2c64087990f2e0afc469825911860cdc1c58359113a082c055833106ed096613b80470d2623141ae839d0ea2107c21283bb0f661ed446c8d5f0ee6233c1fa850f0ad22cca0cac8c3038a011c20f8693072e18c414182d70e86015c46c4047918a235c3498047117a0e5c1c483e1113a230c3a883bb065a285c6838c0906ce233c078850f12c223242b1808b09ca07045538c1f08ce02ce2158376808f235c46282f50cda1a4c023840911a606541dc840504b206941fb870719ca0a3426d80b30f1e1d2c3b9879907d632742cb85c306ba252456085d50616412a204c32f08060a4c186822d10e906564628693008e0bd43368195080a069412c83f70e0e136c059828d0e961dcc3cc8c9d0b2e170c04886891292204c6878b7f0baa3424185c57121250a3646282f50cda2a041858da7172a028c0fd889d11922e346134259918a0bd41fc8a811b4e227412c828d11850fe63a58c9887ef1a9c35486a5118a0bd43498405008e19b4185874b0ee61e5c3cc8c9d0dee0fd446484bb180e2f344a48c1f0f750fd63a587990b2e023c4678a890f7e1e2a185cb5f11b1065617a866d07820eec1de83bf07ee236454088c30c723e0c3bc889d0ac2343c5ef84e509c213ac048868910e220a42198b6d0329011e17a866d0d822fec1ff8cab11860f041df838b113a33bc69a89c5137a02443438829102221c44228d0900a6011c46484ed06161b84469848f0d1e0fbe219829487c7143c4b043e18c96198433588d30f5e23220e2c6390c66236412888ce8193307c61281c4817701c420f80c880f309a41c88f7d00f202ec14e43dd81461c8a12cd065066e0e2c12c8a0914d509f63b185b0800300048678ab883ef0e3c0fb8b1507b608a420c42538c9e1d343698e9f075a0d8c1298f1915420bdc13e86a70d52232c55e87e68457190c735824d0fae20dc2af805316de2b8c17b84550aaa22b20faceb3119d07560fa897d0f8d03ce27380ab20560b1c17f40c18182148201dc03b063e23640d9807b12a100ee08d86f516fa249c04188f50076158411580f3091a0c7c46c859303aa337c4d187c10cd2173c41c84af0c0e0af61058cca84572df4493808311ea107c18189a30f1619a42f0873f06b226041bb41d588762df44938403045608b443440f38dea2df4493803b0ac2075424b88650fa6215404188f50d560c7c18188d9134635fc3348ce51396037c1e78c4d1cee049c53f80f3006907561ee893d007615845be8927010623d408d86f5063e23642c8830319be268c65487c10cd20af42e489b10b2e26543b483e101be08b4665820b01b6437c49f902d0ace25cc029902b03aa04aa1f0c50f1cee36042b3897287bb2df4493808302360d7466f87c1073a02521e7c0f701be049a1e5c51f1b320d421e4c14d0ffe1a221e3c0d10fd50f1600188f28743254445d80c311e90e7e116830194120c04437438187f6072c477437792ae0d44291437589521dec14b40c181b603042134351845a0d441ac43698676036c49f435181b6109a069c0c1166100ce06980328207040c01941f983f200ca189c38100650c4657d8032861f2ff401942af855e00ca186cfc300650b36166803280cb0194019430390ae00ca180cc9300650bce48f803285df0f2401942e1920e00ca16ac53b00650b4e377803285830e7c01942bf8e5e00ca15dcc7f00650ae641d8032856f2c9401942ad9d5e00ca153c9dd00650a6e8618032852f41a4019406f80de00ca148d0cd00650a0e844803284b33ffc019424191c600ca11fd007006508f6772803284771b1c0194237930600ca11acc0b006508be5c38032845b29c40194229860600ca113c3010065088615b803281030204019420793c200ca042c0850065078e15d803283c30b0401941cf844200ca060c227006502ee187803280fb0c440194031862600ca017c04b1275000e01888d700fa02ec49280031276030c60a40038176249401888d71dd622e4060802f13520f440018fb71325))))) (q (q (q (ReplayFast.packedGroup 6 0x10c12e80790bfa0242034c11b02ba085c56783b9019a254a009c01311ea24f403480b1071a020c30882690c3e03141be806b0dcd01be0088095124d01a6008892700de004c47a893d015e09a405883f3071a030c1d0806b1dd6000455f80690af2143c58880b30e7e1dec3be87831dee184416a40b3927a004c47a826905de2a7c4348187159901a6609806881630044493809500dd02be0378011124e020c04ac32119bd020e00988f5070624f2037c3a30022249c00988f5127a01bc45d80c312a22aec1058391018615cc5ff80670a3e2a1c13281f90e6e3c9c804406f80de004449389d30022249c00988f5127a074c54b406f802623d40418001017e01ba041c01106f101be105806f010a0adc0bc8177044e2b42037c06f05de1dec77b406f859a28fa033ca45028604f40338b96802701bc00988bb0022249c04180ce8027004c08e40838022427a009c06f0022249c1d7801300de020c008892707e6085433282f50236337c190890a8107000418f89a880df24f40098001063e26a433689510022249c66f832700de0e8c04189a314ca104c2078215021a0d241a68523062610ac308826f1bea0df43528a2c81070aec6068011124e0c9c18f89a904ee0e8c0bc81731346082410a897b06920d3418980830dca2dec4348427048a09bc08882a6810718440cc811315d60f64265406f83ae08bc4bd82b88067154418a4013802204a449340118606004c4a880c7007626a404188f5002225cc029801312a2268c3348cdf0c9202cc03c4013802225cc04188f507e6004c45d803b13520af46cf401381063e0c49e88f507e6004c03789a905ea10145fd822d034a0ec466f80010bb602c4019406f8dea0c7c0378fa9198e15cc57e87851b321af43588e06802300444a880af0002337c116828906ee02541778441082621a40a98172815f25446668b0f127a254405788bb010623d416d8561036a012c1f389951afe03f41e781b1056903460ee8000818f02bc45d4011802222ec01d83f319be176c05fc5710f7e01a63c5823f03f628fc77b401187e608b40088cdf0bb60892008c6f50aea304c51f828a80130fcc1cc8a1f11b9000600088d907e20042000c00111820e8c469806f11ae1984008878f0d2601a41c38395117a230c44e816904a2284c4678009005215841f388c9184a13940c08165183d0006008800907e2000446c4009802208cc3248239208100063c78001113a0e8c0048955117a234c03788d70cc2158412980bf119e0f9c464868b0156309427281810496113436e86fe817f002445e806f11ae0e8c4698001113a15841298955014219844da80bf0e4e1dc457288b70d52060407d8deb075102fe1d188d300de235c3308009117a25544da8001113a3214050859f1e6e39ac1938c810a8a16343e78ce506661aa428387e68003004400088c3014201bc46b838f13c607dc46c86490ee602fc0a781f4817f0e8c00488d30022000446181f700de235c05089e311b232643248c81023622f433083f3017e10ac6fa86a51f6e1e2c467828916aa232205fc11b0746234c03788d70cc200441f989571f6e149433d88cf0a9e15d405389ef1191000605f801107e2227400488bd0746234c03788d712aa000446c8251119e022c1f388c9045602aa05fc011017e01bc46b8009117a0e8c4698955000209443b983d10272233a004c06f11ae0e8c00480108123068c38082c705922eb203ec92f0d0e024405a8707104e21c427083ee80ef1b5c497870680df00443e0878900221f0480f904080d3031c0084047812e01a2008c011118a011c5408077083e01ba03bc01115022314023878d0f6a01be64588d6802301bc008833706a201f2008c8c500ee22740e0856100de08b41a180470022234c2ef864f0e9a230c141832d07760cec1b3840506ca21d407a8e4304ae00742c58b8515621fcc077812c80fb01bc023801111a60cdc1ac820b1bda295a03bc06f118a011c4808f83117a2c8c461406f9182231400888d3008e177c327806f022e23643bc80770d4a028c0fd85ff1eda309a037c8c5118201bc46b823b1186004446980470bbe193c3a6906516562dac55d8317117a009c10888110f9e06f40659015089a22741c8803f1fb215d403684c51c9607a414d805b127d01be462841f022e3e2c46c4011808e01bc45e801111820fec0258b511185004646283af118a01bc45e80470022230c5b58abb022e083410988d9019e2274567807d019a034446786630e9a23247ec85570a6d033e55d8213041a32ac658812480fb043c07c40118cba1d344e78e1b04aa004478d83c3041a084c2188d350b1501e6272855d08e101be03e88c300f2230402388c516d62aec08b802711b2033c21f806e819f3ae4156406f846209dc222844915fe033c2888427184e098403740cf88922bfc02088c90ec617e423a8ea90f02096c3a388750bba032c3e381ef1e66136446740bb843a0014076407d918a01f403cc22d070a0a4c20188750e860c3203bc7110f09011e02388c1118a2aec105807700f2234c32286af159101e603c88d900ee011c46085f90cc2255446b8779017501e64628047038901de03c87450e7e065445e8155118a011c460816b11a6033c4618269067e419443a811711b202ec46b8157062e38ec80a889d072208f403b41578e22) (ReplayFast.packedGroup 6 0x148c09b8208806f0fcc01b873d0a221e2401e81f4806f148c28f895f05ba112c0778037047704dc1ad4239851e1e2a118c1c102360fcc20282eb06ee03e416e80ef000206440f58097045e257c20f844b03ea08da117c78b0ef6081a049c3c119b608c411a84cd047e1cfc049822e846b1dec0fd878a8463144428f8573045f31ec016422b845615c41e5422b85120fcc3c4878b083e07d2012c0250c0e180c34886aa824715842b38a11024500662b4850f050d003e00783df0032005c21485b88343159c0d04227801a0d02112cc691239079e1f181e7011d02f605e84fe832b05ec4a741218a1e15940ca812103162aca10ec2dd0001085e2cb80f11069082616e80ee84031444756416f8d4a3ab40b78df483d30a5c21341a187c6023c0d08a3f03d1079e0d081e8839f073c0bbc167118d01563ae805482bb05740f3415982ba0562000c177000107360e6800083ff08240004081810200020edc1db0001075e0eb800082a30544000415382a600020fac78f0bb507a63c785ba83bb1e3c37840118f6200420ecc63b002107262da8010838b0f9400841bd8b6600420dbc63f002106c63d0801083571e7c00841a38f6600420cec7b70021066631c8010832f1dfc00841958ec200420c6c7630021062e2b38a02830f1de400840c9819207220c0c5630301058e192816282f31d4c1d6417386c20d7a0b5c5df133102661c7809882cb0f5c5f7415b8eb20dc2037c00b00dd055e3ac8c00811b184404640798cd601e2033c39100cd017e3a981fe80b7017c02d41558612237a0a7c553112d05362b18b04821715a4085413f80063d8a08ec003179d02ee05e8242804f0c9c00983af062e0d2c1a487f51016009c05d40af85da0ef41fe40658b5a0042009c013085e0042009c11b0ef2001609f878b023a053c002854f0ac2156c057824f0941001608e8bdb027e04740a680130f16107c15083af0802101c178814f05261b044778d330f1e14442bd832901d2039c51f800119622aec00288990f721dd40f6885b0faa30e424c80350b2e149c2c7857902a60194252414f829a1e2c20f82a10d4a0ebc33090151bf20854200840705e21dac0c68bdb0ac237340d5414d83820b8a09fc02d00220dbc52088a480271e2c11f8012827b1c4400841398f6e3a9c00841338c92368a096c3af195d04a63a58c8e824b19842b08ab503820bd46d387070e022e541df83bd09c21a1c3dc882710e6009414a41238ace143c2f5808f08ae19042cb80f10b9a04ac26d8ba4824316bc0084005800a1f1c0708b6a800b0ef41df8327000a07c41d5814d100634cc38f411d822e0042031c57500c5044e19b8e70820725b445a85631dd6040c00041118e7e2d2a081c38d14f6040c0ce81110e8a1cdc39e851105a5044655f838d09ca148c28f842b05ba15e403c846702f21da4021844d081e299457b8cf9166207e2081c10302ee05cc4bd82dd021a148a084c3e3131d03ee16783c9074d03e63a2835081df05e400040ed82e60002067c395173d033610086a2808f15d402340c7822e2482060c0d3018102160428000817f1cdc3a08773063902ce3a881b6815f046c4ff856101150256137852a811b0df41bf826f011902263e0893b07da264a041c2e102ce05c203ec0a119d5011e19b80470cf501be084825e80d33cdc5d440598142062c32f8dcc80770764000401383f61332008c03b00260044493808319bd00ee03488bb007626a402c866d0cc2195433588f5134625cc118864480b300444938069117601bc1d24023864a0d342b081b5025a008c55780f50e3625341088e3b0f961f4442982b10fba00d4275805880df01f41f9806e80fb00444938013064a01a445d8561007626a404a834d0416022447a895100d60adc057894d07461e2c4d186a50a8a024403e80b1837e38ac096407d80fa24bc5ca40958022249c03488bb012a082c073800101c2022447a8013007626a40508cdf07460c844d183f300d638ec15b886d1a0e02bc3c582ef0d4a2b34048842b052a02d2057c77b0efa3bda04ac011124e01a445d80e101d2004c19283490746268c057873d012a148c417842b0f96178c30140af8746268c3c582ef0d4a2a6204ac011124e01a445d803b0ac226a4189873d18260a24291857912e610ac2938196811301a445d80130022249c01d856113520c940508643015e02c43e780b3012a0d241d183131346048c6428d07011102ce0098011124e2d0c08e40b1864a028407080f51c1e0d32057c20d049a27346968b68812b00440908926811321b42c686e11771020e5208a2280d301a447a83a31346004c0088927174e01a447a83a3134600444938b2b0746254404180010112075c4cd82bb10d202141ba8ef7159a28fc2ba82dc80d301a42b98c13012a08cc4a8409580260044520892680d3047403783990bf201a4000808903ae085c4cd8173098a066c16e8acd02b501a6034808380220ecc49340698022249c04a839900260044493832500d60d2c1a4820b04320844034808308c201b409f86e90539020e008892700260c9466f8ca70cc20d2c1a48219042201a400087c100d625cc2ae84e51c7a38ec3e5880f01060ee411a81a5122a070c4d98161154618bc37f87750d2e24e2041c325069208441058661073217e413b8953175a03c41258133035e)) (q (ReplayFast.packedGroup 6 0x248400988b502f604f401d878d03f6028c7d280650bae17642bb80bb01dd005600a804512423bac02587c1134219240ce8045124222d402f88ef018624dc6af898f1796018c00c405f8096005402287c1134219240ce892101422f9419383b319020fe44f4834b1f2a09d4431858d09d606e417b87050e0e1a3c3c986ad0b26172a00ac0fd126e012c3e089a10c92067400a811b0ac2017c477806b071a040c0628417034a076c0e6810d014a1c3c13280f10256010c291851f08f60a9202fc04b008a2484324819d002a1f044d083f901423204193856107e62f9402f834d189a084c10687b9106e01cc04681930da605e4228870504f218b2046c3f30096067432487c1134200540228921014232041fc805f064e0d34109820d00e625b42b08c4d0b1a1f3c3dc883708a62d8c4c780f70ea901ce2b08c4d0f7220b457481971cee210c21b80c90972379a02fc04b0c92005408d80fd126e1f044d0819d00be104c20781db021a148c28f842b032e25b42b38441131e2bfc0c9808c80bf0114490801501d2038402587c117ca19240ce89a107f2028464080fd126e072407780ed00e6020405b858d0f9e07b402f842710de184419f815311363e92062c3b918ce0312081c0fd126e012c3e089a10c9201144908f710205005607e893700961f04324819d116a030c0eb88ef17ca005463483b9057103f6025819d0c92357c4c7804512421f044d083f3014203f42b080290a1e1dcc1e88139154a1f1484c83f91806041431982d901e2138c2cb85670a9a25b47b8844d184a3c348008d57097201da07ec04b033a19246af8015116903664d0896d1ee22e52041c00d0566020a025c78d03f6028c6d18fa4808b03644a580450c9204cc17483dd1f49011606c894b021208b408f80fd040623bc3a88be5134203644a5834306020e5445a804b10de032c19d835904160cb45798d07008a1a2441083b703661dcc1e88c0301f506ce06c894b0243067466f4045809a01140d9404b81b2252c08f820311de036c1ac8d130e721d0c0258789033a015c090868a823f036403d894a81fb03644a5807b01b2252c07e8109999a24da07ec9a1040629bc0fe88b511de15840da8d7f0ea20d0c0258d0715e6042406f811f025606cc07880fd183e07944c7411f823e0712084c1b50ac205340938f0112da03c4084420381b20cac4a541fd81b2252c1ca839e83cb30941f1896c82cb22b4142816505fd07663f389cb01ea3c4a0e4c08501dd07160268943063106ce31182f7049a345a0cdc75117e1064659b812a83172c742b94159833605620b8c1c506f903660b88017006e268406c88b5036600b41ac90eb070105c600b81870f16028c0fd8fa501b222d40168acd06b2034c110800182a6000206cc017030e1e2409e80d9006e26846178f8311de224c49b40d9802e061c0d281bb045a03bc3c580810442333c437403783461092016c9a507e6046c0168339067624fc4ab84471662110421587450a3e153c7a0801d066e004c39f8739006e04f40d185791ee21e2c66581fb000613340de858f140a1534226807d1dfa25b203ec73f0f16332c35281fb04ee000c2ff86071a9e13342f1821b0af6201c3f787c909c20b2c14a86fe805b1cfc3c4801300fa0fcc01681e506e603644ed83bb12220cfc43e83bd0762411c0d387b910b631ec09e81b30e8a046c28f8121006b245c2bc84e50a4e00d206cc07d00260fcc01681e50e7e046c1d1823f0f16248400b86a503f604f4266812511ba036443e808101de00040c881eb04e6020a06cc7450e7e0364000858f01da07fc0e481ea80fb004c19e8911077601f2090c44112ad00b6009811b02f6107c09081a318f600b2090c013188501f61f9835d00261cfc39c83230236003419c820303fa081403e839b06ce2cf4078891d024207047d4840505d60abc11f83a3052205c42668017034607fc0de883f03163ca2090c32306ce03c409085650ee62bc43cc419780a601e2066c19903b2065c06685b881270204077405d84ce2c5200bc0370126005c02e841f02f63f5c0bd8f231f6e00b63c58cf1078202141f9802d03821014175822f012e027c0f580ee80bb0fcc02e822b0f1a07d4121422b802e01741f981fb014633c426687890a2207d411841178412149202ec01707e607943a583b1078232646458c7b08020ffc4b2826b107e0bd4408805d149a244200bc3f3022e005c0f280710849005e1f986f503ea0a443c482370f1a368c3bd893f0146005a08bc3f3002609ac08b8573044a1cf438c411787e6004c1358bff0ae624fc4748246812700dc04981168253198482b834a822f0fcc0bd81e50ae21d2c08b822b123a0f040948c99020a16942d38245005a30243f384ad048f08d412342458f7e15c45ff85bd044a21f2115c7bf0ae200145ff85bd127e089651f8296822f0fcc0bd81e50252322c5a64093806e024c016801307821dcc0948c690b2e247404785671b86205421c841f19e21e2a063c0f107c5024e01b80c701260f042ba8117151a089208bc3c118d22cac7364093812631bc01f40938126045c48840939abe2d8c08b891c806f08ac1e08093006e090c122878901f208c6291851f05ba08c2122c73f0e7a0a3a121c78b0f1a304c17e82318ba203ba01bc3f3046209ac01b878b0e7e1cf4609803d86aa) (ReplayFast.packedGroup 6 0x440028f75039622940168358800b00440c38005010e06ec4d980d90cc208fc1d88cdb034e101c82382c90b1a1a243dc882b0fc6216c00e868d0d4e353c64284cd085600ac2198ac308be00d200ec7d50b22052400f816d01ca01d2008c901081a06ec02f400b801a001c0008277002a1984005801106863dd40aa802d014100460c3823f000a03643c58911005a1a940fd818d002232fa005c015030e240420683af047e3edc3c586a503f637e41058013085617fc2ee85df0332002c1c882691756220410e844b05ba06dc0778ad101b9004e56689571b36148a006c007004e3ea4003818700020054006811b002600b4050823f207e1e2c35281fb099a004628880bb1ba9003600381870002005400685df0c9a0044002878b1dc60122008c0150c9a177c1ae818700021e2c352800b0bfe1cdc6f6400d86ba001c01386f5030e000400a8199047e198400580d9000a072c050804906760ce42158423003a01f2005c1870f1607ec352823f002a240459c8511147e2b3421585ff017615d410e844b02a6089a003c0eb002a001c2ef8661030e1e2c3528dd51d59001e00a8027000e158400589470332046c330818700021e2c3528ead0a22077c30f800d125209a40838522801b24ac3a7866104ee0cb4683908703360ee41e680110b2e06ac0b9400b804e001c00a86610002003400589291eea3bac489400b8cc200340da850f0332061c13b80231226072c00589410ace36bc012400b8a1e15846e685970f161a94756800b111d008e0738022801b143c0cc811b030e09dc3c586a51d5a07ec0de888f011e054c0a88941001624a454f88c7010203bc041809703d5002e272811b06ba1d44502854d089a341c38382cb060d001e0008027002a229c58d891300160034293800702760154494818d07220c9c01989410aea01b47258e5b015e029414d805b118d00ce4948391002a177c2a9827700ca1bd422f84e502b600cc2278f331bb610b404e824b0086194415188ed03da05da02ac5df0aa62c6c489827700ca198419289b9076627a471e8219042238ec40e80610bfe015472884e10b261c1c13882fa80ab177c0ad81570d9e239a003c527114e2c6c489827700ca19840c38199000e24a41c88269015a23b44a084e500aa220436687050dfe0bac352878503622ec475580dd12ad015613481990e8617cc2148073033e08f4052400787660c9c2a986611c3638f410c82111c76001c436881300c2024402a825d16d20d940808825016a06e414a89b31ca1018635386a90bf62a8c4258f0680ab139404887070dfe097402a86e116d214bc13d400d914e3edc4a3400b80022c6c00a8661030e08fc3c586a51d5a07ec2888acd147e10ac2ba85ff05ba112c10e80bb0016003403080c502a20d0405780828023061c0cc80110d9a2db405a40af80e607e40b38eaa815b0e4413488ed039e2eaa046c2c30e0d00968708e9b06b100060128001030e005401b80a90f16238400988dd005a046c14181870d4a012c28882bd16b500060128187000203a41e24001804a2384013889f030e000404688dd20063ea446f408d804e06ec00a805f875e100420382f90119000600a866111c2227c1ab80010e9e23743c583af0d4a012c6fc8b61147e2b3410885750856087409485ff028a0d14392872b02fa25d2025c0a300bd0096025811b030e009c00a80d701d600b40568283000206340e0802d076202bc6588cdb20de1ee41dc8dd1105a219c01240ad830e02b2075cca91255035e02580d7030e009c00a878b0d4a049206bc04b002a046c0c380d38cd21e2c3528ead019a244c1bb8bd31995033633483e88097012c0c38027019a00dc00080d311723e0c06b40d3830e012c066800105ea034c0758bc5114903ae0c6803881a70bd41e583b10315000611f803d06ee1e2c66581fb0442034c00084cc819b033402540ad815a03a620f81a30f0903360c380d9004e005411f87890f16068c35281fb019a02b206cc0051145033617a8669172a1c0436680cd042a31045c68916819b19a455c82810c0e0664125842b159a003a025c0cd114e03640138037129e00547c18187045a03e411f804b16da10ac33486070bfe02ec19d842320ba2504272807904fe1c1a025cacd1b2214847568c3f0ad2012a06cc015141a244a066c8a7002a00f4334818712261e2c35283e91d5900963348561038235fc01680cd015600942c990288157014c63b80aa819b19a41d88cab034e1a24572886b19ca18043e587210e56051c4ba40c99bda180a05cc7410a1e02e201ec22d01f20f2c291857505ba00f40778369047500f61e5857501f200f2062c13701dd02ee2ee85df03321d1a05bc37d1d960dea054c0150cc204fa050cf75050502361d780a880e70634132817080cb1d3c3a8814080c7287c1ad405f83f63232025c929128e250422c8a2708160332022c06b071a105a00cc573022d00560228921002a252c00988b5075e006402f81bb009601c44d08b8f11de0c9c0318937007e154c55d8e3d080e0d2c17c82f101d604b44d889b30f8e07543f381f10eea24e466281610b9d018e0228a411241017e00a894b002e009e0c3813d0f11006600a894b002e061c0228921002622d400c823f0f121e2c03886a503f6330c7d28a3f0aea036417a8026803300544a58017008a))) (q (q (ReplayFast.packedGroup 6 0x320403e83f907e60e3413480310016000405a892f0d9a20f42bd800e8063029c0df8e2b12f60642011c0110f161cfc3bd802300d600741ed807312f5008e3c5877d0ef61cfc3c6807b00223234475808515de1a2c01180310452104456d40238f161dec39d8611061e0254117401d871a279a009c00b00021d2c1dc897b180600fa008c015002219a400e8013019a37d4215852312ae1cdc39e82d28027000401080110e9600540058c810cd2007467283f300460fe400981830d1220841db804312222b041bb8b75045a10ac3e58197019624b4220893e808700040058c810ee642641e8832d154a166c07a80fa804701ec0008021002a002c00886690ac20fcc565821f0112249484c8d5d154a143c5b1863306ee165c07889710856153402984a2803b01ec01080110d4a1e2c3bd877d003a005435386a90002002c2b08181004642643e2859b109a3d22011c28912590076000874b001600441f98acb19e642646ae87c515e612b42cd901a802300043a580150042002c03e866107e60044011801d0ee60c9c1fc8c810a8a02d436986d100b6084457c8043037e1a2449787cb107a052c2858c9e8087002c59a804280b7005400083270a8a180430385e308562be45668523062229a200ec0010e960054010800b0ac20072011c01100021d2c00a80210016158403e8023003b0fe464086a90d4e3d1c26a87e6802300043a580150042002c2b0807d0cc20fcc0328023003a1dcc19383f91902151405a86d30da2016c1088011008613946e681c30e0e167c03f404380161584000874b125a010c2cf8499109604d202dc01500021d2c00585610cc215142b589d50c02181c070895b0bc637347284011802a086410880010e96002c2b0866100520244008805b016a038427587cb0b9a203c3c98ad4804700043a580150042002c03e866107e60fe464080b50da601a4011832b06ee237c02e90990826019c104406980020054330800b0e9632041fc80b50da21b4c4888d5f2132165c2cd8069107a01fe162805680cb00043a580150042002c2b0807d0d4a12f4353878b109a1db42cd857f06c6300c79b86f7038606fc0d68065064e16342a287310bc617ec723406580020f44032407d80f60f1203cc417039a02da03ac0151cd6002c0008c81064e0ccc61985450f960134013407383fe081a036c001001615842cb859f0b8201b4034882f00a6053479687ca80db000400585970b3e16fc22a87bb00d32474047891680cf002c00085970b3e023c47540658c7a237c1c9891080c303541e3812680a300544be8e510bfd0086005800100a20084030803980720b043b4836d11710086028800100c2229403d88b9026200845e588a280a301443088061007101460058001002a01844528d5f00a101860eb80ef0126018416e8acd0a461cf40f440618aea0a24112822280af002c272855d002a11bc03c8455085a2aa2026c80f0d12013417b8d0880a301440c240558016000400a88a51146357c0b4817f00a318cc458403f814e355a01bc0010d1605d422c80368077000400a89cb0f96041464182f70fd1006600080150bbe1b4c4dc80b48017006400a8669001609dc0008017032a1bd401d8913046a01442b28571128e25043458b2f007e15cc069403f8e761ccc01f4051802a0064005851f02de29a201dc00b0002005c0ca86f50032005413b8235079615942b98571128e25043458b2f00760cdc308803f0e761d0411c403f8ae2159422c801904ee00040e38037806e14a201dc05504d5006e1ca8e7301820d6a009c0150cd200043698ab902be3a7a005c00b0c92087a005c00b0076333416d86f5003209dc34580010c9208cc6d1878d0e761ccc1888d5d00ad002e16d800b01a2004a005c00b0033000400c801b002e238200dc0190c92017200cc0190036000400b87bf0ae203fa00dc2db0033018400d8019000215cc00b8a2b00ca000400b857300a2250400a803f165e019c28f8c130c2209a404b809f00fe1e1417380b880cb00043a5892900d20f440598459017e147a00cc01b003215cc7fc803b0766019200dc001002e006c000807300da244c7ba805480db01cc00d8eeb1256090c1008230802708d407781c900da0b74009407380e60cac01d407380363bac068823300db0bf40774069800200545e5808b1bae24b4227893280cb00043a5864903a6368c3c6832713a60c44031c8d5069500ee3248da319da1e3200cc03b0031015602a892880c305ec1e2405f80f6000400a89411252050420f807100da1a141c8859f05be281c15286cd0c9e092c1da867480bb1e243be804b0f19016e344858d0f96204412e8f6e80ab026c059894680930e4c5df4043834224ca01bc2e503b900d64c981a112e100962878567024636bc105802480670c143e08788805b115c0164003802a2ae4730801500063d5452e402d87a2426455280bf042d00ae775826a804f000400a85e10bc625f44ad87cf00d20d8a011ca0910c100861f98a1906a6001681b8004803f1f9c3448b3f1a9d00760d681bf0b8a0232006c2150cd20032008c12701ea162c3e780b109d6070c551400d84920082000c1210001002e5068014800f01b430f81431c96291c02e400587e6018a001c5df157217fc105842b1e7500060008005006e000a002c0070002009c00a800d0016) (ReplayFast.packedGroup 6 0x2a40078007125a06a40c44007873215d4003400d800a0026000874b064a003c1d9806313d10016001800b000238840018001000a002400682f31ce23574695400d80020054488802702d22492004c27700f60024067839505e6006c5048a1b07b215d42b484a7006d0026000800b1222357c48e850f0ad20a1c000874b00590016001800b00020024002891111ba357c7db8edc8007000c0078001001a00ac0058001002200e41b5400d8006003c000802b0006002c000801500260c1445287891abe01c445888b9015200642ae88ab034200341a740198016000c000801500260c143c48071117202a4452800f003208545a18ba71426058c6428e550b36074200cc00b0006000400a8013060a1e2403888b9015222946af8019069e2db46f340198016000c0008013060a1e2403888b9015222946af88b1001e068445584e500b22b145b6800b09ca00046af86ff004201da009c00300233bac00740038022002c0008013122600bc00a8f7511c219a44a780191996082c0014019883e00040058f7511c20cdc1358561001e06d4308801900a604ac1168ccb01e2082c06d80ab118e1e2c4fb877d02b1006620f812f1281004e008831b002633340058561002a000400781b51afe19a47338027124a26cc129801919ca00746e6806d12290076005800f036a245c02880df079e049c063891c80330054000800b001e06d42b0825313661d2c3528181122e00642cf83a90dee173200cc00b000224747a681e68027002c008831b0ac2003c0da8001002a1d2c47888dd004e0e3405483c5136632041fc8013008a006474f86d3049602d40888b6c80330e34007800b0c2209a400e8af706f60cfc08c811510fa08f40ae40118022244c00c8277073a2e7c50488c701b6332a00cc0150002002c008826b125200a448988e10396008c327801f0dea00640fa8e56803f005432785df122623840e58001001624a46af8947129e28d400f841f157205ac2ff81e3055200944a0842d00621dbc34c4031802a193c2ef800b0ac2003c0da80011cce357c3a5862f0fa6202c030821b03e607bc39886290f220d92012c0150016003c0da80248047000400589291abe251c0d08023005f1bd40fa892a8047002c4a78a35083e18c40f08023098202f2011c41f0002133c38b401f8002007c34787c4803f002c2b0800f036a000473384151072378a008c011003e015401988b8803f0004005801500221584018801f04a601ec017401f80161584000874b002a003c0da8e670cd201ec00f805301f200d449d81a9030213940118056806b003c000874b0016005458380df0ac206d47338d7f0cd200d44d9818119ca00ea01ac0010e96002c00a80291abe158400781b500a604ac0788b0701be35fc334899302ca18cc6ee8b5d0b2e352200fc00b0ac200043a58015001e06d47338d7f003e24ec49689b3034224cc2cf83a9079e1734368897d13961bdc5a3820f0c09007e00585610002005400781b51cce35fc3348d5f005200d450989b3007a1a9c0c1801e807b1f9c0ec824d0c4500d60058035000100c600585610002005400781b51cce19a448880271abe00a4492891d1426094c0d089170302038c27280238da21bfa008c01106a6228a008c00b0002008c01f802900220cac68f803080230004005803f1abe158400781b51cce01ec05483c5136600f42728010807f012446f403d8016000419588e5034223aa011c00b000224440148023004e00c675383c4804f1f0462140238002002c4888d5f123a158400781b51cce01ec0d080a9078a245c27289b30023004437f8deb00431b440184011801600046af80150d4a1a9c3c580570eda013c64b400f801e002c000874b0022005c49581f500e21bd420f89130f163dd47c183770796332c14488e104d610ac2a7820b12823d140298c8101e611c2008c00f0016000400b892b03ea01c420f89130f1600f439f8282801f00840058561000200540088ccd00f6003c01185df04a6249408e8c3314ae14146f64023802a0044666807b015200043a5802100161584007835d1902008c672802707f2060c02687b9158220dc5ba87cb1cd600fc2cf88430a1214d201fc00b08aa24746128298804f00540548925019a37d46238e5e80470044666807b01520084007835d07e61a94013878b0e7a1dec3be8022804f005435386a900021d2c005856107f232043b9804d102e20843ec83631e8e1be42bf85811a1e0ccc03a87cb05560edc19a83aa804700043b9874b002a002c0548925023a33cc1938e6b095a151401380c8801f00043a580150042002c03d80a907e601f43b983f91902003c3698435190e0d8c05a86a90d4e360c627884d037e2cd2007c0010e960084005807b0152320403e83f90ee6004408d83f3001e149c6348d6907721b34011803f0086012c2bd883d029e24ba021c61100d60e341348078807f0044308807b0f161cec39f801d051205d2011c07d00021dcc005874b002a00842b0807b001e35a436886cd18d20ee42cf85270022184464083f90d4a1aa437b878b1e92173439d873f109a06fc00e8b89172605d2007c0010e96002c03d80a9190201f41fc83f300461a94007804b11d602d42bd8b630da220f4472892f006338ac02b400f804607ec05186a500221844000874b0042002c2b0807b0152)) (q (ReplayFast.packedGroup 3 0x43a58015001e283403d800901520f1447585530b3e31a41e983d503520032003c113001600040138925000e00440c9891c8023000400a8e59089a375a003c113004e249400780150186001c334800b00021d2c004891d0aa600440d489168023002c000874b19020d7408d800f08be011c492891d07f2154c2cf800d9f5e0004005859f18b216343aa8dd90a650026061838f0ad225fc087806f119a2b1a003c8f111b900160028007001224a2003c005002a003c50680030016000400a800d11be01ac1cc807b078a001c74f8dd7049611340d7820b0482295c289842b1b22042c71c4007801600043a5818f00f6) (q (ReplayFast.packedGroup 2 0x3e0c489835d001600043a58015001e184450688e102821dcc13480ad0a4e154c2cf894108b2214433a86cd14e606a44a74007800a000c0058001002a003c0618007001200340fb8a0d00e223ac3b98eb307890036000874b001e005429385691cb20104506845f013100260018005000e030c1ae811b0016) (ReplayFast.packedGroup 1 0x746000c00b80008007000c0058001002a003c002835d000e3e0c4898009141a23840a08391109e064c4a78a3500bd00260038003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305203 : (runProg 6 (evenMask 217) (s2305203,get4 s2305203 0) p2305203).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h22 h28 h29 h33 h58 h60 h62 h64 h74 h93 h94 h106 h110 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305203 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z849 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z290,(R Z3902 u22 22),Z290,Z290⟩,(R (R Z992 u28 28) u148 148),Z1865,Z2686⟩,⟨⟨Z512,(R Z4006 u22 22),Z512,Z512⟩,Z1209,Z2060,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z713 7),Z4122,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1391,(R u37 Z2285 37),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3599,(R u1 Z37 1),(R u1 Z37 1)⟩,Z891,(R Z1658 u94 94),Z2606⟩,⟨⟨(R u71 Z331 71),(R Z3941 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1019,(R u101 Z1895 101),(R u101 Z2742 101)⟩,⟨⟨Z551,Z4028,Z551,Z551⟩,Z1232,(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z749 71),Z4154,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u29 Z1450 29),Z2389,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3668,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z912,(R u106 Z1753 106),Z2642⟩,⟨⟨(R u71 Z366 71),Z3962,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1128 u94 94),(R u101 Z1935 101),Z2795⟩,⟨⟨Z597,Z4067,Z597,Z597⟩,(R Z1282 u93 93),Z2205,(R u121 Z2942 121)⟩,⟨Z777,(R u29 Z1557 29),Z2439,(R u126 Z3305 126)⟩⟩,⟨⟨⟨Z181,Z3811,Z181,Z181⟩,Z945,Z1822,(R u60 Z2658 60)⟩,⟨⟨Z443,Z3984,Z443,Z443⟩,(R u71 Z1171 71),Z2025,Z2832⟩,⟨⟨Z659,Z4096,Z659,Z659⟩,Z1359,(R u60 Z2242 60),(R u121 Z3037 121)⟩,⟨Z802,Z1588,(R u57 Z2493 57),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,Z859,Z1637,Z2573⟩,⟨⟨(R u7 Z304 7),Z3914,(R u7 Z304 7),(R u7 Z304 7)⟩,Z997,Z1869,(R Z2698 u124 124)⟩,⟨⟨Z522,(R Z4011 u22 22),Z522,Z522⟩,Z1215,(R u57 Z2080 57),Z2887⟩,⟨⟨(R u7 Z722 7),Z4130,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1422,(R u101 Z2317 101),(R u126 (R (R (R Z3207 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,Z897,(R u101 (R u65 Z1704 65) 101),(R Z2616 u179 179)⟩,⟨⟨(R u7 Z335 7),Z3947,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1023,(R u101 Z1901 101),Z2765⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4035,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u57 Z1244 57),Z2177,(R u57 Z2925 57)⟩,⟨⟨Z762,Z4164,Z762,Z762⟩,(R (R u29 Z1471 29) u157 157),Z2404,Z3259⟩⟩,⟨⟨⟨Z156,Z3701,Z156,Z156⟩,Z916,(R u106 Z1758 106),Z2646⟩,⟨⟨(R u71 Z370 71),Z3968,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1137 7),Z1958,(R u126 Z2799 126)⟩,⟨⟨(R u29 Z609 29),Z4072,(R u29 Z609 29),(R u29 Z609 29)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2220,Z2999⟩,⟨Z782,Z1562,(R (R Z2458 u64 64) u176 176),Z3318⟩⟩,⟨⟨⟨Z185,Z3818,Z185,Z185⟩,Z952,(R Z1840 u164 164),(R u60 Z2662 60)⟩,⟨⟨Z454,Z3989,Z454,Z454⟩,Z1177,Z2030,Z2841⟩,⟨⟨Z671,Z4106,Z671,Z671⟩,(R (R Z1365 u28 28) u155 155),(R u106 Z2253 106),(R u121 Z3041 121)⟩,⟨Z808,(R Z1600 u93 93),(R Z2511 u33 33),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,Z873,Z1650,(R Z2588 u122 122)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3924,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1004,(R u37 Z1879 37),(R u37 Z2706 37)⟩,⟨⟨Z531,Z4017,Z531,Z531⟩,Z1221,(R u121 (R u106 Z2096 106) 121),Z2903⟩,⟨⟨(R u71 Z733 71),Z4142,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1428,Z2333,Z3226⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,Z903,Z1728,Z2621⟩,⟨⟨(R u7 Z342 7),Z3952,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1073 u69 69) u93 93),(R u37 Z1907 37),(R u126 Z2781 126)⟩,⟨⟨Z579,Z4040,Z579,Z579⟩,(R u57 Z1251 57),Z2188,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z769,(R u29 Z1503 29),Z2418,Z3263⟩⟩,⟨⟨⟨Z160,Z3749,Z160,Z160⟩,Z922,(R (R Z1787 u3 3) u33 33),Z2650⟩,⟨⟨(R u1 Z396 1),Z3973,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1974 7) 37),Z2808⟩,⟨⟨Z629,Z4078,Z629,Z629⟩,Z1316,Z2228,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z791,(R u29 Z1566 29),Z2480,Z3323⟩⟩,⟨⟨⟨Z190,Z3824,Z190,Z190⟩,Z964,(R Z1844 u164 164),(R u60 Z2667 60)⟩,⟨⟨Z493,Z3994,Z493,Z493⟩,Z1191,Z2048,Z2856⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4110,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,Z1378,(R u106 Z2260 106),(R u57 Z3117 57)⟩,⟨(R u1 Z817 1),(R Z1605 u93 93),(R u121 Z2525 121),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,Z884,(R Z1654 u94 94),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z322 71),Z3932,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1012,(R u101 Z1889 101),(R Z2722 u181 181)⟩,⟨⟨Z541,Z4023,Z541,Z541⟩,Z1225,(R u121 Z2109 121),Z2909⟩,⟨⟨(R u71 Z742 71),Z4148,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1437,Z2383,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3661,(R Z87 u74 74),(R Z87 u74 74)⟩,Z907,(R u106 Z1749 106),Z2633⟩,⟨⟨(R u71 Z362 71),Z3956,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1123 u94 94),(R u37 Z1911 37),(R u126 Z2790 126)⟩,⟨⟨(R Z593 u74 74),Z4045,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u121 Z1270 121),(R Z2195 u171 171),(R u121 Z2938 121)⟩,⟨Z773,Z1553,Z2430,Z3298⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3756,(R Z164 u3 3),(R Z164 u3 3)⟩,Z935,Z1813,Z2654⟩,⟨⟨(R u65 Z430 65),Z3979,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),Z2817⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4088,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2232,(R u57 Z3013 57)⟩,⟨Z797,Z1572,(R Z2485 u110 110),Z3328⟩⟩,⟨⟨⟨Z285,Z3868,Z285,Z285⟩,Z971,Z1855,Z2679⟩,⟨⟨Z499,(R Z4000 u22 22),Z499,Z499⟩,Z1202,Z2055,Z2863⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4118,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,Z1386,(R Z2274 u124 124),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u65 Z840 65),Z1614,Z2541,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z851 65),(R (R Z1630 u64 64) u160 160),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z291,Z3904,Z291,Z291⟩,(R (R Z994 u28 28) u148 148),Z1866,Z2689⟩,⟨⟨(R Z514 u3 3),(R Z4007 u22 22),(R Z514 u3 3),(R Z514 u3 3)⟩,Z1210,Z2061,(R Z2882 u184 184)⟩,⟨⟨(R u7 Z714 7),Z4123,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1392,(R u37 Z2290 37),(R u126 Z3186 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R u1 Z38 1),(R u1 Z38 1)⟩,Z892,(R u101 (R u65 Z1692 65) 101),Z2610⟩,⟨⟨(R u71 Z332 71),Z3942,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1020,(R u101 Z1896 101),Z2748⟩,⟨⟨Z555,Z4029,Z555,Z555⟩,Z1235,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z751 71),Z4157,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R u29 Z1468 29) u157 157),Z2392,Z3251⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,Z913,Z1754,Z2643⟩,⟨⟨(R u71 Z367 71),Z3963,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1129,(R u101 Z1937 101),(R u126 Z2796 126)⟩,⟨⟨(R Z598 u74 74),Z4068,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1288,Z2217,(R u121 Z2943 121)⟩,⟨Z778,Z1558,Z2444,(R u126 Z3306 126)⟩⟩,⟨⟨⟨Z182,Z3813,Z182,Z182⟩,Z947,Z1825,Z2659⟩,⟨⟨Z446,Z3986,Z446,Z446⟩,(R u71 Z1172 71),Z2026,Z2833⟩,⟨⟨Z664,Z4102,Z664,Z664⟩,(R (R Z1362 u28 28) u155 155),(R u60 Z2243 60),(R u121 Z3038 121)⟩,⟨Z803,Z1589,(R u57 Z2497 57),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1639,Z2579⟩,⟨⟨(R u7 Z306 7),Z3916,(R u7 Z306 7),(R u7 Z306 7)⟩,Z999,(R u37 Z1873 37),(R Z2699 u124 124)⟩,⟨⟨Z523,(R Z4012 u22 22),Z523,Z523⟩,Z1217,(R u57 Z2083 57),Z2890⟩,⟨⟨(R u7 Z723 7),Z4131,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1423,(R u101 Z2320 101),(R u126 (R (R (R Z3209 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,Z899,Z1712,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z339 7),Z3948,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1046 u5 5) u22 22),(R u101 (R Z1904 u69 69) 101),(R (R Z2777 u22 22) u62 62)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4037,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u57 Z1245 57),Z2181,(R u57 Z2926 57)⟩,⟨Z764,(R (R u29 Z1472 29) u157 157),Z2408,Z3260⟩⟩,⟨⟨⟨Z157,Z3703,Z157,Z157⟩,Z917,Z1761,Z2647⟩,⟨⟨Z387,Z3969,Z387,Z387⟩,(R u7 Z1139 7),(R u37 (R u7 Z1962 7) 37),Z2802⟩,⟨⟨(R u29 Z618 29),Z4073,(R u29 Z618 29),(R u29 Z618 29)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2221,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z785,Z1563,(R (R Z2459 u64 64) u176 176),Z3319⟩⟩,⟨⟨⟨Z186,Z3820,Z186,Z186⟩,Z954,(R Z1841 u164 164),(R u60 Z2664 60)⟩,⟨⟨Z457,Z3991,Z457,Z457⟩,Z1182,Z2031,Z2843⟩,⟨⟨(R Z675 u142 142),Z4107,(R Z675 u142 142),(R Z675 u142 142)⟩,(R (R Z1366 u28 28) u155 155),Z2254,(R Z3050 u124 124)⟩,⟨Z809,(R Z1601 u93 93),(R u121 Z2516 121),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,Z878,Z1651,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z319 71),Z3926,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1008,(R u37 Z1880 37),(R u37 Z2712 37)⟩,⟨⟨Z535,Z4019,Z535,Z535⟩,Z1222,(R u121 (R u106 Z2100 106) 121),Z2906⟩,⟨⟨(R u71 Z736 71),Z4143,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1431,Z2344,Z3231⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,Z904,(R (R Z1734 u33 33) u42 42),Z2624⟩,⟨⟨(R u7 Z343 7),Z3953,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1075 u69 69) u93 93),(R u37 Z1908 37),(R u126 Z2784 126)⟩,⟨⟨Z581,Z4042,Z581,Z581⟩,(R u57 (R u29 Z1253 29) 57),(R Z2191 u171 171),(R u121 Z2935 121)⟩,⟨Z770,(R u29 Z1506 29),Z2420,(R u126 Z3292 126)⟩⟩,⟨⟨⟨Z161,Z3753,Z161,Z161⟩,Z924,(R (R Z1788 u3 3) u33 33),Z2651⟩,⟨⟨(R u1 Z398 1),Z3974,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),Z2811⟩,⟨⟨Z632,Z4080,Z632,Z632⟩,(R (R Z1336 u94 94) u122 122),(R u60 Z2229 60),(R u57 Z3010 57)⟩,⟨Z794,(R u29 Z1568 29),(R Z2482 u110 110),Z3324⟩⟩,⟨⟨⟨Z247,Z3825,Z247,Z247⟩,Z966,Z1845,Z2674⟩,⟨⟨Z494,Z3995,Z494,Z494⟩,Z1199,Z2049,Z2858⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4113,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,Z1379,(R u106 Z2262 106),(R u57 (R u29 Z3118 29) 57)⟩,⟨(R u1 Z819 1),Z1606,(R u121 Z2529 121),Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3545,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z885 u22 22),(R Z1655 u94 94),Z2594⟩,⟨⟨(R u71 Z327 71),Z3938,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1015,(R u101 Z1890 101),(R u101 Z2729 101)⟩,⟨⟨Z546,Z4024,Z546,Z546⟩,Z1226,(R u106 Z2145 106),Z2910⟩,⟨⟨(R u71 Z745 71),Z4149,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1443 u124 124),Z2385,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z908,Z1750,Z2636⟩,⟨⟨(R u71 Z363 71),Z3959,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1124 u94 94),(R u37 Z1912 37),Z2792⟩,⟨⟨(R Z594 u74 74),Z4046,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u121 Z1271 121),(R Z2196 u171 171),(R u121 Z2939 121)⟩,⟨Z774,(R u29 Z1554 29),Z2432,Z3299⟩⟩,⟨⟨⟨Z178,Z3757,Z178,Z178⟩,(R Z938 u3 3),Z1814,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z431 65),(R Z3980 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1165 71),Z2011,Z2824⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4090,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u60 Z2233 60),(R u57 Z3014 57)⟩,⟨Z798,Z1584,Z2486,Z3351⟩⟩,⟨⟨⟨Z286,Z3896,Z286,Z286⟩,Z973,Z1858,Z2680⟩,⟨⟨Z500,(R Z4002 u22 22),Z500,Z500⟩,(R Z1203 u22 22),Z2056,Z2869⟩,⟨⟨Z705,Z4119,Z705,Z705⟩,Z1388,Z2276,(R u126 (R u121 Z3136 121) 126)⟩,⟨(R u65 Z843 65),Z1620,Z2548,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z854 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z293,Z3906,Z293,Z293⟩,(R (R Z995 u28 28) u148 148),Z1867,Z2692⟩,⟨⟨(R Z515 u3 3),(R Z4009 u22 22),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1212,Z2064,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z716 7),Z4124,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1393,(R u37 Z2291 37),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,Z894,(R u101 (R u65 Z1698 65) 101),Z2613⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3943,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1021,(R u101 Z1898 101),Z2753⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,(R u57 Z1239 57),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z758,Z4158,Z758,Z758⟩,(R (R u29 Z1469 29) u157 157),Z2394,Z3257⟩⟩,⟨⟨⟨Z153,Z3689,Z153,Z153⟩,Z914,(R u106 Z1755 106),Z2644⟩,⟨⟨(R u71 Z368 71),Z3965,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1132 7),(R u101 Z1938 101),(R u126 Z2797 126)⟩,⟨⟨Z599,Z4069,Z599,Z599⟩,Z1296,Z2218,(R u121 Z2944 121)⟩,⟨Z779,Z1559,Z2450,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z183,Z3816,Z183,Z183⟩,Z948,Z1831,Z2660⟩,⟨⟨Z451,Z3987,Z451,Z451⟩,(R u71 Z1174 71),Z2028,Z2837⟩,⟨⟨Z665,Z4103,Z665,Z665⟩,(R (R Z1363 u28 28) u155 155),(R u106 Z2250 106),(R u121 Z3039 121)⟩,⟨Z804,Z1597,(R u57 Z2499 57),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,Z1641,Z2580⟩,⟨⟨(R u7 Z315 7),Z3919,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1000,(R u37 Z1875 37),Z2700⟩,⟨⟨Z525,(R Z4013 u22 22),Z525,Z525⟩,Z1219,(R (R Z2086 u33 33) u42 42),Z2893⟩,⟨⟨(R u7 Z725 7),Z4140,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1425,(R u101 Z2322 101),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,Z901,Z1724,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z340 7),Z3949,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1050,Z1905,(R (R Z2778 u22 22) u62 62)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4038,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u57 (R u29 Z1248 29) 57),Z2183,(R u57 Z2927 57)⟩,⟨Z765,(R (R u29 Z1473 29) u157 157),Z2411,Z3261⟩⟩,⟨⟨⟨Z158,Z3742,Z158,Z158⟩,Z919,Z1765,Z2648⟩,⟨⟨(R u1 Z389 1),Z3970,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1143 7),(R u37 (R u7 Z1971 7) 37),Z2806⟩,⟨⟨(R Z621 u5 5),Z4074,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z787,(R u29 Z1564 29),(R (R Z2460 u64 64) u176 176),Z3321⟩⟩,⟨⟨⟨Z187,Z3821,Z187,Z187⟩,Z958,(R Z1842 u164 164),(R u60 Z2665 60)⟩,⟨⟨(R Z462 u42 42),Z3992,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1187,Z2033,Z2850⟩,⟨⟨(R Z676 u142 142),Z4108,(R Z676 u142 142),(R Z676 u142 142)⟩,Z1368,Z2256,Z3105⟩,⟨Z811,(R Z1602 u93 93),(R u121 Z2519 121),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,Z879,Z1652,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z320 71),Z3928,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1009,(R u37 Z1885 37),(R u37 Z2714 37)⟩,⟨⟨Z538,Z4021,Z538,Z538⟩,Z1223,(R u121 Z2102 121),Z2907⟩,⟨⟨(R u71 Z739 71),Z4146,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1432,(R (R Z2354 u42 42) u62 62),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,Z905,(R Z1735 u33 33),Z2627⟩,⟨⟨(R u7 Z344 7),Z3954,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1118,(R u37 Z1909 37),Z2786⟩,⟨⟨Z590,Z4043,Z590,Z590⟩,(R u57 (R u29 Z1254 29) 57),(R Z2193 u171 171),(R u121 Z2936 121)⟩,⟨Z771,Z1512,Z2424,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3754,(R Z162 u3 3),(R Z162 u3 3)⟩,Z926,(R (R Z1791 u3 3) u33 33),(R u60 Z2652 60)⟩,⟨⟨(R u1 Z402 1),Z3975,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1997 71) 101),Z2813⟩,⟨⟨Z638,Z4083,Z638,Z638⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2230,(R u57 Z3011 57)⟩,⟨Z795,(R u29 Z1569 29),(R Z2483 u110 110),Z3325⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3854,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z969,Z1846,Z2676⟩,⟨⟨Z496,Z3998,Z496,Z496⟩,Z1200,Z2050,Z2859⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4116,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1381,(R u106 Z2264 106),(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u1 Z821 1),Z1608,(R u121 Z2532 121),Z3415⟩⟩⟩,⟨⟨⟨⟨Z35,Z3547,Z35,Z35⟩,(R Z887 u22 22),(R Z1656 u94 94),Z2601⟩,⟨⟨(R u71 Z328 71),Z3939,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1017,(R u101 Z1891 101),(R u101 Z2732 101)⟩,⟨⟨Z547,Z4026,Z547,Z547⟩,Z1227,(R (R (R u106 Z2164 106) u110 110) u122 122),Z2911⟩,⟨⟨(R u71 Z746 71),Z4152,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1445 u124 124),Z2386,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z909,Z1751,Z2639⟩,⟨⟨(R u71 Z364 71),Z3960,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1125,(R u37 Z1913 37),(R u126 Z2793 126)⟩,⟨⟨(R Z595 u74 74),Z4049,(R Z595 u74 74),(R Z595 u74 74)⟩,(R u121 Z1276 121),Z2202,(R u121 Z2940 121)⟩,⟨Z775,(R u29 Z1555 29),Z2435,Z3300⟩⟩,⟨⟨⟨Z179,Z3773,Z179,Z179⟩,(R Z940 u3 3),Z1817,(R u60 Z2656 60)⟩,⟨⟨(R Z436 u74 74),Z3981,(R Z436 u74 74),(R Z436 u74 74)⟩,(R u71 Z1167 71),Z2022,Z2829⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,Z1341,(R u60 Z2240 60),(R u57 Z3015 57)⟩,⟨Z800,Z1585,Z2488,Z3352⟩⟩,⟨⟨⟨Z287,Z3898,Z287,Z287⟩,Z976,Z1859,Z2683⟩,⟨⟨Z503,(R Z4004 u22 22),Z503,Z503⟩,(R Z1205 u22 22),Z2057,Z2875⟩,⟨⟨(R u7 Z707 7),Z4120,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1389,(R u37 Z2278 37),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u65 Z845 65),(R (R Z1627 u28 28) u160 160),Z2560,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3488,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z856 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R Z296 u69 69),Z3910,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z996 u28 28) u148 148),Z1868,(R Z2694 u124 124)⟩,⟨⟨(R Z519 u3 3),(R Z4010 u22 22),(R Z519 u3 3),(R Z519 u3 3)⟩,Z1213,(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z720 7),Z4125,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1421,(R Z2299 u173 173),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,Z895,(R u101 (R u65 Z1703 65) 101),(R Z2615 u179 179)⟩,⟨⟨Z334,Z3945,Z334,Z334⟩,Z1022,(R u101 Z1899 101),Z2754⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4033,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u57 (R u29 Z1242 29) 57),Z2170,(R u57 Z2924 57)⟩,⟨⟨Z761,Z4161,Z761,Z761⟩,(R (R u29 Z1470 29) u157 157),Z2401,Z3258⟩⟩,⟨⟨⟨Z155,Z3696,Z155,Z155⟩,Z915,(R u106 Z1756 106),Z2645⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1135 7),(R u101 Z1941 101),Z2798⟩,⟨⟨(R u29 Z605 29),Z4071,(R u29 Z605 29),(R u29 Z605 29)⟩,Z1305,Z2219,(R (R u121 Z2945 121) u122 122)⟩,⟨Z780,Z1560,(R (R Z2456 u64 64) u176 176),Z3317⟩⟩,⟨⟨⟨Z184,Z3817,Z184,Z184⟩,Z950,(R Z1839 u164 164),(R u60 Z2661 60)⟩,⟨⟨Z452,Z3988,Z452,Z452⟩,(R u71 Z1175 71),Z2029,Z2839⟩,⟨⟨Z668,Z4104,Z668,Z668⟩,(R (R Z1364 u28 28) u155 155),(R u106 Z2251 106),(R u121 Z3040 121)⟩,⟨Z806,Z1598,(R u57 Z2503 57),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,Z1642,Z2586⟩,⟨⟨(R u7 Z316 7),Z3920,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1002,(R u37 Z1876 37),(R u37 Z2703 37)⟩,⟨⟨Z529,(R Z4016 u22 22),Z529,Z529⟩,Z1220,(R u121 (R u106 Z2093 106) 121),Z2894⟩,⟨⟨(R Z728 u143 143),Z4141,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1426,(R Z2325 u110 110),Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,Z1725,(R Z2620 u179 179)⟩,⟨⟨(R u7 Z341 7),Z3950,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1056,(R u37 Z1906 37),Z2780⟩,⟨⟨Z577,Z4039,Z577,Z577⟩,(R u57 Z1250 57),Z2185,(R u57 Z2928 57)⟩,⟨Z768,(R u29 Z1501 29),Z2414,Z3262⟩⟩,⟨⟨⟨Z159,Z3743,Z159,Z159⟩,Z921,Z1773,(R u60 Z2649 60)⟩,⟨⟨(R u1 Z392 1),Z3972,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),Z2807⟩,⟨⟨Z626,Z4075,Z626,Z626⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2223,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z790,(R u29 Z1565 29),(R (R Z2461 u64 64) u176 176),Z3322⟩⟩,⟨⟨⟨Z189,Z3823,Z189,Z189⟩,Z961,(R Z1843 u164 164),Z2666⟩,⟨⟨(R Z465 u42 42),Z3993,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1189,Z2034,Z2855⟩,⟨⟨(R Z678 u142 142),Z4109,(R Z678 u142 142),(R Z678 u142 142)⟩,Z1373,Z2258,(R u57 Z3116 57)⟩,⟨(R u1 Z814 1),(R Z1603 u93 93),(R u121 Z2523 121),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,Z880,(R Z1653 u94 94),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z321 71),Z3930,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1011,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2716 37)⟩,⟨⟨Z540,Z4022,Z540,Z540⟩,Z1224,(R u121 Z2106 121),Z2908⟩,⟨⟨(R u71 Z740 71),Z4147,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1434,Z2382,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3651,(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,(R (R Z1737 u33 33) u42 42),Z2632⟩,⟨⟨(R Z360 u136 136),Z3955,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1121,(R u37 Z1910 37),(R u126 Z2788 126)⟩,⟨⟨Z591,Z4044,Z591,Z591⟩,(R u121 Z1265 121),(R Z2194 u171 171),(R u121 Z2937 121)⟩,⟨Z772,(R (R Z1526 u22 22) u62 62),Z2427,(R u126 Z3294 126)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3755,(R Z163 u3 3),(R Z163 u3 3)⟩,Z932,Z1799,Z2653⟩,⟨⟨(R u65 Z424 65),Z3976,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u101 (R u71 Z1999 71) 101),Z2815⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4084,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R (R Z1338 u74 74) u122 122),(R u60 Z2231 60),(R u57 Z3012 57)⟩,⟨Z796,Z1571,(R Z2484 u110 110),Z3327⟩⟩,⟨⟨⟨Z284,Z3866,Z284,Z284⟩,Z970,Z1852,Z2677⟩,⟨⟨Z497,(R Z3999 u22 22),Z497,Z497⟩,Z1201,Z2054,Z2862⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4117,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,Z1384,Z2267,(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u1 Z823 1),Z1609,Z2537,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3551,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z889 u22 22),Z1657,Z2604⟩,⟨⟨(R u71 Z330 71),Z3940,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1018,(R u101 Z1892 101),(R u101 Z2736 101)⟩,⟨⟨Z548,Z4027,Z548,Z548⟩,Z1228,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z748 71),Z4153,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1446 u124 124),Z2388,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z910,(R u106 Z1752 106),Z2641⟩,⟨⟨(R u71 Z365 71),(R Z3961 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1126 u94 94),(R u101 Z1934 101),(R u126 Z2794 126)⟩,⟨⟨(R Z596 u74 74),Z4066,(R Z596 u74 74),(R Z596 u74 74)⟩,(R u121 Z1277 121),Z2203,(R u121 Z2941 121)⟩,⟨Z776,(R u29 Z1556 29),Z2437,(R u126 Z3304 126)⟩⟩,⟨⟨⟨Z180,Z3810,Z180,Z180⟩,(R Z943 u3 3),Z1818,Z2657⟩,⟨⟨Z441,Z3982,Z441,Z441⟩,(R u71 Z1169 71),Z2023,Z2830⟩,⟨⟨Z653,Z4094,Z653,Z653⟩,Z1358,Z2241,(R u121 Z3036 121)⟩,⟨Z801,Z1586,(R u57 Z2490 57),Z3353⟩⟩,⟨⟨⟨Z289,Z3900,Z289,Z289⟩,Z982,Z1864,Z2685⟩,⟨⟨Z509,(R Z4005 u22 22),Z509,Z509⟩,(R Z1206 u22 22),Z2059,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z710 7),Z4121,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1390,(R u37 Z2281 37),(R u121 Z3142 121)⟩,⟨(R u65 Z847 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305203 ok2305203)
