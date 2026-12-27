import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2480239 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (lf 8338730055520019054755) (lf 1695949) (lf 62129454227529)) (node (node (lf 1216014783430770704) (lf 117657945423896) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 96768634421388) (lf 981902380672499858) (lf 140203773485231)) (node (node (lf 100615985488019) (lf 17047126142) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 6241755165) (lf 8523849851)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 12953575585) (lf 6913040483) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3277149) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 7315628109) (lf 132506789388457)) (node (node (lf 5436219409) (lf 117658213859356) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 119311441748167) (lf 132507192074417)) (node (node (lf 14563877015) (lf 13893107776) (lf 14563877015) (lf 14563877015)) (lf 4228358195) (lf 69825498701915) (lf 68727732019293)) (node (lf 53328528793629) (lf 6778560517) (lf 59930162520101) (lf 3244303))) (node (node (node (lf 1368199) (lf 3342703) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 1958095) (lf 15772442795)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 123709622395033) (lf 1007715)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 8389140541) (lf 140202833862815) (lf 572024230805094462)) (node (lf 87046201075363972919820304) (lf 7896134315035445444742) (lf 61029808365607) (lf 3211553))) (node (node (node (lf 6198790635083801870468) (lf 15033491552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1400875) (lf 123709085556881) (lf 69826572574823)) (node (node (lf 86321931657363) (lf 15436447846) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 14698569883) (lf 1728691)) (node (node (lf 121506840682645) (lf 15302516836) (lf 121506840682645) (lf 121506840682645)) (lf 140200686117039) (lf 123710025212065) (lf 141304359002353)) (node (lf 8265006124671490523280) (lf 128107668906183) (lf 9076870068535266394278) (lf 3326251)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (lf 1315073083908046852) (lf 1794255) (lf 57731139051561)) (node (node (lf 1302663) (lf 131951596797976) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 6241689621) (lf 9372022478413690945710)) (node (node (lf 7895918115861830975622) (lf 1491023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405017) (lf 123709890977949) (lf 8523833451)) (node (node (lf 10805829783) (lf 126459138850916) (lf 10805829783) (lf 10805829783)) (lf 17248559265) (lf 6913024035) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (lf 8412526040113757855906) (lf 14832738501) (lf 1080992019110232232)) (node (node (lf 14026940553) (lf 131951865233436) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 122609976631447) (lf 141303419314353)) (node (node (lf 14563877001) (lf 126456722931776) (lf 14563877001) (lf 14563877001)) (lf 4094058539) (lf 69825498701855) (lf 68727664902204)) (node (lf 18143888220177) (lf 125907571875973) (lf 486445941139456036) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 10201653272) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 53331750395921) (lf 68726792478821)) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (lf 132504104607919) (lf 123159866572952) (lf 811059)) (node (node (lf 51129505521685) (lf 117661166649416) (lf 51129505521685) (lf 51129505521685)) (lf 1564735) (lf 8265145767599913156766) (lf 141304358985967)) (node (lf 123705863954585) (lf 40136939708425) (lf 4058752127208773959718) (lf 3195173))) (node (node (node (lf 95118293082253) (lf 16912539772) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664867) (lf 132505178546321) (lf 69826438324271)) (node (node (lf 99516339658901) (lf 1491124) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 6510321755) (lf 974951)) (node (node (lf 990879889489084564) (lf 16107823216) (lf 990879889489084564) (lf 990879889489084564)) (lf 864796144030826654) (lf 141302345474265) (lf 141304358904001)) (node (lf 3422855203) (lf 128107668906181) (lf 9076870067985174806694) (lf 3326257)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (lf 125905692565667) (lf 1925339) (lf 7047028777)) (node (node (lf 927837191354318982) (lf 11544002588) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 50583038361620) (lf 62129856913457)) (node (node (lf 13745439023113) (lf 15302312036) (lf 13745439023113) (lf 13745439023113)) (lf 12953493673) (lf 139103322218653) (lf 1007707)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (lf 1728707) (lf 15772459235) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (lf 56627600613411) (lf 1695823) (lf 7315742819)) (node (node (lf 7674638256168252833928) (lf 12080971816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 8191327264458147414166) (lf 1085498367650955440)) (node (node (lf 6107144219) (lf 13423370312) (lf 6107144219) (lf 6107144219)) (lf 8254906411) (lf 105784551419033653416149022) (lf 140754468946140)) (node (lf 53328528777233) (lf 1026930679425286276) (lf 127558718603460) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 1474695) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372964) (lf 62128917192721) (lf 68726792429645)) (node (node (lf 1220629) (lf 12886310976) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 4501428942933745877018) (lf 2023651)) (node (node (lf 3394471143134332141588) (lf 131954818023496) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 69823350956079) (lf 53332690051105) (lf 140204578693311)) (node (lf 123705863938201) (lf 468414498119122952) (lf 128108608643239) (lf 3211559))) (node (node (node (lf 112711552966797) (lf 11543969816) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292621) (lf 8855446076609906966672) (lf 110621361574202983892762670)) (node (node (lf 1237015) (lf 1474639) (lf 1237015) (lf 1237015)) (lf 819754100241744018) (lf 6241869853) (lf 7986798679)) (node (node (lf 1302559) (lf 17047347326) (lf 1302559) (lf 1302559)) (lf 35738356260897) (lf 141302345375905) (lf 141304224555201)) (node (lf 6644129827) (lf 8560226109437932765320) (lf 57731273498697) (lf 3309887)))) (node (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (lf 125905692598437) (lf 6241787981) (lf 132506789404873)) (node (node (lf 3288473609) (lf 13087506460) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 531476438915366982) (lf 508967238281003056)) (node (node (lf 13745371906056) (lf 17047142526) (lf 13745371906056) (lf 13745371906056)) (lf 105565331554472) (lf 1135030266232520860) (lf 17114816747)) (node (node (lf 8191210140627843104918) (lf 139654083887216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 6778593349) (lf 15772442787) (lf 3227913))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 909391) (lf 7181459499)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 62125695639569) (lf 9076798001593970114710) (lf 1007735)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 549473243426537498) (lf 140202833862875) (lf 17181941980)) (node (lf 53330676293657) (lf 1468220762757857351) (lf 125909249589412) (lf 3195163))) (node (node (node (lf 110511187370117) (lf 13422878792) (lf 110511187370117) (lf 110511187370117)) (lf 15637749927) (lf 123709085556937) (lf 1957999)) (node (node (lf 1946361877) (lf 1695916) (lf 1946361877) (lf 1946361877)) (lf 132503030800529) (lf 14832853147) (lf 2056403)) (node (node (lf 86322065875085) (lf 14362992726) (lf 86322065875085) (lf 86322065875085)) (lf 11732696719620923834398) (lf 53332622934048) (lf 9445881521099733975230)) (node (lf 123705863905425) (lf 128106595147973) (lf 131407143526567) (lf 3162411))) (node (node (node (lf 647185) (lf 13087473688) (lf 647185) (lf 647185)) (lf 96768634470564) (lf 679955) (lf 132507192058031)) (node (node (lf 1252017190694215698) (lf 15302295652) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 99517749035156) (lf 68725987057741) (lf 16577781975)) (node (node (lf 6375612447) (lf 131955757547606) (lf 6375612447) (lf 6375612447)) (lf 35738289143840) (lf 9445746397716005126304) (lf 1157564759124213952)) (node (lf 15235063971) (lf 876621) (lf 62129454243881) (lf 3227973))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (lf 1351717) (lf 1679555) (lf 62129454227497)) (node (node (lf 1302673) (lf 123155503644696) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 6241804357) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 12886392896) (lf 118209782145171) (lf 118209782145171)) (lf 9076653868811560468630) (lf 8389369885) (lf 8389615723)) (node (node (lf 6375858207) (lf 131956428636256) (lf 6375858207) (lf 6375858207)) (lf 17248559295) (lf 7181475939) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 14027432133) (lf 132506789159081)) (node (node (lf 2951695242168969035784) (lf 123155772080156) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452267) (lf 119311441748119) (lf 141303419363537)) (node (node (lf 10805780629) (lf 117660629778496) (lf 10805780629) (lf 10805780629)) (lf 4228358187) (lf 53332690034719) (lf 68727732019261)) (node (lf 35736342749209) (lf 11953940561512800755716) (lf 55531981545509) (lf 3260687))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 1712209) (lf 1126030764498763946)) (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 123159866687688) (lf 1007699)) (node (node (lf 18143888236565) (lf 17047249022) (lf 18143888236565) (lf 18143888236565)) (lf 8389107741) (lf 140202699612375) (lf 572024230804963390)) (node (lf 88521357631641) (lf 8486430125394151096454) (lf 61029808136231) (lf 3277089))) (node (node (node (lf 7379454313395251101828) (lf 15301927012) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154468899) (lf 132505178579089) (lf 62129856897071)) (node (node (lf 99516071190675) (lf 16107536496) (lf 99516071190675) (lf 99516071190675)) (lf 417827) (lf 16846119067) (lf 1126035161941164210)) (node (node (lf 121506840682637) (lf 15435874383) (lf 121506840682637) (lf 121506840682637)) (lf 140200686117023) (lf 141302345490641) (lf 141304359002337)) (node (lf 1335331) (lf 128106595147913) (lf 8781695141208057757862) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (lf 1315106069256880132) (lf 1925327) (lf 7584161865)) (node (node (lf 1433759) (lf 138548666662936) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 6174687300) (lf 1974385)) (node (node (lf 7896026202252887867526) (lf 1695926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953510057) (lf 139103053766813) (lf 8523833435)) (node (node (lf 12819112095) (lf 131956697071716) (lf 12819112095) (lf 12819112095)) (lf 1153027620231053472) (lf 7181459491) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (lf 8412526040113757855876) (lf 13758931085) (lf 1080992018976014504)) (node (node (lf 11879587985) (lf 138548935098396) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 118211661586583) (lf 141303419117745)) (node (node (lf 7969714099905612644488) (lf 131954281152576) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8254890027) (lf 69825364451415) (lf 68727664771132)) (node (lf 35736342732825) (lf 125907840311429) (lf 468429893160960036) (lf 3195157))) (node (node (node (lf 40134925950981) (lf 10470088732) (lf 40134925950981) (lf 40134925950981)) (lf 26940786663433) (lf 62128917192777) (lf 68727060930661)) (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (lf 106114751766697) (lf 1794139) (lf 679987)) (node (node (lf 51131384602653) (lf 123158724870216) (lf 51131384602653) (lf 51131384602653)) (lf 4362592303) (lf 9371954918371161129118) (lf 141304358887647)) (node (lf 123708011454623) (lf 44535120437257) (lf 4353900032388126785574) (lf 3309861))) (node (node (node (lf 112710479126669) (lf 17046757502) (lf 112710479126669) (lf 112710479126669)) (lf 129204361732267) (lf 132506252353681) (lf 69826438291503)) (node (node (lf 99516339626117) (lf 12886376512) (lf 99516339626117) (lf 99516339626117)) (lf 12148170899) (lf 68725987057755) (lf 974935)) (node (node (lf 990879889489084556) (lf 16912449615) (lf 990879889489084556) (lf 990879889489084556)) (lf 1144019871287591070) (lf 141302345474257) (lf 141304358772929)) (node (lf 6644080675) (lf 128107668971721) (lf 1908841) (lf 3178813)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (lf 125906229436579) (lf 1053962173398220994) (lf 132506789404901)) (node (node (lf 1187857) (lf 12080873500) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 6174572564) (lf 62129856716849)) (node (node (lf 18143619768329) (lf 15436529766) (lf 18143619768329) (lf 18143619768329)) (lf 12953493657) (lf 139103053652125) (lf 17114833147)) (node (node (lf 14966579355) (lf 138553901154406) (lf 14966579355) (lf 14966579355)) (lf 1859779) (lf 15369789603) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 663631) (lf 7315742763)) (node (node (lf 1204243) (lf 12215189544) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 9076798002144061571222) (lf 1153054011731607728)) (node (node (lf 6107127827) (lf 1597519) (lf 6107127827) (lf 6107127827)) (lf 279256165601591322) (lf 105785658228184424664121374) (lf 17181942010)) (node (lf 53330676293661) (lf 1026932878448541828) (lf 127558718603428) (lf 3277079))) (node (node (node (lf 9740205143287027277828) (lf 1491079) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 468396903785332744) (lf 101553310987325458780586000) (lf 13429734148749317144652)) (node (node (lf 1677893651) (lf 1597612) (lf 1677893651) (lf 1677893651)) (lf 132504104607917) (lf 14967087323) (lf 2023635)) (node (node (lf 3394471143134332092428) (lf 138551887888456) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 69823350956063) (lf 53332689952801) (lf 140203773386943)) (node (lf 106113677893777) (lf 468418346611163144) (lf 131407277777063) (lf 3227943))) (node (node (node (lf 918820095555379332) (lf 12080840728) (lf 918820095555379332) (lf 918820095555379332)) (lf 95119232770189) (lf 1728595) (lf 132507192090855)) (node (node (lf 17044108140563) (lf 1695924) (lf 17044108140563) (lf 17044108140563)) (lf 12148170917) (lf 6510321741) (lf 17114783975)) (node (node (lf 2214846491) (lf 123159664394326) (lf 2214846491) (lf 2214846491)) (lf 35738356162593) (lf 9445746397716005191888) (lf 141303419248833)) (node (lf 3615787041520735256611) (lf 8560262138234951729288) (lf 57731273498665) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3293521) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063557) (lf 7315529805) (lf 132506789404841)) (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 531476438915366934) (lf 508967238012370992)) (node (node (lf 17593863946248) (lf 13087801408) (lf 17593863946248) (lf 17593863946248)) (lf 100067639099544) (lf 1135030266232406172) (lf 17114816731)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 4899512325) (lf 8634112179769926238370) (lf 3326217))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 1712335) (lf 4501501009324950700074)) (node (node (lf 1812127763) (lf 11274936360) (lf 1812127763) (lf 1812127763)) (lf 62126769446929) (lf 123709622509769) (lf 974947)) (node (node (lf 120407060603027) (lf 15302418532) (lf 120407060603027) (lf 120407060603027)) (lf 549472143243821082) (lf 123710025195679) (lf 2089087)) (node (lf 53330676293649) (lf 1468229558850879559) (lf 127558718357668) (lf 3277083))) (node (node (node (lf 110511187435657) (lf 1105999) (lf 110511187435657) (lf 110511187435657)) (lf 15637749925) (lf 132505178579145) (lf 62129856929895)) (node (node (lf 1677893637) (lf 14362706006) (lf 1677893637) (lf 1677893637)) (lf 132504104607889) (lf 14967070931) (lf 2056371)) (node (node (lf 121506572230805) (lf 15033172047) (lf 121506572230805) (lf 121506572230805)) (lf 106115691372719) (lf 53332622835744) (lf 9445881521099197104318)) (node (lf 123708011454609) (lf 119311039013063) (lf 127008828350631) (lf 3195179))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 792728653582860428) (lf 6107619411) (lf 140203907735727)) (node (node (lf 1252047977422446610) (lf 15436513382) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12819292327) (lf 53332555702301) (lf 16577781943)) (node (node (lf 2080595991) (lf 138552827412566) (lf 2080595991) (lf 2080595991)) (lf 35738289045536) (lf 9445746397715736690848) (lf 1157564758318907584)) (node (lf 11476983971) (lf 876623) (lf 7047274569) (lf 3293509))))) (node (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (lf 55528088969251) (lf 1794253) (lf 7047258185)) (node (node (lf 1433745) (lf 125354526933016) (lf 1433745) (lf 1433745)) (lf 3288719403) (lf 6241804309) (lf 8855513644349823500462)) (node (node (lf 118209782210711) (lf 1597622) (lf 118209782210711) (lf 118209782210711)) (lf 12953510069) (lf 105181121531399715726917660) (lf 8389615707)) (node (node (lf 3468267126628559306774) (lf 138553498501216) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 12953460897) (lf 6778806307) (lf 3219847))) (node (node (node (lf 2483200005) (lf 3244383) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 14832771277) (lf 1080992019110461608)) (node (node (lf 10805715085) (lf 125354795368476) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 119311441649815) (lf 141303419363505)) (node (node (lf 14563877013) (lf 123158187999296) (lf 14563877013) (lf 14563877013)) (lf 4228358171) (lf 69825498701911) (lf 68726792364093)) (node (lf 53328528793625) (lf 125907840344261) (lf 59930162274341) (lf 3293455))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 53331750395977) (lf 62129722712165)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 132503030849709) (lf 123159866687640) (lf 1007667)) (node (node (lf 51129505521691) (lf 13422420040) (lf 51129505521691) (lf 51129505521691)) (lf 68723839311901) (lf 122610245099679) (lf 572024230268092478)) (node (lf 106113677910173) (lf 8486466157489704943750) (lf 4353927054535982596166) (lf 3326241))) (node (node (node (lf 1155085) (lf 15436144742) (lf 1155085) (lf 1155085)) (lf 7181000739) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 99516339626131) (lf 16912842876) (lf 99516339626131) (lf 99516339626131)) (lf 417811) (lf 9224371956933029675162) (lf 2023543)) (node (node (lf 121506572181645) (lf 15436734566) (lf 121506572181645) (lf 121506572181645)) (lf 140200551833775) (lf 123710025113761) (lf 141304359002305)) (node (lf 2617548835) (lf 119311039013061) (lf 9076843046387410583718) (lf 3260721)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (lf 99517145063587) (lf 1794243) (lf 7584161833)) (node (node (lf 1695903) (lf 139648178307096) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 6174687252) (lf 62129856946257)) (node (node (lf 1253401) (lf 14362787926) (lf 1253401) (lf 1253401)) (lf 12953510041) (lf 139103322218701) (lf 1040507)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 1614019) (lf 13060772241828668530722) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 14832738445) (lf 1925227)) (node (node (lf 14027071633) (lf 139648446742556) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 122609976533143) (lf 1153054011731804368)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 4228276267) (lf 69825364451359) (lf 68726725247036)) (node (lf 53328528777241) (lf 1026932878649893058) (lf 486444291670442020) (lf 3277077))) (node (node (node (lf 22541666230281) (lf 11275395112) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 53331750363153) (lf 62129722662989)) (node (node (lf 14161240211) (lf 1474732) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 6376104027) (lf 549504032302579762)) (node (node (lf 51131384569877) (lf 125357748158536) (lf 51131384569877) (lf 51131384569877)) (lf 4362592287) (lf 1843297) (lf 140204578824415)) (node (lf 88521223381137) (lf 468418346611163204) (lf 4353927054535982366758) (lf 3326245))) (node (node (node (lf 95118293049477) (lf 85772107743256) (lf 95118293049477) (lf 95118293049477)) (lf 129204227498147) (lf 8265082710607389065360) (lf 110620845065368920025317422)) (node (node (lf 702645114753925252) (lf 1597620) (lf 702645114753925252) (lf 702645114753925252)) (lf 12282388643) (lf 53332555816989) (lf 8523800679)) (node (node (lf 990878240020267148) (lf 16913129596) (lf 990878240020267148) (lf 990878240020267148)) (lf 1581121) (lf 141302345474209) (lf 141304224686305)) (node (lf 2886000675) (lf 8560262142083443769540) (lf 62129454243941) (lf 3195197)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 1679437) (lf 128108608659657)) (node (node (lf 1140957193) (lf 12215091228) (lf 1140957193) (lf 1140957193)) (lf 4058562945784431853606) (lf 1761367) (lf 62129722499121)) (node (node (lf 18143619751945) (lf 16107618416) (lf 18143619751945) (lf 18143619751945)) (lf 12148088985) (lf 1135030266232520908) (lf 16980599019)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 15772475619) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3260781) (lf 11074183301) (lf 11074183301)) (lf 56628003266595) (lf 647239) (lf 7449960547)) (node (node (lf 1543675923) (lf 105564391079976) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 9076770979996205891734) (lf 9445818464106941382832)) (node (node (lf 10404368998033204142098) (lf 1695939) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 549473243426603050) (lf 105785658223678075989245982) (lf 140754468946140)) (node (lf 35736342700049) (lf 1630279) (lf 1044961022799544484) (lf 3326231))) (node (node (node (lf 9740205152083120300036) (lf 12886007872) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 468400752277372936) (lf 101553901283135817486237712) (lf 13429788193594314408012)) (node (node (lf 1946329107) (lf 13423181896) (lf 1946329107) (lf 1946329107)) (lf 132503030833297) (lf 14832853203) (lf 2023603)) (node (node (lf 88521223397525) (lf 139651399532616) (lf 88521223397525) (lf 88521223397525)) (lf 8523341871) (lf 53332555735073) (lf 9445881521099734106334)) (node (lf 123705863938193) (lf 468418346611146760) (lf 128108608413863) (lf 3260711))) (node (node (node (lf 253969) (lf 12215058456) (lf 253969) (lf 253969)) (lf 97318390243469) (lf 712787) (lf 140203907735787)) (node (node (lf 47830433718291) (lf 14362771542) (lf 47830433718291) (lf 47830433718291)) (lf 12148170901) (lf 8389402717) (lf 17114783959)) (node (node (lf 2214846487) (lf 125358687682646) (lf 2214846487) (lf 2214846487)) (lf 35738221944865) (lf 8302034753247350751392) (lf 1157564759124345056)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 7584161895) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 6241755205) (lf 128108608430249)) (node (node (lf 3288604689) (lf 10469629980) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 531472590289027094) (lf 508966138500743216)) (node (node (lf 17593863929864) (lf 109964048269376) (lf 17593863929864) (lf 17593863929864)) (lf 105565331456152) (lf 1826911) (lf 1144052860663447770)) (node (lf 18144022470681) (lf 6778626117) (lf 1876069) (lf 3162383))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (lf 100617059360931) (lf 1695943) (lf 16040943843)) (node (node (lf 3422740499) (lf 13892911144) (lf 3422740499) (lf 3422740499)) (lf 11216124826914795094032) (lf 123709622509721) (lf 974931)) (node (node (lf 119857371906203) (lf 15436636262) (lf 119857371906203) (lf 119857371906203)) (lf 549473242755448858) (lf 140202833862871) (lf 69827243663455)) (node (lf 87045020344130017658339344) (lf 1468229559387799623) (lf 1892455) (lf 3326235))) (node (node (node (lf 110512261177481) (lf 1695879) (lf 110512261177481) (lf 110512261177481)) (lf 15637815465) (lf 114912724066449) (lf 69826572574827)) (node (node (lf 1946329093) (lf 15033794656) (lf 1946329093) (lf 1946329093)) (lf 7084346957107568115856) (lf 16846151899) (lf 1859795)) (node (node (lf 121506572230797) (lf 15034081376) (lf 121506572230797) (lf 121506572230797)) (lf 106115691372703) (lf 53332488618016) (lf 9445881518900173848766)) (node (lf 8265006124671624773784) (lf 128107132035271) (lf 131407143297191) (lf 3244331))) (node (node (node (lf 647199) (lf 10201194520) (lf 647199) (lf 647199)) (lf 96768634470540) (lf 14698602707) (lf 140203773485287)) (node (node (lf 118207768879251) (lf 16107602032) (lf 118207768879251) (lf 118207768879251)) (lf 12819292311) (lf 68725987057693) (lf 16577650871)) (node (node (lf 4228112411) (lf 139652339056726) (lf 4228112411) (lf 4228112411)) (lf 35738154827808) (lf 9445746396616225063072) (lf 1157563658807279808)) (node (lf 15235080355) (lf 876635) (lf 7047274537) (lf 3342661))))) (node (node (node (node (node (lf 141839281831940) (lf 3342663) (lf 141839281831940) (lf 141839281831940)) (lf 55528088969221) (lf 1925325) (lf 7047258153)) (node (node (lf 1695889) (lf 126454038577176) (lf 1695889) (lf 1695889)) (lf 3288719399) (lf 5570600981) (lf 9372026984762097385646)) (node (node (lf 6715326495144419672198) (lf 13423263816) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405033) (lf 139103322218715) (lf 1024123)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 17248559281) (lf 7181492323) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (lf 6641602578041397330052) (lf 14027432077) (lf 1049465172316979368)) (node (node (lf 14026940557) (lf 126454307012636) (lf 14026940557) (lf 14026940557)) (lf 16040452263) (lf 122609976631495) (lf 132507191877809)) (node (node (lf 14563942553) (lf 125357211287616) (lf 14563942553) (lf 14563942553)) (lf 8254906429) (lf 53332690001951) (lf 68727664902236)) (node (lf 53330676293663) (lf 112713432342661) (lf 486445941139456068) (lf 3326223))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 10403111059) (lf 131952670539816) (lf 10403111059) (lf 10403111059)) (lf 132503030849705) (lf 119311374549144) (lf 811091)) (node (node (lf 33537319477269) (lf 13893173320) (lf 33537319477269) (lf 33537319477269)) (lf 1423205656265465884) (lf 140202699579551) (lf 572022031244836926)) (node (lf 123705863954589) (lf 1646665) (lf 4353927054535982596134) (lf 3178789))) (node (node (node (lf 112709673787525) (lf 16107233392) (lf 112709673787525) (lf 112709673787525)) (lf 1342130966160039970) (lf 123709085524113) (lf 69826438324327)) (node (node (lf 86321931657349) (lf 17047060606) (lf 86321931657349) (lf 86321931657349)) (lf 12282405043) (lf 1810525) (lf 1040503)) (node (node (lf 720662262378037388) (lf 16107044943) (lf 720662262378037388) (lf 720662262378037388)) (lf 140200551833759) (lf 141302345490593) (lf 141304358904033)) (node (lf 2885984291) (lf 114912455598217) (lf 9076870068535266164902) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (lf 99517413499043) (lf 1925315) (lf 62129453998121)) (node (node (lf 1695919) (lf 92369446043676) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 5503483924) (lf 62129856946225)) (node (node (lf 18143619768341) (lf 15033876576) (lf 18143619768341) (lf 18143619768341)) (lf 12282306713) (lf 123709890863261) (lf 1007723)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 1630403) (lf 15504023779) (lf 3293443))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (lf 25841275035683) (lf 990906280989720716) (lf 7449976939)) (node (node (lf 14027202705) (lf 11544100904) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 9076798002144061571270) (lf 1153054011731804336)) (node (node (lf 1946378259) (lf 139650862661696) (lf 1946378259) (lf 1946378259)) (lf 4228276251) (lf 69825364418591) (lf 141304224768221)) (node (lf 35736342732817) (lf 918844288368394372) (lf 486445941139210276) (lf 3211543))) (node (node (node (lf 40134926016521) (lf 1409159) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128457) (lf 62127843385361) (lf 68727060930637)) (node (node (lf 7748434236364146507923) (lf 1491116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833321) (lf 6376087579) (lf 2056439)) (node (node (lf 2213753419977885646860) (lf 126457259802696) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 8523358271) (lf 53332690051153) (lf 140204578824383)) (node (lf 106113677893785) (lf 360328107062231048) (lf 131407277777123) (lf 3162407))) (node (node (node (lf 112710479093893) (lf 92369177608216) (lf 112710479093893) (lf 112710479093893)) (lf 128654538793122) (lf 8855378520966094717072) (lf 110621361578709332567638062)) (node (node (lf 810731505810817156) (lf 13423247432) (lf 810731505810817156) (lf 810731505810817156)) (lf 12282388627) (lf 8389369947) (lf 8523800663)) (node (node (lf 990879889489035404) (lf 17046683727) (lf 990879889489035404) (lf 990879889489035404)) (lf 35738356260913) (lf 141302345441441) (lf 141304224686273)) (node (lf 6644097059) (lf 7969930299079227113608) (lf 7047274597) (lf 3162431)))) (node (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 5436448837) (lf 128108608659625)) (node (node (lf 2214731785) (lf 105563585773596) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 52232641372183) (lf 508967238281003088)) (node (node (lf 17593863946260) (lf 16912924796) (lf 17593863946260) (lf 17593863946260)) (lf 12953395353) (lf 1008927827197264028) (lf 16980599003)) (node (node (lf 14966841503) (lf 138554572243056) (lf 14966841503) (lf 14966841503)) (lf 5167980613) (lf 15504007331) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 1324114368627269666) (lf 778319) (lf 7449960491)) (node (node (lf 1812111379) (lf 13087604776) (lf 1812111379) (lf 1812111379)) (lf 62126769446953) (lf 9076798002144061472918) (lf 1153054011328954544)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 549473243426603034) (lf 123710025195735) (lf 16980590812)) (node (lf 53328528744465) (lf 56630687899719) (lf 1044961022799544484) (lf 3162395))) (node (node (node (lf 110510650499205) (lf 1597575) (lf 110510650499205) (lf 110510650499205)) (lf 468400752277356552) (lf 101553901350691461298487312) (lf 13429788191944845590604)) (node (node (lf 15944596496389) (lf 1409103) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607913) (lf 16846135515) (lf 2056419)) (node (node (lf 88521223397517) (lf 14362001487) (lf 88521223397517) (lf 88521223397517)) (lf 8523341855) (lf 53332622934096) (lf 9445881521099734106302)) (node (lf 123708011454621) (lf 114912455614661) (lf 131407143526599) (lf 3309863))) (node (node (node (lf 385041) (lf 105563317338136) (lf 385041) (lf 385041)) (lf 792728653582860428) (lf 745555) (lf 140203907735783)) (node (node (lf 47830836387863) (lf 15033860192) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 6510321693) (lf 17114783927)) (node (node (lf 4228128799) (lf 126458199326806) (lf 4228128799) (lf 4228128799)) (lf 35738289143856) (lf 9445746397716005191840) (lf 1157564759124345024)) (node (lf 11476967587) (lf 745549) (lf 62129454243913) (lf 3195205)))) (node (node (node (node (lf 1409359877) (lf 3178845) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 7315497029) (lf 132506789388489)) (node (node (lf 5436088337) (lf 13892812828) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 122610110882003) (lf 141303419363561)) (node (node (lf 10268893333) (lf 12885549120) (lf 10268893333) (lf 10268893333)) (lf 105565197238424) (lf 53332690034775) (lf 2072701)) (node (lf 35736342749213) (lf 5167947781) (lf 59930162520133) (lf 3211535))) (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 1827023) (lf 16040943787)) (node (node (lf 3025491222364862709779) (lf 117659019165736) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11216124835161333678096) (lf 119311441666201) (lf 974899)) (node (node (lf 119857371898002) (lf 16107724912) (lf 119857371898002) (lf 119857371898002)) (lf 4362575901) (lf 123710025162911) (lf 572024230805094494)) (node (lf 87046200935750735069642768) (lf 127008023060679) (lf 61029808365639) (lf 3178785))) (node (node (node (lf 110512261243017) (lf 14362402902) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 132506252353741) (lf 62129856929839)) (node (node (lf 10182728842672787832836) (lf 15302230116) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8855301943827497287824) (lf 14967070875) (lf 1859763)) (node (node (lf 88521223348365) (lf 15301640271) (lf 88521223348365) (lf 88521223348365)) (lf 140200686117047) (lf 141302345490653) (lf 9408965512754617893054)) (node (lf 8265006124671624741008) (lf 114912455614601) (lf 9076870068535266394310) (lf 3309867))) (node (node (node (lf 647215) (lf 13892780056) (lf 647215) (lf 647215)) (lf 95119165653132) (lf 14430134419) (lf 131407411994799)) (node (node (lf 118209782161559) (lf 16912908412) (lf 118209782161559) (lf 118209782161559)) (lf 12282290327) (lf 8389369933) (lf 2056315)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 12953575601) (lf 1859683) (lf 3162371)) (node (lf 15235113123) (lf 1486246157188972620) (lf 7584161893) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p2480239 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24bc19f8785153a250c4b88a27082a25bc53e899914e2261c27b81b315860ad415783790aba0d34565c4551593020440a88450f3929f619f82b714f92b1e19f89da958706cc1be4a718eda29c255fc01504dd2af627b848c951b2a743898a8294f311d42464785957e1c4c3c2898f153a29e4497876f0ee226644c3860b08962af418888cb0dae16e41ca831307aa01444464a798e26250c4b88a270f0a263c54e86d714f2232c10e85b30b7210ac12e828111cd29e6389894312e2289c3c2898f153a2b0c53c8a8c958b088417c4ac38dae0ab4473822105022ae621585b8951b1c4c446805106da091c54e8785131e2afc308831d0e5e250c4b88a270dfe1b6c36b86cf04ae0954101822d0b720be455c8a85023a0c0c0cd81ab06922a344564ac18c2616ca55fc713128625c45138785131e2a7436b8739085216e455ec22111cd2a8e06c8aa28f0b18143c24abb80a2095a4e0c44b0ab91e163898ab711960e6454e891913822aa42478a05040a081c23c8007060a0c243c1892f111a1e140288a7f0f5e04740d180fa93831c4c48c8ab7119627041cc8a9d0dae1b3c55c82030612282c446899500a2094c1e8822d076a179255cca9d0db626da55bca9d0e262ada55ac33f156927061cc83c71381203640683fe956b06ac1bc49c1956a1c4c2f5859d153a250c4b88a27082a25bc38f86db05f2080c12d862b0d1616ac2d786c70b06122c27387390eda261c274880987fe27044044ab58e262ad454e8ab7860e246255ac0d10e2617ac2ce894312e2289c3158ab50926139c47387390d521db4140898700e227ec4564ab581a2080c5544ab388ea122a558c5810b4d2abe07f84b48c030e6430085ae955b06e408b418f818e063a555c4f715492aa62d586c7091d2a9e1cc8a04954b0e642494aa3835a2a7a550c39509252a7e028811c953b1c4c4804a9b8dd2265254cc6170b652a5e1d285b0952b09fc096826106752a4e45689a30e712a461818918901f250c068886b05ee03ac07480e5111a006c0f1880f151f24bc541c30512312a063f58346901f250c38a897113461ce4513871f0dfe1b5c0cd81b9034606d44c3876d13322a0454685b9131e203c247839912aa1164541842e901f261c0a0841512e221ac4b7847508f225f4407839907422554003845909761e0c21785750f0a01ac29f879f01220a0c040480f88ee1b1c24985a70a0a1914410878d87fe1e344074a8d872a10ac247816b0d9604b419e826104fe239a540c6d70bd617fc5404a8b86f60ab44738a8980e20a02543c29f03f609ba542c0c10e2e063c397894312e2289c08f888d01e203444358305125e2a1400d80eb115a06ac08b4a85911a003407680d1022e066c0b58a8380e2239a540c5b3131d063e0c7813e94ff014408c49b98dae16444dc873094fb0df40d58a7b911a29e6184891894ef0ea42db4a7581e2045a539c60f08960f4a538c7390e661c544dc4a6f8b1e1be41df86150bc908ae39c87330852289a114c229001a08aa536c64b0e5126ae33b86f31356177c3aa853d078129ae33b86f30d6a0b241b185410eb929a633985950bbd299e29b847d095d29960cd8378858f0b1c0484a178e26285a164c2db05920242531c0ab053a02423c0c78110120ffa530c0ff077e12d252fc6610a4a1d1252ec5810b51296e423878294b30f1430e83c083c31c0439441dd83ba020c0f04a578132025c1bd4a558c5e18d42d34a538326137c2a54a5188ea126a3a3c3d101360f323a2c7470d721d12527c70d0669293635f86c50e85292e50e886e94931db43994a4788ee13bc2484a458cc21a5a521c3bf097129061a0888a947f21cc51ec30710e928ee2c985b29473202c1ff4a378c720cf251ac267067528ce3b18a318a7a1bd43ac4a2f8db212ca516c4f5092528ae2928742945311642be4a278e2a1c5c2094a2586c20d8c0484a2389ea1572510c58f0b61287e10782f8943b0c244594a1b8cf6024250cc7130e61285e33b8756900b20f44024a15861e23a2509c3bf0df212d2508c7070e55283e5058926941b0d7c37b8756941716042f785aa9413006c1c6838f07e5281e14d818b0121281623a848e94070b4c23287730d6d28063d787b9908e1ee24ffc9ff05960b3c49549ff91a20b5c47149fd88e6123a4fdc4f709251f6e42387da93f30e942dc49f78db61cda4fac315062e23aa4f9c763124927c647c861f11f927be1898315116927b6445876311051f5641e87d493d7198c32d89e981020ffc4f3c79f108e202a4f2c7130e65278e27b81b30ab127862c786170bc1277e330869893bb14942ac49db83560df24ecc51d0e7d275e281872a929f17f44a749d58a0612324e9c08100aa1e74422879493a3139c39347a7900e1e4e04087930f4d273e169838a939b0e5424749cb844216ca4e4c28104fa07dc13749c783720de24e2c46b0af1270e034828093831e044dfc82f0ca926f60d983788f13001c0408783108e1e7a3c3c0070f121e1a4ddc47d097126e6283850d082526de06882f8936b001c1ff8787108620324d9c7070e5126c638383410e5126be04082bd0f3a21143f149ad85020854110862693571c6438d8412935307540e38090934f075c1c549a58732122a207c40f0035268e28585130825268622384fb0ab9267e48985f51229267648885ff1229) (ReplayFast.packedGroup 6 0x2194423484590962112421c863108520f6435883c906b213441a4831909e20c2416c8591059217601b83ae90af10f452c441390ba104a3f9c85b0fe50e3e021838e878b10f41e243c1887a0f021e1c43d078520a642e8828877b10d41de43bb886a0eea1dcc4350771104e42b841280330064209400f801e104a00bc0170825006e49f801a923724e400d49059282006a43cc879003523b6482801a91a7246c00d48b791da006a44cc9370035211e49e801a908b226400d48439276006a41ec943003520d645b801a9063234c00d482d9262006a414c93500351fce499801a881b103400d438f871e006a1c8c3910035100e201801a871b0e3400d43938726006a3c8c7f30f211fa63f987e88fc31fcc3f047cd8fe61f323e2c7f30f891ef63f987bc8f6b1fcc3da479b8fe61e6a1ffc82907fd02064148080800f20a400347fb90521fea40dc82910351e2e41e878a902320f441a47d390861f4a3d8c8430f61200e42188028b1b211c2c647ff908e28e23c1c8470f051fde42388308fdf211c3fb47ed908e1fb23d5c8470f551e76422879c8fb321143f747cf908a1f623dbc8450f9d1e9642287b68f4321143ff458d905a16321ffc81107fd02063d280808f3b1e74040478f8f420202003c78f000d1e2e3c580068f231e4400347e588721f92115c38d045526e61c989b88b6b185c2da4a5d8bde297252cc38f14b1287e1748a1e9407187c501466f887219ba22ac43308a919b621c866c8ce310e43384535886e14d2298c4370a6114ce21b853288a710cc22944578866115a238c44114c50ebe1c683ae80c700f40314061807a0182237c43b08dd11b621d846c848b10ec2384109807e0422083c03f020d010602082448d0b110434242438082090a2a5c43f0a9512061c88480875b0e341d643b1871a0ec2343c4410d0d166e1c9859a8a9310fc2a443c5871e0f121e0c38f07811a26220868887870e3c1e1410b807e042a529c43f14a52dee512876b0a8212de3ad84b70af12de63308b778b02171a5baca930e552dce3b5853d0aed2dc62818aee96df1be41df85de96db18bc39f4b6b8f661e8e3d1808094b7001c52d87ae96cf1a6c32c875e86bb11e436640ef86b60d7457f806902d605bc06180ef027e003401a841116cd2da625c86d10b711e0e3c1800696cf09bc13b4b6587320f425b1c6610e8114ee29d819896c3181c306898a96bf1a5c34e865d057227a25aec26d04f12d6e32c85c696b314743af4b5789ea1c9a5aac3990b5d2d4e3838b50940f02ac5034a95952a05aa5a8c4f50e552d3e0b580c302dd2d362c9820096971b242d44b498a8215e4353875a968f0b541628090968b04d419d4b4384da0802405c51d0e851f961ff866d1016211c41d47c38fca20f43e14b418a3a12ba59fc4d709a61d6259ec42d04f92cee01f804110d61bdc1814b3981fe12c259bc6af0ad61ac259ac6dd0db2190a599c7010e4d109621286b2966311dc3664b2f85b62cb623586b2965701a44e44b298a5e14ac4f44b279612122a592c7690cee1aba591c5930b712c865908080837b02040de8b218f3a21143df46d3843216ea25bc4430cb21a6a258c4b10da612da58fc15d04f91f263e888470f912c7637c83bf096d2c6e3c087f49633034455047a3907a1e8a58bc6e712312c56375890c87670e341d94b1386920e2a588c6190cee1ad2587c19b07152c3633a86b29617289404882c3071528be37a853d097628bc3ac4b098d8e121c2d54b0781fa12ca2dac2190b1e16d2582c3490cb21d0254dc6e715352c0e214842507d92c0637084b293b319644ec4aff86ba0d6c0484a6b8082010c2f349ab8cee1bcc3b586130b1e17845718041071e10f4535845f13552bf636c8754929f253c30885fb1189253e4a788b88ebb0d941b380908eb71d74367875a95e3221c578887a95f71cac57cc6c309152bde35e848c95eb11d424e4af38822145228dc61f0b61146628d84050a312bc611d8a6e95df1c043954aed8b1e2b8a23dc47b0a3e1262575c7010e851dfe422877f000d1fe642187f893cf0ffc0bb89e695d318542ef479990861e62573c4f515cb1c1c3934ae38de619dc2ef4ae18de6165c3714adf896a12dc23e854a93cf279c0404add8e0e2b6e27e872a9027204c1ff4ad9845a0c0a56bc4e70e6d2b5627a8ad38e0e2b461a0872a959f0a7c1814acd86920c0a55bc0d102392ac61cc848e953b161c2c489b4952f13d42464a938d861232548c39915612a3622583d4951708c42e54a85876e172a53ec2d105860242538c1ad0ab91e7e3cf8080944f16042e2480f832604fa3c2ca710f0a1c4c4a189710e2a2a4a3c2c713156e2a343c28a9d128625c4513886b0db61b3c17c8a71115a039407480eb00360c74542880f06920c0c0fd88e7134701c413f480f953a1b6c3c282f90e262a34497894312e2289c4078a8a8f0b1c4c54e894312e2289c38b87150db61b3c53e89a305ee1e1415688e700e205b44e4827d031e0a7c1508a908f0b2a7417b8a7d0e26250c38a897113462a344978a2711ce01c40b7819b06f61c5c53e871312861c544b889a3153a0bdc51388e700e205b40c78203156e232c36d86cf06922464181822d0f0a094253ec71314e222b23c2c713156e232c3c28955128625c451386d70bd6181c54b898e94e31c4c55b88cb151a)) (q (ReplayFast.packedGroup 6 0x303409786c90d960b8c172848d091e1e0c28080290736011c3ff8c5504a6046432e82370e7e125c2e2412f8dce1c3460f860d026230344938c47025e2ba43c18047023203ec23a8a790d9a14040a2814b0ffe18e419d412f88f204bc622c14b091904c623b813109e230ec2684ae992061b9c60f8c2d08ea248c07d85310dfa29fc39f891d0cb21984494858f077e2ba2616c48d0d9a14042c587fe825f11e4097848d0d9a0cec27885010c721ffa60cc3051895302e61d8530981325fc11088dc966330342c28b3096db1b9c60b868b188e1c3460f873b0a9a30245b6877a981304740238a9f0f3a1fd43cf860d0e1a1b9c6168c0b14f230245024b6d835a1b9c623870d183e305c3ce87eb17ea18343cf8b6d068e1b2c3dc8479026a0cec61684750d8e1e3c40187a30f6603ec53f81190772011c60c81ed0b960c145ddc9071222244c48686f90c2a2eea5b6cbf5183e123427985550aa22d7c5b687fe982b30546228c4e98b3068c62bc34d06f131563ce87a30fea1ecc1d18001008e03ec08c4c53855e0d2c1bb4c5198a224bc3b0892a98a31d943b78998989f24043b288ea984318345fa879f0f1e30a43c1880300a229fc22583d507a611e407a8397077a30843664c4d904614c2625c9030ee2243a624c1351725311e3868c2517da045a60acc15188b0db418f4c43856a06d41bd4c41834630fe0c08116987b1ffc413853114f210745024c3b88ee13342464c39869e0db43868c1f0e7615340dc8bcf155a1dec54f811d06f61a2c02382af0f461ecc07d800505ca11e405d8c290d9a16045c94c378a4a03ea617cc2d01a6036c60d8782985b2fd46064c158dce1c3460f8c1511d61dc43b788f711fa307460b8c2f01a20364449816f00ca30b43cf80a3836e028a616c70d11ee03440b4812d186a30b44664c3588ee13a429084d098670b8c0f38c31868e0cea617c6e7182e183447b8c1d0e1a307c5fa8ba10f3e23346168893154606b427b8a79181530b647b8c1f0e762f8c39b86d90d9e1c5c5cc841500e21ffc0b5865d14a6063c39f84b30a4a23d2615c47508f2296e52d80fa97db1c340c08bec98531e743cf87f50f0611e4246848f184f10741d14c2582ee05e43a14c2396420702610c5870ffd307e21c84370e7d30665fa879f0f0611e424684f30aa21ffc32e873e982b1b9c3868c1911e223ac3b8876f11ee132426288fd183a0f1c24a860d182e302c06880d901a6036c449816f00ca028c60a879e8147013415c84510145306e1718c1a9817045c08e8bf51742011c3cf87a30fde30343d98c0b01f53076386852917d93066373870d11e223ac3b8876f11ee132447e81ad034a06dc3068893182e1e7c60c80d301b630563c182e3182a306e102858516121b3260cc8f10e1a2fd46068c1591f230544664c178e1a0d543328740981b303436582e305ca123c1d08782982b2f8c39b86d70e2e2e641d280710b620fac2174c0d98262fdc6068aa898270814103878308f2304636685a3091d303e5fb85af181b0e743ff4c0b88f212342478c0989e60e8a5ffc8bd17fd301e45e816902de287c038806d106a301609d8be3002d300e326880c98030d3c3a14bff801e006400b8834977f0d3c5df4bfd88aa156a5fdc6610dda1cfa5fcc55b0d261d125fbc6450b0616a25fac47709d212325f9c38306052fc634d85530e892fbe32e86450d312fb61ab87428a370e9428d4beb874a18542d84be98afe16a25f3c08b17cb020c16f4be38e2a1cda5f0c34f15692f7e11680f106052e5e4908b9697bb11d45e14845801e21125edc45f0d6d2f165e284b497b30ed432c85de969f248439b86d70e2a1c5c2d885b30072084442c801700e22d3a5ebc3bb09312f561a883530f1d2f4e22a8bd18f0220525e7c70d069e28aa5ccc8f317312f36078811897970e641ea4bc9837206ac4514bc792160064007801710c52f16082854b095d2f0e06c8abc97831c345154bbf8e1a2d8a5dec3950b552eee1df858f14de177c153824303ea16ca5dcc3990b552ede3c88bb589d22ece279881297630d3c1bb4baf888615e25d6c44d088a2e8a515c6ef14552d8e3768b6297571e3c40183ba975318241cc8aa8974f110c34e4ba581021e8c3ef87bb04ce04d419e4ba38a4214a44f44ba1809a06dc08e4b9f80a2183c12b4b9d808e094a5c5c00f17152e6e23c848c9733006400b800f109d2e5e00c8017001e21625cac4cf02692e4e3868741067a0a3431b8081107e19b25c8c44713d12e3e25884b3008611f423f801907212d963048b64971b05bc0b580e5027d2e2e00b801910612e2636e84ae970f0144307844b153e0f54244855c970b0adc1bd4b83840626da5c0c01916ff005c43248458032005c4224a7380a229ca5bec55d0ab613a429a4a638736124a52cc4350f4e0ef251cc33f1121250e2f58250928325fc30388c0927f22ec3c4493d92b61e2249dc46b0ece15f249cc2b30c8e27a249bc46b0ece1ada49ac70115d60de41bb872b02f21334298809d0f2620aa499c67d0b2a190a498c7f30f11246e16987730715241625884b30df20f0a476c5770aea11943bb48d38b061b322f3c5850d99178e2f186d10bcd22de00b88588037219c00d489990c2246a43cc86912092196424887890c7214c476485990aa234a427c851116d212e42f8898908f) (ReplayFast.packedGroup 6 0x2dba65bc6590c2a2dba5c0c7170e2a21fc0078b80825f04bc39c4cb58e2a1c5c5cb4cb388be15e20d4c04d035204725b9c4bb16e532c63758a50995f11942bc4cad8976248a655c7150e2e2e62654c069144a0e2a653c2b7194b06e41be4ca38f0a1cd2650c2050b5130560d2817f022d2dfe1a48ad88d570134645412f825e1aac5bf4b8190fe1c5438b8b8096ff21cc43b87ed860a21d2355cc5b0e1a1b9c1a78c1511121db4441874310e226f443686ab01a205bc036807110e621fc50f87370fda2192355c76d110626f4436836d10e61aac39b82ad0e2a1c5c5bf49bd867e26f25bfc87f193614045bf816e9937083c54480188d571cdc38b87150eda220c1b6887f06f606cc2a8886d09260e54355816f143e2dfe5bf8c8c8d5721fc28082f7003201c454486ab085d306617284790d9a12345e086350aa21ffc1bd82b5055e1e7a60acc5b069e0db438686e70e7621fc43e868b0c1a0adc3bd854d177e1d0460b83770cba21c419f887310da3054068873702de287c64687150e2e2dfe018807116fd30561a786e706ee0cfc386837b184a1d0c61d8bb3150214c452b882504ae09543e981e5046d301661d848d169f2f045a7402184a2008412a48b7867e2b0a280c0e501d621921a3c7830f0e1e7c32f880c825f305409780d101b20d1c62d88b70a02323460c876d115225a4471816f02d2287c038821f180a006a60cc95d114623740b78a1f00e2087c39b88990fdb1c543f64b3184ae04541bd48b781a22cc460c88b696631834068836d069e0adc6468b850406045412b434781b6034c06c80d118b6326c1a38b31116f225c4908c8d11a205bc0188737143e01c438a8717116d30be31b833c8fdb1c5c00b47eb85161d021a3c6e70e1a307c39d854d0d1618343bd8347009a06dc15c845104ae09542ad869b0aba0794290865d0fd50d1e3868305182e307c60e88950f3e05a43f68783185e04b41718911068e233c19d822104c20e1c13c4c9f89d2156264dc6e70e1a307c60e80d301b20d3c0dc8bcf0e86310c5c2837b0a420abc3cf87a30f721ecc09a8c9b049e327607d811a99371c3460f878f10061e8c3d9879f01b6034c07d811b00a2092c1dc878319331c3460f82e3172616242e54c9785d60be264ac5230ab1324e12b8c9184063232647c4550ab9323617c82e7063904be60a812f18b5322e0da811c99131d943b8898693e727cc4974c87990a26643b68986990b1d8c3b08982990710cc21c869a99030d340d18b8498ff106420b849298fb06ac1a583710f3e1e8c3dc87b3026a03ec19d8119008e1e0c0f38c7b83da094263cc117170a0d2c5b58c5e9043141441087a30cbe1e3263bc7f9074531d6023811c98e706e454f8c6598ca1e743d18815104e115429a855a98e30e441c986e298df0ac434d869d052216941284c6d88aa206440b87870ffe31ae171870f04ca0cf251bca370d9931a640987810f221fd4633c2e30bce0e8a632c2af18c70d2c1bd4c61886610dc2ad4c5d83722fd43ce879f0f461e3c3fa8815104e1ecc62f8bc118ba1c3c3ff4c5f88ea11e407d4c5d97ea123c5e087ff08aa0e8c2ad85830a6a1b3407a82e30f0d316e3c28736989f111c279869d1897107c2494c4984c608bc0f94c3d8562014461cc44b04aa30ce148869a9863011c0148256984f08bc0f5825097af18d431886988737111c2798556825f1b9c3868c1f188e04bc1b6834f0e861d046218ab518760e6c2b18a810cd619a45d9853110461ee43ff8bc10d9611e46244bc1891a10742474bb388ea2814246841d169f1e344108504950330ec3ce87a3103e209c2988475140a123420e85048ac70d3c6218c4718710e6e373870d183e1cec3458c170cba1dec3cf87a30a9a30f2097c12f1742158c373804d023a027c04e80770c1a1a7412a869b04ae18bc33081e507361b2c172848f046e00a43c187d087370794386839b0b1a1fdc60987830052124c21086568b1b1f4411b439b83ca11e424786cd046e16942c687d0825f04bc1cd85638a0224943b6892a8a031dc43b7898287371b9c623870d183e2fd41cd8a9f022e0474023850106aa1d045e0828d0cd2158c19e86cb05c60b9424687eb8f222eca2b1cbf5017603ec3d787b90ffe04d427989fb082e1572280c70d183e1e7c2b18c1f0f1e200c3d187b317ea140407d84750a4a1264366873f0b7e0eea280c79f000a11e4614848f0d9a0e742c187fe87371b9c5fa8c470e1a307c0d6839b06aa1d0c3a085510cd60a3424686cb08f22e4c19a81350f4a2a021cdc6e717ea311c3868c1f0f3e1e3c40185010d960b8c172848d091e1e0c279855107360e843ff8c550e7e199c5eb45018dce311c3868c1f0f461ecc3cf87b90f3a1fac3f181ad17ea140423a8479026a03ec08c80470f062cc444b8c270bd6181c4938b4f11a1309e6198c3116db07b415f825096631dbc574c305122914065fa8c1f091a1b3427985510ffe18d439f412f8dce311c3868c1f0e76305c3cf8b6d025e045c54f811d008a011c280856385c60b943c1450198961e8c3d9879d0fea1e7c306868b060a1dec28080fb0f0629e45028b31184d140648e80f1000a11e407a8c29091e1b3449183950b0212ec49483bf07de158c258412f8dce311c3868c1f182e1e8c3d9882701021f5c3ce87bf0f3e18340e08c190262))) (q (q (ReplayFast.packedGroup 6 0x36c06982b70146318c6734be581a230122e0c8ff122e0b9c375897b0dce266c35d86bf0dca01944cb82b7158e22ac434896d11ca01c4034806d0eba17044c2853d0af215dc25d846e8b830adc640896b014606e46538c63170a0c8c3c78ce10f0d04ce4458997056e2b1c640896b0d5604cc373870d182e0d3c6068c128267222c4cb82b7158e22ac47f836d12d6266c2e08133131a23941108be5191904ce60682b7184204cc1a3c047040e095a099c2b7190204cc53f8b9f07320814615848e82671aac15b8ac7190204cc5fb8c3304a104ce15b8205068e0fdc23b848f18de169434c8cc1026609521a3ccbf068d308660686ab19021e4c6278cd5184211dc1038cc4989f1b0c38787111782204a610c6ab19021e7c3c78c0d19aa330c6634c0d8d560adc6408c4f0372329c6318bf5170a047463c83210f261e7c19380470d9a204c606858b184117064cd86ab056e32044b586b90d7a1bac247897b186233a44c2853d0af215dc22184bb0d361a744a9862f00a2170412a4ce992d61b9448b88ff05ce239435e848f072a1ba44c98bc10dd61aac15b8ac7115632040dc8b8718c62fd45568b85023a1e8c3cf8c55181e03c41a480450f66080c18180fb047e02cc43c80eb182b01b401d432b825e158c1954821925a1b1666488fe8ac7181c4c685fd1326163c2f588e5139623fa0f2c25703ca0952195c12f1042265c2b1832b125a1dcc3b4898513361b9c60e432b9116158c60a80d101b222ac0b4812d02de23fc0b8807500f6265c434896d06da0d340d18bb3180a0de4156898d11ca01c4034806d0122335c195899b0ef21c345f6874302361474297805112f6254c25d88ec8657239409680d91156036c069899712da25ac3b38985159e1b1437f86c10d861c3c388832b19ba1e1c0f1820503e621e4118813b002e264c135893299bb20644068ce509e6122a567c8e5055a036c0698c1b0f0e1f7440c8cdd05c21b2448b86f706ca33942d58203049a046c13c80f1159d33961ce83990912323a66ec33d04ce18cc2c18a37090e169a66bc86912da1afc35c86e70dd20cf44cd8917132609843ae867b18db09041554c1580ea265c4b58ccf13361d9c3b48985125a06945fa8c15155a31046658a9f023a05ec2ac855b008e10646364ccf8dce311a5d9c34d03460dea2b1c8ff11162ecc2b180d101b2034c06d88ab02d205bc6678cd71319333e455896b19ba333c66fc2b5055e339a66ec99710d225b44b586e50d7e1aec373899b122e1da4173892d056a0abc472879d0f1e01a4036882f0f0e1d741028ce10b5216ac1328c73873a19522b1c9970ac625ac4c287730ece24b44cd86ab055e1b9c3868be1069e304e54087428ac725ac5d08c73199e2e840dc8aad055e158c54f8cdd02392ece609898d1766034466bcccf180b0db466b8c8c9767265c445896b19be26143b98767125a266c56386ab0dce1c341a788ab11ca1d0c3a0822118762a043348c8d17660a4460280eb01ca14c4010847910f220940f1878699af08844724c13932e222c4b58c1301a6036c66b89850ee61d9c496899b0dce1c341a78c4306f61d0467381150522095266bc0d111160364455816902de036c0698ce519d2013412b820319ae2392566c36d18862b3418e4ce981b6034c4b58ce7199e318e0dc8c6299cf1e4c3c787870b0a081460d85ab0e1e1c441ce881299cb25ac37286bf0d761b9c374899b122e1da4173892d03720df41bd834906960c8c472806d19c21e1c3c1878f0fa20134671c23704a933860f1820503e621e411680c70605304e4cb896b19be26143b98767125a266c56386ab0dce1c341a787430e8230ec54082910cd22ecc1288c050a621b2c609882299bf25ac5d08c7319be333a661c2051986304a66fcba10372158c556837b153e04741a58cdd808e3172639cbf5132e25ac35e86e70dd62f044cd8c730ed224b2410c12f104223fa66dc071085d2086097882111c92f7e5ef8254904304bc4108cce99b31ba42e24cd781a2036417c88ab05d60ba40b7806d10f133563c7879f181a334e06980db19a3306c3c34c0f97ee303c32687fe999f33244964ccd81a626d2665c0d301e6045a664c305122d2086345812f11160db415b8777158e22ac410898d044232340688be581d6039443c82e90b260c7437b8ccb17ca32f438c8cc899971c6c664c6e308e6123c1ca85b8986730cc663c477198904ce38883f700a201342298819102a1e1c3ce82e502660d2c146c28d067932fe32686450b4a204c3c8847901a6123a410c12f11160adc56388ab0d160db43bb873b0efa1534640896d12d620842658477198a080c64680eb01ca21e45f280190e3232fa5f2c0711512268c0b5829717ca04fa662c71107fa0fdc15b8b9f04a2095c023804d0b821a6c2298819102a1e741a5822f06f62cc43c3811305ca04cc05f45c1852202043c7883f0ce21ba42e082310d9a330e172878699831a6434e829115932b242294cbf8406323406880eb01ca123c43c85a50b3209b434c86590c85208615b882117ee2e7c1288257009a30ce65f864d0ffe205c3cf8453186532fe34c8c0f05221e7a410c2b706da080c1038205191a034435583470c9a19142d287810926207c28243478d321a7463f882117360d1a65ec96d0032003c00b8878997701a45124cb98cb2) (ReplayFast.packedGroup 6 0x2b245af4c81902a114a566c7070c961c9c27a84ef09fe2b3463ec43308721a5a566c821159a31e606980db0912318e2d3858313692b3663188218b0a3282155c3430d161c1c38f891f12422154468877d0eee225c2a68acd0b3a088464680d101ca03ac42c81e30b260c7437b89fd0e4e208427784ff17d20ab415882b9184605c40bc817514fe247465889230a7a12ec2ba844308ce1a5c3ae80910cb208f413482aa97d31a7434c809f18ca05d40b98a7f0232114c0238c7893fb1c9455085b8904304740268047022e03c454f891d0a9a247c39384ef09fe03cc1588c29199620843c889230ffa14f425d83a313fa12ca566c8d1123e0d0c38389270c961c9c27784ff159a3234101821f041e16a45fb86010b5e216435d86c7074202cc6344acd924e225c42a8921123e034407280eb10b2078c174820f063a318c63e82ad05620ae45668c2302e205d40488119047a09a41268be9040131f61a3869d0d32027c632817502e629fc2298c7990321e1c1728479017d31960e08c230f82197c3ff4c63953e045c08e8047009a03cc158824d0b522fdc2d786bb0d8e27a46658c6881e71a7434c84531032205c40a87870ffe03cc32f879c98bf163c30a85b298bb0d0415b870719020df40da8c530e521cac327864709de320c4f44c3391ae27a2616cc8d0b7203444e64c2192be27a25e8c12f17a1306625d8576982711f43714bd197a21ce44644c079186301611088ae97a321bc46488bd17a21dbc3b68761116a230446581b9069e2f84458837b111e0ab44578c0701ca03ac39b88350e2a1c5c64d4bd197a222d44588be5860a22ca521c6f914852f4643788c911622f4406880d9111e301c4574bd186da231c46488bb18b61cec373870d182e0d3c6678be10ef61d0c2a68a8114ae322a2b1c65b0b8904ce50280fa825f04bc2b18132904303dc08b4133825e04cc4104bb386922bfc3a1851d13892dee3f182be96930e2c5a482c896171dfc12b8acf8f8e082a566c06902de12de17b828086572dec585414f860a23fa099c12f11160cac434896d11fe04cc0a780d101b222ac25b807b00ea05c41a681a317660ab4472816902de30140968069131a024466b8acd13361c3460e8743130a14746098578959b239406c88ab01a205bc0388169025a0ab43458acd130a304c2bc8b0d0a7232f2566c0db01a625ac56786c10d861c3c3888cdd0f0e08142d5839d17a2339225bc88b01b6034c06888ff12d612dc4cd86e7069e2b34068836d11162aee6488b30896f222c06d80d301a223fc4b584b715762b3666f8c0513192aee44580d106da2aec4c28acd0af211944a9805119252dfe0da878e959b147429e897b14a203c4088810f122e09541bd86f705ce2dfa55dc88b01b6034c068896b0372318c1bd8349122e301437b82e7131a339c0268ab597be046a25bc88b01b222ac06d80d301a21a2c47f886912da25ac37286bb0dd61ba44bd8917132619dc2e08985037212dc15a82af0f3a1e3c40a8787180a26341028ce50b5512de1bd83490eb61d5c0b788e50a861c640388cbc829f04bc1958133111623fc43486ab029e05c4620834d03462ecc6678ab5153e045c08e82ad13362394455895301ee05ec126824b096e2aec4c68c050c3e272c07280eb0b260e4a55dc97b153e2aa41ce8abb0ab626146098ac78a7a15e255dc9530d16110c22a8b111032264c4018581103f0ee42e544b790d225b43748993162211a466b8090829f04bc1958133111625ac25b814f0e1a0d3c3a187410a3a207c157829118c609544c280510af211944a9481f8e1a0d3c3a18c3b0e822f8435587a315021ecc5568bcf183203ea0a7c12f11160cac09984b70d1623fc1b6886912da25ac4cd8acd130a2f944c6814f05060abc56388ab11ca08846068c8d0af20394075846508be21e4197c3af1645053e44588ff131a25ac0a7801d008e04740d588ab065e0ab460288e501ca088443c8a890b26272c2dc85058c3e0eba197c047023a06ac00080030d561e4c627879d103e30c42478a0509261b2c23b850518fa0fe45d2414f92d6222c3558793189e1e8c3d9879f0f1e263447f8abb055a30144728221050201940178c21115603b419f81ab156a04c40a780b3022e0cbc3c38c5f185930864c68221050200bc4b580e5151221e40f18593185216e41e383ae9577222c355836d158e22ac472896b0f3a1f1c47f898d1116088464680eb01ca21e40f18c2904162aea5f2c96b0d1612dc566898513361aac47f886912da304c2bc853d12f628141d08be505060abc56388ab181a2392609c44308ca254c0288bca981b150429c809100d22e325f2c96b0f261e3c3cf8807189e330c5d4895308ca15e428e853d12f611d424c8a5101ea0eec3c3858105c61b32566c6ab03722ab454f811d008e31741578c62896f21a44b686e50d7a1b9c37586e91782266c4bd8917132619dc25b8a9f037226142e0c53d138a1d743ad44b7933619dc4bd86ab0d1625ac4a98619077e177c36b87550a7a26140dc8bf518c904ce4458997056e2b1c4558c8111fe25ac09980d101a6036c0b4816f00ca2f944c685c111ca01a46068985096e266c60b834f1886339a25bc88b01b6034c15b886912da25ac25b80910506339c02681b504aa046c11680f1122e1bdc1738acc896f15040c884b6981b)) (q (ReplayFast.packedGroup 6 0x164c42c4cfd91a20d0c48f892b0e0e1c9c27a84ef09fe24943b3892f0dce0b8467ccccf19f2204c3ff880d0f6a1f343e28077009a047408c809d03ca095412b858d0267082c0008c31026516361a3878705ca11e436685810b191f163ff882310261f1466786e713d207041aa8a9f022e04743a180470a6211d450280f518d10b8648f80d101a6036c24482e119f708846464cf98dce33d444b891f125633dc026811d013a027c0f2825504ae080c1948927191a039407588590b2630b42d984830c3e0f5448e43298b060d1c2d384830d9a0b9419487830c761f44333823699ef333c3738cc319eb0d54677c6690e81330e611879f0f1e2a7c08b811d0fde1ec40238cc318520e8c00281329987160c66185a899d71c1c1a08c530e521cac28184f5084213bc6758c5919de27a4679c2b519e306d41be4cef8872256c4b38c930ece25ba675c3410e0e18b43178649192632dc6758cef1332239c4568221191a03940758ce1107933be3b389691152238c1108c8d01ca03ac00d82e90b2630b42dc831d08e61b2c37b8a950dc610ac38d801899d7228c46e8c091306323466e80eb19c3164c2dc85b30d52187c54483ae99af1aac35f86bd0dd61ba419a848f069a1e7462a8a59102a014422b83d2996f262c4bf8767131d324e3738c8b869e1d020f6cbd118ba07b25cfc05107a11e8628e863f0ebd07b634587070e3e33940f68a6d0e521cac323850309ea13bc5cf80d301b6318c65b830519ae1e846134c639916249a5cfc68b18c632dc677830512121e043fa88130f6a318c1828c9319c22e7c000804718620464502817501f52e7e3e687c5173e1e42670c30503c633ac58d4c938572324a5cfc00508f2082c2478ce107460ae45cf4cef953e045c08e8ced12b6235c3d089450ed6088462f8a9a99db011c40987810f6a1fd41d1848f140a1b2c23c80fb02fe05ec19b4ceb912a0394674c0eb10c5337645180e501d6226265bc8d10eee225c1108c8d01ca03ac42c8c7985d2164c616831d08e61b2c37b8a950dc601c438c871b172d318e493895f12fe1ffc3b5898f0dce305c6678c2116bf013415c811d03ca095404f869b0cc2163231cc05107a50b86493882118c503ce383872709de31f46728acd01e50aae3838ce5123e249c3258acd0e4e13bc05f41ef985e2e840f781a5196d07b61a1870719ca0aac63c859d03da2d7c1828cd70f42337406880d301b60b8431c86470e4a309c23b848b0d9a0e542bf8cc70b7118e606882e101b6034c383834319ca1c9c66f84ef090a1b34613858b0c721dfc66287bf0381339627f864f0e4d33763838cd70f420d0c66e86470e4a124c24686cb08ee11e440987810f8a1fd467087dd809a0ae408c81e5194e30c43ee4ce199260704653817514fd3376383872718fa13bc66f8c9319ba1a745f487ff03ca205c028845299bf0ae404f869c99bb31f46498c6499af2c5c3b5890e98cb31f434c8be918ca18dc1718cc582ee05cc19e4c938562308c6678c93121d2d7e2ce83430e0e13d40d281b70e4e193c3238cb7022a0c142ce8cb701b6034c0688c2f184e11dc2458cc50fea0e8c61e879f16be1e0a662c77f0f3a0ac40f24cb7985e124c5fa85c8985f10cc21b85568b9327a43c082b1187a1fd465341ed8b3a0d0c38381ed0c9e191c39285c912620c1448480d1060a0b8406d80d30b3a309c23b848b196e014408d8b5f0fbb1e1c3bf87830fba1f1c1058b9f05620ae43cf8267185d32de06883050b3a0e8c3fa8b5f0efd309e06888130f222d7e0f18b1b919e2254110816f05f201b417588629263123465086bd08ee1fd43c087a192b6307c3b5896e8b931c94323864f0b3a288c2ac8c61170e1144346869503de0c1406d80d30b3a24c423b85230a3e122c65387f50f421dfc3ce83b903c60a0c1178c270b92090c489890714de2432498c0db0b3a1ffc3c088010fea0e8c24586bd0d8e11d41dc88cf120e17141108c5f122507be5fa8b1b194107b61a187070e4e13d427784ff18fa167407980d101a6036c2448485060a0b8449888130ffe1e44400881703de014408d83d5089e079415889e9185e07b40f3825283df2dcc366857f0b1207bc0f583bb04a2094c15c811108a6127434b890d120e32dc4894931860a0b8466b805107a2046c1ea844f1262162c13286cd0c7630bc37586e90cbe2962498c3050b3a1e443bf881d0f8e233c44a820b044205bc5af82f900da0ac466282eb05d224c266bcb730d9a162c31a87910d321a5c40e82b908a50b861708cd585f2331e11088ce96e72c5458b890f16e6241a662c4530d26014408d818102fe243c3a28c938ed624625afc69d173e114a079c11d009a011c54f8b5f01e60ffc3ff8781107e200440b87f508a60e8c34b869d091e2814158824b0d7a1b1c1dc85cb0ce103ce08e804d022e2a7c07982e30b16099431d865f185e1e7440a84530d3a093412581f2985f05fc0bd833c81e704740268047022e2a7c07982b11852332c0bf817b0efe1fd440a83a308a6123c34b86cb185d31e66498c791915329e61883a298f30d0c383864b0e4e13d427784ff18fa208463c80bf90422fa415882b9184605d40b98a7f0232011c12685a917ee16bc36486bb0d8e02fc6344ca1953e047424980470745324e5668c8b860a24425afc6e7182e2a7c08e8ccf009a) (ReplayFast.packedGroup 6 0x216463c892e85572f4438380650e521c9c1a0834309ea13bc27f891f11a2225c49282e1055624ac5f4892f0dce33e25f4c85512422fa462a844308ca247402883d5072a0e64493822118db16442dc4c558af22c341628c0c97d32fa42bc85770886119422f84c7123a2e5c37a805114fe0f4c23e80f1076a12e25f4c5390a822e5c0388b8c85571c1c39483410e4e13fc46884ef05c213d44928343112e247c15580f30442337c64680e501d621640f18be90562308c667817502f224bc53f8cb1123a248c60cc53d183130f627a8aee970f24c45afc9e903460d4c1bc4931855e0d441bb47db8fb61e7a0bec39914fe2a7c2478175185501965e8806510e61fb40be47cd8742081c55447758dbe164c28082f882fb21cc43b834110fa1c1c62987290e5613d421084ef110605f44448767111a1b9c1a78c9306f20ddc3178c25056a27a20bec87706821c1c395850310da13bc394842118a621fc43e88490e3e1a2c32382b70c961ddc40987ff06fa0ddc43888850f9a0d241a6822110ea1e7c64682e70dee024c04b80d10a02095c0f282550b26082c116802906060804502826911020414048406597a205f4032467f8e0e191c39440658e0e019433f87290e5623f447884f5084213bc47b87730ece23ac4808c5318b233cc649862f13d119fe032870706820d0c0f688cd11fa23c444987730ed20b4c47b890109ea1b9c60e8727064a04e433f841f0836124c245855d01a2034c06d86cb036e04540b4812d0eea0d543a0866b17251dd63cf80810f061f9c15f81e48cff1b9c68888130cfe034c06d8ce08cff1ffc40088130f7a1b9c60e848d092629e45d08aa508f20e844f483b9026a1e441aa822f193104e63738c1d09ea0d0c44988f310a223c446687070c5a0fe431786310c9233d439f874111f2149419086cd08f219fc068816f02d201a40368071173204ec09c884f0122084413482788cff124c5d08c5480cb1c1c67288ed06da0194394872b11e2191c28184f509de233444988f710261dac48085c98dce028c06880d301b605bc0b4806900da01c42e440a38dce305c3ff8b5f0f890196476836d0e0e339438f8343119a23c44498cad0cfe192c392806511ee1dac48086e7182e028c06880d301b605bc0b4806900da01c409685c9100e1ff4409847709a2122c296852b074601443ba82b9089e1a6c1e9866107791dd63d18c230f6632722e4c12d182e23cc42888f10f22078c427813b026e005c53e809104d609e410185c906ae1e4c02682b903c917261718741067a1a3c63d40a3891a124c667893108ee11e44f4809d1026013461881e50f210196479885111e21a2c2a681ef0eea034406980db02de05a4032806900da01c409680a3144a1724265847709a22e64245851d0a46147c38c88f50dea1d7c3408091026e213c0f187830efe1e7c3fa8c3d074517260f780db01a623e4479885111e2204c2e487911566078c47a884f11d21bd4065813b026e031c00b830301221c642c882a704d6190a2e4c7810b921fd40d28b87074519fe6568343112623cc42888f1119a23b41b6870719ca1c9c27a84ef11ee20343b589010dce330c06880d301b612140b781690f0e01a4036807103c60b8c42786cd11d204ec09b8a9d15fe005c53e809111f609ac33f8c6c99871c1c39384ef09ea33943e28cdf01e532b6478834311da0db43838ce50c8e1c9c27a88f70ed624043738c170cba1a6439f87410572060c191878f198618ec06980db0b161e1a476cc5d11d507b61a088ea82fb2f440f6870702fa23b4656872a99c3306c3c848ed91da1c1c67083430e4a33f468580db01a603446178d0f1a11344632983ff106d343e383865115d21da46868c1b150626d4192c7070a4230d41928aea9a1b0c1458b4d0b891a124c36586bd08ee11e420f88ed185e2e8440983ff0f7a20dc3298d01074230743c889e9026a0d54131833c99fb338439283430e0e192468480d119fa2ba43b9897f181233742c989fc9a13340c682c305119d340e18289111637088458d82e905f133f61fc83fb091a124c53c8ba10d7a11e457487691506307467a8c558f1e31543d880fb14fd33863838727195b13d44764c9792b6228c46e880d0f0e05bc0f1882100da22646048c9691db0cd43b98ae8866b0c14487417d8e0e33ac495891f11da1ca4395850309ea10842778897124a1d9c49786e7195a204c3de858d01a6036c242879105c61b340f8833b066a05f409a458d87fe20dc40687ff0dce1f1403b804d023a02740f282550b1a194a656c64911a2249c1108c8d01ca03ac670885891db247c49587070e3e0d0c468889719fa1c9467f89270c92194468189250ece24bc3738d0501a2034c06d8c1b02d21e44096881308ee122c26883990a3a14ac48e8cad11d93416246849308ee11e41d088130f8a1e4402681e5013a0472681c8551242247c495854d0ef21cec68080d101a6036c0b7816900d201b4038812d1a0a02441418d03009a06dc2ae80a103ca095c3c885a51026341e23b848a9a07340406d80d31a0606942ac855d0302148c08d87ff00a2205c22a4d05827204dc5cb88590cea1c6413685990c85340e3cf8ce701021e0c35f87e70fe208141ac8b6d067934065fa8a7917422a943ff8817104611542ae8557034a14d267fc221191a034407280eb13fa)))) (q (q (q (ReplayFast.packedGroup 6 0x12342498be90d7a1b1c23b8399038210d421c807d00fe30bc60f85c50ff50706246847717d2203456389e9199e3404613417d81e61944324870709ea13bc16287cd06da1634182817d000a08145548ba909062dcc63440038c96000c06880d91a1101d637586e9077a0c145cf8b728007193c325864706da1c1c03a872b03de123424983430d9611dc23c839503821e0400187f50fb9070646b895f0ca604ce11085b88007124c3ff83ff0f021f043ef87f51942070403d89ab198a0e8c001826680eb193c325864706da1c1c392850309ea13bc16283ff0f1a04cc3ef87cb0f7601dc03a804d0572079412b826704162d14618848e82671ffc3e781330f82123c0e086cb02ee0ca60b9833682671ffc3e087cf0266011c0e0817502310b16182890882671ffc3c087cf0f821fd40e089ab074503ce38387290e4e0d0c27a84ef09fe0b14194813301a2034c06d8489192e342407985a7086610d421c843712ce235c35d8581079a1cfc3ec41338d2e1f1403c8075009a1ffc1ff8119023a1ebc3e5809d03ca04cc12b47c590760db43e28945984e0c144848c0d050627a234bc8210f9a1a5c4a28079009a203408e8787013a0b9423c8c1104ad25163e6869706da05f43e2cc1f0f891fee4f48c3312b6259c3ecc96f128a258c169846516211a5e373817d82fa0b82194c32901a2122434b8d088fab0ab458947b7850633d460646978b06169a194c3290d2e01dc03a804d0232047404f809d10760d661ac825504ae07943ea83d5090630c410587c70f6e1dfc11b82e50b0e1b323eac7d9000230c42478a050d8e03ec3d988050faa0ee411b86670b891f661058c2b0f96123c3fd83a286b320ec12b81e506da0d6461883d505c10d6610587c70fb21dfc172847901760d6451b483b860a20ea34bc3fb06da33dc6138697050630361828919122a2254467890f10a6242c606891b138a2892613c2e1135729fc0ba8a9e90771ba45b98b17122224544878913078e26aa34bc3fb06da308c54f82e086530fec1b688210b06169c1cc82e10dce33dc67a804d023a0274194825485c30c1448a8895119e246448788531216241c48d8361181a32ba162c7070e4e13fc277872906860db463e82c5017e034c06d80f318fa034468188df060a309a079c821136902fe63e87070e4e13fc27784f50e520d0c0798cc30ffe1e0405f8cdf10021f0440b883b0fea070403d817902ea32c453f81190772114c02386970d3a0e8c338824b091e1ba436385ca858b1c1c394834306da0b141708c6581a2342262ec04d05722c2e0f28b0a959f1dfc5674acd860a22523f8c2eb05d2218a3f4c79f01021ee43c187f1026a0b8c2c582650d9a0cf4373835885c331f4383872709fe13bc27a872906860db40798cdf18ca0ac4611830502f205d46678a7f19622464487890d1832241a162cc7d0e0e1c9c27f84ef09ea1ca41a18acd0b0602fc24485a685572f44383806505560b84162872b06820d0c495889711a233fc49386490ca21fa42658477091612341cc80d1123a05bc0b48071025a2e5c268851d195e2494290851f125e248c37a8c558cea1c643aa47e9923e20343d88ac70fd201d40268be901a6036c3c38c1b03ca1bac624c09d19392fa60268493023a16945b6c09d04ad1fa648f88130fd2203446889e9057e0d1c5f480d101a605bc0b4878700da04b40f182e3183608142c28b6d03e60cf442c86e5045a0d2417580c70606240a5f4c92b123e333c4978d0117d22492563cac701a6036c3c382e3040a16146244ac7891a124c3e686cb0d8e11e42d28c490f0d1f3e08e8117153e33b2329c439086a15fc2c78cd912c50b165e884ff09de13d428182ab05c21c1c03282c50ca6247c4958897124a234449786e70f9e34444068cd30b191f3e31786490e7e249c28e822119f615e407280eb08ca117c19788588f4b18bc64946538e0e1f3c170872519e6314c62c8653195a1e923e7c439192625ba3d2cc5918a633cc27f84ef13d10b165e884ff09de13d428182ab05c20194162891f1256225c49288d117d2034406980db091233ec6468927040619242d586bf901a16143c342c58e4a0b846798c5318b20b14329c4ff09de13d428187250e0e235c619878f0f4618c431986490f7631ec06980db0f0e04d464c42c58e4a33cc6298c5918f213fc277850305c21c1c65682c501a2122467d8c2113d210cc21a8967113a0f34646816f128a080c13a846514162c444b142c593d2259c44e82c51842194c110882f191a1e943e780e501d61fcc0f1859304ce3172162c7cd0d7e120c554820305891afe42d8437086210e421a848f158e167c35f85c5093224244b189570cee1702563c48f0b3e0e6436689450dd611945638956858b216c2188c8d01ca03ac3f981e302fa2514232857918aa14e460682c5193532b627f84ef09ea140c392870707f618c4319864918f6034406980db19f622940b4878f0f0e04b464cc2e3067531ee66b878f0f461eec5a2848f0d9a0b8c1728787026a011c618833906e6047263cc4ff09de13d428187250e0e256c3d189e90f7618cc324897f1812323466e859318bb30b45a2c6cb08f22d12170c70718ba192c49388d105c21cac1a18cff112d0b8662e88d10c96249c110891f0c9e191c38387250a0613d42778897191a034407280eb0146) (ReplayFast.packedGroup 6 0xaa41698a25065319d45954325854e090a170c2210b750b761cc86090b4e1b1c24542d18b26272a13ac0d903562a7a138c4ef0e5507be674889483db040c23f8a128383039417c417d856e276a0b9c451036e288a09cc69d0d32114422389ea817f13d423a86ef0a4a2a5c24d810f0ab1000e0018bd1017e21cc30688fd0c1a17f430886070bd605cc09c88f9119a23bc50188f682731c1c47788fb16a223e42c7817d0e0e2d5c03f889311e213d446682d3164a240409c83251a22107c20d848b09262acc2ab847301a223d428e816f02d21be453783bf097201b406388e9047e213a0bec6e70dd6240416888f482e701fc38385fd0c22181c2f581ed03de23e40b987290e5623c447788eb11ee10842778cf318a631644f487930f3e18bc319880710561ee46498b45077614cc480849904ea306447a41738bd61b9c0b9817d130d05ce37586e50bd609d413881c102e6163c33b8ae314d61ab421e84650b8225220f7c1ed16a505f637286e70dd62a6c58b886b12e225544be858f08ca12ec53783bf047e177c1fa8a6707da19cc016838d074a005a0b9c94f183225da05fcbd1000602fc30685fd0c22181c0b9817d03de34120e0cb151226070448341ef8bd60b4c1c58305122208844e582790b261644150826e82fb181c30885fd0c1a05cc68287730bd605f44a0894b1302302462f417d85a61da427a817d0442272c2dd82810dbe163c2c9803305f226544238aef01ca0d0c453417d89ea1da44c78aef16660d0c68480d102f905ce07788e2817f000c2fe86070bd602fc44288870b1e272c43840bf97a2000c30386110bfa02fc383817306521cac30386110bfa183447180bf09ea13bc27f82e10e0e18442f581ef05ba2474497892508ca32bc37389d90d590b763838cf318a6316461987a511cd07be2fe86110c0e17ac0f788dd11c21bcc2c786770bc21ab4357846b05320b72195c95b13d10ca65e880030c1a05cc67588d085c3181c30885fd017e26ca168c3bf15c509d63b3827192e6252c4c081c1877e2bb20b9c6070c2217f430680bf0e0e17ac03f872b0e5213d427784ff01de05cc0e0827112be07bc68887a5131d09c61108cfb139616ec2c78593006e229c072884683df17ac4a689891282119433b86ac838333ac0b9c927125203ce2c789ca81df262c4a880a3132102fe1a08927123a24a446880a38442317a032c2d1138500d66798b868007000c4398bd100ca000c0798707006a1cac27a88f7014623f446688f310a2246c18d835f12021b9c5d940a38e0e1cac27a88f709fe13bc03f889311e621443948647119a028c48081730635028e44988cd11e2204c1b685c8806b2f4403f8065000603cc466885111e6224c01a88fd05a60e2c077831a806b23a43838ce500fe224c479885111e223340e088f702e6240405f87250c8e192c051838b06b62bfc034816f02d609f414089c9018607dc01a840e81471b9c60b836d055a29f40b880a308ee122c246802701a62c2c62e80510f3e1fbc65340a38dce305c05189e901a6036c62e40bf919a2144479807f11261c1c0e088f702e6240467288f106da1c9c27781ef04e2197405f881301a2034c06d879102de05a40f1806d00d2213c57f813714fa269a138c6990faa1d020b9c35f02e6269a0f7c6e70dd6240447a835f0a7a269c2bc82ad174d070667288f310a2233427a87270c8e192c47c81ef01a2034c06d816f02d201b40348aff07160ab453e827104ea04dc42781e30b260bb43bf82010f8e08b4105825081e707b438388ed00fe1cac39488f111d613d427784ff19e6314c62c879f13d21ee431886330c9231ec06980db026a32643c1400397a2019400187ed01e505d60ba81810ab105ce15682d1065503ce43b83410e0e1cac27f84ef09ea01fc436872901e622240e08c5310fa204c3f082e1069a0aac1bc82e304ce05cc19c42e190fa1ffc411888318a627a404982b506fa0ddc04b8349069e09544468533045a21d443f884905ce1bdc18180f1196222042e0810514350aae1a6832906f1070643b83410e0e19244428871044233ec3ba85b30b7203ac616861f0d960ebc0388a9481e721b443b834118a621f438382b714da191c1be8377110a204c438834d04421ef43f087930eea025c61681e504ce2d1203cc04d19be047203ac2e30bcd000e5e88065055603cc001807500f201fc632407980ea01fc079870700f21cac0bec3051222233c58d8911119e225411080eb01ca27f42c9886280f301d403f80f30e0e1c9427a84ef09fe20ec0be807907f6307c4a2417d907605f468886310c6601f40e08077009a046408e809f013a0d620e0c36d0382011c08e87b7184507061b687b70fd21e7c3dc8b4482fb333c613407d85ca0d7203ac07f01e61c1c03e80d100ea2ba40be81c1183e10c442d889d185e235c4ad896f169232ec0b741c180fe01f438380f301a201d406d865101a61924574817d18361cac4da84770382122c2cf85a507321b3417083210e822bac295852d058a339c026878304ae1ebc62442c585220a2c12841c1864a0c145418895119e214c485816f05a632a20bec6bd0dd23434245830512260e6448388cf0cee186416986ae80eb1944324870709ea13bc24482c501b6034c3ff880d100201d4668407f8e0e0d0c4eb407d81e61944324870702fa)) (q (ReplayFast.packedGroup 6 0x1964748d290e02243c032873b162e139c599894f0fe21c7c692868b10a6242c48486510c92233c1698163199a273c189834910ea2bac3a085290cb21acc22182f90aba080c0db815d13d1058e16984e703362c4c0b1855d04fa110c15186b280cb23a4032890f1a52139c429890b12122ccc523840d13ce22cc0cc819b039e2c4c2ae855910ea0a0c29085290a4a2e8c406809b0f6225324f3c215119d066669488e900ca139c599840d1a4a1a2c0cc831310e91036328840c83331c7c487873b162e333405f88e909ce2ccc52387011212066440687b113ce14a45d181b7009a25324f3c5590e8606dc4f34ccd899630d428a812d085a059a0ccc8e909ce243c5998a470e762c5c38083830a420662523c649081b331c48843838e860a4c39f41998e762c5c2738b33040624240aec70106aa34443a08607058901964a7873b162e243c694870111d21c7c69284e710a6242c484831106260e241c1838711662ccc43a80bf119e01941408a8904f2057428a84cb09a6307469889110ca2181c324840d03c609a4048819901e228dc4f483550e820b141038ccd148d1036265880d0f621044206826f01660a0c07d8a3713d134ce026811a9a630be436f8504907f020441f4d2f80a2241a696c2d3119d34a669489169a5714242878bc68a0b16e42d984290a09349669288ce9a53142c2898d211a4f1c545e34d259a4a0b4c0b2827d050207dc43180e511d1349607588e8929f233c47482d3043e253a691c191027d34863b78732960f11fc5834d1f8f461ecc07d44f989f21cb268ec05102352c8659081be9a37083c10f8878854b0a941814d198dba16c2674c5ff0d351fee21987fa946f013451b49d581b22752530c6fd14c124e615d89388c7710cc31d4cc199063302540c437150104e6641813886b311041ac4c6f8c0631ba5d6c43717591bbe3778ce892bf10e44af47c188661f024b1c43712c52ca621b8b2882631c440984ba3886e2e8a329c4370ca533e644e89e8825f091c0974bc58dfa2f12530c4bf14c12b761a18adc92970ac44a54a918e0a09c22f8c5f115212c2e37a8b0a955f1bf45574ac18b1e2b020e0c2eb038130d63858c3497d7163c5f54c898dfa33e2339c6190ce51406074850093e732244f949338e3224ca68bc76f0e712e2e46c8b8a90af010c42b43c580860f121e1c04307852d761088b5c9a2b04b40ae833d04c209f2684c971001e34222b1c47708f21e442b14d1383f601022b1c80710260ee42b14d0f8bf20adc1284d0d89ce122a5dcc5810be22ee2685c4430ab934264b88019002e20f231dc6950c75340e0cb84db0a95340636885b299ff12e41f084b28ca7149429086528783010c1e04cfd8a261ce267dc6e1095d33e623f8103097133de2268cf583761572676c44d0ab52a162f88581150933ae22683d499d3149451586c30931339e380873e99c312043714cdf8a12139266cc75f060212e266bc1ad09fa1572669c04507e133463768351199f19ac3a04cc581d62162661c64b03c132ee2738734995b192c4424ca98c9616042f685a899431bb448d4c978c962d5a649c2eb10b131f6220843f0ea918ee3e086930c7531ee11587330dae16e263cc1b9153d319629c871b0eb131760068040989300b41d9489f8a0629e2422c89f108930ce15b8376985b13d454b8c0d0d8627f45a84c138e361bd46094afd887a10fc22086f515fa12e2613c40d10960e3c01f86f513750bc600c8017001e104c1788c70982332341698280981b2a4c3934a47840a081c32886490b4a123c52384791369300e38186490e512fa62478bd98d8e169a276c4ed0a4215625d9c44b0aad1afe2c186be974f19842e34b9f89ce1ce25c8c147029a15725c3c4ed0a42155a3e9c7d30f1d2de614582870b8d285e3b086f3142d2dce38987610e692d263098a2081e7184c0794b458a261cda589c1d3162519ce339859516dd2c9633985950bc12c6e1678a88962707140484aed8c262bb2585c53d0ece1d52571c6770de61d540cb8756958f13040014a9b876e126254ac0d914f12a0e3c688270a6929ae0d2811a94cf208c2994a37836e046a511c4730915286e27a85589407192410289b493d7192c2d349d981a6036c3c144eb89d61c1439549a78e561ca421084eb1019260615a81bb06f9258e293851f13d1252e2fc894a92730acc49c89e90e061ca24afc6650cba27a22fbc44b0bee291210bc217129f01b4140494d823a046c06980fa9297198c34d40f9816a03e24a2c5ed0dda1984513491b8bda2de2476c4e70e55235e36e86d1155d216e17686fb047e0c0a424c20305f1211e39b86d70b6520ee225855a8ff71a4c3e087090e811ede3db85b08f9f1c243e747ed88ea12623f4c35105660dea3f0c64518051f7605e80f88fb319845b187d58e8a1c245d147cf8e1627a23e3c5950dc51f16385873e8f8311445c847bd849a04723dbc039075d1ebe1db85c48c1f112c307869a8f4f06e41bd47a58e2e1cd23c4c73304561b5c2d847758c4216ca34bc707122d0a9615282a70ead0b6640083b8858f0b6416346538772179e401880c8b93171c2e2823301af1e9c1dc4047808e035c08e45c185da0bbc1c6458d81ee03d43c4446385aa118c35944838e4e1c0c382881287f71bbc292873e86bb192c4d8435b8dde12645ec873e86b3) (ReplayFast.packedGroup 6 0x12ca20ec1050605106626e86e2881700cc55c83ae881302ec09a8a0101f510061ca83f284f7156420c855a84130e5c245403591e600d4183890a830b0aec678413d85760dea071c1bb05760df2060c791100d001e00387cb041100d601a88bc811f193c27c40878c9e1cb203cc0eb00da05b201ac90b1a521024071896d0e3e102c38e80c1010e091c01a868b011e0db416f82b70dae1c1c03c843b087e1104394864b12c223641bb837d0e562e242d985b90692066c273875b0efa15d456386291a5a08fc414826f006609ea071c96d1a4a24841a080351a4a248415b843f08820ddc1a4834f1a8e25c2060c34112d901e64b68035087a10fc4798079027a034406080c501c6192c53c896111b2124c4ac8221072a2da209ec07911e602cc09e818512c104f6175813c830b00d44b6860d0862192c4108b370e4e1e44360848301970e742d3407991e6032c4b680790812102c20084e70e4a038c0c2884502d213d44ae81d7068224820c2c50312d9038e204840b0802038c072887f1a8a2112065c96d006a032c46c864b12c20054047840b04de23cc005808708020bac562822101ca01cc13f40cb936625b2046c28f04a101e663e896d006a1024046813f0e0e032c061818512c2192c4e88078830b23cc09ecac511b101e603c89710816023c0468409027e0054137896d0e0e04f401a860d048e10f4220864b14da0d04479892111b235241018ca90b5225942bf86f30bd20c1412140798816023c0468409027e005413780c3019602cc09e896d0e0e00d4306887f025a1b9c47988d9158a258432588210e4e139c6a4820317ee27dc20e848900f206144a68786830b00d460b8431101a1e3c2668bed184a0d5c0c24d49848e09fc0ab80029a8b25b406c8503181925b64b6890a9a8703c4658496d92da34a257ec1ad0ab125b64b68afd1a86242a3e9c7d3046d31160a38c4495fb25b44858afd006a0adc204840b08022e140cd8377067e23cc4228511061204ba57ecafd1a89350e1a48d43087e11046a44d45806a257415b843f088221fc3d383491a8a35263898d478dee1d7a6a2c035056e257443f87a71a870d3c4b84d4183662e1269fc19b1a7b091c0014d3b8a4a278a695c58503e528960fd824292d308743ba403598fa2894220843b12d200d43588d2b11b2257443f896d055a0b4c4908341194934ae4b4843b088200d435886ad0ece25c43b98921055a2ec44b4843b088200d43568773124228941a0896c998f27643cf4c7d92162bf618488f2944b00d44b4843b08821ac4356876f0ec21db44ae897112420ab41a788f30f4e21fc184890a806b34ac01a896d144a10ec22089690eda1acc156890b15fa31f44b84ca38a221ce263ec409081610ec21f8401069e0dec1bb819b0af2144419f8844944b00d469588d9121628944794b89844608444144a2592d225b457e897112ba28941a78309198d2bf637b8c7c944b0b9c4ae836d087a1024047808d010e102c21f8401179e0cfc1a78959108a322465182f906120c1c43f81df0f4e2f441568165139100d647980351215251e5c485e8806b34ec695834100691ebe156837a806b25a44ae87af006a0c1c45e47af8dce2bf43b38970806b1c1c394872b09de25a44ae87070e5628944b884210862251c3d78035061221fa4a3c93108620d3c49a47af8bd618c4317864912c2187c30989470f5e2592512c969087610fc22087670d661d6c1568a249a772b546954d3989ce284269bc27302cd34d627a8d3187322bea696c43d08821b5c36785e89a57242c694cd251241328e107821f10512bf621e843f08821b9437386e90dd625c44b2890b12b21d6c6518afd0dae0c042f44d25860a23ca666c0410605331e4e3887e98fb1c4c3b08c7c99471bdc63e4c818a26142c00c4b6196c2231a608c8f90c0e22c25f8cb4704f92e6e0cd837a9683044c12a4b378c06081c1d089f6965f09dc100829905bd2c5e1568376928b25145fd83b516812c4e5f8837a95e70ffc41b8656948f0e643c08c80944b0d241bb4991842209fa4c4c8fd056e22c22f9c8c1056e260a2f6c5ed0be626242fc898a8be717cc30189908bdb230c46385ed118927de32585ae93cf27dc17c49cf880e2bca4a7c7170e6d253606d87cc89a7034c5cd44b78712000a206c4e7000506662888ca282c701c413e406580ca233c68b81990336075c429890b16260714164838902c61a5c2068d17096e245a206cd170d2e245c141890f11d20c4411088b31222181c5ab8725148e10342ac855d08861acc32c867b0cf2246458b8913175a16040e7c6530b89058e474819910a6242c58981c505920c444678163039e0be43f8806d1821058e0af816304d209da25bcb51121d0e061e184b886b3056425b419991d20c44459831300ca000a0b1c14102c6218c0f780e70635058e07080e506350196696806503ae1dcc69488e91a4a0e2c1898311069221d4459816312322c5c380894f0e82196459b86b30bd6110c232890700a20f54467839912220884698416380ca1dcc0eb838b1a56214c4858675165e2892032cd290e3e3494429890b00ca24643b48d2d02c60e04512819906b2233a0ccc71f084a145426c816700d2233a0b1c76907162c4c33d875b09a6109428a406591d201940aec311116501964748d25129e01944888cc71a61))) (q (q (ReplayFast.packedGroup 6 0x11064278d770dfa0bec0cb84b30dba23343e5820087c717f410181f504a6095c1818233056a0d2446682110e1a23e43a087431416199c1ce8ba281af0c2437e843101fe04ac02c8045078e23c455788d70962361468185b3060623e4116858104aa172c15a82af01ad08a602283c701fe1bf41f18aaf096214746818303045a095415a82af01ae31720e6c01d0b7a018c18480ff1aee22c42fe86fd086211041da8043160223f41148d0b039a02446c38303045a08f42e5838f0afe16044f88a7711f1342e09583e3007a0f7c02c884f047a0c0c14d8d8884530c2400e80ff116217f437e8441076a2c0447e80430b7a018c6bb82031b1604ac0cd81cd1ade024414182290e1a0d3c3a0874306f6196433382ad056a2e8c2798d0b0d6108a647e8043076a22c42fe88f107ba27c430f85810b8a196433382289b1701141f1803d07be094c12b822d055a0c0c6c4c2a90d6135de37e86e11aee12ca6c3c71d054209e44664229840608a45058a5d09060e743c086b3105e1de438f86549adf148464f47cb84da1f2c0388d6e9b0b03fc37e8aaf09621b841c88d0303ea0c0a62ec5eb0b961b046004b018cc21bf42e285cd0d8208b45b1873f06921474580830280c703fc37e83c3155e110425886e10116020c0e18d0302560c0c62e80629b071b045b14d81867e224a00ec30f003935fe3f382bc9aa30bbc6a84d7d8e8233443338ba29af71b0439e85c69af31b8425c8d778a3a35d63868c00803b0c2400e4d6589060a02689c29f1a25354e0788a50803b23ac00e88f69a470ddc1bc82b51641007600e84a112012f561a08c3c94bf0dc42ac401d91d623dc480801d01fe35a200ec01d11ed294e4988bd484f7025c590401d803a240207cc43508ea149452f8a2b0e8a1c24385866b01f210d41bd827b00b60abc1db87e4803b00746b4436b8d9e1cda07cc1a703761f3c3d18bc10f6603e202dc37b04f6156c15a8bd2807b00f402d41f98c3e16ca0fbc70d0e85007600e84bf07861bf4092812703ee1b8417782ed097223346b68a531aee059a0fbcd6d1aea049c092801d097e0f0c46686fd03f207dc18181f503f607f41b541f98db21c540fc436b8e6e1ccc13c80350ef61a9432141f78dfa0d2417d8d2303ee35941b58197032212e46a986dd16853596150829b04f107e625c8a531aa507de0fc81f70e6e00d46b286429aeb35b4092801d097e0f0c6a88127024a1bf46ba88cd1aef01b44274d759ade10ec181808b008135be21d819102cd0076184801c99db14946584b71868a2dc200ec30f00391f6e073884e84cf1b3419b833b0b060d2c3ed8266836306c4676401d91d6007447b4bd59ade0df41bc82b517a935be0cf81af0f1d00762de810d003a0f1c25f88f1120222c447a852508ea35c465883bb1002201c40187b50fba35cc0d381bb1ade24c45d54d738ab209ec27487fe8fbb1c241fd8a2b0c6a0d4c3ee86cc9ae314943f64bab886a2eaa2f3c52514561bbc55985570e121c2c1dd84170bcd35be23a81a706e203e45158bf517821c24406401d803a24046b6c9bd1125357e6af8736955713dc5558d6101aa037410287869ad71e3c5ea82af06f5357e6af8d5b8852356a6b4cbcf11e9007600e89009acf152c25c401d824a0074250c7a9187a23fa00ec127098603fc37d801d0b2e0bb411f885b0692348c37184a10bd2359632c8d638e1a1d02691c0150e2a1c5c6918d52803b049c26180ff0df60074177847f1a9e033c09d80170a2605bc03888cc803b049c086801c80df1ccc39b877b0a26356a00ec8b1003a213c38b8715001e144c037816e9ac30e645938aa49abf2d246ac4d5d834e15623d4c34111fd007647781411ab218445a28d5b0e1a213c47c801d07321cdc273848b154a11e406f8c1b0efe1ea2686cd0d0e6d356e5a483af00722b026acc77b0e65355e1c187e50e7d26f61a789bc9aab05bc01d85130759354e01a81689aa311fc08180cf14a63222218c2ef08fe040c21880ce9a9f1c543e34c7d8b2e31f2015c02b00720fc2654c00f003232a26a6c7190e3600626a5c4e70ab135261778b3685b70b6c35b4d478e36150c3af4d4588521452696c2230b7134a638d85430ea930560738c149a4b08642d94ca9802e2192421c00f002e00644214c9b8d722d42640c65918f502be35680af0d5d31f611f85e480b7016c0484c7b856e183a4d2c6bd13492fc631689e890af17a442b85e0979b186c33b85e2971f19f42ca85e897132f0c44a4b698a16144c5e3440982f610225a3c6e90dd625da59bc47f0dc52c2e00b801a95ff2f3425c4adf801e005c00c884a95b7005c0078019113129f6273812e80cb019448a4a0788aa155a500c6771615274630f878893731d8c3b38996905b006441649518c2218344a849a989f21d643ab854712e319ec048496d878612ba4b2c9870a2222b24b0c73312a525760bf811a92b3150c4dd49218e3232f2485c2b706f923ce35c8ada806b00d464048d9806a2fc245ec03518f50bc601a82f08f1300d43c442c7806a0b1a43fc0351935003e01a800e802f00d400b4829806a29f23e5c035171d006601a80188ebb00d457f471d806a281a27cc0350eb9120e01a8b46888300d456f42c9806a0b22115c035045510fe01a89b8812300d4048443d806a26a221dc16702de136409f443194a6) (ReplayFast.packedGroup 6 0x21ec02d888705e6186444083bf162600c4015816d02de11a40c381de91af0e6446b85ab0d821d0a67ac01d0e7a221430382471106323443e871f1ac221ec02d888705e6186444083bf147e2c4e18e86f918fa35444324a3f843e21c202dc1cf00b51cf600e8a3e80c71a2c00e88830ef60d3c5cf88090e7a2fd424684930d8611d43a08b6319ea220432c8887073a107c1cb888500c621ec2c7886f0c3a2dba39ec8091602034458988850bfe2c245fb848b073a1cf42908ba312be3512589c873140e28fe1238c8d044221c2503ca3f10dd018e580860d056e094458983770d3a0a4432e80630f8120763c98ba3103a281a6acc28f0b8d0f2e249855d023a026c63f83cb08aa01543cd881c9aab144c2858b9699eb1d0467a87428657108431784ef065519a6334880c9a8b0acc5894d0d8e62356c5a44cfb88ee11e409a4bf9873a124a3f4c4f3088e15723eec7e906f61f742948bf899eb14a44af4c378a26142c6544b6b8d86297e25087408f6b1ed4515874101f60a2c5b547b589e61c243e78bb505161ed461b874480c71c2c2908a5f0e850076031801d123133563028a5498bb0cfc4504c1588e612ba513c5ef144d30063028d6097631c343664b018a523572250c37b0aba0a2c250480983760dec050855c8eeb0864404850b0a2632ac3ba8b98937b1c245da47758b221ccc3ba877a902710e421b87449013211c39c86210ef5018e00e8063064b0c54474406380c60c92336c525176511263e0866d0fca210422487928ff7106c40444418cc211023eec95f0f9e1d0239ec7450e861c2c4af44c38c123352031c01d00c6240a250c0a101021fec6bf4063937a018a0e7c5810bde14845058399073a073c3a08b630cce2ec20e7c7090e7a073a037c20718b90086010805280b301642504063979e0074031891706823002031c01d112a0d3c00e890d116601bc26180e900c6204c48986f9077e07dc28e87dd095e0be436e86d9025218646ac4813878e03a438f801d1212016c2908529160224442c0870d177e01f43a08cd10cce2ec41018205040e279c3c8878709ce204c3c7844919e92ec652e8a0b073a2022580c0e9177e233c48a8aab958a088436f81f880c703a400e890d1212241c3088aab122607dc28e80631222235c60a8203076a1f7417c406381d2018c4674aab803a241c48685bd078607dc28e84b101fa1f7417c820317622c023eec6d519f5016e3a187450d861c24385866b0cc2016c0d387dc80df01bc1924121856a06bc1bd406f80de0482114c07f1259048600e890280df0074459806f003a048444a8917068a3002090c06f003a242444a81b309ee23a44f185290a4a243425f89070c2233dc6b58aab1222049400e88cf097e018c56283c3069e1b5409082289763084c5d84d0b90b2087c46840c181820eea681c70119ca257a66ac3991ac22a942458205040e11e43c587ad01bd1f760dd87930f9e2ed42ab84170915130e00e88e880df01bc192c01d121d0c661ce8ab3084216ba094c5e50bbe07d419240f9813e2c82031cac50db6018a037c01d1206007445980f90b7a00740868129092a149426183c706320d4c1a8890908ea29446b883bb1756200440381bb0f6a01ba18cc129092a130c18c80f88bcf087c17c4319878e16f4179cd71145610d41dd87090e16179c40084f30ffd04a61a780f9003a0c643ee801d19aa24341798129024e049425f88cf0fe213640368d5499ab0bcc17482eb0dbe04a40938125003a335425f861514ee212a66ac6db19aa30f41bb82b715821dec399899699ab0ba417586db119e018c26c834110f11f7600e87dd063131761d085aa98af007c3e64c1587320f341e885530a9e0dec1268d6089b301b40b78167007613646a24849868223923eec125121a12fc4838cd512220e6430889090fba212446bc5290a420e642d58d610d82160c27985510e821ffc1bd82c5056a1e7a3eec7430d8221242d540f9803a244c00e80f912051bbe56b855881f300743ee810d069e22cc2928a2b0dde1b0c07c849a8fbb0074489801d0fba241c25f890c8fbb00740908125078e130c1e18903003a0c643ee8c150daa235a60acd7911ad300661e89168fbb007418c87dd0daa33525d8c22510c51f761a787dc96032ee448848d792220e644248a0a8fbb3354114c6e1045212e23e5c4770a69170e2e1869a803b0074184890089db069c62b44a18752088c60a44418b8e1b045fd401d861e00721f1c00f075d0f7e2c8864284531c3440541cd856e2ec200ec30911ee0c2400e412b82fe126a00ec8eb061200746b4406f8fba35ca00ec01d0941018e0958732803b35b407f86fd00c6007447d870d069e1d0c28e84b3163a073423988ef00de23e41cc8d0c839b1b6437f84b30a3a3002095cd5f0ef5018e031811f861223da031c30911d6018c08f80d106120074386834f179e1d0c47a851d0dfa12cc23986d9152e123456b88fe80c7018c06bc30911d5022628d8b9680c72f3c18488f50612007437e80ff11e222c42fe8063112606cc27b89e309da157428e84b3096211cc1da848d0916035406e8417153a172c2e282310cce26d2031c01d061203fc6bb88b10bfa23c437e84310b7a018c0e6808902e2070c095804500b2213c11480d7076a0f7c58088fd07c61104181822d04aa173415686590d61)) (q (ReplayFast.packedGroup 6 0xdec38a8717055a21fa014c1e317ea21f41018809092612341ca802908f22c8c3c18787110a1e7c1ce8668873f034443e89fb036613dc0908029170a2c0424688891ad611e41cf8787040a221201ac165006a09b413f45ad8b5a22aa3f5c917060e2322019c033075d0dae39d836d06d51f560af82808f772b1436f89ca8863036c63a442588fe040c259436b803a00ac212836b069e10c22d6c0eb10f110c612384310372160c38084f507f31d0c290843707f1160e183891686d70d3c1b5454f80a2184412b44a18c921c9a224c6510e4d0dae00e802b086206e4250844909ee0daa250c8c911761c0427a87430a420fe2224c4490f4e0ad4157870d0e860dac27987ba889306e422488c911761c045ab87430c9e14840c3444983722e12218cad51115109656a88fe87f32c0452f42a3967a10b4212805b85462722015c02b17c2016a031cb4f1525016e031890f069e018c02d88dd0e1a0c1c46088a30056007438f87410e860f2c1bd819b036a068c097850b0a262b6c1e785eb128216444e543cf84ae0b1408a8a8087971c343a086590e860c1c460871f055a17cc15a82af079603446208a8087972374386830711820b9c17c8a1f158a302410f89411132253405983cb12e611d4297807512790f2e37e8d51086213241f083db0d61073e07281ce84b7204c3ba41cf81d6006a031c34f039e00ac0dc806306d635bc40984f709e6061c45440638d1600ac0dc837b003a073c0ee805b0e3e0dac27384f709e61c343a187410a9e0a2c5e887bb00c6096c52b88a50c0a2f2a0e7c02b039e1dec5cf836b83721564292855d160220246b7837b10261c343a0869309420a2c6b588030f620dac02883ca86d7204c3cf88d707f2105c22483b90fa9073e02d81cf06d600ac1e7825b83720dec156881309ce091c345870d0e861d042948659051626bc52b811d01a21cdc36d87170e2a0be410a825b11aa2e2c22d86b0879f00ac02d81cf06d6139c03182470d1600741e384c903720dec409870d0e8628ac3a0851d0a52153c14589af14ae047408d848901e20f541e78605076a12c44ba436b8056073c1b582470d1620240dc855d160235bc40988d7082e2dac245436b805606e40e78cf71602204c123868b0eea0dea0e7c02b0372016c38f801d0b0622ec1bd836b117216b42738b930a3a14a429288bf0fd6295c4b6811b0e6e230c07886d9039e290c46247eb91761a2c3bac70d0fd626ba2d6c8b906f60ab46b788bb0d162c042ae88090886235c20b841b09161b0c36387410b5a1964461861f0d610dae01581b90b0635bc345801d078e13243ba84e7172614742948525117e0dec45d870d0e6e0dac3a086d9051612cc4d780f114ae046a5c9c4e70e861bfc39b477591761dd24dec6091ac1235e22a8817102a1ffc3ce870919dd160e01581b918c205041bd82af056a160c27988d7178a14a43c989bd0d161eee3a081b918c214a43d187bb0f1e1ec43cf85251ade2e8c6be863500fa04d45c982e301f6276408b496d8e6e2f8c36b86d90d9e1c5c4b6861f0a36272c5c5496d899223544a480f312d92f16630868b0ab6115440a8c1d0f392ede31689c891af00ac2c181f70a9e01443088c7909120f522c1c1b906f60ad41578d6f18c21a2c58085590aba1e3c3ce879f0a4a200c40a870d0b0611541dc83f9082e1f5422487408fbb08c44ec47d58bfa124c24589d90d8e2a2a2c1c1b906f61c343a0805103720ad4157878f0f6214941e5cbad0c6a01f464e405b91ee00ac0dc8d6f11e2016c47e87e9069e061e1bd82bb0fb9016e47b802b00b606e4345818711260364179c4f713f6047401183ca830f23dc015805b116206e42c1834f116223bc311868b11ee23c438f87d509ce061c47c88d711f60bcc47a870d0e6e1d0436b8cb891af35bc52e81cf0ab61d1431787fa8fab23dc6b788f10eeb2c043868a5e8b0723dc4788775030e23e41cc86050b562aa42c2858301b6034c5db4775980223e40c3c7751199016e01588f703721f540c380d1153e0474477834f170a23f447b8bc509e6139c38f87a7049e1cdc36b8cab00b6146c47c47d5837223c406c84f7035234ec08b84d3160235ac3d880fa80b723c43d388d700b60abc15a88ef05e623ec47a861916de19643ea8740830f224c47b802b037200745e284e719ea091c38f82ad119a1cdc38a8cab17a201c40b689c9030e02140ef4bc5848e06e42698bc5131233d61a7837a978b0d3c589c68b03721564292855d08862c0447887a710120ab41578d6b0f3e1ec438687410cb21ac407d85eb03722ab408d89d900a2306c51fc9f111dd07e6397812e805700ac0fc4a07947a21ba0fcc01d140d018e10e8621108d00ae1a7802b01a2091c00e888300c62224439887d0e3e28fc27384f710da14040fc8885175221ec02d888705e6186444086f9077e31f418e41f991061cdc10985930db21bfc38b831d158207e451584c907862f144404a3f81a22fd4444887d0e3e2024249848d0d861b1c3a0839f110a181c6b0805b073a16a416287e58c5e1f921cfc0d1091a1b0c3a18493072a2c0443e859d1692221c6be8cd1072e31fc1cf855d185206cc0f1850110d900ae00e8063111221cc1a7802a8e7b28fc43240318dfa10c2015c247003a220c43e871f191a1cf4442860719ea139c27b886d11ae) (q (ReplayFast.packedGroup 6 0x1f941a7891b06f60c24458860d0d1601240018b4f1126144438687e512361c7c2a6834f10260f3c60b8741184a197407c827b0d3a095c0f288310fa21fdc5af865717c62bac20a8b9896bf081c2d0807d0f052d5647a88fb11de03fc58e4b4f8fca0c3c3f2833f069e0ddc48dc68b061226223f2c0030d160d3c024891b10da144438f87e5169d22661bc8377013a22625a7c86f167b2f4415b8b9a92370cfc1a787a79866246a2b1c4750ac510ce21987a6964318145aa4b1384222c8a206c6e708192076617881c8ac71af42b140638e02018a580cc611ae512de12384b6958f091c5634a6b81ee29aa07cc43301f120b63b6882c91af1db446b47fb88661fea220c6ed088126a637b89a895e71ae46bd410185de040210dc6f104352a163788a8491e70d144794aeb8a16253a070c0e901c1109637e842495931bd46a34ab78dea34a252fc6f3171d289637d8c7c853f0a7c51247f185ce1fc21e7cd83079d295e47c88fb1497163c69249358c1a21ba248c6c70921246e43787e5860e21ca3edc60d04a9114e34c869b0836114a3e4c03f020a02423dac1af06f917b6031874318821032024c5ed11fe012448b453188ee14c2024c30700911dde0d580d9022d17b62f689670092091c1a7834106571c043a080030a9a0cac1bb828b12690cae3808aeb0e820ddc1bc852f065519a66208c3b13d104f60da813c8bdb0d3c1a087010e821f6c39440638e121c2c031440d8e821d0c3328a8080c71b0c03143cf8cc2171c3a2869b046605e407c41e1800615340e640498092265c0f0834f079e19946b143cf919225ac1a7820b131a0adc1bd81b5034606ac08688ff000615341b688e504421c34646874301a22a02105c60d056e0dec0da81a30356000c2a6870d0e821d0c3328a81079e00ac10289d883c3295c024c5ed0e020124463834115de24c40f084ff09de0d3c3f28740839b19a43a140498e020db40e6810d041622c467288af081a088464680d1069e0d043a18c3b0091103638088c3068229b2105c1cd0e0217b4001854d0eee183460f820b170a1d043a18665036a068c15b802b1a0630ec08a835383ca2762105c60d0b3a0adc1a88353081a0dc421887b504aa095c0f2820b0f9208da3dac70119ca0adc02680510f4e35ac34e869b0ff21c94653848b08ee340a206c10d12162bbc0cd840c8eef1cec1b68777069e1c0467282b70c1a307c0018b850e821d0c1bb819b034606d432e86650a3a1ed432587250d1a308441a8b2908ee30ec3fc8a59091604541e98ca6839b073452588b08f6b2ccc34e84e7175d17b6001854d0bda167448d8a5f119225ac4cb88ff0bf20adc330869b0d32106c3da87090e162bca54dc82f0cad1ed633085f9056e1a6434d841b021a0db45b18bfb19a20d4c3d387b503ca080c54d8371156e323254dccf302fa331c5404a5f8b3a1c0452f896706821ca454d862f19152a6e380872915de10842778d1094bf1c041a78b62839b0d040e64a57911628ee47f8a2b8612245a48dcbbf11fa2224300c309122917b63008a2b0b7a17b4001854d119225ac4c68997056e19844a6891b17de1a6c34c82330462106c51d870b101a1ffc65f87870056332c3da4a3b88362d8c5fd83530f6a169465f8477099a122a515c7011456231c4b3898b19a20d0451d444989fe112251dc7010e522bbc6798c030ca213bc5af4a2b86821c0466188c30e5230cc577890b0c8e193c1a8835309de06d461046018c02245c2de85ed122224543808661198628ac1b787409457192c4ef46018c02222c18488fe8c030d043808a2b0c020c245368884945723f44b0c3091111180653688f880930de43a081a3036a257a015c1a30055001e1cc860107aa169c5f480490b0a034c00346338b5618cc63943e384422504399843f0b721c5438b83e2905b1c7c4b087150e2e250400b800f1059275e4a0873312db1c5438b88449283143439c48d794921ce42868b80913305e4590483583462dfa418c1e519c516b645580e50b591f6e34783768f7b080c01485a90b5e02cc2c283a1127d1ed62fc82b71a1e095c11987a7809a0144564466992620de40bc8d228203040409b80ce8aa32f6424844858eda188421f85b081c303843ed43f98e021d021e5c07d13690e7e25e8b3886d70d144eb421b88ea2a6a104c47504122ca2014c029042a083410d8830805322bc10f820f1069000e0148003118223dc183890e8657027414589ae805706d43cf400386da1cec00e802911060d3c12388f711ba0cac4c2802b17c2080c4518c8d063a33741e5803506f6066c001432b86da1cec00e802911060d3c380874106822bbc62c893119e60cac3944187842628ea014c73b06da00741b5802910e60e7c1a781b9030e034c06d83f9000e12140f481eb17610e7e1b6873b003a00a443981b911e20dac123834f06f6262412682b5023a046c0698b13183a1ed2014c55106d62f541a78029073e1fac0dc820305f21b6c56b83f88aa30d3c014839f01a2061e409818687f31c341fc4187837235bc1bd811d14ae1544279870d030e1d0c294825a8aa32a4c1fc439f86d60d3c014836d0e7600741018247191a03440dc87bd0f4d00a61b6873b003a281c1b6873b003a0dac1018bd51116091c1a78c8d073e21b428080d10e1a30743a1874110e200a427385510e6e) (ReplayFast.packedGroup 6 0x2534386834f0e8614743a0865910d225ac4248049033e000c1b6810d0b5a32341018d1b043e0b1405982eb07c6066c0ea81c706f6018424182b5122e10344a98465067205b42b686b2867301c41d98338881b0e6402883d10236125c5f68d1e87c702cc10188c90c0e1c344b586e717a2059c27385090a1e09cc00b862d166a033c48b810312f611d418c8ab30a560e64634439f80ba02c219cc4650d621acc30c856f07de10941e242bd82f21afc2d58a030b4d067e19f86e70006001c3d48147828e23f20a2c19f028a1ea20d7c34511fd05160cf81af067e1b9c02482090c420512104c84905a21eec1a085ac835f0cfc0cf8849048e1b9c0cf804906da04340798221191a034435581ae83c3066c54f41af8dce000c2a6834f0e1a0d043a1899318823344540419f867e001c3738003033e23f40d788c71152144410e88e313ce10340e741af867e1b9c001819f000e0434454851117c6091c38f836d025e0d3c0cd88e306f6088457582ad191a21fc0e7419f8eda1ce42888be113ad05ee18a814586822322019c42b0065050e003812102f6067c47e834f06ee0de415688e3044209e4130870d149e0ce43658145028612320cfcbaf024207840d7876d0c020f8c1a7843f033e05ec0e686e7126214c41bb82ad105a1edc30983c30e1a1d043a186590a3a1acc22f88e10cce233c1cf82bd1716236c38a820909ce17b23dbcbdb090918061a786e702f6067c0d7812103c22ebc3b681cd11de1c343a08743126214c41bb86590a3a0ab435786b30c26117c1e188fb1956199c2f688e909ce0e7c10488f4890b1edc2d941af83c207340038121175e06bc30088fc833f073400387c302f60784373800702422ebc24288bb069e067a242c76d045612123e1c8c70eeb0c5447e41af8eda27420bdc17b000e2ebc2a6834f0e1a06ba0f0c1cd14762dc43ba834f03c11dd65d7854d069e1dd20f0c7010f861c0437381e08f871b9c60f47758e02001c5b881ae839b001c5d78889039a235c52041cd800e22245d788d703990af638b85070bd9073643e8baf0a9a222c5cf834f039906be37382bc833f0ddc1bc81af033e1dd20a3c76d028d0cae463876d1946223a0a5c8fb077e23d2090c34f0242052a124c76d1945052e5d7814b000e24543b689410e72141c6938a4882f313bc683414b8296204c2a6832b122d052e5b8891682431f0c090830911f104863e18179069e2ebc5df812106120c3c45841218eda048418481479946224a090c30916b61db4409854d0dce23bc1cc814702960cfc15783990242181c003837914a6067c4018249077a0f341e88947049a106c590424987322a9c0a48ab28297091c2de86270491051e1bb837b028e052c2494b5b867e1194260876d06ee0de4156819b0af614743a286590d65092615685810c0e2ee41248b5b0d5d2efe00387c3061223f23e1c179175e001c46b888882f32efc0bc834f175e1534184881311fe1ea40e642bd8e820ddc1bc828b013a309415e87c3037d2efe0bc830916e223fa195c341039b1c043738007039a0caa5d8c011001221925d7c6e700052e7e5b8888a9737307c3ff8c4d1aad2e4e10a831c971f13fc6884b7f877e264a5b5c01b041e238a525cbdf0231251e3ce881508ad211e31787b58b0e1712349c5a507a11a4622f8cda8cbb16442d945ed8eda1cc2298c2b50f69082e2c78613158216c451281f780720e320bdc6e71262000c2a6834f03ed05e64458179068221f43738007069e0caa0bcc6e706821c041b5887d000615341a781cc819719442d34007869e082c525871f02f2043434588f10e1a1b9c0018b630a9a23ec60b87410e8604f45f08659112617b4288817b000e068c015879313b220ac47486fb0476278447c807508ea14c2003c68b02f20434525871f04160d3c373800317c2224c288817b048e1c343a0865d0cb204f43a18c1716c623ec1bd868f0d261a4446687e511f2001c47788e90a3a1bec11d8947019505ee4c48b9b17a102ee0bd80bb1a3d082e3738a4b0416211c1a785ed01a2000c5b582ad060e225446782150382287c10b886296d703441a7830706f6066c4678895042a070450f851102de01b4431420b908e1b9c0bc80030416292c38f810d06da22ec4478511069e1c3460b8bd1027a17b43a087430336034406980db0cba0dec646868f0d22080c4578221118616bc59087bd16120e742968c68908f2f840bc45ed82f21b9c09e881300061534525871f0bd907fe32081ff0b35103610a8be315d6211c12e887e8417292c0bc810d056e082c3738003069e0dec0cd840d0a2234f2206c179056e0dec0d5889484171b9c1738179056e292c38f810d000615341a78b85033606ac0d181b510260ddc69e85111472082c38688a5081a03445624947877e12ec4a34b5f95ea046c028804d17552d3e01b82f894af003c00c8c7094971a2c48dc6e7009105e63738178879f00f41f7417982f20f3c192891a82f30f3c0bc88b292370f3c43a4179856e246c1e780030a9a1a2c1a78049112a242443a85110c1a1c343a18c1706f605e4474827b01d2095c10189e692370f3c1a78875067e0ddc15b8325116515461ce864d0aa1215e48d88cc8fcb185c52543cf8fca0c3c1e740cb93c223e447a8857165215fc065491b8bd617d42ff8a5683ef204c44c81f6879f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xecc1a5834d0a5e096419c88fc84b31c6c38c8b990db6214437b87670bda179c47a851d0a821d3465880f106060c7c12c82c70d5d14be03f889282ff05fc0c18cb08767021c1d988fd11e214bc1be8a910cfe01243ff834b005514be04388fd05120d3404388f106710ece043885106561bdc1a48767073e319451887590eae020c23588f50a3a19dc33a826b196223ec5cc817f076e23bc1d9837d13b6066c449850f00d628a41458ac711610ece04982ad051204cc30f89368657021c474413391e201e447c408780060ecc19586ff010e14bc09980868a5f0d041a5834d060e043439584e706b234f41f1c19b12150d6645d833882670d041a5834d12120ce2043c08706b20d2c1a6852e810f0cac0868691010e0d041a5834d02660504300850f07c60c1c1be8d3f118d180638c871b001e3534585413380fe22a2043c32b0db60d240018b3b0e321c6c36b834106960d341838087001e2ffc6a68017071a1fcc6798079108604cc5c540878682021c18387670db6000c59d86ff0dae043420a845f0ada1edc679807f15221cac67c84e71806224445286010a36131c2b946018ece15043a686008f6f01fc447456d88be0d0418387670db6000c59d87190d9e043428785e70a3a15043a6856d060603c465888bf1a7a066c35982ad06f915b6287845f150e058c4578d3d087a0a6435940878ece1b6c0018b3b0e321c6c37f853d0eb619ec33b83810f92021c049846b060e15b43b3853d0eb619dc1c080f1010e196424a86ff082a17b444e888f114e1ba42fe872915221cac67c84e70c6215e42e4819b1a3915b642288ed0ad91a4648a832b0e321c6c1a48767178e214c22f807f112a179c2a0874d119e180624186b28bdb1d9c29e875b0bce19dc01f83808bcf117c287856c82c7120c0b1458393b204d41328c988adb1d6c2bc867b087914ee21e850f13890e0629e86cf0db228bc1c0432b80060cac1d9c34b069a2464001810d11ce1c1c1a0872b09ce0ecc1be819b1a7a14c618388ca876701fc456870706821cac27382e712de0ab418388cb056a34f403c83b3131d0cae1a4832b06960d34124852f8e0e0d04086807f0e56139c27a843506fa066c69e843f860e230221ac8dd1146256c17382ad060e230415a8d3d00f225fc60487d5158909263838341021a092421f819b036a14bc548872b0cfe01242738d3d086914be0cd810d0e56139c69e8497860e231a21fc34106fa09243838341021a01fc548872b0e52139c27f83e30576242c3238435860e22ec4f443e3855a0b9c4b388a911c60c1c46382b51a7a01e44c583b3958a08843ea42498e0e0d0437b82e700062cec0868767073e28c43ac875718ca147433b8675168e01fc39584e7076609241be819b1a7a24ec26383e3081b0c1c44743e3833611ac173800316760f8c658810f140a0c1c1ca88af0d222ffa1f1c08315be22fc035828a876710d43f68956849311ac049824903aa029445088a7108a01e410d842f114a0e9444d424981261a2c12442a58dee1d6428e85411962024407882a4873f1d9c3ac87570a8225c2195c32b06b32b54487432b86920db4086839f06820d2c1a6807f1212225419c8915119e0cac36a831d021722544298215059e2c6c17c81c104f20a041ac81ef021609b4134815f00d2006429d809086571d9c3ac87570a820caa1cfc34914621d9c1a0834b069a242448a833980922a4433f893919e227a2195c8530cf619d42418b2b01210a2e163839e84d71bac3f6425b81d6179a0cfc10f02261834525414581d631c204ec0eb044a0be2043c36b0d86275203cca91180627a427f86510e59012627f80868007096c02486e7069e0de40d181ab06ee027403c819f0006153438687410e860a2c0a288350056034c06d87870f720b8c5ca833684b70124373834f06f2068c0cd8377013a01e40cf8007021a1c04577874109ce0a2c124cd3d135d067e60f870112d5056e35f85aa80f301243738079069e0ddc003824706f202740d1825a828b204c0a24157800e238a0a2c6e700c62a043a1407980921b9c00180070e3e04341a78be106f2066c5e885110a1a22a44b68a4880930cfc3738003000e0124454834111561db44eb4049833e05143738003000e0db408680490e3e1444124898b12ce0d3c38687410e86238c28e815701a2287c03c815b0406085410f8bd1118e2d8400d8c1b16620b1406380cd13b20ad43cf87370e7214bc367856f096625e20adc15b191901e650f807902da006c03887370e2a1c5c00b4157800e1b9c001819f009209240ab815b860e24520abc6e700060124288871f021a2f440cd81170a9a001c19586ab0492259c1a7806317da1d0c1bd82af150101260cf81450dce000c003810d009221241a0898d10d20d3c3868339025a056c1018d1b042a04ec09b88c90906181c4a683b31a7a055c21e827d04c209ac19e8cbd0d92117c5de842e876704ec059850f1a2a005c36482e3169618b42d58791073a20e432a415b82b60d042c1819e82b70ce41a0819f06da0434464815b1a7a0554646415b8672067c1b6810d02b6323219cc19f06720d042c143398dce0d0443488490092067c001836d021a232419c820f076634f40e3843d090609a413b815f19190ece10785090a1e0064136827f02ca323219cc6e7028a0d044c688c90c0e) (ReplayFast.packedGroup 6 0x350c1738303060e0102319c98313c622a221bc4750ec232145e188a883e3000c0cfc7850ec61cca088c58305ce0d240018b3b0dee1bac3c2847506da04340a087d50c0205fc0888185033e32c40f881b9194a1fa4556890b0512258c06880d301b61c3c1838c8d127e01d460341f1886e07c20cfc18502fe0b9c001878506920db40868307033e06e46528c610fd2242c45782890f3e093c0688c8d158a080c46185ff17ee17ce4b18b00849f2b5c53c419f91820c7c2f9819e82231bac00187d506921e142c186f705ce2cec300817f12ce260c0dc837d051204446588aad0236147404c875f060e1e7c32c88c713b2092c5af824f0b12171a088c0030faa1e1437b82e71676180437589830372259c23a836d021a03c41818307045a231c21889810b1a238c3c981e3039e3234562820313162d8412980750222313a2c1c4cf0ec6160c23a8b89121d160e267852f030a05fc3b18909121e06e4652890b119e0ab414488b30f3e08542d682f90b06034407a8aac8b5b085c3f845838382096c17c886301a2078c08e8a0500461e0a299cb45066114be3b08914899f000c209c7850e650cee28e85490ab2063453e4331882614ba020c041065700540fe86e309b61202022c08108ea021c1a488ff0dd6038c37b804502fe0cc43bb8cb1067606e4195433b830a021c4b581f1810e000c1a5879f0f262a044ec882b05c614cc38884cf0d9a07c419d433185ce03c418187eb045a0adc485860d168109d632c867716ee264a022c087008a1bfc38d8719197a0cc44558777082a0d341a5808712d61fac06c81ab0dd611d4355879f0fde09d40238a05074601d42c64331808a1c64043871b197a10541a6834b0dfe038c37b896b069205040b1898503720df41988cb1022e046c28f80d3013227a43cf87b90b05058e38c871b197a265c37b86eb10d226e42f3851d0a82354c173886906062a1c0b188e4808b021c4cb80e30dd621a423a8349008a22ac2d68bc3130916b617386f7092a0e7c4dc80850eb21d5c632851d0cee126c0788303060e18ca022c087132e038c17386f70dd612541a4810d0516261426281b906fa0cc46588af5023614741da80450eb21d7c34f86a30cee0fd44c983b712a50cc614481b902820b9c375808712d611d41a480f106061fac1168981086223942c681e305c616b417c8ac50406263403a83311a550a2e4cb86f710d212541cf89b9010a020c0ea846b0eb21d5c632851d0cea19dc65e850f00d624ec263828b196203c41818633808207f400a8ce081c7021c48b40818692020407188f5121a18cc4bc8813114206ac3f948138c6625e400187d512e606e43f9c90b060e22fa3eac763033118ce173800316761bdc3c287610eb21d5c28e86750c02228431989e312e518ce3b08c6515be0aee2868a1881c7000c0408785069a0d2c1a48a33057623c447b81b90c66242c071879310561eee56b86919382156426985351a3e1eec5fa46338692000c3c28a3311ee06e437a88fd06e71d8412c42bb8692000c3c28a330dea0d341a58087021a18cc34882e716760aec0cd81b906e62f244ad802b060e23045e8860d09ce134c46e82c712fe0d1c3c187c3840a079460781150f6f11dc24642c784422b140e0803502890aee1a4869105ce000c59d87851466242c18388bb063e0aec163888e8577242c45d86f500061e143db84e70a26142c4e0852f0c5a0df415d84d30fd2156468f86690f77046c06d89d28f6f000c62d469180061e14519890f12121a4444a82c781b206e45618117057602ec16346919466243c0dc890b11661a443f8837d119e0ab410b46919466243c0dc890b1166214c39b8b6906fa233c156825b042a09e40e0826d081d18ce00187850c6606e428c463386920d2c19c830705ce000c59d87851466021c1b6810d0c6607745e884e706720c1c00187850e661d844b388a9118e0364355815101761dda319c2e70dea180431986418a161cda319cb4505ce1bd4297837d0c82238c081825b0c661cda320c2ad11c6096c39b863301ca11fc37180cf0c822c7a319c8e3081e2dac01a8a1e8c031d845a28b730eae2cfc33a852f802e295a28ccc850e650ce6001878514661bd448a890f0ec206e412c4081810e043447f897b122e020438d8719197a0ce418388c90a32242a19cc087122e1c6c38c8cbd021a0c1c19c8519833606ac0dc8bd111560e0628789848673021c4cb871b0e3232f436c82e70dea21a41a4836d021a0df415688e5067214640a0835300e221fc2d681030202236454383028673265c38d8719197a14f42f689b90eb622ac33b80d914ea0e02040c08711fe0d341a5833903720cac1a5834d067206e42a68087122e0db4086830706fa020428cc1dd0a322f42040c0871192245c173897b0dea25ac1a6834b06920ab415a80810f3e239441b8353016603940818d1f158a0c0c4c6822d0c0e045c4ec82e3104208141d9c5850c6607ca1a9cd1b05ce096c17c887901a229d437a830310b6344c13c43398692021c4bd86f5130a14f43af8659146226e448b896b021a0cac0cd81b506e600ac3ce8815060e23245e8860d09ce134c2298d1f00a20d4c53f432b92161faa18fc90b11810b1e27b815084b31d6428e8d4b0e71021e00180871202021c12c8ad511ed09661a0808711e20cac1a4836d021a)) (q (ReplayFast.packedGroup 6 0xd2c1a68a3917a2227445188a9111e139c3f4832d0ab215744e0851d08a2226c21884d30ebe1e7c3c9878f1a3e1e1c32c87f71056045c0f186990a6a034426583fd08ee0be428b865700ea087c20186e908fe040c52188a683df061401181cf867e22520c2c0030692008c02280a50f0a0dc41b7836d021a0504191832106960d340c286df0daa0ba417582e70fe207bc467890d10a62424487821f191a0ce412385ad0d160b04166825d032602444e5854712221d7c32c80e30d321e4c322882b176a1a420c2c0030f0a0d240c286f7167618040e7895712e625e446d8b45060e096c45f832d0862038c3cf81fd05f2287c5628203109625d412880b3181e08b43c184cb060608c419880c91a9e25da0fec9790fd2255c37b80d101ca045c5fa8c7101e227a4181885b0c5a0cac11e86850ebd073e001818516761bdc3c28307039e0cb4641833b0fd2038c3cf835307922d1412d81fd05f2287c101827518e107f637b80d101ca045c5fa8c7101e21ffc181862d03fa304c19843c98dee0c1c1968ab500a2320c3cf88d507920be41018251045a0c0c0788103022e27640f1823118e2238404e83bf11be297c60784cb0a650f26218879f0fd2034407580e5022e2fd463880f10ffe078c42d8c2911c21604374865b0b910d4e641879310561e143dd433b99061e141838b3b0dee230446e8431156a2d1402680510f3a1e4c40a884108a6196456483310c5a19c439b84e7058e134c4bf893d040a08c4695432d8bea183430585ff118a22e446180a3115d073e3c283070dee2cec300851912ce231c471825b01de10c455a804d00a21e743c988151056073c17c820316d609d6128810315b1073e06881cf022e2fd40f18c2b04b314d45e08bfc81df18442fe860701dd0616001878506da0434467890d10a6243c37a8601122a038c0c2820997260be20c2c9090f2620ac08680d1022e347c18e8001048e06120c9c9150bd6267c306899d0b1e34944594185823a2fd44e985351075038e2288ad70ab902963c287631466066462e404580460dc41b7808706920db44b588ff008a125423a80a50dae1b6c36786ff0e361c644248cbd06420cfc1a5834d082a22ac48b80710dd61fac36680e3130a06140c989970efa18343ad8ab50cb2013434c879f0c6217ca0c9c371010e0cfc3f5843108ea0c8437586cd122e0d341a5896b06de0d240f88ab500a201344a9851b131a01d42c0858d16bd061628e85490ab2064c0c684e702d5038e043871b0e3232f448b8415069a0d2c36786db12d60d24001854d02c6183455a804d08661e743c9869b0d3a20bc42086350ce2160432b40a5808a021c47f8023010e1bac23a80a5130a2f0c24a837106920db408680e30dee0b9c19383210d9a1fac2bf86e302221d643af877d0cee1a7c10489930b022632088c4db0675029604380810a9a021c375817f08ea25ac1b8836f0692000c08680e30dee0b9c145832706420d2c36687eb0c1a2ad4028804d0f3a1e4c40a884108a6196431a875f0ce214742df826a808b021c47f896b00460dc41b7834900060db4086897b0dea011436d871b0e32212465e833f06960d3420a88ab122e01c43f58307014a26140c281110efa1a2c0f88ab500a201343ce8793102a20ac22a8b7c83e317ac3038209131906161b8808710921b6c19f88ab0fd61b5c38c871b197a10c41a4836f06960d3448b80a5130a096c20a86ff12d619643a68185132e183c306869b0d32254c22887930f3e07c44c68645176a2c0426986690f06078c60d88790dd22dfc64441f1844227e20c2c849197a22ac03886f510d219ec33b89c913261a8424186e90bfa0824082898d060608b413a4111930a1d6c28e85470ab2139c5e881df015602144e440a58db60c1c12d87190e3632f437a8869021a14f42f6850f132e2f44306843d156a01444a984bb084a346c43c8269134501160438023008a020619f88aa808b021c4bd88ff0046011437a837106de021c1a4836d01c60b9c18388c901021a2c306877d0a9a14f43af8659156a1a6c34c841b06960d34219408185ce0c1c0a086f5132e26e44c28849010219dc34f86a50cea08241a9801508fe166c371408185ce0c1c46486f510d21d7c28e854709060d4c2ad81030382110c18182030d6208b44a14045810e23fc0118349010e25ec37a87570eb2151c28e8a31130a21a41b8836f06da043402280e3060e15642ad84e709d221245e8834b069a11c40ef80a50f8202145db40458692021c4bd86f50eae19643ac85470a861474518898512d621a44cb86770cf619d44c98091197a1ba404984150ab2156c27480e305ce0c1c46485fd156a014422a8819102e200c3ff83b90f69008e001808108ea01143c2811111e2008c47b81b902fe0df41448bc3112607c43b088fd030a1fa43cf825912c60c7e31682bb968a19045cc4259851205fc375847504d615642ad883b160213a45d5870f0b0e1b34196863a83e323a437b878506920962011c081008a044447486f711e2000c3c283490ec631943ac87570a3a1f54449802303e223f2011c6eb08ea036409581ab030a09ac4ed8289023a28141e480231216274a0f8c7630cea0aec5cc411188ea160c088804103e22f244858307063e2f0c44740418dee000c3c28495069207c421b87590eae14743198a170cf6) (ReplayFast.packedGroup 6 0x1e445280f304422b1404a8279050200bc03980a701da02145868abe8053000408680290ece021c619804310ce080401f4043800204340cc403f810e3164629824880530004086803f008607740148c3310ce08061b2843d02fb34e469e402986ca0d9c13384f9087a00a410b871b0e3204ee1838bfe80531bdc29e875506ca0d9c17384f9087a085c10083310d0a11f4284817d18262b8460c85790276163c1c980a7015200a41d680eb00750806173863f0c7a1b8c23f802905f20bec1008144842f101403541dd800204345188087033306645328d3c83331bfc4764087860e22ec0cc88c680870c1c4bc8c33117d00fe17386f7000204340ee8365042e00fc42f84f9087a14ec4e28509010e1c6456f403f8dee093c008803f0012004c0218c2709721b64532808684e30b9c1278267860e2132127c3650dee13e421e89c509ce142404386ff0e55085e1b2853d10be10f4383830703de22fa0eec2e70dee000c0868b3b18ca07743ad85e70eb219d433d86ff087a0c1c5ff81ef91da34f20eec6f718ca0b9c0018b3b0a7a15040ee8757073e19d40ea806b15bd077638c856d15bd01ae287806b1719073e3838001066e09c420441518e32021a085c91702a21254000810d06f20ddc0cd81a3036a06e4156890910a622544878023122a233c3b386970e56139c69e88b3135e085410b828305021fc4034810b0122065c65784c70aed054648b81510002271c484890f0ece24540ccc00103270ddc62c802282a3054448b417f8dea28c463285ed1241054600089c7121e1c1c1b6810d02a21b5c38d871903261d3c3a88853112a2f1c0bf803108be1c74359419382a21c6438d86d70e0e0db4086890d10a622545e3853d0bce05fe48a8a6d1222233c1108a890b66097418e41518e0e00041b68151121a242442988950dea14f43aa82a906d210f40b8819506ee1cac01184e7122a3064500867500620f0c4dd8bc682fb11f466f415380020de20a8ca311219038e4e38984814b00044e3409588be1adc2bc857b085a12ec4d640878eaa19d419880318a1e32ca011c049152224e2000c031067e008c00189010046000c000803106e2021c4cd80a505ce0c1c4658431064e239c3c288ad168a1bac23a896f049e1cdc0a880d101a6139c285855d0ab22b145598d09082e147c4c783990c5a31a2018c03101b200040118003010e266c3c2824e806300040118003115a05fc043899b0f0a25bc0a887370372139c289850b06fa2acc2ac855d1a120a2428f80a1082e2fc2000c023000624040018023010e266c3c2800100621cdc19f800300460d244be808713361e14071854d014a0b9c18388cb0dfa0db43bd84e706e20dbc4b788ad168a142c684834b069a239c04a8607129a134c0808ab501a2014402682f912aa1e3c10186730f0e094411889948203045c5d08d1e812b22b443582c7131d00c619f81508003008c001896f02a606e400088ad09ee0d2c04a400181c60db401181530a9a1dec05282e7000625f437e808713361e14435810d168a1cdc273850b1a12000406888e704b6287c41e8d5108fe00c408086e309920f841ed84830c7a1ac2000caf70001054e07180a50046000c043899b0f0a321c0a8817d0a6105464b28736822306644564001869a0d2c0dc8023000625bc1be8aad023a026418387931a3e02ec4658c4f000a000423c82e5153e099c614409581b2025408e40e38046000c04384131335025606c81ab0eee05440a9809501750296011804580062462020c5f50b8d008e01180411b0201040528003008a1e140118371069205fc08888f7069623a437b88f106e623f43f480e30f3e0c7c2f94111808a000c3ea40418046010417381cf00820b9c02280030faa243c26781930a5d010602280a508ea000c3c2802306e2021c1b6810d022201040f7854d03ba1bac0bf8c610fd20c9c190834b039e1b341838bd109ce038c53c85590f3e258c2c589d883df0cfc451876313ad010602081ce8223000c01180450f0a029423a83710dd605fc0f78c6102221fa413a86f70de60c9c190834b0d9a244c2c380e30be61e7a13ac023008a02940018785022207bc0bf8371069619043f48c6101c61e7c5a285f30c5a0cc20c9c02306e2029437587e90d1631840bf804508ea000c3c2836f064e0c841a586cd119e064c071879f17ae17ca088c1ef0dd611d41b8832706421b342bf81110dee14bc267411180061f5424a8785010e0d24086873306e61b8c2978307168a231c088875f0c820cc4240867d0d0200540648ccc83df1bac0bf80030faa11d43c2837106de0d244ad8519064e0c841a586cd121e0c1c37b832d118210c455a804d00a21e7c3ce8793102a210422986350ce216042c489d918510616228855c814b008c0528d81014a0d2400180450f0a23d4428802306e20dbc193834b069a233447481ef030907f632c8b5883df1bd43b089a905aa1d5c0428328830b23f40f78aeb11e2000c3c288f5146623dc071879310561e7c3f787e9168a1bd45cc862d160227a45da87370cd211dc4e0848b0d2206144ec8ca71266306c37488fa83df183442b88b0830b139c28985590f422e62052c023030a029417381ce814b06140118c5d0692008c022818503de000c04380a50f0a1bdc399876116760db408681dd06e20dbc1838327067e))) (q (q (ReplayFast.packedGroup 6 0xb1c316897f005603bc0688aba81df1234249855108ee291c637402b89a6008c1ba83470372256c0da81a300561f0c49e4083800600fc3ea808105ce1bdc000836d01062e1421f80ef060e0cb41bd813d056604043f488bb021a034406980db191a2b1410188c3017615642ae86950f7a16a429186be82031fa40018785168a038c320833081df0c1c4574083800600fc04082e70f0a1c7c000836d021a14640228967092e238c12380ef0106034406980db191a2b141bd8c430406262c15780bb1612300404a85590aba122c08d8181082e2b2a040c08111d1029647e87610e72139c289850b0149031e0a081468103000c01f87d5010206e448740818102000401f88cf06f60ab45c280c7020216b44594101919e1fa4000837b056604f40018785168a0db4086820901a2038c3208bc681c7318400187850c5a19a437740c7800600fc3ea890e8103000c01f87850101029647b8b990ab2147462a4081808a245201fc0230002043401f871b0e321ea442480a5197a0cfc45589170fd602040cd81b9070204ba040c6db0e361c6465e86cf06da1ebc0388a89139209f468d82f7010a022c1508a870606031c0b681670a1e077a01fc023007e0d04040403f814a25ac01187a901c60b9c424814100020db4086803f130a06e418388c9170a07c41bd8c4308620ab4157808301a2034c562898d012a046c03984750dd629ac2c680750f3a0814410870f105e0c6432a409581a6093412580511612025405d85590aba122c29184170d7e11542d488190ff61e1c13280f785c607ca05dc4f309d212240ad40958f3a1e7c417878305c60ecc41040738216347c27384f309d212240b88bd102b601cc0ef4083837200041bd82af0862310c54f8117010611d43758a0501ee16345e0879d0f261fd46278c66810706e408b8a9f00020dec157843118862e1400180bb0106332c0ba8c4109e6156c22a8819102e1e1c6358b0081072fd454f81010f461e7423c8827102a096201fc0a500461ea407182e70dee21240a08001021a153408788c9007e2e1430682b70336068c0da812f09ce143c2848cbd0c5a020c53c8ab301a204545988ac504aa26342d2839d07323302041c60d00022e140da81a3056e15344b5897b0a7a020c068811516622b140f28255131a276440088170f3e0a44119869908a60ef4349408389a625ac2468493152611cc36586bd0d8e11dc618808314fe254c25d84af076a0efc4c985cb046608c45d2408382260794615403f90d2265c4dc80950106075416a803e821f008c3d4830701c5042e0ba8d1e81c7245c052c341004501163b08732805f139c60640238006008c4808023000600bc4cd80010216232c6198023000602940a98987190e06ac088402f8006008c08788cb008a263c0178900808b000c011896f0002038a017c133008a0b9c01180030002043c4658c33133200bc456886b0c3e239c12d822105c20b440e0838c8267011417380230006000408788cb005e22b44b7837906ee33cc0d182ad055e239c03c825b131e2b1411080e515120cbc41e410f8046000c480810b860e0116011804481c7054c0d181b500f20abc1bb40bd81b2227a04ac6f709f20e7a011c023005f06ac0a9402989e62fe2011c023005200ba011c0290046000405e80e3012a30cc4e3843e81c7133c01140bd8002271c4874095938e3212043c6030d3220843318787136a148c3c7406b8372000c3c28ad7138100a6001819f0047008c01488fe80bb2a742e3863703e500c602e83f08053008c014802f814a23da014c023005e00a43b38001112600c42328b17162100c6000837911de1d9c086819b0062131c1e088f515da23e41cc8ab309ce28142bb810f0a3a32c2018c6770ece14f45008ab700621c645cc4029805e00a4232876700d501ce10189c280d71a2c00088f111f61ba41bc8377034606d415680730d6e17ac30f8b79026500a6014802f800223c40c988fc80531d9c345800111e223bc47d86e90bf60de41bb807316f200a4028802f00d501ce54886c10b02161c3958b8f0e5101ae0008379036a068c54885fb11e200a43cf878f00a21ee43d8806b14fe034c4ec81350462094c0f381e9066501ae07d80bd039d010e1028782805f066c23a86f1076e086c24e83d30a3a043c2218a7909ce15e2014c00106f20ddc0d181b5135d008e000810b004622ac07182e70fd600a44bd8001021a1fac4348c33132e26e41bc837703360ab4017836709f200fe10b8d3d08d614245868cbc805f0b9c0b1828a8053000408680e30a7a21a437b8c33132e26e40bf836509f210f469e853b0a12054465e40238216000408680a500460de40cd802902fa10fa014c00106f2066c086817d00020de40d18377081a00bc3b38028805f125c159830706b100a6133800106ee0ab4014827109f21d4c59640298dee00041bc819b092a319401487190ada04ea014c6f704ce319417382a50eae020c03586750275008e05282e70002000c086802312e6256c451843f1866260c014837906ee33cc0d182ad055e237403c8cb718122b141408165086900a643088a312b60b9c000837906ee33cc0d182ad055e237403c897f18122b141408a8919ba01a46a689a880470b9c000810d0052228444e853d06f20ddc0cd81a3036a0ab4011889111521d9c183888f055e) (ReplayFast.packedGroup 6 0x2822207c009081d0e46004839088070024201443580122412219c0090eb9109e004871c884b002427c44218012120a20bc00908e10b2600482c881230024048440d89ea1cb2204c90300cb019444a43fd8a5230942ac401d8036216418288628037213c004836d00022194373873b003a0e4c1c68121000e050c00d876d0b721ce4110851114710f862738ad285431bf455780ff097a359a018c62308d200c20ffc2a1050e08ec12c41718b7a07fa040c1710101015602a80808047008c04043db94d20202105c20b01010f4e3f2808087933434040412982520202051c0a301010f164f080808787297c04043bf944a02021d9c5bd1a250eb658e8080873f290c040438194c20202079c0f301010dce5b7808086e3288404043658ce602021adcb2501010d66560808086a72d24040434795c6020219dcaed01010ce61ad808083db07b4040433797d60202199cc5f01010cbe4998080865716d4040432994de0202193ca130101090612080808647177404042fb8baa020211cc239010108fe11f808085eb0efc04042d58cf20202168c5d301010b363418080858f19f404042c18bae020215fc597010108ee11d808085671bcc04042a58df20202150c61b01010a3e30b80808517187404042898b7a189a143c6fb01010a1630a808084f7186404042758b7a1a12138c5e90101099e2f1808084cb178404042598bca0202127c5df0101092633b8080842f16f434342098bb60202100c5cf010107e62ec808083e7174404041f18b2a02020f3c58f0101077e2de83c483bb16f434441cf8b7a18920e0c5bd078506e63098080836b16f431441b187160b2c18d41ab89de1eda04cc42708dd004e128809904a500463678d20801321444298013001200441848bb1060a000442c41438002050a0d1c01904dd030e061816283430d0c4d9407b80f60df20cfc6f70e260d7c3b287588333114415c869c81c7112c5c3866d0a4a13ec2ad81b10342257c071869a83270e240b7417f8eca2832040c08111f505f63258c0c810302044894145862612da07ac4e715c9030637a8756812b13dc53840898e3e07e2040c30512520c24000888680f70ddc128825702ee0a3c13d40598936126407a80c0805b00b4573892c805b234449684f5123e0164308802d124e01ec43b8d35129a1c8c269817c80f713d40a0810d098500b6475892d0a9a08840e0807b01d22b1450f86df10b216e4040802d00da136420889cf012901ee27a824710ee3234028813501a203ac08c8a9710b205d40f18c2a80b323ac4968247123a01ec32589270442070402c817f1919016611081c101d2016450f885880f724740c988eb125a24ac0448649028a194403d41458c0e24b427a83a1040e2c9c554408990aa249c110861f01122aac0e08d01030e0bd40a2407b91d601ec07bc309120501ee495891d03261cec475892d048e247c43b807b124e088430f8c8d0382061c662407b89ea181c26982bd0b3e1694050807b01ee0afc12b819908aa2f4c40a8bf50f3a045464a41998aba06940cf40f78fc61f9c3ce881b034a323a03dc4f50142134c03d8199050a0a1c129819f08aa206407b8786833f155c2ae811517ea29e454141998142134c1288257045e26d43c38bf5103204546474193925a13d42a688eb048e247c49786e70e02007443b84d30326249c303894d0892044c325817d057a16940508199011b0b143a082890119066627a881d1746069450d40a1836e01342ae80a104ad064e2a6892f0dce00741108c8d038205fe0688c2d0b2633120bec44907320af2040c925125a0be417582e910b21c1c5a8808100da0a0413f829704dd05c62c78a9882c7137c407415385620ae43d140fd88fe03f425a41518dd623d20a3c6630466173209ec3991239022636b87190e36022209dc609129a26f45d480d3017504d606d8a6282670ae415889e882271c0c250411182ee09ea087c7290e5610844238d1082171dbc45e41098cb61ed2080c5ff13ed03be107828081c71cfc3a282890f9d031e31086b6814b02e4366409582da070c09f40838e261cda040c84911a101ce0c4810880d7139c56840558e321f1a01fc17712b900ae21c883f0cdd008e11d8bcc8007203438289a68003000c0158901005600040018055130e06e41bd8003005601544c381b900460d044cd87850e660db4473873709ce0cfc01f82e7115a0c1c465855909a610c45a2850b1a1218b43bd868b12de043415682b5055e01ac0688ac505f2263c1018607012a2c2408d848b00e60e744b1406b800600ac011834113360cfc456803f060e232c15782b500aa261c3c2873709ce06e42ae8b450a16342463f80e280ab000c01580230682266c3c28733067e22b4000810d0a9a1444643803f060e2cf4465403f80062464015c02300563604011802b000600fc3c2804500aa2f240118001067e22a45c2840d112901563b1833f13ad00ae01f802b00aa06e447b8763194501560158003007e02043ea88f700020dec15987e9027a23c45c280030f0a2d14035873709ce142c2698559173218b4071896301b6042c08d805513a61e5c29187fe810300fc01580c701021bdc052402b81021bdc001803f0f0a1c7c011800106da043417387d50106066c0da81b906ea10fc28c830710c2256c306812f09ce144c28588dd15b6)) (q (ReplayFast.packedGroup 6 0x307422583cd07aa013c52c40e38dce1c5c38a8b9908520e5450280d101c603bc44940e386d223bc2f587170e2a2e6421480e3024b120c39c410b803a1c5c38a8b990dae16e41d285b30112042c092414581e203fc43980d914fd04960da8123861623a2077c19319f9022600e88eb003a1e1438b87150dae01cc2d98143067e233445e88930d522a245cc4073800e23f200ec073003a1b5c2dc842913cd01ce00e86d70b7210a438f873900e60c44189838917a101ce3c286d7003a16cc2dc84290e7202242118ab90e261bfc039825d116902263c2801d0dae16e42d98423074a10a40688ab90e261bfc39c814500e6247407b887703c20222039c6e70002050c0e6812501d2048c1a78a390e860a0428e86a90aca157a00ec7850e2e1c5400b8019001e007200dcb97002e0064007801a806b11d40ca402f81d215d40418577116a03940758859041e03a4068815900e600d4496802f1a7901ce0aa88b501ca03ac42c82e9041e03a40b0815f02e2062c18e802d0e6e03bc367827f084e10840fd841d00e505c60af8159116a0394075885905d2083c0e381d5012209a44c88277124e0ab42108427082e24ac0f186030da21b5c15f81710ebe14443ab41719256277c497415581ca03ac42c82e9041e05c4491847d032205840af8155079614dc0e381d509ca024436b826903c6108413b43cb82c2253c01688b4832322d407280eb10b2083c0748191005a00d601a83ca8323064445a43cb8e3e2f420c8c50901d234f20b8c0e501d6216410780d108ea06440b841e382be071c0ea809104d22cba0b8c36901d221dc23a88b501ca03ac42c81e301a2249c0b8802d091e14241d08d3d0336071c0ea8117023a024402682830b190a6626d84188347138427186e28317057c140857904fd05c607280eb10b2083c01a894e82b322d407280eb10b2083c0f180d102b2248c23a81710996062c0c889270346253c49641a386d211d438386490ca21bac247859f07420f2a0c8c859139a2c8a0c5c50b0b1505c607280eb10b20ba41078171031624ac2bd892d0c96249c591858309ba0a642148018831703940758859041e056445a80e9063a0fa4039c2e903f609a413681a310fe108426b818b005a1ce439b86cf011201cc21383028317071c69e4159916a0394075885905d2083c074857d12560c7437e815907d207ec134826d034621fc0388421020a0c0c0c8818b02d6135e289802d09bd0fa613f815f02ca34f20b8c593057e05c42cc89a30031056607280eb10b20ba410780e908fa0fa426b86d7057e05c413c827f084205640b2854509c9135e23e86e30e2e135c0168d3d02be071c21f43e988fa0ba42c9818716460fa4371457d916a0394075885905d2083c074868b0af624b432589270b262c8c2be816508520a0414c80190b1700b4284457d8b260ba42be84dd08fa1b8c37e831c89bb164c174820f0b062f9c14c813f09b915f61078b23030e0ba41f4857d0b072d7443f457d8b262f9c2be829909bb006455c89a30af205aa14ccb4304da0a6413f806905bd0fa636786d9080a13741d783d907d212ba2bec4e3027d15ee45a80e501d6216410780e9006a1ce439b87150e2e022465a887f134615e65f380ab0af115de041825d860e240a041c0e90aea03a400080eb01ca21940e6888d0aee020c445857b059e222412e8187195a26c22bdc00101d203ac0728865039a2234041857b1115020e1078035010515ee00080e910de15dc15683410e0e0df40cd81ee8af309a4048457781d2000407580e510ca083c140815f02ca15dc69e886e8aef000451e457590e2000446845738a6a04261b488251046200c3ff83b9021115c617a84bb07d90da6484836911e114fe25f8519012200f423383f4815b1504056853e8adf1c54399456d8dea13ec62a456b89b21ce22b4c4650d6d0da6182830906d1017604882c905aa1ad2002c00500b906263258188828f17e40a340fd897e03f22b3c6210da515362a687788993153426444c58a9a131228bc54d0a2d14562a685148acb15343bd45618a9a1df2236c54d08d909162a682448a9715342a5411f8af6047a2afc575023d15262bc811e8a8315dc08f453f8ae6047a29ec57d023d07660ec811e83b7076c08f41c7838e047a0e4c1c9023d072e0e5811e8a6f14dc08f45098a12047a283c507023d14ee2b7811e897b12f408f44bb8976047a260c4c1023d14e62b5811e88c3118408f446b88d6047a298c565023d14be2b8811e88cf119c08f446588ca047a291c561023d146629f811e8a23159c08f450f8a82047a286c539023d13ee29e811e89f3157c08f445f88be047a26fc50f023d1366286811e88b3116408f44cf8ece047a0e8c1d1023d07560ea811e898f144408f44c38ee6047a250c569023d12763b6811e89331d8c08f44978ed6047a0ebc1d7023d120e3b8811e88e30adc674446f854a0bd412c44558c2218e2229c4f50aad0da643e8001123d0cd61188801103d0a6e0f386e28313140c39640ed806a03b208fc11f124a0cd447b411f8312047c487419586f631141bb40fd85ea03f20c4c001110502be3ab87550d5e02bc0cb829b084a0da2083c107032a06241c541f7850e0c0a004c00903ed082e004820a887f00246b2443d8012170221cc00910510e36004838c872700241c944378012) (ReplayFast.packedGroup 6 0x1b9c44686eb11020c1c437830510ee0adc17a82e70046096413386dd0cb20b3410f88650e7a0cb418187c900ae1ba417a869b08862d3c1f8432d8ea60bf41cf421f820632243a981f68217087c2b140238dd622043748023111217fc49a860b15e22212011c6eb11021b9c44686e90492008c17a887b0c0a1844442810b10dd008e373888d0dd20cec01188850c0e21ba059c39d15f2112202ac86d06da020c02a8b531116281c0e6888d0e2630cc022888880ab161c0cd886d039a22341a083751116158c3898a1f008a222443a86f705ce0c1c17c825b158a21bc1968bd1040621944428251186e02cc02a8581046208cc03787830375015602a832f019a34da2c3c1cd111a0de41bd834111161c4c0228889056e281a1e9c3d30ac511063748a26883311942e442238446158a16cc71311fa1d84057412b8bf219842258451088e162c0a384410e8a1cfc11986c10d861c2420c85c5032204ac16c41478bf219842258451088e149429483c50b0e2e8c32981468bbb165c35b42218442158a094c1e7054a0ca412c8953003a0d641a9803911de135c09445db83ce174a051c0a30ac5176600c800f002e0e3a2ebc0011109175647785d39396158a2e8c2bf0725173e0008880843308642b145279a5e22ca095c52702551736260859a8b93072408f44db8356136c60545c78706027c0b045c181f6296c3d985890462201440f45bf8b1208c45d343c9803a0f222decd2d0ac516d606d80d3082d16b63048399129a032c245459b800221ca2cbc2d30ac5165604f83831039163e4bc89c112910b2e16585628b1b0c3c439458b8a421f120ddc1a7037605821a3c4e909150b26245847908ee113a149c2931ab102be1a382b304921abc16480ae8b070074263873687c7071c1f1457d835a27022b6c4cf0ad904e62fa8138830b06ec0c2402180421f6a090c0010241120626384808af7069464a42538566093a065c6c708f2009606582bc803f007c01282528ac7158c467457989fe312a2b1c563060a23322bbc01d0535084e26182128aeb107c20d83d48ad308fc15f827b08dd0d46335823306a23344579874484730a2c11c4563919a0c242ba41fd8896183c0fe8556893f11d429283388903126439a429985ce025c14c849f090115163d489b28a7f06445334537828624020ecc51d191107260ec81c90121146e0008785003a048211cc2bf047211ba272c4650d5900b6016889689c7200c0ac44e19a4223f226ec9ef10ee0c44437409f813e156210ec15f16f505ee3b780ee813f027c2ab411982f6087424e88bc80e7045c039811889b7064c41344d785d62cda248c0dd07421244037442b800229ea20ec1e1137d102e10e865c843717fc3258be880570edc2c0839904362bd454285c50be21d1c1e6818105222954346802a87c7075404843698b62108c356427d87c61522115c3cb0839089e0f38333081616e202dc05b04f9088e21086b28397072c0ed80908427188c2b442118dea13ec3ac410b850e042a0b6c50709b2006a0abc2d50d61051626080ff06520bd425882410a7d04a6109838e80bb119413d84bb05ea01742b8853d07ea2c0c624405d8986076c0e5805c81df0074399409785ce0a1c3714073812e0a8200ec01d01de01cc093c21304222332077c01d0113088c11288cc80e7022403988eb0112007411088d080e71e1400e8073044200040e68309119d01ce38a87170f0a022400d8403003a03bc09382470dce1c4c37f86d90dae01cc113834f0286000428d8d81039a0704289807101c205b40b78743026e07444748525028903be09480ef116104a610e8c04824f1c5438b87850112006c115801d04421e140ab81b90f121cbc00e82210f0a091c19b87130e2e1b3c36c86d703720d4c24e842b0286000451c81cd0a020c240b6816f024e04a40c781370782152c21a422b8f0a1c5438b808900361c4c3678073028600041a9833f1126073421584290456038424e816d02de2f3c09b88f50a96049c583400386d2000a03dc36900f5132e1b487d282a70da40a944b786d21f82099c3690265043e1b4810e82230da4088447d86d22f4a09dc369027500161b48004810f0da404340bb86d202ea15ec3690579113e1b489b480f30da403c415b86d2056a031c36900c5109e1b48898883b0da468f441986d21f3a20bc3690d7d06f61b481bc87ff0da42b143e986d22ed21e8c3690fb10f2e1b4858c878b0da42e443a586d232fa150c36918450a3e1b48c6884ef0da4688423b86d2303a0fdc36913d1078e1b483fe83c30da43c0419386d21e320c8c3690ffd062e1b4879282e30da43d1416186d21e7a0afc3690f3905661b4880c82ab0da43c740ef84322332044c7170e2a02245cc808911d20c34071808901de1b3c36c86d710e6055444984f7154603640d689fb14f215644778117072a23d428e80f119fe16c20aac513096e33f20a2c2a111e9042e11d83c481df03bc00e82190616233a077c0891161038e241856a811300741108d04803b007438b871517321b5c2dc83a50b662ae40448785021606e414788fd11d21b9c47785eb182e22c41ca87170e2a2e6437f86cf0db2038c47a80ef090633f4449814502aa113c0ac83d100a20c344394159876a296425c83571015055636786d9079a0f541da8051096a12f443940ef982e)))) (q (q (q (ReplayFast.packedGroup 6 0x87e48a896100022ba4495421587320af2108c4bd0a81083e1958562841308542b142018b322d0a0fcc1f9040101a6034856284031dd44448001125507e6185891483ef109c0c1853e83e711dc290870b07ee1b9c39f8665186a0ff42e38bf5068e2ecc04f81550fde009c05b8c670f0d07b60f08a9a833f158c21c838a832b10842b1417f88ca187c35b409b856e183c12a86990d36026c20d80210cae1fdc3cb40ed81b206a42468bc109e207ea060cac50ac502be00a86fd00aa2202056c2870029027600a887481071dbc16982a31a2d01ae11d8160802b005403540558a4a1c345fd401590e6019c183886f013a222415b88b700ce21b400a81cd111a01541a4830710de027444482b7126a0b9c389836d0696158c041825b158a323450f8885040621941288bf7045a0c0c07881031102294418c89630e6e139c0c2409d839a22343b089e480cf019c24c8483111a024e0e6887680cf1ce426c8b810e6500de24e8732802b1b9c374888d002a222401b888b0126019c43d40938ec21c4c13d80ae80cf1b9c44687130ec21ba465d83c707922694442403790e6030437486eb1102005444486e7111a0924033856d099e00dc55b84251952118c2b140678e3e290464d4037899e13ec3ad402384f60dca00ac6eb11021b9c446801510f6008c28e84fb006e222c2258452807708842dc40378dce22343758881004613ec28e8037002a21cc17386e90dca1c4c03380970952129c183803b047e2194060886f10f61a2c63d865904a6278c315809d10d9008e43986e7111a008c1a4835f10ee024c4458713060e21bc619833f10da0154240409380461b9c446835f10ee0d041a487a6804721cc373888d0d721b94183886f00461d7c3ad87131116024c24b887706821cac48584e71a7d024e439868b060a1582011c873060e21bc00a887b0cb2008c63d806b90ee015e182887280471b9c44686e9059a21cc17380370dd6220435c86e500460c8c182830310ee12ac3e484a500d61d6402b832c80d71d24371405780d602b2011c6e7111a1ba416382cd0cb221cc173830710de1bac44080230d721b9402b87590db21c4c38d84b9111632a43e4846101260306182887681270d04476827c80af126424b888b10ee0adc1b5869910da158c3258083158a221201bc01510f61bac44086e7111a008c37486bb0dca1b5c0f38885006e024c02b80c104221264445839913d5030643986e7111a1b9437486eb110200dc049830510ee015c36e86d706920bf418384b910de0b046198755068227b2049c6dd0dae08240fc8cd880af00dc37481e70dae1b9c44686e500760bf402b82c10ebd00de37481e70dd62204373888d09f600dc01d84ad00af21cc1828877002a21ec34586e9060e21bc3158c8104cd00ee439830510ee0b9c37481f7060e0d244378c33067e015201bc6eb11021b9c44684fb0dd2082400a86dd0dd6220437284c905fe12d200ac6eb11021b9c44686e90dca0bd400a800d0076090401b86d70dba07c40fc81f30126151c2a18091001e015c1d380c081270e7c180875e806f1ba43758881006e1b94373888d002a003401d80ed02fe08b4439830710de0b9c01186bd0d72024c4428c971116067c43b82b704a2158c10182f904b6034455e886c82ff090417a84bb075a0c043e4875f00ae119c16883f4806f03b43748015001a00ec120800b0dca21cc373888d0dd6220435c851d09f6151c2a18091053200dc4458c97110a024e112828514ed00de4398307002a00340058093006e00241828c8c8127005402b8093001a00ec11686e910e61b9c44686eb11020c1c43782f5078e008c1f783f3088611741688ca902fe18b443b82b70042155c3cd83e881db1ba400a800d00761b9c44686eb11021ae436c8713111603b41b98285110a065464b84fa832b1b9437486eb11020bd435c84af192e12ea076c7190e36003c1d386d904820bd4168874d073e1f2402b80c188ba0fc200ac6e90dd6220417a86e7111a21cc3728015110a0ca40f38285047e0dcc4328c890e9a135a00ac6eb1102030425d86e50dd221cc373888d05ea0b9c35c80150dae07c415f85d10076040c64481f912b2147464b888b02fe080443b40158dd6220406084bb0dca21cc373888d0d7200544328067192e222a033c71309ad005637588810dca1ba443986e7111a0c1c43782f500460054182823f10ee09c415b865900cd030637286e910e61b9c44686eb11020c1c43782f5004607b443285d1060a0efc11f827110ee0a1432c82b7110a019e2b1869910ca083c325888b0e26287c07687368077019c4398865021600ea033c6e910e61bac440830710de0c1443b82b705ce1af408181ed03ee12ec1a4819500a900ee43986e7111a0c1443b86eb11021ba437282f507861a2c173806704e21b5c01d8ac901821d7c28e84fb0ac208064f1853310d900ee37286e90dd6220417a88730dce2234182887707860c1c4378349084a00ec65482fd12b1019e10f86e910e61b9c44686eb11020c1c437830510ee0bd41e182e704020b341978349084a00ec6098ca88077015c37486eb11020bd4439806708ba0e9c01d83ef0a0212ec6a0886c865f21cc182887705ce1b9418187c900ae304c654806708ba0e9c01d83ef0a0212ec251886d0dc623cc196c7131115087e37286e910e6) (ReplayFast.packedGroup 6 0xadc157836f0aba0114221835102421b9c386859d05761d043168659175a28fc35840098bd6183400485fd05b101de16d8d81067e22c400188ff0a36000443980df085601141a881210dce1c341a7873705761d04404837b0c5a164432c819b0c860ce413080e100ee122c365833d025a059c03682730a0901de2ce83950b620d4c4f88077072e23ba06fc3590002001c0c281fd06922e142a9869b0d3a18bc112819302e2057c0c581fb104e1eb441788410e222fd414686570ce2009c06f859f0dd201f20c9c62f12960b141018193104e0a341ca85a511f2079c2dc428d95661f2c24541939022064c32b84770b4a122a112c185000e089420f8823104e122c3dc81710d961b0c67d828c83fb001c1a8818506b223fc28d834b03fa05c4413822486b3069c1a6837a869714741a58b850aa61a6c4a5865905661d7a0fec00706a2061447f851b000221cc0af8155105e200c474851d11fe1bdc3af81fd0cb223bc34c831f0cae258c47a83b9097e11045aa42db9162000c47f851b000214dc276898118a6062c16d804508562624485860d18662b0c1a488e90dee0fdc1ac851d0aa62d9a1fbc55507d21a6c317869c86b302740b887ad05be0c7c0fd42df88ee1c445fa848b09a2009c05b80de808b146c02242db930213b46298171104e14dc0a1800311fe146c1128045085509de2218222844b13cc1fb82b70c1a0e6c22385350d3a107c5594003868223a4000887302860d4416d834909ea1cac38186ff16ea103427586f7061e22c413b82250c9607f4001422589ea13ac3958703081a2bec20f822484ef13d457d841f056e0896112827685b713d439584eb081a2bec381841f06f20ddc0c8800103760abc458858d11d10a6e101824d0849082e183842683eb133c1a8408f89f60d42001c4f515f619fc0478003004e31da0f9c4e903e502ae1338be7052e0b7c13780ab080e104421d851682df05bc04e405d898601720b4c169013905ee23482da80730a7c321400983ea17f400485eb0072176c475403983ea1834308803902f623bc47e84c30b2e05fa0bdc03903ea183410588ff02f623f2105c03903ea17f430883510bd623bc38081e711d20a1c105849f0295082e14381e70dce0efc1278659053623d41058ce70a3a3224044884e85371c0424f420b850e079c1278659077e1b9c2dd8ce7075207641c640398bfa00e40fac6070012249c4888247060a30420abc76f003503f6285809c8013002407e4129832a055c04840fd82420d42038c0710139002600483510c1a17f40a1842b01e61ea45e7803680731834079821e8013118c00485cf061223d2004c5fd050e181c308836d0bd6082c38f8453003a03f44a8812906a60d640fa8039001210f414d40fd8bfa0a1c3068001002a03f4215445388a60d42105c3510c0e0db422983510bfa079c30885eb0286000448d8a410baa03f614382f501fa082a231c6070bfa18441238bba88c30ea42de43a1874224b222ec90d017a21d201bc49d006e141c39c4037893a03bc01b4439898e02742738a9500cd00de21c803706a21274090801b11d5114e0908926887310e424e856e826303640984439893a345c26c843888930364552443f8a0e2e6221cc01b173100de3898036886f0dac48e442b843e23f2016c02d1169109e4818007122910964db811c8843000445a441d883a2f9445a441d800221ba20dc73909b232d439941d183a20272199c20306650fbe00e873680bf12fc152805e847b08f41348b4c86a30d4448043d1855a079416443ad8b060272129ca8d0905032e27a82530916081c065435188562a3a0ebc1d701390a2e1b6831713de22c2125c205089d01de1a88ba2809f01dc027883084731b9c60b409d813a225c000886d0496224a02fc28b00be08e407e8436865b1c0c3238b56844b181c0008224837b296453981bc853711fc14d42e38e1e234a169c51f193d092e1848894813b2b3444940058b0201bc03a8c1b10420b8c118820508ee2aa420f8005083900fe2f786e90cc23284095858b046633a452282b90496191432683d1007e07ea041c9630fda126c0ba8baa80371ccc28d801b010603dc43b408380361ccc36783130139006e00d873301de146c38a87170f0a1b6436b87390546020c1828bc685470434273816d1aaa0b4c19686e7112e2a8c06c81ad129a2474623811714f2134c2ac80f10b82248c28e839e80371ccc28d87150e2e1e1439c83ad116a006c12d82a2875b020c1d3c31117fd06060c0853487430004445436b800221ea19dc1f9118d0bfe00c82fe867316641368642842b181c10a432f82ea1702196c5eb0c0e174c49340d588f20354246432b8612218a191c9030633000443a40bb97ee16bc55485ab0c9a02ec2c282c8860306b44ee42ff802e003c170c00110c90b4e2eb8926859f14ac19c402f80fe00bc44b40838106158a151c2a30ac5016e02d856281e703cc2b141b18362158a100c2010ac50b362b38562858710fc2b142c19626158a15fc2e10ac50a6621c85628503287c2b1427384e6158a134c2690ac509fe161856284db09b42b1406d80da158a13ec27f0ac501c6038856284f309e42b142678502158a12dc2cf0ac5094e27a8b271459089627a8113016634d43968afb13022a44001847d0b4a0e840c887990aba06ec02982af04ad)) (q (ReplayFast.packedGroup 6 0x1a5c1a08afb1522139c0f1844f02d21f7c1728c53025a28d200fc0b90d160e3c4d8801f0612241a00fc6510c92181c086839917722aa40bc85ab1612161424581910e4a20043e8881700f60abc15a823708ae007c1e6815b077a07dc05a8cb0817307d41c7860703a2043421686490ca20aac2d285a1040e08144778025057a0b2455880b909ce1c843668151011e0842155c6070e3e23bc1cc87a90b5601ec3838c530d920ad41558078882b100c20a842a885b1c7c2a244258dd605440478b54882b0d741c7440381ee23aa012c6c708f201bc01243bb87761fb21fac2d904f61aba1f9c35903f90fc60478b3887db0e2c1ac8298871f0e3c47c409b8136041a0dec271089627041cb8557036e258c0de43d98b820e7a1c7c38f18c50f260db844d0ab90f061c585310d6501ce0398c25022d0e460e98090871f175c1848910859f0b3c00d435187fa16521a5c4550aae0ef429084e2854b192c57242a3811e0d8a14ec3b9088109c60288212849f0acc16382a1007209c2121c24f03fe0f02073c06d01ce05ba106c2e9041a0be2018cb030061073600081cc83ff023c1488350832f0d3c1a5809082f707d40bd418d85fe2e5a0bdc28d06a1025e0f38096820f0a34199836280bf0acc36b82bb05421764127403187da31241fa40238546017c011829d04f61dbc2b78031002d017e14e876f04f615bc018801880470a743b7827b004615bc02f40618b2e1aba02fc00f0063116c2ee4023853a1dbc13d8391081e17441c7838d08060f24152802308de0b54030824300620b5c02f8091020e12e40cb818d0715018616a827b006e1dbc18681ff02f61ce42198061012205041f881c50d4e0e2a1e4c29d04f600dc5e3830d03fe13141f683f308d2018214ec29d05471c5c690429d853a1dbc2b7429d8ede006c3b783c9173223bc47c822f8ede1ce4273842d1802080c2cb8266826324ac01b892c817701a40b540838d16167404183750e661ce436b86d90e2a0a8a041c13b123a181c5fb8131129a091c3c2873709ce134c05080bb073a0a74491847514f2020c158825104ae08bc08a82d3089d0a763c2873709ce043409c81ad178603642ac8473022e1474078839e82731cdc15980fd06f62e5c0f882c70672135c1ef885902163232098c6e50d7a1b9c37486eb17861e14491890305ce1cdc27380fd06f612345cb80d103e20b1c19c82f909ae342a02dc139123a0a7402d8bf7129a043420d89f3083e1cdc69e86d90d9e1bfc65a85110a7610540358071085e0e541ec8aa9095e034c60d8b091246056c16484cd00b101ae60b80d9026206a4623806a883f043427383c3094213e421c80d91246123415282f518290a7622c8cb50e6e14e420d405b923a04e45fb810d083627cc02d80d915520e542b8892308ea305c62380ec80b70f0c39b8d3d0dae1b3c65a8715038e0754038890301220904132829d00b504a60e381d50251106635b8549038e0652206c27b09c90d1e1bd8346881719641af43ff83e20b1c1a88271011e0f021fbc1bb044902c603480b087c701c413343df81d6039442c434781fa2e5a0b3c347120505060a08516813b059c04e416b82d602720e3c1c7013907560ea809c8787131c04e439b89be02721c0c5090139070e0e1809c838b071404e406980d202720b2c165013901b6036809c81cf039c04e40eb81d602720e9c1d301390396072809c81d303a404e437b8a26027209bc13701390dd639d856486df1cec2a643678e76152a10bc73b042d077639d81dc86a31d541a843638eb20d421b0c75706a10d7e3ad835086b3143c1a84353892e0d42163c2c706a10d3e1b1835086970d841a8434786ce0d4219ec54706a10cce1af8350863f19ec1a842f18cea0d42124c24906a10b7e3a9835085b71d2c1a842d98ed20d42167c76106a10b163b2835085670acc1a842bb8e360d42150c71906a10a4637a8350851b1bdc1a841bd837a0a82130c70b059d08f61fe85c6844b1b1c1ff412b8dda04aa0a3c6ed028d00ae378802a8233091c08c40b389fe02ca109c60b151907f6260841883771bb42df419388ee0d1a0a2c285028905c6093823c827300dc10f410585ae084a070c6210815031e12d80c6814f1c541ef40418a0e010204cc0a70131037e39884d905e102de01b842a813f0f8c04e409b8a1a0d42046c6fd020a1464259407789320d42022c70d0dce0232020c4830f4900862c48040801300044398a15000623fc16d807700420d44022842b13120022010c6e71ae900261ac88ff116200246c0833f0a360004003839b06a203842ac809f0aae112c477802111f20aec31680df016e1a6404d8657046604e441940df8002064a05bc2c50cc60cca010c5570896027c00383510736002428d8001016e208434c80df0cc6197c1488139004205640b8879681bf155c225809f0ab20d6400081bb02be1eac3ca82df01bd02de2ab844b013e1564003835107360d6428d8001063e02dc0c9c1bb03f605c63d582de816f002405b84b70f3204e41198020816f11dc3888bf505be122c26880270f5a169405b878b045e094209cc2b311de002443988030f320eec010826b045a23d40a588e901fe0e041e189590dc214ca070c51b15ad037e09c84cb004101de00188ff0a362b5c00188ff1162002416d8d810a3601dc15683751312) (ReplayFast.packedGroup 6 0x45c48e892315fa11cc35e80f102ea14742b9839e8057047c00f804b021a23ac345890305ce00ac24a8031039e316c1a380830c5a021c10182f907be0594136827c810f06940db86e9071e16043038a0f027629741ce83c50d1e198c12b81fb022a2fd2041c38f0c0e1fa4475894d09ce0d1c4e0855d09a61564316891d08a2020c102829b05921694043408388860e3c3038a0f14ba0e5434686950882095c1da8cd280631e1409c402b871e047c025801f1206043447582e70c0e1a2c26289230106073c01581df123a316c273837b00622acc12280a90801020e3c288eb021a02e40cd8d3d09ce29e45c18082817323ac303894d0fd20b4c39b84e7068e134c316824b010501be14680148097067c08f801f03420b3c21582b7116e047c0d0804b051a0c2400a404b80960c72029c0e502cd012e0d0811f059e10ac0cf838f003e1e14074828101721cdc27380fd06f6012c0d4817d030a181c2c0806f056e094412b823300a61e5c3ca823b02be069c64a40b9871e007c08f87850342181c167842b033e03a414082b705661cdc27380fd06f6061402581a903e2093c1638643076a0a7c132862b02b62c5405c817d84060be4175840f00da05f205cc25718ae014c3cb823b08f62432025c6070732358416e8c7b042633540258205017106a60078017065506860cf8009003d067e201887682fb0a044f380ab04f904b627e81ad0aba044c06c8aa3025a02cc0d581a908f9047e0be811f003e002456a83090741047e08f801e83130024475417d803e047c0bdcad5122d047e114802c81eb0d4c1ac8523033d007e07a8785003e0d4c39940f5803e03d4185811f122d05be14882a2823f03d400f830b01ea05bc0fc811f003e0b5c1a9817b03960c7c1e0835e82f7007c188831706a606c20b7c11f01ea007c1c7817b06a60b2c10d411f803e03d419980c3862223a205dc0690176030c0b740f581ea007c0a7891701eb007c1a980f503120cec2cb81a1023e0d7c18f817c8343007c0c4833b0b2e0d4c0d0838b06b20d4c0e58531055d06861ac83530446065a0c4c01f071e047c32585ff06a6062208fc01f066622ca07ac211003e03d40d0830503b6047c2cb88fc823f007c1a981a1020e0a8415d833306be0c1410d88fd17320c7c124845f0396152435b811f09ce0a2406c84bb14f223d20edc01f06a6084407a81a1060a0d640ed81cb0a620abc47e41db86a60ccc1f641a1803e0d4c0d081db06be09d40e5838b0b2e245213ac31f1229076e1a9835905320e2c0e58531055e24520d0c10d003e0d4c1a781970532076c0d0891508d6088c359811f04921adc14484bb08b9088e23582df04450686032801e831306240d0821a83130d4c0c440f5871e192c07a817b071e181c00f83530312086a07ac211021a03d2096c503025903d61c7864b003e065c0ed80f4846f0c3448b4211803e084402b88748437075c1c54211803e07fe18981fd861a23a20eac33311d1072615982a1058e0d820e3c64b01eb03d469e4189855a0a6434c8359081505f60e5838a80f30a8413a401f803e01e40be8319060e166a0bec30f064905260bd838e825b03640be40b18bfe192c10d85b50b4d01e600f803d84ba23aa00fc01f016a007c01e403584f6099200fc0b1003e000401a814900cd00d601a80b1003e01e403b81f5043e0e3c0968a2a80f300d403c8413145505261a28503142104b61a28188806b0e3c058801f006a01dc47f8077035e07d40c4842a806b0e3c058801f006a0a4404784bd029223fc3c280b703fe0d8c15481c902590526047838f068a140c69888ef0312071c215408b8dd21094474403581620e3c00f808b029223fc47a8785006e02dc4c48035069223a4146836106c6196428e847104d6110c1da833f1216066c26080370a7a136421f8031039e0b1a0a4c8f502920536215803711fd052623a88ef07322ac4559814d0292242a045c08b0a060d142608d3111dd022e28183451a6223d455988ef03120e5421581c708ca022c28e822304d60c7c1da83ce838f119404582af03f902c603c80b082f7192c0d0408b81160fca03cc07f003f01e400f80b5884221ba03cc01f071e01e405a406780ce222a03cc00100ce0e840bd8d3d0336071c0ea809105060d041bc837d069a0ad403c417b8002084444481f509ce0e041cd82ff05420bc40ff85cf15660e641b5846504460d640bd832284230004033835d0741059e07582e0816b05a400f838f125a08440fa8167016a247423283cd1a7902d611b820710ee0144155819b0b5a046c54f84ff016a085211bc1f5046e247423282ab079b071c0ea8091055f0c7c11142ab82ce34f211bc60710ee0e6455480d301b62c84328821482cf07d427383810736063415082f103fe248c5598399123a1194111835902ce0d7a108c01f071e24ac47588770202080c0bcc02f19190406303864b15ca13bc2738821016625340808bf7047612242278d3d0336071c0ea811d19960244026828302c1007e00f8a3b02d31e1403b873282b707c417a824e825b023c08f81ff0886196423840b98c9a0b22058c92d00ee106a03dc2b305420ffa00fc01f007b2874458401f8806074420a81f5003e1304232811f06b20654111831f007a02c4048401f871e1c7c0e880b901d2007c1038205061226c432486510b4a))) (q (q (ReplayFast.packedGroup 6 0x94014801300620104373838f0e1a181c4a684750a4a33b403a838300b20f2c1cc805119d5010601a801f024200440254035803e048400889028037147429480f107b1004601a801f0dce0e3c0098025005200c430380410022253421580231a2e006c3868c1d0b020014273807d0f221e0c11e88070a4a296c1dc8a370b9608cc0b04011809a0c340088014809b00a42154041806a00940a7403f8cce0fa201ac03511d200a40ab821e8053007c014803f0082048445a830711d5010601f8305005222c4185803f803e1a2c21388e9062200a44594035804a245a014c01f0dce0e3c00985ff006a00fc0f9894d182e3074021823b008208141d2847901a60b940cc82e3005207ea021c7d102c2013415c88308083010c11d4035806a007c09080410097035c0494041806a004c012801f0082222c05780ac80830c3401ac01f024200be481806b10e9009602582470e3e007c0908013071e00d4012802d025a024a012c0350026007c38084f50e560d0c017804b002613d41c7801f0dce181c59986510c921c0464b80cb004a0d440508045174500be02b802e806b007c0908403061a004c27a801f0e021cac1a1802f8026007c1c78701192e048420440258c0e081c2d085a5004a0af4052848e8027019c00f812111d6004c033801f024203da009c01f00ce024c1c7804b0c0e1b9c4a6812100821c3402d80b300c610ac481802f1a7a139c1cd83810e4e044c57784d30b5a063415e891d0b3e1694022801301da02c4584844f0f0e1b341908a4d0a5a14ac0aa85c1009a2db408d40138dce0a1c13d836506b60f6c491822d076a1fb40098b28805f019c00f81211206018c215805b071e012c30380930dce091c475802f008202cc386894d0336027c1418071123a02345998821017200d42c085a700fa12243c38c47023a01340aa4035850e090416a8034817315fc64885a8811b019c00f8121071e012c04986070dce253402d80b3033601c448e8041013e0a0c031842b0e1a1924046858100fa0af42d280b1089e1e1c54884770d9a0c84526852d0a5605542e08d328163007c386838f0c0e1b9c11880751836004c23b813a811b119413d812880e308540698a9e80c7007c0908067071e012c30380930dce016c059870d129a010408082390c96071c1028ae5033613bc05884890b46311c031811d00fa0134115405b80ce007c090804b008224b41e188eb025e106c04f852f00820e3c033804b048e007c090809312060b9c03983c30c0e1b9c39b8cb500e210bc1ca83b1078e023464682031416016a046c3df05ee09a413e4073821603ac17c406780e6019c00f80410dce048421585970986086c1a483f90cb21acc2358433081101ce033801f071e012c02081d70c962ccc27381ff1a7901ae18988e880cf019c020823707860492033c067009601040eb812f0786053a033c04103ae019a031c6e700c601ca033c04b008204bc1e1891680bb0c140ae404180d60594033830510ea0104281838f00ba181c00f808d09222ccc32886490e021b9c06c80bd09a61edc552841701da2e6c6ab819d187d02360a4804180d6019c1828917090601042b780e3178d0176033801f024213740c283c7011a140c00f806b071e0364599864b0c92194419d80bd0356165c2618465020a22fc0c886b300ba200405c418582ca0234281806700d60e3c188886f089222e2046c06b00ce02342418041024a15bc26c83a6811b1fac033c07f029a0e3c0b28067003e03640c28493073212342398a9314f201ac47f88ef11ea120c25d88e90dfa02344a28299064e03c417e8b0f022d0616273818483430c2c458418580d6049447f416580d60c4c0fe806b803e0484475806b003e05943458309084d037606e87cc82cb007c090813d80fe04c2076ca790356113c0c8833480d7007c09088eb003e048403f81310d1601ac10588b480d7007c049838f024201fc098892d083617fc06c894d00d6139c24684930aa204f41e383f7083d01ae00f812100fe04c400f8093071e03642ff894d0dce04bc0cd806b182e311c08e8117040a09346158bef01d904ee62381fa81871b9c1aa866b07f102e632c829c8097012c05c80c3033e22c2061c28b009502e6025830b0185012e00f8121116a23ac00f812104b900c619d801f024200c446488b502ae22c200dc38f0ede006c1178cab0e6500c619d89f500621b143b7801b024500c64ff801f125a23ac049820904ce00ac1f1806d196a00c40b28736805703640d682f2803f007c05c8add003e0e3c05c813b0056012c0c2419f86221072065c3990195061600f818515ba02e20c2c38f003e00ac05c813b11fa0b642cb81d501230e2c0cd81c503a6024418f835f0a3a09dc2ad417d824622c209dc4f5054902e6015813b017233220bac3131115059e1628412804308c4010868f04a1056e15981f1058e099209dc0b911fd04e6124859707e9047e2ac8299161d02e63c2802b058a1cca025c36d060a102201ec1c5072100ae01e802b0096166c054c3070645012e025801e810f3144209403d807a00aa041c2930cc608d41318b790529012e18a80088063083464982f8805700ac210802b116a007c4378a1d001100ae025811f0056000449582cf11d500ae02580010096007c1c78607005606b44d080d915462f7427b8bc317ea) (ReplayFast.packedGroup 6 0x121c02c8041051e1fd4101857b02be0ac4128405781c60ccc14380ed1566122c47a814b08e60dcc08184b90a3a0cf416d811e808b038c1e380ed01ba096447a83b508ea2acc23d828e804f07344758027008a003402b88ff06161c04373850310e623bc45880d9026a18440288a7f153e26ac05e80d50336296c07d817503ca1ecc0a988fc80af009c00688ff0e021b9c43980bd00d9009e0e688eb008a003401381d70dce23fc43988ef0e020c2c458861100a234f4273838107362ccc2698135173215d40ba862d11fa08e402b80810a9e1a5434782b908aa1cfc3a08b2906ae2962040c051022607a40f581e50d9a0ae423b8487135607ea02bc57507aa0b2434a81e4804f011400681d70616038c1e386e7050e03b447f887311621c0469e84e707020e6c2698b99020a18b401c88fd0102339423a826114f22acc013828e808b062402b88ff0dce1c0427a83fd024a073443988b111de02fc308813b085602ec101854f008a028410e40578dce0034071828701da23fc380849f00ad020607180ed11ea052c1b983bf0cb2213c0ec873e80db038c02bc0ed11ea052c1b983bf0cb21cfc28e8c89109e00e602d80890081003602b800d02d2015c006803902b600dc213403980ae0034036812100ee0acc00e80390e62141c06f406d80ae003401b802f0856001c475402f890603ba006c91700fe015c474802f0102003418980e900be049c06b80c10fe2074403680e7013a0e0409f8be704cd03de57d80e5872a00ea006c05711d200bc040800d0639026602983de801b01fc051835300be075c15980ed00720034174828101ca34f404c40e587362174058409983ae0d4c03d8549013205ac0d180b108462ffa006c00d01af0bac07280c081030204474402f922e01fc06b88e900ae03b40178145084d00be1b681d700d600bc204870119ca22cc30680ed024e34f42738b3315de00ec323807d014603dc133839501b6149c1e840d791d2015c18889030646109c08581428177035c2cb814880bf035c05d805e82ff01fc47f403981da0b1c150803882f7075c1a9807b0a8102ee12481f5081901ee0eb835306b202ec14c8197043500e601c807a82eb035c261859707162c143574171828223aa0b2c38107362e62082c4c308ca177202fc16501da09240fa810500bd059615980ed049207d412141558b3623aa0a0c7a9028502ae26a8140814b007439b80ed01d610a4065405782aa029402b8121003f007c07681270076028c08c80f7085221741d7827d0502002c055415582aa029402b8165122e240c45983450366242c00f821e82cb055402b817b0059055604080a582e2015e052816702a9003609380ed007603dc133800d071a0e1c1bf80570392003a030c24901ae0b6403040a582ca02940ba80ed028a046a0bac16502e300244814165814a056c474411589260454129415b803a1ccc09380f702b5029e13980a682b70e1c13340a582aa03b40c480a5125a051448d40a58312028c0c48081187a03b400f81271236087c052802d123a112c5c8415591d205540ad817481030824040415b81da028c00f81270242254c10f804b11920e54138415591d20c4c47480ed0146049c05280f701a2099c13e8281070a09fc137800d033e101c28a8d3c828b035c018412582520b2c0a28124829f21cc47788b114e623f2006c0ed009610442028033075e099c13e800d04fe09ba0a4c041028b00cc133411b86ea03ba03dc07b01c6056a00cc23f0236080400c413b88962ccc32786470695025e458887311de09c447e4029805207e2002c097000904de1d68004825f118400240a7814e0012096c1710009022604480048253086400240c181820012093c221000903be0778004824b083c002412187a6001208ec17f0009004e00981ec8237049c002403b8076001208cc3ef0009044e0098ace821f15dc002410b8232001200ec01d000904161b480048203051400240f7844e0012070c0e10009028e051800481e70cdc002408181020012076c1e7000903ae1b8800481c70a1400240dd8652001206bc1b90009034e009810e818f031c00240cf859a0012065c485000902e60c38004816731b400240b185820012057cd19000902b66808004814b30b4002409b92d20012046c2bf000901f64fe800480eb004c6534071802627c2033c5b70009018e30f800480b70ea4002405980260e8a02bc3ab000901362d98004809716e400240418b76001201fc593000900d62c880048063174c00240298c420012012c3530576026a00fc0f30009006e15d82a11731004e2ce800480232b7447f40058026007c1c78121004a1b9c01480310c0e004400284f701aa037447580350612024c55181ad01b22f0c180891d0ab2045c239801b124500160148025003e1b9c1c780130062181c020894d0e1a30740258581000a01f43c1803f14b628dc0b08355199d00fe00f86e7071e004c0128029006201043868607009600144a6858100fa1e0c3c8852507f600fc11e404b803e1b9c1c78013004a00a401880110242010460e870d0c0e012c026891d073201440c98b6519d60f541de8a59088a200c1aa815914aa1d02026c01f024200440258923004a24b4009802911d600d4173807308560bd41b28569068e0f7c42c8737020611fc0678c890e2e04dc1b3404b803e)) (q (ReplayFast.packedGroup 6 0x2e0fe8011002a01fc474800b0d16004c008801f0005002e009801100160a34199801b10e623f4001800511de01441a981c10b2e086c01180bd11e9008e047816f01b21b6457f401b91620c2c005401383fa004c0088015805e23fa009c00302fa091c00a80050d1606d4008801303ae34f41cd8165006a032a00ac01111fa130c439817d0b2e23a400a834900fe086a00ac0030b2e130c00288ef00a217f438086e90e821d0c32c86670d66110c23583d508660e5c10d80d91356006a009c011005e23fc01088728023004c0b388e9061a000c008800502461a2c0da801311d20a340e088ff11de053c04b844b076e0e5447a84f50992155c28e80af095d0046008801302cd004600988e900220ccc47e82d90b2e0242005c00b0635004e00a802300061bb4330858b000a23bc2fb801303fa21ca009c003000a23bc22585f5003a1c7c04a80ef0e6e139c1bd80fd0aba2e6408a862d072e004a011c039002b07f44748015000617d433086ed000a23fc47788730e023394673832d02e6112c1858ba30d360ac4458401580060014477887311fe13d437685fb079204d4269870107fa0db400588b100a2030c0b0821d03ca1e0a005c00503f20b5c094802902910016002831303fa0016005802f0016059c002830510ea00540058157043e13dc18880271165005600580d70232005c273803b025e0e541c68023092500160058167000a000c005803900aa23d2002c8e900161bf400a803d000a002c08c84e7004e0682002c68b00061bf4005801d023203f41bd8005025e00fc4278b9905da04b410b8338807f1bf400e8d48807b002c01cc01d09c1009e00181ad15fa051c2ae400b804e002c6644027801623fa010c0030a061c045b18bfb1666060c323864f0037036405e84da80330a9c0ee400b80fe002a006c047022e134c197400b80160c34035800b8016006c664830510ea0174006842b002e035c09381d7078e006401084e70d2e07bc013872680331c046728d3d09ce2ccc3238018804f00ec03e812f071a008e068828080430d4c0eb807b02f615241f583e500cd006e00d88fe803f0d4c199821b04fe0a641ac810700f20d7a00dc00b02fa0f1c00681d710e623f44748d3d09ce0e6c0b287070c5a339400c828d06660d4c00d80f506c5006600184d30bfa2fec5b181bb0306007c26d80db0f220064164401f8a5629e406d844e801b018c082400b80160c4c474830d0017002c66483c7060a035c188800f043e10740068874802f035c36f803f00e60e4a007c12700c602e402080390719002e47488ff00061ba427a830b078e0db443988b10bfa1c1c5ab800d085601c42cb800b0406028400b80c3183a003c10e818b145a15e461880198ffa016200bc33305b21abc1c5831f0079003e00184f50bfa1ba405080c3183a08740b087dd04a1003600186e90e0e2d5c2fe84f509a605cc672800d03262fd42bd80db00b21fd40af877f004207ac041400d800617f419681e103221fd4400800d00b201d421881a50265003600185fd09ea1ba45168ab30916036c1dc86c715160892005c0030616165c031804104f2099c01c80ad072a10f41d98069156610cc47a830302061f24134884e800b1b5c36f80350661000e006800b0612000c076800b001a00740028473001e0a1c00a80d901ca123a007c307060a007c09b400b801e00340058003002e0c3c00e88eb1162002405b800700ee15ac398833f0a0e30cc5cc83490391005e001800f031204da007c00d061a002e2cd88eb001a0a1c0018015001603640078003001a008c143801502ce00bc0778119014a06b426484e7022e03c42ac89dd0a3a163c21a84b10dc20bec5f9400f8016000c00680f301c60a1c076802f023203ac09780ab087a043a005c003001a009c01780230616046407e837b0016003c1768018801704641bd80fd014a03bc143800b05de005c1d7810f0166032406680c517e60e2404e82d1014d003e4278089001e02cc1ca809680870e54059402780060034071828701da0464075812f09ce0e5421e8a23021d000e0068003061200340018027060a0e82013c07f001a000c1848043000600341838305074202d4022805f043e015c21b80270002290415b804e80af028c0014045801a000c1838305074203b401684f50002290407b4043801a000c1848003001a073418283a1004f00341838025824e05e2001c027000623fc4758503035e2842001c043001a009401388ff11d6000c02f842b061e000c02f89891162043402288ef0682013e3068377121619fc548804902ee07840f187bf0fae013c0df4045861e000c02f8989078e1734080808b11ea0d041be83770cfe2a44024817702b214fc40183ba808705c4013c025061a0032012c15511fe01fc006802700860c2c199887311de22c4012861109ea01441b6806111fa27040d2870716ae191c0de82b11871010e006802706660c2c0218025804a0d4c0e481d711622e641cd8d3c808713d4185813901c60f1c43988b111fa18340b9870719ca2d5c323805701b6011435e8151091603741ca8059045a01043fa87ef04060784128857b0562010a02bc4f501c60f1c5168bf514f20e540ac88f500821fe406e820300b208b45ce404581c600e418588b1027223f430684d3078e0a1c06d8045045a08fc4278057072a) (q (ReplayFast.packedGroup 5 0x2a000c005024e006c17c86e10daa005c06b8281002210ac007804b000600cc1ca838d04fa0b0c1338297003209bc000809d0822139c0b1818f09722acc4864005801a007c0048005000e05a2000c0e70001006e07480008033070c0004015862a0002001c1c10005004e0da800280230c24000400d91fe00440bf801f000a1a2c4c488b1002623d40068003003e00142fa800700120d040248a91186619fc4858c5303ee0d34088826b01f2170c12a4013803e0f840008003003e00240e88005000e0a4404784bd0abe23a407f801d096607041ee83d7015d004650a8000800b0014215801311d2006400f8003002210ac0a0814d116217f41a080150e0e01fc1da872b003a139c47a801b076e23ba00ac0030dd20d045488014803b000425e83f080330c3c0004013831200da008c005031100360868001800a0034000801100260e8403783228023001400c800d00021c7c5208011024e01fc383801d191a1cac437831d00a6139c69e82e7025a027a00ec0050152004200ccad50019005638380d2801b001400680130046007c00a8019125900564f980ee801b0014001800d0bea1ba443b8013002a06b406c8bdd134213dc4e08bf5022e04240c08afc802b0014011802d003e001409380170232323401d84e716310036002801510ee007445a813d00061ba406c85fd035a2a8c27b8bdd001900760028015125621dc067839501b227ec2498503026100560028013010e00541d0801911d5006e0fa806308ca047420c8359032900560028029003623aa009c0050126000400280150026024c4958023116a007c09380d900420e8400e873701de139c1ba8493008605b2010c003004204ac66b4023803e001412e401f800a23aa00ac0050026073400a83a111d6049c0bc8005039a23ac009820a802b001408d81368027001400a81cd0d16004c0988011003300140124015800a073434580130262024c00a850301b22a84067401580221a2c014801a8027001400a80b500260e8400e80930022049c39b8c8d09ce034424983950162023404c8063154610da00ac00501260044345809b048e00ac00b4013800a073400880930e3e004c05a802d154603644fd8437072a018c0464013800a1c7c1b7801104120384001868b0052033c12d80c70d5e108c0ee8015010a097c1f3846c802300140aa400b92060016005830500160c4c00180190d1600440058005120e21d448b801d0026091c0da87370e66139c241857d0037005c01840198022002c48a8157122d004600980190d1601fc001800b024e00141238010803301fc03240158032000a009c15d0015004600b81b50099) (ReplayFast.packedGroup 2 0x280010012003400580ef0006001c03b801103660cfc48588b2801b0004002842b0006002c167833f0285002e002800b0022245a005c07f0001002600a80048003001400d80150502035c00b80010d1600c401d801300b60e32001c0050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480239 : (runProg 6 (evenMask 217) (s2480239,get4 s2480239 0) p2480239).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  intro h3 h22 h26 h27 h28 h29 h33 h42 h44 h58 h60 h64 h92 h93 h94 h106 h118 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2480239 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,Z859,(R u101 Z1889 101),Z2659⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3952,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1128 u94 94) u118 118),(R Z2112 u106 106),Z2847⟩,⟨⟨Z531,(R Z4033 u26 26),Z531,Z531⟩,Z1384,(R u42 Z2347 42),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z723 7),Z4148,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u92 Z1638 92),(R u57 Z2490 57),Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3746,(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,(R u37 Z1913 37),Z2686⟩,⟨⟨(R u7 Z344 7),Z3972,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),Z2198,Z2892⟩,⟨⟨(R u92 Z582 92),Z4069,(R u92 Z582 92),(R u92 Z582 92)⟩,(R u29 Z1448 29),Z2385,Z3166⟩,⟨Z762,(R u42 Z1732 42),Z2548,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u101 (R u71 Z2000 71) 101),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z415 65),Z3992,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1209,Z2267,(R u57 Z2923 57)⟩,⟨⟨Z652,Z4100,Z652,Z652⟩,(R u29 Z1504 29),Z2418,(R (R Z3233 u64 64) u191 191)⟩,⟨Z782,Z1813,Z2607,Z3470⟩⟩,⟨⟨⟨Z188,Z3926,Z188,Z188⟩,Z1023,Z2052,Z2811⟩,⟨⟨Z467,(R Z4012 u22 22),Z467,Z467⟩,Z1235,(R u101 Z2320 101),(R u121 Z2944 121)⟩,⟨⟨Z691,Z4121,Z691,Z691⟩,Z1588,Z2465,Z3292⟩,⟨Z810,Z1852,Z2642,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z885 u22 22) u26 26),(R u101 Z1895 101),Z2663⟩,⟨⟨(R u71 Z327 71),Z3956,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),(R u42 Z2135 42),Z2858⟩,⟨⟨Z541,(R Z4039 u27 27),Z541,Z541⟩,(R u92 Z1423 92),Z2359,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z736 71),Z4153,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u92 Z1651 92),(R u57 Z2503 57),Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,Z912,(R u101 Z1936 101),(R Z2698 u124 124)⟩,⟨⟨(R u71 Z367 71),Z3976,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),Z2209,Z2903⟩,⟨⟨(R u92 Z592 92),Z4074,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u29 Z1452 29),Z2392,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z769,Z1754,(R (R Z2563 u58 58) u178 178),Z3412⟩⟩,⟨⟨⟨Z156,Z3896,Z156,Z156⟩,Z971,Z2026,Z2758⟩,⟨⟨(R u65 Z428 65),Z3997,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1217,(R (R Z2275 u106 106) u124 124),(R u57 Z2927 57)⟩,⟨⟨Z665,Z4106,Z665,Z665⟩,Z1553,Z2430,Z3239⟩,⟨Z791,Z1822,(R Z2617 u179 179),Z3489⟩⟩,⟨⟨⟨Z287,Z3936,Z287,Z287⟩,Z1050,Z2056,Z2821⟩,⟨⟨Z478,(R (R Z4017 u26 26) u27 27),Z478,Z478⟩,(R u121 Z1270 121),(R u42 Z2330 42),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R Z701 u94 94),Z4125,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1600 u93 93),Z2473,Z3299⟩,⟨(R u1 Z819 1),Z1858,Z2646,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,(R u101 Z1901 101),(R u60 Z2667 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3961 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2866⟩,⟨⟨Z548,(R Z4044 u27 27),Z548,Z548⟩,(R u92 Z1431 92),Z2371,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u71 Z745 71),Z4158,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2519 121),Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,Z921,Z1958,(R u37 Z2706 37)⟩,⟨⟨Z386,(R Z3981 u26 26),Z386,Z386⟩,Z1189,Z2218,(R Z2908 u118 118)⟩,⟨⟨(R u29 Z609 29),Z4080,(R u29 Z609 29),(R u29 Z609 29)⟩,(R u29 Z1462 29),Z2404,(R (R Z3205 u118 118) u122 122)⟩,⟨Z773,(R Z1762 u106 106),(R (R Z2588 u118 118) u122 122),Z3425⟩⟩,⟨⟨⟨Z161,(R Z3904 u26 26),Z161,Z161⟩,(R (R Z992 u28 28) u148 148),Z2031,Z2770⟩,⟨⟨Z440,(R Z4002 u22 22),Z440,Z440⟩,Z1222,(R Z2299 u173 173),(R u121 Z2936 121)⟩,⟨⟨(R Z675 u142 142),Z4110,(R Z675 u142 142),(R Z675 u142 142)⟩,Z1562,Z2439,Z3253⟩,⟨Z797,(R (R Z1842 u44 44) u164 164),Z2624,Z3500⟩⟩,⟨⟨⟨Z293,(R Z3941 u22 22),Z293,Z293⟩,Z1105,Z2061,Z2832⟩,⟨⟨Z493,(R Z4023 u26 26),Z493,Z493⟩,(R Z1282 u93 93),(R u42 Z2336 42),(R u57 Z3013 57)⟩,⟨⟨Z705,Z4131,Z705,Z705⟩,Z1609,Z2481,Z3306⟩,⟨(R u1 Z830 1),Z1867,Z2650,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,Z903,(R u37 Z1907 37),Z2679⟩,⟨⟨(R u7 Z340 7),Z3967,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R (R Z2191 u44 44) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4049 u27 27),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R u92 Z1442 92) u124 124),(R Z2378 u106 106),(R u121 Z3142 121)⟩,⟨⟨Z754,Z4164,Z754,Z754⟩,(R u42 Z1726 42),(R u121 Z2532 121),Z3353⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R u37 (R u7 Z1974 7) 37),(R u37 Z2719 37)⟩,⟨⟨(R u1 Z395 1),Z3987,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1201,Z2222,(R u57 Z2919 57)⟩,⟨⟨Z629,Z4090,Z629,Z629⟩,(R (R u29 Z1471 29) u157 157),Z2411,(R (R (R Z3210 u94 94) u118 118) u122 122)⟩,⟨Z777,(R (R Z1787 u3 3) u33 33),(R (R Z2592 u118 118) u122 122),Z3443⟩⟩,⟨⟨⟨Z182,Z3916,Z182,Z182⟩,(R u92 Z1005 92),Z2048,Z2806⟩,⟨⟨(R u42 Z453 42),(R Z4007 u22 22),(R u42 Z453 42),(R u42 Z453 42)⟩,Z1227,(R u101 Z2311 101),(R u121 Z2940 121)⟩,⟨⟨Z683,Z4117,Z683,Z683⟩,(R Z1578 u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3260⟩,⟨Z802,Z1847,Z2633,Z3517⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3947,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1124 u94 94) u118 118),(R u57 (R u42 Z2074 42) 57),Z2839⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R Z4028 u26 26),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,(R (R Z1339 u94 94) u122 122),Z2343,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z714 7),Z4143,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2485,(R Z3313 u124 124)⟩,⟨(R u65 Z847 65),(R u37 Z1876 37),Z2654,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,Z864,(R u101 Z1890 101),Z2660⟩,⟨⟨(R u71 Z320 71),Z3953,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,(R u42 Z2122 42),Z2850⟩,⟨⟨Z535,(R Z4035 u27 27),Z535,Z535⟩,Z1393,(R u42 Z2348 42),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z725 7),Z4149,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u92 Z1639 92),(R u57 Z2493 57),Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,(R u101 Z1932 101),Z2692⟩,⟨⟨(R Z360 u136 136),Z3973,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1171 71),Z2200,Z2893⟩,⟨⟨(R u92 Z584 92),Z4071,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u29 Z1449 29),Z2386,Z3167⟩,⟨Z764,(R Z1735 u33 33),Z2551,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,Z2011,(R Z2748 u118 118)⟩,⟨⟨(R u65 Z418 65),Z3993,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1210,(R (R Z2270 u106 106) u124 124),(R u57 Z2924 57)⟩,⟨⟨Z653,Z4102,Z653,Z653⟩,(R u29 Z1510 29),Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨Z785,Z1814,Z2613,Z3472⟩⟩,⟨⟨⟨Z190,Z3928,Z190,Z190⟩,(R u29 Z1034 29),Z2053,Z2813⟩,⟨⟨Z469,(R Z4013 u22 22),Z469,Z469⟩,(R u57 (R u29 Z1253 29) 57),(R u101 Z2322 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z693,Z4122,Z693,Z693⟩,Z1589,Z2469,Z3293⟩,⟨Z811,Z1854,Z2643,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z889 u22 22) u26 26),(R u101 Z1896 101),(R u60 Z2664 60)⟩,⟨⟨(R u71 Z330 71),Z3958,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z2859⟩,⟨⟨Z543,(R Z4040 u27 27),Z543,Z543⟩,(R u92 Z1425 92),Z2365,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z739 71),Z4154,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1656 u94 94),(R u57 Z2506 57),Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,Z916,(R u101 Z1938 101),(R Z2699 u124 124)⟩,⟨⟨(R u71 Z368 71),Z3978,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,Z2211,Z2905⟩,⟨⟨Z594,Z4075,Z594,Z594⟩,(R u29 Z1456 29),Z2394,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z770,Z1757,(R (R Z2565 u58 58) u178 178),Z3413⟩⟩,⟨⟨⟨Z157,Z3898,Z157,Z157⟩,Z976,Z2028,Z2764⟩,⟨⟨(R u65 Z430 65),Z3998,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1219,Z2276,(R u57 Z2928 57)⟩,⟨⟨Z668,Z4107,Z668,Z668⟩,(R u29 Z1555 29),Z2432,Z3245⟩,⟨Z794,Z1831,(R Z2618 u179 179),Z3495⟩⟩,⟨⟨⟨Z288,Z3938,Z288,Z288⟩,Z1053,Z2057,Z2824⟩,⟨⟨Z483,(R Z4019 u26 26),Z483,Z483⟩,(R u121 Z1271 121),Z2332,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z702 u94 94),Z4128,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1603 u93 93),Z2475,Z3300⟩,⟨(R u1 Z821 1),Z1861,Z2647,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,(R u101 (R Z1904 u69 69) 101),Z2674⟩,⟨⟨Z334,(R Z3962 u26 26),Z334,Z334⟩,(R u7 Z1149 7),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2869⟩,⟨⟨Z551,(R Z4045 u27 27),Z551,Z551⟩,(R u92 Z1432 92),Z2375,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z746 71),Z4160,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2523 121),Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,Z924,(R u37 (R u7 Z1962 7) 37),(R u37 Z2710 37)⟩,⟨⟨Z387,(R Z3982 u27 27),Z387,Z387⟩,Z1191,Z2219,(R Z2909 u118 118)⟩,⟨⟨(R u29 Z618 29),Z4083,(R u29 Z618 29),(R u29 Z618 29)⟩,(R (R u29 Z1468 29) u157 157),Z2406,(R (R (R Z3206 u94 94) u118 118) u122 122)⟩,⟨Z774,(R Z1763 u106 106),(R (R Z2589 u118 118) u122 122),Z3427⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z3906 u27 27),(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z994 u28 28) u148 148),Z2033,(R Z2776 u22 22)⟩,⟨⟨(R u42 Z444 42),(R Z4004 u22 22),(R u42 Z444 42),(R u42 Z444 42)⟩,Z1223,(R u101 Z2304 101),(R u121 Z2937 121)⟩,⟨⟨(R Z678 u142 142),Z4112,(R Z678 u142 142),(R Z678 u142 142)⟩,Z1563,Z2444,Z3257⟩,⟨Z798,(R (R Z1843 u44 44) u164 164),Z2627,Z3501⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3942 u26 26),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1108,Z2064,Z2833⟩,⟨⟨Z494,(R Z4024 u26 26),Z494,Z494⟩,(R u92 Z1316 92),(R u42 Z2340 42),(R u121 Z3036 121)⟩,⟨⟨(R u7 Z707 7),Z4140,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1614,Z2482,Z3310⟩,⟨(R Z833 u145 145),Z1868,Z2651,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3694,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z904,(R u37 Z1908 37),Z2680⟩,⟨⟨(R u7 Z341 7),Z3968,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R (R Z2193 u44 44) u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4066,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R u92 Z1444 92) u124 124),(R Z2381 u106 106),(R u121 Z3143 121)⟩,⟨⟨Z758,Z4167,Z758,Z758⟩,(R u42 Z1727 42),Z2537,Z3359⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,Z952,(R u101 (R u71 Z1988 71) 101),(R Z2722 u181 181)⟩,⟨⟨(R u1 Z398 1),Z3988,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1202,Z2254,(R u57 Z2920 57)⟩,⟨⟨Z632,Z4092,Z632,Z632⟩,(R (R u29 Z1472 29) u157 157),Z2412,Z3211⟩,⟨Z778,(R (R Z1788 u3 3) u33 33),(R (R Z2593 u118 118) u122 122),Z3446⟩⟩,⟨⟨⟨Z185,Z3919,Z185,Z185⟩,(R u92 Z1011 92),Z2049,Z2807⟩,⟨⟨(R u42 Z455 42),(R Z4009 u22 22),(R u42 Z455 42),(R u42 Z455 42)⟩,Z1228,(R u101 Z2313 101),(R u121 Z2941 121)⟩,⟨⟨Z685,Z4118,Z685,Z685⟩,Z1584,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3261⟩,⟨Z804,Z1849,Z2636,Z3519⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3948,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1125 u118 118),(R u57 Z2076 57),Z2841⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4029 u26 26),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,(R u92 Z1372 92),Z2344,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z716 7),Z4145,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,(R Z3315 u124 124)⟩,⟨(R u65 Z849 65),(R u37 Z1880 37),(R u60 Z2655 60),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,Z868,(R u101 Z1891 101),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z321 71),Z3954,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1132 7),(R u42 Z2124 42),Z2855⟩,⟨⟨Z538,(R Z4037 u27 27),Z538,Z538⟩,(R u92 Z1421 92),Z2353,(R u57 Z3111 57)⟩,⟨⟨(R Z728 u143 143),Z4151,(R Z728 u143 143),(R Z728 u143 143)⟩,(R u92 Z1649 92),(R u57 Z2497 57),Z3320⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3753,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,(R u101 Z1933 101),(R Z2695 u124 124)⟩,⟨⟨(R u71 Z362 71),Z3974,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),Z2205,Z2894⟩,⟨⟨(R u92 Z588 92),Z4072,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u29 Z1450 29),Z2388,Z3178⟩,⟨Z765,Z1750,Z2560,Z3388⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z966,Z2022,Z2754⟩,⟨⟨(R u65 Z422 65),Z3994,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1212,(R (R Z2272 u106 106) u124 124),(R u57 Z2925 57)⟩,⟨⟨Z656,Z4103,Z656,Z656⟩,Z1516,Z2421,(R (R Z3235 u64 64) u191 191)⟩,⟨Z787,Z1817,(R Z2615 u179 179),Z3475⟩⟩,⟨⟨⟨Z247,Z3930,Z247,Z247⟩,(R u29 Z1041 29),Z2054,Z2815⟩,⟨⟨Z472,(R Z4015 u22 22),Z472,Z472⟩,(R u57 (R u29 Z1254 29) 57),Z2325,Z2999⟩,⟨⟨Z696,Z4123,Z696,Z696⟩,Z1597,Z2470,Z3294⟩,⟨(R u1 Z814 1),Z1855,Z2644,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,Z892,(R u101 Z1898 101),(R u60 Z2665 60)⟩,⟨⟨(R u71 Z331 71),Z3959,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z2862⟩,⟨⟨Z546,(R Z4042 u27 27),Z546,Z546⟩,(R u92 Z1426 92),Z2369,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u71 Z740 71),Z4156,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2511 u33 33),Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u101 Z1940 101),Z2700⟩,⟨⟨(R u71 Z369 71),Z3979,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,Z2214,(R Z2906 u118 118)⟩,⟨⟨Z599,Z4077,Z599,Z599⟩,(R u29 Z1458 29),Z2398,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z771,(R Z1759 u106 106),(R (R Z2566 u58 58) u178 178),Z3417⟩⟩,⟨⟨⟨Z158,Z3900,Z158,Z158⟩,Z982,Z2029,Z2765⟩,⟨⟨(R u65 Z431 65),(R (R Z3999 u22 22) u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1220,(R u37 Z2278 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z671,Z4108,Z671,Z671⟩,(R u29 Z1556 29),Z2435,Z3251⟩,⟨Z795,(R (R Z1839 u44 44) u164 164),(R Z2619 u179 179),Z3496⟩⟩,⟨⟨⟨Z290,Z3939,Z290,Z290⟩,Z1056,Z2059,Z2829⟩,⟨⟨(R Z488 u106 106),(R Z4021 u26 26),(R Z488 u106 106),(R Z488 u106 106)⟩,(R u121 Z1276 121),Z2333,(R u57 Z3010 57)⟩,⟨⟨(R Z703 u94 94),Z4129,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1606,Z2477,Z3304⟩,⟨(R u1 Z823 1),Z1865,Z2648,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,Z901,Z1905,Z2676⟩,⟨⟨(R u7 Z335 7),(R Z3963 u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1151 u151 151),Z2170,Z2875⟩,⟨⟨Z557,(R Z4046 u27 27),Z557,Z557⟩,(R u92 Z1434 92),(R Z2376 u106 106),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z748 71),Z4161,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1712,(R u121 Z2525 121),Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3814,(R u65 Z69 65),(R u65 Z69 65)⟩,Z930,(R u37 (R u7 Z1971 7) 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z389 1),Z3984,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1199,Z2220,Z2910⟩,⟨⟨(R Z621 u5 5),Z4084,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R u29 Z1469 29) u157 157),Z2408,(R (R Z3207 u94 94) u122 122)⟩,⟨Z775,Z1765,(R Z2590 u118 118),Z3430⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3910,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z995 u28 28) u148 148),Z2034,(R Z2777 u22 22)⟩,⟨⟨(R u42 Z447 42),(R Z4005 u22 22),(R u42 Z447 42),(R u42 Z447 42)⟩,Z1224,(R u101 Z2307 101),(R u121 Z2938 121)⟩,⟨⟨Z679,Z4113,Z679,Z679⟩,(R u29 Z1568 29),Z2450,Z3258⟩,⟨Z799,(R (R Z1844 u44 44) u164 164),Z2630,Z3503⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3943 u27 27),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1114,(R u57 (R u42 Z2067 42) 57),Z2834⟩,⟨⟨Z497,(R Z4026 u26 26),Z497,Z497⟩,(R u92 Z1317 92),(R u42 Z2341 42),(R u121 Z3037 121)⟩,⟨⟨(R u7 Z710 7),Z4141,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1620,Z2483,(R Z3311 u124 124)⟩,⟨(R u65 Z840 65),Z1869,(R u60 Z2652 60),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,Z905,(R u37 Z1910 37),Z2683⟩,⟨⟨(R u7 Z342 7),Z3969,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),(R (R Z2194 u44 44) u171 171),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4067,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R u92 Z1445 92) u124 124),Z2382,(R Z3155 u93 93)⟩,⟨Z759,(R u42 Z1729 42),Z2541,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z954,(R u101 (R u71 Z1997 71) 101),(R u101 Z2738 101)⟩,⟨⟨(R u1 Z401 1),Z3989,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1205 u22 22),Z2256,(R u57 Z2921 57)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z4094,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R (R u29 Z1473 29) u157 157),Z2414,Z3225⟩,⟨Z779,(R (R Z1791 u3 3) u33 33),Z2594,Z3449⟩⟩,⟨⟨⟨Z186,Z3920,Z186,Z186⟩,(R u92 Z1014 92),Z2050,Z2808⟩,⟨⟨(R u42 Z458 42),(R Z4010 u22 22),(R u42 Z458 42),(R u42 Z458 42)⟩,Z1229,(R u101 Z2316 101),(R u121 Z2942 121)⟩,⟨⟨Z687,Z4119,Z687,Z687⟩,Z1585,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3262⟩,⟨Z807,Z1850,Z2639,Z3521⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3949,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1126 u94 94) u118 118),(R u121 Z2102 121),Z2843⟩,⟨⟨Z523,(R Z4030 u26 26),Z523,Z523⟩,(R u92 Z1373 92),Z2345,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z719 7),Z4146,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2487,(R Z3316 u124 124)⟩,⟨(R u65 Z853 65),(R u37 Z1885 37),(R u60 Z2656 60),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3651,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z880,(R u101 Z1892 101),(R u60 Z2662 60)⟩,⟨⟨(R u71 Z322 71),Z3955,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1135 7),(R u42 Z2126 42),Z2857⟩,⟨⟨Z540,(R Z4038 u27 27),Z540,Z540⟩,(R u92 Z1422 92),Z2358,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u92 Z1650 92),(R u57 Z2499 57),Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,Z911,(R u101 Z1935 101),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z364 71),Z3975,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1174 71),Z2207,Z2895⟩,⟨⟨(R u92 Z591 92),Z4073,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u29 Z1451 29),Z2389,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z768,Z1751,(R (R Z2562 u58 58) u178 178),Z3390⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,Z970,Z2025,Z2755⟩,⟨⟨(R u65 Z424 65),Z3995,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1215,(R (R Z2273 u106 106) u124 124),(R u57 Z2926 57)⟩,⟨⟨Z664,Z4104,Z664,Z664⟩,(R (R Z1526 u22 22) u26 26),Z2427,(R (R Z3236 u64 64) u191 191)⟩,⟨Z788,Z1818,(R Z2616 u179 179),Z3488⟩⟩,⟨⟨⟨Z286,Z3932,Z286,Z286⟩,(R (R Z1046 u5 5) u22 22),Z2055,Z2817⟩,⟨⟨Z477,(R Z4016 u22 22),Z477,Z477⟩,(R u121 Z1265 121),Z2329,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R Z699 u94 94),Z4124,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1598,Z2471,Z3298⟩,⟨(R u1 Z817 1),Z1857,Z2645,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,(R u101 Z1899 101),Z2666⟩,⟨⟨(R u71 Z332 71),Z3960,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z2863⟩,⟨⟨Z547,(R Z4043 u27 27),Z547,Z547⟩,(R u92 Z1428 92),Z2370,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u71 Z742 71),Z4157,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2516 121),Z3325⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,Z918,(R Z1957 u118 118),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),(R Z3980 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,Z2217,(R Z2907 u118 118)⟩,⟨⟨(R u29 Z605 29),Z4078,(R u29 Z605 29),(R u29 Z605 29)⟩,(R u29 Z1459 29),Z2401,Z3187⟩,⟨Z772,(R Z1760 u106 106),(R (R Z2567 u58 58) u178 178),Z3424⟩⟩,⟨⟨⟨Z160,(R Z3902 u22 22),Z160,Z160⟩,Z989,Z2030,Z2767⟩,⟨⟨Z436,(R (R Z4000 u22 22) u27 27),Z436,Z436⟩,Z1221,(R u37 Z2291 37),(R u121 Z2935 121)⟩,⟨⟨(R Z673 u142 142),Z4109,(R Z673 u142 142),(R Z673 u142 142)⟩,(R u29 Z1557 29),Z2437,Z3252⟩,⟨Z796,(R (R Z1840 u44 44) u164 164),Z2621,Z3498⟩⟩,⟨⟨⟨Z291,Z3940,Z291,Z291⟩,(R (R Z1075 u69 69) u93 93),Z2060,Z2830⟩,⟨⟨(R Z490 u106 106),(R Z4022 u26 26),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u121 Z1277 121),(R u42 Z2335 42),(R u57 Z3011 57)⟩,⟨⟨(R Z704 u94 94),Z4130,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1608,Z2480,Z3305⟩,⟨(R u1 Z827 1),Z1866,(R u60 Z2649 60),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,Z902,(R u37 Z1906 37),Z2677⟩,⟨⟨(R u7 Z339 7),Z3965,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),Z2188,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4048 u27 27),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 Z1437 92),(R Z2377 u106 106),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z751 71),Z4163,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u42 Z1723 42),(R u121 Z2529 121),Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z943 u3 3) u27 27),(R u37 (R u7 Z1973 7) 37),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z392 1),Z3986,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1200,Z2221,(R Z2911 u118 118)⟩,⟨⟨Z626,Z4088,Z626,Z626⟩,(R (R u29 Z1470 29) u157 157),Z2409,(R (R (R Z3209 u94 94) u118 118) u122 122)⟩,⟨Z776,Z1773,(R Z2591 u122 122),Z3441⟩⟩,⟨⟨⟨Z180,Z3914,Z180,Z180⟩,(R (R Z996 u28 28) u148 148),Z2035,(R Z2778 u22 22)⟩,⟨⟨Z451,(R Z4006 u22 22),Z451,Z451⟩,Z1226,(R u101 Z2310 101),(R u121 Z2939 121)⟩,⟨⟨Z680,Z4116,Z680,Z680⟩,(R u29 Z1569 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3259⟩,⟨Z800,Z1845,Z2632,Z3505⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3945,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1123 u94 94),(R u57 (R u42 Z2070 42) 57),Z2837⟩,⟨⟨Z500,(R Z4027 u26 26),Z500,Z500⟩,(R u92 Z1328 92),(R u42 Z2342 42),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z713 7),Z4142,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2484,(R Z3312 u124 124)⟩,⟨(R u65 Z843 65),(R u37 Z1875 37),Z2653,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3742,(R u1 Z37 1),(R u1 Z37 1)⟩,Z907,(R u37 Z1911 37),Z2685⟩,⟨⟨(R u7 Z343 7),Z3970,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),Z2197,Z2890⟩,⟨⟨(R u92 Z575 92),Z4068,(R u92 Z575 92),(R u92 Z575 92)⟩,(R (R u92 Z1446 92) u124 124),Z2383,Z3158⟩,⟨Z761,(R u42 Z1730 42),Z2547,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101)⟩,⟨⟨(R Z410 u137 137),Z3991,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1206 u22 22),Z2258,(R u57 Z2922 57)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4096,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u29 Z1503 29),Z2415,(R (R Z3232 u64 64) u191 191)⟩,⟨Z780,Z1799,Z2606,Z3469⟩⟩,⟨⟨⟨Z187,Z3924,Z187,Z187⟩,Z1019,Z2051,Z2810⟩,⟨⟨(R Z461 u26 26),(R Z4011 u22 22),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1233,(R u101 Z2317 101),(R u121 Z2943 121)⟩,⟨⟨Z689,Z4120,Z689,Z689⟩,Z1586,Z2464,Z3263⟩,⟨Z809,Z1851,Z2641,Z3524⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3950,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1127 u94 94) u118 118),(R u121 Z2106 121),Z2845⟩,⟨⟨Z529,(R Z4032 u26 26),Z529,Z529⟩,(R u92 Z1375 92),(R u42 Z2346 42),Z3105⟩,⟨⟨(R u7 Z722 7),Z4147,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u92 Z1637 92),Z2488,Z3317⟩,⟨(R u65 Z856 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u60 Z2658 60),Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480239 ok2480239)
