import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2479126 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13892943916) (lf 286725) (lf 286725)) (lf 29140078338053) (lf 15906513101) (lf 7449960547)) (node (node (lf 647185) (lf 14362001487) (lf 647185) (lf 647185)) (lf 8707655931444491223180) (lf 51682885648454) (lf 1007699)) (node (lf 87421443301523) (lf 69823350956079) (lf 121510733455517) (lf 3293443)) (node (lf 6375858207) (lf 125908377182341) (lf 7181475939) (lf 3318163))) (node (node (node (lf 1409359877) (lf 15033172020) (lf 1409359877) (lf 1409359877)) (lf 1368227) (lf 1958095) (lf 8389501029)) (node (node (lf 2214731785) (lf 138552693194836) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 119311441764505) (lf 8523849851)) (node (lf 17593863929864) (lf 17114325167) (lf 9298154428528259072156) (lf 3227925)) (node (lf 53328528793629) (lf 57729259986953) (lf 486445941139456068) (lf 1597575))) (node (node (node (lf 1630343) (lf 139650862661696) (lf 1630343) (lf 1630343)) (lf 127555161342116) (lf 1728595) (lf 139104127393965)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (lf 106114751783085) (lf 4501428942933745877018) (lf 16980476124)) (node (lf 10537361555) (lf 1153027620231053472) (lf 123710025195679) (lf 3309863)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 495453140528414790) (lf 13087473688))) (node (node (node (lf 7379382255801213173892) (lf 15436636262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1417261) (lf 50583239802948) (lf 1144045712696983758)) (node (lf 29139004497941) (lf 16577454231) (lf 68725987057749) (lf 1148553160883421374)) (node (lf 121506840682651) (lf 46734143692805) (lf 141302345490653) (lf 3195211)) (node (lf 8265006124671624741008) (lf 1925327) (lf 57731273498697) (lf 109961632350236)))) (node (node (node (node (lf 1161964990027153412) (lf 125355869110316) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 10773132750418740527108) (lf 15906611405) (lf 15906726059)) (node (node (lf 1187975) (lf 15301640271) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 122610110882003) (lf 679987)) (node (lf 14429659287) (lf 1581247) (lf 123709890928797) (lf 3211529)) (node (lf 12819112095) (lf 1630279) (lf 15504023779) (lf 3285391))) (node (node (node (lf 2483200005) (lf 17046683700) (lf 2483200005) (lf 2483200005)) (lf 1892519) (lf 6510223437) (lf 8389500973)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 123709622493385) (lf 8523833435)) (node (lf 87971199107208) (lf 1581121) (lf 69825498701915) (lf 3326231)) (node (lf 35736342732825) (lf 468414498119122952) (lf 128108474425541) (lf 14228185172))) (node (node (node (lf 1188963496839159812) (lf 1695811) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 127555161325704) (lf 6107619411) (lf 1957999)) (node (lf 5570207763) (lf 106114751766673) (lf 14967070931) (lf 69827243532351)) (node (lf 14698143899) (lf 565315) (lf 8265145767599913156766) (lf 3244351)) (node (lf 123708011454623) (lf 745549) (lf 495452590436827174) (lf 116558433779736))) (node (node (node (lf 95117487743109) (lf 17047249022) (lf 95117487743109) (lf 95117487743109)) (lf 486415151055323172) (lf 50583239688212) (lf 7449976937)) (node (lf 46732801155093) (lf 16510337174) (lf 68725987057693) (lf 141304224555201)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 141302345441489) (lf 3342667)) (node (lf 3422855203) (lf 1053962173398220994) (lf 860261) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 12885426228) (lf 1597573) (lf 1597573)) (lf 125905692565667) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 1302663) (lf 16912449615) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 118211661586583) (lf 1859795)) (node (lf 7895918115861830975622) (lf 12953575599) (lf 139103053717709) (lf 3195149)) (node (lf 14966579355) (lf 12027736550504854511682) (lf 15504007331) (lf 3187075))) (node (node (node (lf 13221568645) (lf 12885549120) (lf 13221568645) (lf 13221568645)) (lf 11208532105) (lf 6510223377) (lf 68726792233005)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 3288719405) (lf 1008925627905638600) (lf 8389607532)) (node (lf 972865490711134344) (lf 35738289045536) (lf 69825498701855) (lf 3178785)) (node (lf 53330676293661) (lf 119310502125765) (lf 130307497435301) (lf 15436144742))) (node (node (node (lf 110510650499205) (lf 14228676692) (lf 110510650499205) (lf 110510650499205)) (lf 11611234467) (lf 14295916691) (lf 7449927727)) (node (lf 14161240211) (lf 3557187603) (lf 1810525) (lf 69827176415294)) (node (lf 18143888236565) (lf 1614019) (lf 53332690051153) (lf 3178821)) (node (lf 106113677893777) (lf 876611) (lf 9076870068535266394278) (lf 126454038577176))) (node (node (node (lf 112710479093893) (lf 117661166649416) (lf 112710479093893) (lf 112710479093893)) (lf 97318390292621) (lf 121510599237829) (lf 7315726385)) (node (lf 46732801122309) (lf 12819194011) (lf 68725718491165) (lf 141304157438144)) (node (lf 120957017759884) (lf 125907840344261) (lf 9445746397716005191888) (lf 3178845)) (node (lf 11476967587) (lf 7315529805) (lf 128108608659657) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 647220) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 909391) (lf 7315742765)) (node (node (lf 1695919) (lf 117661971955796) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 9076798002144061472918) (lf 2089207)) (node (lf 144128933447761928) (lf 140200686117023) (lf 9298167940976811344076) (lf 3260687)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 59930162520101) (lf 11543830572))) (node (node (node (lf 882795696314450053) (lf 123158187999296) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879620745) (lf 123709085556881) (lf 139104127639725)) (node (node (lf 11879587985) (lf 138553766936676) (lf 11879587985) (lf 11879587985)) (lf 3288702993) (lf 1794139) (lf 141304224653533)) (node (lf 1270064574955216914) (lf 141300197630113) (lf 105785658228184424664121374) (lf 3227941)) (node (lf 53330676293649) (lf 8560262142083443769540) (lf 1044961022799544484) (lf 94568200896536))) (node (node (node (lf 10268844169) (lf 15033983072) (lf 10268844169) (lf 10268844169)) (lf 129204361715875) (lf 8043744303020015894674) (lf 110621361574202983892762670)) (node (lf 46730922074131) (lf 29140413874196) (lf 68725718605909) (lf 1153061708850118878)) (node (lf 414348759850500116) (lf 1613893) (lf 53332622934096) (lf 3211591)) (node (lf 123705863905425) (lf 1679555) (lf 9076870067985174806694) (lf 10469408796))) (node (node (node (lf 918828892453732493) (lf 138551887888456) (lf 918828892453732493) (lf 918828892453732493)) (lf 130303739125901) (lf 120960574963908) (lf 60480387940400)) (node (lf 47830433718291) (lf 12752076954) (lf 123709890978005) (lf 3227907)) (node (lf 6375612447) (lf 125907571875973) (lf 9445746397715736690848) (lf 3293533)) (node (lf 1351717) (lf 5167947789) (lf 128108541542600) (lf 11543273516))))) (node (node (node (node (node (lf 548869) (lf 116559775957036) (lf 548869) (lf 548869)) (lf 55528894341157) (lf 14832738501) (lf 8255299691)) (node (node (lf 647199) (lf 14362992726) (lf 647199) (lf 647199)) (lf 1062946280693907596) (lf 51682885648406) (lf 1007667)) (node (lf 10268893331) (lf 69823350956063) (lf 139103053766813) (lf 3326211)) (node (lf 3468267126628559306774) (lf 7822338331541218279556) (lf 6778806307) (lf 3342687))) (node (node (node (lf 2483101701) (lf 15301640244) (lf 2483101701) (lf 2483101701)) (lf 15503515811) (lf 1712209) (lf 7315693645)) (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 123709622509769) (lf 8389615723)) (node (lf 88520954929289) (lf 17114325151) (lf 9298167940976408625308) (lf 3211543)) (node (lf 35736342749209) (lf 57729796874309) (lf 486445941139456036) (lf 13422878792))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 1044931881714614408) (lf 5839167571) (lf 1135037413930598604)) (node (lf 1543675923) (lf 12953460911) (lf 14967087323) (lf 140754468831452)) (node (lf 120407060603027) (lf 1153027620231053472) (lf 140202833862871) (lf 3326247)) (node (lf 123705863954589) (lf 8560262142083443753096) (lf 495453140528414758) (lf 109961363914776))) (node (node (node (lf 1155085) (lf 16912449603) (lf 1155085) (lf 1155085)) (lf 26941055082509) (lf 50583239802900) (lf 1076488969238724782)) (node (lf 46731190542357) (lf 16577257623) (lf 53332555767837) (lf 141304359002337)) (node (lf 121506572230797) (lf 55530236715013) (lf 141302345490649) (lf 3244363)) (node (lf 1335331) (lf 1794243) (lf 860263) (lf 10469629980)))) (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (lf 10773348923200854310916) (lf 14832738445) (lf 16040943843)) (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 119311441748167) (lf 67076786634802)) (node (lf 10671546515) (lf 12953575599) (lf 139103322218701) (lf 3227913)) (node (lf 14966595743) (lf 56630687899719) (lf 15772459235) (lf 3309935))) (node (node (node (lf 4630683653) (lf 12885450816) (lf 4630683653) (lf 4630683653)) (lf 15503515811) (lf 6510223433) (lf 7315497005)) (node (node (lf 5436219409) (lf 138552827412566) (lf 5436219409) (lf 5436219409)) (lf 8781505959783715651750) (lf 123709622493337) (lf 2072701)) (node (lf 972865490711134344) (lf 35738356162593) (lf 53332690034719) (lf 3195163)) (node (lf 53328528777241) (lf 468418346611163144) (lf 130307497681093) (lf 14362402902))) (node (node (node (lf 1188989885118226436) (lf 1597519) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1400875) (lf 5839151123) (lf 7449960551)) (node (lf 3422740499) (lf 12953460881) (lf 14967070875) (lf 69826438225983)) (node (lf 14698111123) (lf 581699) (lf 9371954918371161129118) (lf 3277119)) (node (lf 88521223381137) (lf 745551) (lf 131407277777123) (lf 117657945423896))) (node (node (node (lf 95118293082253) (lf 13422420040) (lf 95118293082253) (lf 95118293082253)) (lf 486415151055323148) (lf 121510599237843) (lf 7449976913)) (node (lf 29139004465157) (lf 16510140566) (lf 68725718556749) (lf 141304291885280)) (node (lf 120957017759898) (lf 97926681079912863791333380) (lf 123709622460577) (lf 3178833)) (node (lf 6644080675) (lf 1679437) (lf 7047258185) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 548916) (lf 1204359) (lf 1204359)) (lf 11611185285) (lf 663631) (lf 1941613)) (node (node (lf 1433735) (lf 16913129596) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 9076798002144061571270) (lf 16510632146)) (node (lf 1253401) (lf 12953575583) (lf 121510330736797) (lf 3162383)) (node (lf 12819095703) (lf 127008023060679) (lf 15772442787) (lf 3219847))) (node (node (node (lf 11074117765) (lf 13893107776) (lf 11074117765) (lf 11074117765)) (lf 15637733541) (lf 101553310987325458780586000) (lf 110016824868412175078228012)) (node (node (lf 10805715081) (lf 138553498501216) (lf 10805715081) (lf 10805715081)) (lf 4362477615) (lf 1008925627905638552) (lf 8389607516)) (node (lf 118757994471560) (lf 35738289045536) (lf 69825364451415) (lf 3244321)) (node (lf 35736342700049) (lf 110514274869385) (lf 1062977070778040516) (lf 16912539772))) (node (node (node (lf 10268778629) (lf 14362001475) (lf 10268778629) (lf 10268778629)) (lf 129204227498147) (lf 14698602707) (lf 8523735087)) (node (lf 115459056910483) (lf 29140480991253) (lf 53332555817045) (lf 69826371108926)) (node (lf 18143888187405) (lf 1630403) (lf 53332690051105) (lf 3195205)) (node (lf 123705863938193) (lf 876635) (lf 8781695141208057757862) (lf 138548666662936))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 130304007577771) (lf 990910679573217476) (lf 7315529777)) (node (lf 83418980732527781374738436) (lf 12752076954) (lf 105180088500219139439820828) (lf 3162371)) (node (lf 1302559) (lf 112713432342661) (lf 8302034753247350751392) (lf 3195229)) (node (lf 11476983971) (lf 5436448781) (lf 15638257893) (lf 139648446742556)))) (node (node (node (node (lf 1597603) (lf 1695796) (lf 1597603) (lf 1597603)) (lf 1368103) (lf 1712335) (lf 68726792478821)) (node (node (lf 927837191354318982) (lf 123159530176596) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 9076798001593970114710) (lf 16577781975)) (node (lf 17593863946260) (lf 1564847) (lf 8265136760400524181660) (lf 3293455)) (node (lf 1318945) (lf 1646665) (lf 55531981545509) (lf 1105972))) (node (node (node (lf 1122439) (lf 125357211287616) (lf 1122439) (lf 1122439)) (lf 15637815461) (lf 123709085524113) (lf 139104127590605)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 4362477585) (lf 6376104027) (lf 140754468831452)) (node (lf 87421711769747) (lf 106115624206496) (lf 105785658223678075989245982) (lf 3309861)) (node (lf 87045020344130017658339344) (lf 7969930299079227113608) (lf 1062975421309026468) (lf 10200973336))) (node (node (node (lf 110511187435657) (lf 15301640259) (lf 110511187435657) (lf 110511187435657)) (lf 15772016811) (lf 1744981) (lf 140203773485287)) (node (lf 29139004465171) (lf 29140413874196) (lf 51133398294557) (lf 1153061708850118846)) (node (lf 414348759850500108) (lf 46734412161093) (lf 53332622934048) (lf 3227975)) (node (lf 123708011454617) (lf 1794253) (lf 1908841) (lf 105563585773596))) (node (node (node (lf 918828892453707908) (lf 139651399532616) (lf 918828892453707908) (lf 918828892453707908)) (lf 130304007577741) (lf 120960776315076) (lf 60480119504944)) (node (lf 47830836387863) (lf 1392794) (lf 139103322218715) (lf 3252619)) (node (lf 4228112411) (lf 125908377247941) (lf 9445746396616225063072) (lf 3211615)) (node (lf 29140078338083) (lf 7315628109) (lf 1925227) (lf 13087637548))))) (node (node (node (node (node (lf 286739) (lf 117659287601196) (lf 286739) (lf 286739)) (lf 55528357404677) (lf 15906480325) (lf 4501501009324950700074)) (node (node (lf 647215) (lf 15033172047) (lf 647215) (lf 647215)) (lf 1062944631225090188) (lf 47834259308566) (lf 811091)) (node (lf 10671562903) (lf 1432179870104141854) (lf 123709890928845) (lf 3350935)) (node (lf 10805829787) (lf 8412634141899923931268) (lf 7181492323) (lf 3244397))) (node (node (node (lf 4630585349) (lf 15435874356) (lf 4630585349) (lf 4630585349)) (lf 1433767) (lf 53331750395977) (lf 7315693613)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 123709622509721) (lf 8389615707)) (node (lf 119307817394327) (lf 17114325167) (lf 1826911) (lf 3227927)) (node (lf 53328528793625) (lf 44535120437257) (lf 468429893160960036) (lf 1105999))) (node (node (node (lf 40133852209157) (lf 13423370312) (lf 40133852209157) (lf 40133852209157)) (lf 127554490237064) (lf 6107603027) (lf 1067481769849749676)) (node (lf 1812111379) (lf 12953460909) (lf 14832853203) (lf 2089087)) (node (lf 14698127515) (lf 140750441808032) (lf 140202833862815) (lf 3178801)) (node (lf 106113677910169) (lf 647245) (lf 468430992672604198) (lf 10201194520))) (node (node (node (lf 9887797121270329483268) (lf 16913031292) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926672416805) (lf 46734747664404) (lf 1144045712696787118)) (node (lf 29138736029701) (lf 12752044182) (lf 68725987057741) (lf 141304359002305)) (node (lf 121506840682637) (lf 55531042086981) (lf 141302345474257) (lf 3260747)) (node (lf 2617548835) (lf 1925315) (lf 7047274569) (lf 13892812828)))) (node (node (node (node (lf 1204357) (lf 138550008840236) (lf 1204357) (lf 1204357)) (lf 11611185315) (lf 15906480269) (lf 16040943787)) (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 122610110881943) (lf 2023651)) (node (lf 14429642899) (lf 12953575583) (lf 123709890863261) (lf 3326217)) (node (lf 10671579287) (lf 12027664488512367419458) (lf 15369789603) (lf 3342703))) (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (lf 15503581351) (lf 53331750363153) (lf 68726792429645)) (node (node (lf 9731940489) (lf 139652339056726) (lf 9731940489) (lf 9731940489)) (lf 1450033) (lf 119311307448473) (lf 68727732019293)) (node (lf 118757994471574) (lf 4362584112) (lf 69825498701911) (lf 3244315)) (node (lf 35736342732817) (lf 468418346611146760) (lf 125909316706469) (lf 15033491552))) (node (node (node (lf 84122371432581) (lf 1695939) (lf 84122371432581) (lf 84122371432581)) (lf 96218878664867) (lf 14430150867) (lf 8523735147)) (node (lf 10403111059) (lf 864788446912544912) (lf 14698569883) (lf 69827176546398)) (node (lf 981871590655615122) (lf 680003) (lf 9371950412022486253726) (lf 3326271)) (node (lf 106113677893785) (lf 876623) (lf 131407143526567) (lf 123155503644696))) (node (node (node (lf 112711552868493) (lf 13893173320) (lf 112711552868493) (lf 112711552868493)) (lf 486415151055273996) (lf 119311307530437) (lf 7449976881)) (node (lf 46731190509573) (lf 135252682260630) (lf 51132995575837) (lf 141304291885248)) (node (lf 990879889489084556) (lf 97926681115943859833552900) (lf 141302345441441) (lf 3211601)) (node (lf 3615787041520735256611) (lf 5436448837) (lf 7047258185) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 1597492) (lf 1335431) (lf 1335431)) (lf 15369347237) (lf 647239) (lf 7315742821)) (node (node (lf 1433759) (lf 17046683727) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 18143619768341) (lf 17114341567) (lf 139103053717661) (lf 3211535)) (node (lf 14966579351) (lf 7896134315035445444742) (lf 8634112179769926238370) (lf 10201653272))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 11879637129) (lf 123709085556937) (lf 139104127639781)) (node (node (lf 11879456905) (lf 139653010145376) (lf 11879456905) (lf 11879456905)) (lf 35737416605713) (lf 977398781112287384) (lf 68727664902236)) (node (lf 1269787) (lf 4362469408) (lf 69825364418591) (lf 3178789)) (node (lf 53328528744465) (lf 128107132035269) (lf 1062977070778040484) (lf 17046757502))) (node (node (node (lf 110511187370117) (lf 14362894422) (lf 110511187370117) (lf 110511187370117)) (lf 15772000427) (lf 14430134419) (lf 69826438324327)) (node (lf 15944596496403) (lf 3557179428) (lf 68725987057755) (lf 141304358887615)) (node (lf 51129505521685) (lf 1728707) (lf 53332689952801) (lf 3227973)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 9076843046387410583718) (lf 139648178307096))) (node (node (node (lf 918820095555379332) (lf 125357748158536) (lf 918820095555379332) (lf 918820095555379332)) (lf 95119232770189) (lf 120960776315090) (lf 60480388137040)) (node (lf 1237015) (lf 1556650) (lf 105181121531399715726917660) (lf 3187075)) (node (lf 2214846487) (lf 125908377215173) (lf 9445746397716005191840) (lf 3244381)) (node (lf 15235113123) (lf 6241755205) (lf 15638257865) (lf 11543150636)))) (node (node (node (node (lf 873787397950718084) (lf 14227767348) (lf 873787397950718084) (lf 873787397950718084)) (lf 161631296610338) (lf 1695943) (lf 59930565189677)) (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 123709622509781) (lf 2023655)) (node (lf 13745371906056) (lf 1564831) (lf 9298167940976811344028) (lf 3326223)) (node (lf 18144022470681) (lf 44535120453701) (lf 57731139018789) (lf 12886007872))) (node (node (node (lf 1237127) (lf 126456722931776) (lf 1237127) (lf 1237127)) (lf 15637717129) (lf 1008921229322191048) (lf 139104127590573)) (node (node (lf 14027202705) (lf 138553901154406) (lf 14027202705) (lf 14027202705)) (lf 11215908654132681342992) (lf 6241869907) (lf 17181941996)) (node (lf 10671595675) (lf 140750441922736) (lf 123710025195735) (lf 3211559)) (node (lf 87046200935750735069642768) (lf 8560226109437932765320) (lf 1062977070777794724) (lf 105563317338136))) (node (node (node (lf 13490069641) (lf 15302418532) (lf 13490069641) (lf 13490069641)) (lf 15771984035) (lf 46734814781461) (lf 131407411994799)) (node (lf 46731190509587) (lf 3557064724) (lf 68725718605853) (lf 1153061708849987774)) (node (lf 414347110381682700) (lf 55530505183301) (lf 53332622835744) (lf 3342663)) (node (lf 123708011454609) (lf 1925325) (lf 7047274597) (lf 10469531676))) (node (node (node (lf 253969) (lf 14227767375) (lf 253969) (lf 253969)) (lf 792728653582860428) (lf 1761367) (lf 59380607877168)) (node (lf 1252017190694215698) (lf 12752076954) (lf 123709890977949) (lf 3260675)) (node (lf 4228112407) (lf 117111747289221) (lf 1859683) (lf 3244383)) (node (lf 55528357404707) (lf 6241755149) (lf 7449976939) (lf 109962706092076))))) (node (node (node (node (node (lf 548899) (lf 123156845821996) (lf 548899) (lf 548899)) (lf 55528894275589) (lf 13758931085) (lf 16040960235)) (node (node (lf 1216014783430770704) (lf 15034081376) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1062946280693858444) (lf 51682885550102) (lf 811059)) (node (lf 118208171548823) (lf 1432213954964602910) (lf 139103322218709) (lf 3178761)) (node (lf 10805829783) (lf 8412670172895966150788) (lf 6913024035) (lf 3211631))) (node (node (node (lf 4630618117) (lf 16912449588) (lf 4630618117) (lf 4630618117)) (lf 15503581351) (lf 5436448841) (lf 8389501005)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 119311441666201) (lf 8523833451)) (node (lf 119307280507017) (lf 17114325151) (lf 53332690034775) (lf 3277079)) (node (lf 53330676293663) (lf 468418346611163204) (lf 486445941139210276) (lf 1695879))) (node (node (node (lf 40133852274697) (lf 647235) (lf 40133852274697) (lf 40133852274697)) (lf 127555161342088) (lf 5704933395) (lf 1135037413930401964)) (node (lf 3422724115) (lf 11879686289) (lf 14832853147) (lf 69827243663455)) (node (lf 10671579283) (lf 1597507) (lf 140202699612375) (lf 3211583)) (node (lf 123705863954585) (lf 630851) (lf 495453140528185382) (lf 13892780056))) (node (node (node (lf 86321394720901) (lf 17046683715) (lf 86321394720901) (lf 86321394720901)) (lf 216197523944275980) (lf 414377900465750036) (lf 1144045712428351662)) (node (lf 46730922074117) (lf 16510337190) (lf 53332555702301) (lf 141304358772929)) (node (lf 87971467575436) (lf 55531042021381) (lf 141302345474209) (lf 3293515)) (node (lf 2885984291) (lf 1925339) (lf 7047274569) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 139649520484396) (lf 1335429) (lf 1335429)) (lf 15369281699) (lf 8707854109071898083468) (lf 15772442795)) (node (node (lf 1695889) (lf 15436734566) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 122609976631495) (lf 2023635)) (node (lf 14429708439) (lf 17114341567) (lf 139103322218653) (lf 3178765)) (node (lf 12819095707) (lf 12027736546106405347394) (lf 15772475619) (lf 3252619))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 11879637157) (lf 5436416017) (lf 68726792429613)) (node (node (lf 10805715085) (lf 125359358771296) (lf 10805715085) (lf 10805715085)) (lf 35737416622125) (lf 123709622395033) (lf 68727664902236)) (node (lf 118757524684936) (lf 4362584096) (lf 53332690001951) (lf 3277083)) (node (lf 53328528777233) (lf 114912455614661) (lf 130307766132933) (lf 15301927012))) (node (node (node (lf 9731907717) (lf 14227767363) (lf 9731907717) (lf 9731907717)) (lf 11745468587) (lf 14698586323) (lf 8523735143)) (node (lf 14161207443) (lf 3557187619) (lf 999920078253867162) (lf 69827176546366)) (node (lf 1286173) (lf 811075) (lf 1843297) (lf 3350935)) (node (lf 123705863938201) (lf 745539) (lf 9076870068535266394310) (lf 125354526933016))) (node (node (node (lf 95118293049477) (lf 116561655005256) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 121510330785989) (lf 7449747505)) (node (lf 46732801187861) (lf 135252682260630) (lf 68725718556701) (lf 141304291655872)) (node (lf 120956816408716) (lf 117111747322053) (lf 141302345375905) (lf 3244369)) (node (lf 11208532131) (lf 6241787981) (lf 860233) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 13422362676) (lf 1335443) (lf 1335443)) (lf 15369281669) (lf 778319) (lf 8389501035)) (node (node (lf 1695903) (lf 17047347326) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 9076770979996205891734) (lf 17114783959)) (node (lf 13745439023113) (lf 140200686117039) (lf 139103053652125) (lf 3244303)) (node (lf 14966841503) (lf 8486430125394151096454) (lf 1876069) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 15637815463) (lf 114912724066449) (lf 130307900350637)) (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (lf 4362477613) (lf 1008925627905540248) (lf 8389492828)) (node (lf 1270031589472165906) (lf 141300197744817) (lf 105784551419033653416149022) (lf 3195173)) (node (lf 53330676293657) (lf 128107668906181) (lf 8707908163813707907236) (lf 85772107743256))) (node (node (node (lf 13490004101) (lf 15033172035) (lf 13490004101) (lf 13490004101)) (lf 11745452195) (lf 14698569875) (lf 69826438291503)) (node (lf 29138736029715) (lf 3557179412) (lf 53332555816989) (lf 141304358756543)) (node (lf 144131132739452940) (lf 1859779) (lf 53332555735073) (lf 3342661)) (node (lf 106113677861009) (lf 1695949) (lf 9076870068535266164902) (lf 94568469331996))) (node (node (node (lf 918828891648401540) (lf 126457259802696) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125925) (lf 118761551708356) (lf 60480388137008)) (node (lf 17044108140563) (lf 1556634) (lf 105181121517887267174711324) (lf 3195139)) (node (lf 4228128799) (lf 117111478853765) (lf 9445746397716005126304) (lf 3277149)) (node (lf 1017906985415508131) (lf 7315497029) (lf 15638241481) (lf 105564659515436)))) (node (node (node (node (lf 1089541) (lf 14362001460) (lf 1089541) (lf 1089541)) (lf 11745419427) (lf 1827023) (lf 68726792478765)) (node (node (lf 3288473613) (lf 126458065109076) (lf 3288473613) (lf 3288473613)) (lf 11745452199) (lf 119311441764553) (lf 2023639)) (node (lf 17593863946248) (lf 2089151) (lf 9298167940976811278492) (lf 3178773)) (node (lf 35736342749213) (lf 40136939708425) (lf 59930162274341) (lf 1105987))) (node (node (node (lf 1368199) (lf 138551351017536) (lf 1368199) (lf 1368199)) (lf 96768164659336) (lf 1008921229322190992) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 8255168603) (lf 17181941980)) (node (lf 120407194837147) (lf 140750441922720) (lf 140202833862875) (lf 3227943)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 1892455) (lf 10201096216))) (node (node (node (lf 13490135177) (lf 15435874371) (lf 13490135177) (lf 13490135177)) (lf 1053937981860438178) (lf 51132995510293) (lf 140203773452463)) (node (lf 46732801122323) (lf 12819161239) (lf 53332555767885) (lf 1153061708313116862)) (node (lf 88521223397517) (lf 55531042054213) (lf 53332488618016) (lf 3162443)) (node (lf 8265006124671624773776) (lf 1794255) (lf 7047274597) (lf 13087506460))) (node (node (node (lf 385041) (lf 14228774996) (lf 385041) (lf 385041)) (lf 1062946280693907620) (lf 52232641372183) (lf 1007715)) (node (lf 1252047977422446610) (lf 1564735) (lf 139103053766869) (lf 3285391)) (node (lf 6375596055) (lf 125907840311429) (lf 6913040483) (lf 3277151)) (node (lf 55528894275619) (lf 14832771277) (lf 7315742819) (lf 11543371820))))))
set_option maxRecDepth 524288 in
private def p2479126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1472565c5e30bde21da564c19301352b1e07a8482958b017c0994ac3859624fa560c6990db92afe21d8578957b04240984abb88860e2c2424ab980b202fa55bc0ef147d2ad62c585b4956713445534ab18d661a042304aaf88861212556c3d907c61462555c42b0cf92aa6113865f0ba1148e2c485ce8a3b148c1ed851c93d7015c4f54aa78c521ada552c6a10d652a8e2688aa181d2296254fc9af05ad2a76306825e9537085c2da4a99841a094413e4a9784a207da54ac14102d52a4e02e8246952311242938480951f1a843684a8d80d6072c0b84a8b8f221bcc00447558f1e1d52544c22900be091a543c0f509091c2e3c7870a892f125c24c84530a952a16162833c9507102c03a4a8181de296652c82d694ff11e423d844d096d29f627486b28ed31da41ea4a7b8c261b0253cc0e905ad29de347847294eb145423a4a7381c20b5a538c44d093e11d2537c4ff099d251e17582e9054a251a536c0e9024129ae31086b694d307e411f4a678b0a161c46b4a6589c2118a531c68108c529861af8a3494bf10ac1d64a5d8c2616ea52dc2d914b31a242314a57871617123a2c2c90582026a15ec2bd0e8a021a52ac1ab0abd294e50d880e8e2b1c540434a51856e2902527c38b149b15fc2e0492b840624aa525c359075129261018952948f04240974a458c822842521c1a9143529060d88334945f177c5174a3f8886118a51ec2ff05d128ee215855e8ec71d8c1ea4a3983520cba51bc44308c128d62bf85a094670d7c2f585a6946303a40db811a945703bc5154a2f8afe18942d1492f925e1692516c35f126928ae2718a2986be11a2513c2ff05cd289607a82e8944707340b84a21821a0baa50fc0e908c9287608482e894370adc19a4a19824608fa50bc6410d85285611082e694270b1414347658eee1bfe1ea86ff0ec928460398286941f0de42dc4a0d81ea046a505c6b5141319fc2d14a0784aa0a124ebc5890be6275a502c9df042e09142da85b9080a00c41c148f3838e23ca501c10905d528062c4869b072617c42ea49ff8be609024fec5a313f719fc35849e589fe27924fcc0e905b927de18482f693eb102430483e893e7075c165834293e3021c18389ef8e321e243a549ed8c421ac24f5c217048927a605c809a8e3f002407986f30f221c7a4f3c219042200724f2c44f08f1278e2c483750be216e24f0c5ef0fc1277e10b83810b7114f629e845309252776082809a93b7066c19749d9889e11ca4ebc20f0b6927562c585b293a701541bb83be8ebf02e414e809a8deb1bd43af83d493a3193c29686d2939f15fc2d149cd8f261bda4e5c2bb139310c433e49c7873217d41ca49c585ee132c37049c38d421ac24e0c6070cca0aa415182f4937f0644265854a937b110c24149bb875202941d349b981d226de16b89b58d1211924d9c57f0b8515be0c3856e92bf076c4af49b18caa1b324d7c6830d6526b64d189690135268e12789a2932f093c4cb49ab86ea16ca4d4c64f0ce9269e127809a934b050448e47618ec20f524d1c31b05e9268618e809a933f1a641744941909a25024cec3210646026a4cdc6e31333150c34b86dc932f04f404d499584a20bea4c9c5151323113423a4969827a0c7417b4941928217dc4b4494f895a253a4a6c30b1299263e29686d0931b06144bbc2f705f606244bb498b857e026a4c4c31f05d1261e112831b05c92616348847486630bfc1984983886a15ea4c0c3170632026a4bfc24703de09224bec4e10abd25ee18482e892f3089404d49778542026a4bac20f048925ce2c485b292e318f42da496f8b1216e24b6c40508061aea4b5c2290489253e25784a7129e226a4b4c3d7083610741c383ba92cf0e4c34d849692cb1a8431786b092c71a0435949618d1a16d22b7c56f03bd257e374834492bb0dd42dc495b84420baa4acc221047d255e18a89558d321b6a4a9c57f0bbe16924a8c01d06a20d4c1df494f926a22924a6c30d0135251611289449297088417249498536251e0c4809a928b0c441724943858608941234941883610741e0493f8586026a49ec02105b924ee18782f69273113c23a49378d2211da49ac44308c924ce27786b692630e4c2ea472b8f261caa497c68508c924b631285e90b4d24ae31285a6925315fc2d249278c7a1af2492c4ad025d248e10a823e9243138c23445418a82133a428c8510039247e3d4887f0135247622880d292371b8c41c49198322053248bc6510c96245604383d50e2a1e4c3b0491387ce147a488c69108da16e2487c5150d7d243628384749217113424b490989c6241e0d8855a920b16242f985d0920714b42ad490183520cd247fc5150d8123f6227869291f7143427e83e891f3113424948f788a211d247ac4ef0d6523ce0ec809a91e3110c477c4ef08c523b6043804b0e261e4438348eb89a21ada474c06b050d1c763ae8705810e1c1438e48e789d2156a472c1f905a9238e10182d491c307240ee809a91bf184c35a48dd86b2119246dc1b7065d23660d8832e8df7002404386f70f261c5237cc0090df61be246bc00907aa1be43c7876291ab141c35d470380121c1438148d381de0b5a3a2c7130f221d12468c2f10505233e0e981c3013523360ea834087cb0f9400e48cb8852139c2af48c989ae149c2ad48c786ea11ca462c5e90bc622da461c2b70659) (ReplayFast.packedGroup 6 0x1e46430801c8f1f1f7c00e478990ba00723c0c86900391de63fd801c8ee7211400e4767909a00723a7c84b00390f8e1f1801c86a70d4c00e4347868e00721aac35500390f661ec801c86a30d4400e435786ae00723a6c74f0e991d0e3a787428e531d3c394470d8e9e1c321eac78107a9021e3c0808680131e0400447618f021de237ec7890df91cfe3c7873e8e731e3c39c47258f1e1c92390c78f0e411d6e3c7875a8ea71e4c3b046f78f261bda38dc7930ee51c5e3c987528e231e4c38847138f221c4a1eac76707a9021e38d80868e271c4c04347018e2e021a004c70100111bf637e8008940b00445024a67869e299a4e0c4211381263604b898c95531a5455445b78be616da537c44f14dd274e25689d2940f18e450349cf8bbe273a4e3c353138d15be05d856e86d70d241b546598832196229dc4170a7514de20b85368a73105c29c436d86920db21b4c34906d110ce209843296770c7c597475f88421d7a1c1c3510705018601d8060887f106c21f443d883610f2088c03d0221198e21086628a97107c2a5445986aa11621c2c3510709198621086608ccb108433246678842199a2cac3570b29153620f854c8a93107c2a4439986a60e621cac35307290e5e1a98396953b0a8c54e49bf883e26fa587c41f08362c3a59cc64f13652cde53186b2966b0c54599c6e7068509c647d82708e331c6404349cd801227343914b2f8d321b824f7c9ef060925be2f9896e96531a342dd4b1f8b1216d237bc6f700112c4e027823e961f15cc4434af5861e1baa571c64f0d9d279e0bc8558934319242e149498a4a1b82467c4e10d5d0bce2a786ea84e30bcc3ce883304e202e446789490fb613bc0778b2d161e25e43de494984e20bcc3ce8833017226b2467c0b9129109c6179879d1066233c13887db09de03bc5968b0f16261ef24c5c4e10d6509c6467883302c61e74179827102da04f4163898a91bf16340fb48cf93420bce46f8ae30f7a2cb43ed8af501d21e74419882d163e138441c88cf049e0bcc0af814104fa0a0c4f381f90c262ca441d4b258d0e168a58fcae30f7a2cb43ed88df14b62bd43ce8833105a14840fc8b25163e09f412882f7028a05041f4801d080a00e405989ac91bf2bd40c48ae30f7a2cb43ed879d10660c7c18d88410136233c35080af1072138429081f911bd2bd657187bd0f3a20cc4168163165a1f6c57a8b2e966304341744b2f94b62cbc0b8807304ea0fa40a282f2965f2c9458f8170965b03a4595c4ef153d2bd63ce883302c60c6c18e809b00d605c2379c00904161bcc3c8873495c72cac3ed84ef01de2c3c57182e902122bd2571c31f15c52c462778b1096571e744198163151a26b2594c5e9164f168c34382d8964b09fc143825100de0074591c14105ed09c613882f49643094417a4b1f84f20bd258bc25303ed2bce163809a959b0bc413e4ab380a604c20b1cab302c61fdc2688b1f159a2bcc19c830910021e6458b4af389a22bcc58fcaf90f712bce1848af2959b2b3455187b8959b0c2422d86ab159a0cfa58bc2cb0586026c0b2c105025208d4172416382c605941628b16963b1a7c08782e89637130c36e4b198812102c1414b1786121aac22d851d0676159c19e4b15807a00ec0944b13858e25e2588c0ef153d2c3e34f8af5947e20da556c01f0df105960b187db09a22a020b1c16302ca0b145564aed8212125256ec99701352ab60ea88fb86120cea0b2c163106620b447d8a5b02ca268614d82c70f3a20cc4d0416582c620cc41688fb02ca296e12a82f482cb058c26881650c26269c18f8840934f1a8435a4165906620b456e416382c60c240b28997807a00fc172452181d2296a0b2c2c50d56116c18489970675058e355845b0f3a058c42086a1107220c44158aed09a21abc313861702ca14844d389f582c20bda4d3c79d057e0b1c57a45218d420bfc18d831d151e1b3c04d85310a52194c04e891482cb20e426886ab08b61e740b188410d421abc310883b0c262bb4556852115de14642058a11134e07e40b245218c261a8417f831b063a1b3c04d866b00d625f40cd89a682c72bb4556831f05ea0bdc4d68aef04a227d40b081630282146400e840307fe148413780b500711486290828682cb296c0b280e90f7914860178520961b182417a4b0b80b204a2584c14d05ed2c1e02c8132960b14d4299891495bb23ec12a8add05052c0e22e8460932f07444cb47318e62021a580c559073a120257fc6970dc106ee04381bb0e631c4c3c88730934f059c143814113cd05960b281cb037e269c1414afd8cb61b6a24cc41f083615e224ac4950d1e126239bc7930e6d2bee02d813295f303a454f4af78dea1d42579c6ab08b62bca57ac09b027a0be4138816695e72b3419d49ef93de021a38cc7890e31265e28e8aed132e05840e0809b049e0be246fc8df050d2bc62968a8e932f2bbc4cb84090a31265e576851d15de14642058167132e0a0a577c4c705ed2bb61eb83df0a312bae03581668a4302fc205806b0a412ba6109824895cf03a43db438786a20e1a572c30f06812b8e552884095c301bc56fc21305092b760b182fa95b71a04357445d8d0a11742d24ad98c2623aa56bc6130b792b5610a896e8b6f08542c485b695a713445524ad181ea26f24bcc2e905ce04144bc4acf820604a2566c1cd03b6)) (q (ReplayFast.packedGroup 6 0xb7416a80e51319325638a87010dee263406b82d699272c9416a4c9183161b72647c6b50b41323605d83ba991707e416e4c898a662e7a643c301190b0c0c48a4c8386b211e263fc61718fd32061598b53122a31fe35186b098fb0dd42de4c7b8ca6193448a4c79888603a45324c77885617944d448e78356239a63ac21b0b8d31ce2f28c718ca219ea637c0c301f931b62f2838b075531ae39280fc949b17743278a4c9673177459c4a4f8c9e293a634c3350cfa06cc21946b58cfe1ad2633c52d0a5e27c2632c0f5033604c2631c3590b41318627086b698bf2b8c33f85c096f30ccc369898f034e06e4329864d0d5224545bc8b6707f6156224bc495092e065c58e4c5d85ce0bfc3694c5b8856157262cc2b70665315e15d833498931a9c6244c558eba1d6c3828b870ca61b4a629c4430901314618082b306652e8630a8ba0989f0d8c4c64c4d889a11ca625c64f15c61b4c3538b7098931aa448a4c478d0a1702622c58f0d25310e27f847498831aa43664c3f86ee11da5b3c43116cd30f63128676983713fc35f493f987a306c4a681c1127e0cf261ec1d105960d1261dc20305b9308661086d8987316242ea45b188f216c43604c37834e0cba61ac19b026507ce14f81f2986700b450f4c31840e0b62617cb2316421ea20f9c1f304bd30b633583a693bb0e343ad8762845b253417382e9045a2772615c4490896235a614c25d03ed1bee07d80f90df5309e1b487170e1130961ba89370b71308e2a188f8984319242e04c1f8a5a1b3260ec5a10d0a11824b3c10d08aa259a4bec431036a25f2300c6010d15245e33e8677086210a448b4c1b929a0cfa60cc4ef1549305e16488e8982b0a441354c13888e1192608c17502fe156a607c4230af530362c085a098171a142e24c098ec6160c37c4c0780de05c2602c44508c1300e0d9833498030ab433b4bff83d61a2a5fec64d0d9d1d963b284f297f70c544cf4bf989d62fde31386ae97eb104c20b855897e70d341a4846097e3104c20c867497df222442d891497db0c5419f4beb83661c025f4c58d0b752f9e037803897cb06ac08d4ba5973a2e94311875281ef036407b811a8f0f1e1c32c4be38c4618542cf87690e06111c06c846497c3224c00d801100321ea25efc5250da1211643f884497bb086c2e14a25944a120a5edc1b706692f663fa86410c722daa5ebc98d0ec52f560d28bd382fa046a5e8c1af0abd2de633e8b7908621c523bbcbc10eed2f3e37286e91169246e48d8840979b104c20c867a97970fbc1f6846897930d541ab8692978f104c20b855c978b22543728830978710a426f85589783118c1fa84648eef1bfc3bb84f4977f2ec438987190ee21dfc29b8443126a118c1fa84f4977b00b437b873c977711fc2e04bb9976214da5dbc34d069211925dac63d0d812ece0d1817f02352ec622284bb08c52ebe29680fe975b1114269852909812eae4e680fe975305dc0bc86d0974f106420b86cc96f319f433b842916f12e965ce85a706ca1d4a5d1c6130d752e863118762973f193c3664b9d8c2a16042d14b9b888a134c2314b998cf615543694b978c9a185433b4b9586e217c42d94b938c6a1b025c8c24b04d521160088844971f19dc17f86490db52e361a2833f06261d125b4c83316d12e2e2218b7e96c300445b04b898a6203fa5c3c30106061c025c2c63b0c6a2dae40d8b6a9707181c3314b81836e06a43f54b7f81c6138c2314b7d853a198a5bdc42d084a2dc25bcc64d0ea52dde2c4867d0cf6184c32485b30b9e0d645bac389074d2dce380875b071d2dc6294853112292dbe2aa867c96cb00445b24b6d888e118a5b5c01b003200443cc4b698036006400887a2946718945194b67885224525b2c01900361de25b1c6130cf92d8600d80190f1d211600d884496bf1dfc29b471d882a1c741c84b5d856e19f25adc5b90b6a10141c14b598d2a196c2e74b5780d609f25aac857110a1bea5a9c2b30c2e24525a8c65b0b1e18425a7c57b0dae15ca5a6c2c7057e2b725a5c251041a08840fb868d05d60b9c082831b01360164163823e9693040c0808129130e016404d4b4786122d16162833a96870e0401b8643050d2d0652d8018967f162c3494b3d863e0bf24e3c14513ed263616782d10df121a6203847890cb1024202847890c3213417b485d863e0bd242ac04f017d1506227814909f21502160c2c10592215242cc5830d1504062288101028e034a42ac94d013604f417c48518d6e1ac426e84f10d461d8a2e9c5d30d1a175a426c14b07c5212e43f825104aa0044422c0190f2d20b61a88478902b093c128876701351fee01a80748fbf2a2c37c87350ec618b410547c190660954008883304a2095400c87a28f5f02444c6401d8f5a00723d4c7b310291e563ca87c08f471e743fd47998f361f7a3cbc7a910a11e4e3d587928f231ec43c8478f8f2e1e3a3c4c7af0f111e063da87808ef31e643bc47738f461dca3d0c41d138d0fa63d383e88e9f1e943a7435380820d4a1a3c79f068d0e6620e8398872b10741ca4397883a0e5a3b3c7a70ecd0e4620a8390871f10541c7438d882a0e321c8c34b07210e3e1a5838e871b0d2c1c643e98f420fa200dc01b07d1004600883e8803300641f4401d90b2007240ac86500391f063e0801c8ff720b400e47df902a00723c9c8550039) (ReplayFast.packedGroup 6 0x26525f1c0e918622f8c16c4df181d2118a6f7c0d916d937b618782f49bd70c2c17c4de98a1e1afa6f3c5ed1bcb0d7c683413f80ee04fc0b64de3828a05b26f0c06f050d377e36882970d993776185825b05e9376e127827c9bb3051417b4dd783a2019c0b84ac980760d1419f829b016a2b226eac7190e4e03fa6e9c62d1ba3139435b4dcf8e1a1d72398c7310379373631f85ba952f16441068a969b5705140b74da3828a133a5a1c37d16852d260098b4893bb0d2c4ee4b4b802a2d2a430c01310c1348e2268d229853164c61445d3883a10842e94d8989c22a925bcc52d16f1320615d8c809a57104c6954bbf882e2efa48bcbcd122d33865e38ce0968700d45a14d7f869235fa5bdc41716f5319e20b8c6698f7106463d4b6788262d9a293c4170a4d2c1620b8b0496e3105c5b84d31842e36aa4eec41713b933be0098d3099130d246774c2b8d523222502c34d1855251e6b6894693d727ac5024d158be63452527c5dd149d29861638da28bc317845304d5d8bee35726aac5f71aa9359e34c8d66975b1aa45d64b958b122e523d7c08b0f5d288634f8a20979f1a7c6c4491b979e246a5acc58f16b12d964008b648ff7101c3fd47a180821e821ccc04107310e5e02083969b971a3401a80330b7537260b8816b00de05043c04db3912e00446d94dc784aa0bea6e2c37508ed370e0d88a3a9b8318e435e4dbf871636f621585e5074d36ee3148d6a9b7313e4282801a9b6f0d8c10385a49b6b052417d4db3912e006c00c87809b6300a40794daf902e364c40f4d2b8ce634aa69ec57f0bc2168a13bc6390d8500be034800d006e00bc137827705ee02fc2078161029921860a58017001a0f9c4308d3d05f536b62f2838b188f311c2424dab8bee0de46ae8d530b7936a6114869d187134b61658d2c9b4f18f41434b1385962c4a66bc0e919ad369618482e69b47084c5894d9994f619da6acc69f1a5124c634e893105960b0c6cc4931845217d46ac893093bb14b429489dc93d717dc4f54d598d1a08a42fa8d589b4317dc2d94d9f86ea27562fb89d49b3b0e042dd86c10b1613fc2888010987317cc61c4d9b8c6a1af246ec57d0d0a23742dc4be383fe2f8a6cac3091b290e5602083949b33253458e809a80c3346c03082449b2f089418d82e69b2b27dc69482e89b2717946c8c64f1a25363e2c882230ba136361c2847897bf2f7c24d4d8b8d421b3a6c4c455021a126a6c3c42d0372157a6c2c42d0ab9360e0a0816e94af17842bf8a569b0334346514d7f86ba0d8c46b4d7d8a5a263c340848083270bac0c982e69af7065c24d4d798d421b326bbc31f0db535361ee8d4c9aeb18946b9c203139d35c636d86d9032e15226b2c9df070235942c585130a0200426b7c47708ea100c1c24d6d807a00fc1754d6b89d21ada6b4c2411a360b326b3c225064a0b9a574c2c7009e2ba26b2c9df1ac71a4423c4d6188a211e2605cc0b0909357e16388e89abb015c1bc83bc9ab718a44e14d29819a34a26accd3b05ce091c02e894c9a830c2417482e7044a3504165809b031a27da6abc3010cae1b3a6aac057042e09226a9c401087d354630989c29a9f138429686a10d5e15643358c1e9a9b0f9c28d48ef81c623ba6a5c4d10d7d352641b82b7100931762968b390c9e086c62e4d47906a0adc4014d45907a0adc4054d4390760adc4044d41999a0cea69fc393077d34f6150825e9a7700ec01f82469a730c2419e4d378a4a2b1a69ac5310da134c64a68d31013534ce2bf85dd0b8534c608582e89a5f0adc3dc4d2d80ba0922695cb670cde1812694c18d0221349e256847a9a4b039402281209a4712744864d218a7e1b7268fc22b05d5347612b81f69a37090405a82449a3303bc07087c89a2f1a8453e4d158b12085c10783530ba928ae45d887b114628ac4144b618fca2d82689c38b0a5a170433f86cc93d306144f445d78d3617d41c985d69a230a8415281f69a1f298c3574d0d8d46186c3584d0b8c5e34261018c929a0f1194682c6850b412f8e2cf8be3088a1192681c4d70a52156a680c42b0ab130262c08c0899ff193c2e142ed85960b0c4a6809b020a0bb267ec1031249242e084869f0942242a67dc4e919f3038454f4cf7820a04b2676c69519d932a626e8ca899eb080c3178cf385aa33c634186b092bf0b144af422d8d3a08b2677ca8b0ea20da2676c65f062e1b6a675c4e3150133a60d68c5699cf028c4f84ce5820a04c2671c133030e04ba670c28d0abe156c05581810e01337e33685a099bb0a3c14585c299b708a434e82e699b30d7c4db4cd786be1192667c1ff040e26346674cd581b60b5a669c2d50d0e1692668c1ff0df1333e16b80db0ded33360e881c10135029605180a50cf9324618a8699067e0cf4648875e999700941b64c9b99361ac2664c0a501421572663c6870b852b6e56d8460998b07ec64a4cc383ca0b5230fc6a30c3e1ac2660c76303ca1be265fc621138532f62708af892c713844b18a64997707fc16a4b538576189c5a94cb98716121a65bc77b0a7132d62208460996715f42d04cb189c2156a657c0d901ce1bda656c68f08ed32ae26a8ca98d4a1aca653c4e5194b189c35b4ca38d661ac41fd84d50ec5328617f819b0675327e0dc8334993b066c09445278a5e149c48a4c218a4a308264dc67f0b4132662688474992f))) (q (q (ReplayFast.packedGroup 6 0xee441988931092104420f842105fe023c2318bc108ca13443d38e0510022c845da888b18d20d9c3b38b2305ea1f9412584db05ae0b743418687131a167c59d8763112e19343024c69888611941af85e91782221c436841b083a0d6402b83bb095e1f1c00f88490822107c21082d705ba26342cf8b3b0ede225c63482bb170d381608c88931092104420f8421056e0b5c16e833503d20b44016820316762a2c37c88970ea21b045c3836b0c2602a45e8c5ef0cf91e9e4248411083e108416b82dd013207a4168802d16761be45c38896811f0bfc07787e501be03a40478b2f112d02660dc8c56811f1f1c17f811907ae0ee441988930132023c1f082f517a20cd40cd8e05110e1e9c287825f02e2003c03b4e058606104429681b9137a2e1c3928c6e97a30bfc08c82f506061f1c4498411056e0aec4008b870f4e1c9444380fd1c6528762188bd0928303bc23143b98612046444983b9143a381c3748e311106250444b869d1c0a223a718c69f0771381e3e3869f1106381c4438941112e220c296811911261afc268855b03360cfa703c941112e0464449841b083e381c3f286bf103603847184a1d9282225c1dc811911261a7c34e8883111e38143748a1c9c0b193c2f188870a5a307c33f86810b86120c6cac21b01ea0b9250ec1db067d250608c8893083e1084702456789c628ea291c42b0cf512660e68b4487732cbc44b83b9111e193c2f18a15083a106c20f8da5043634cc2e185c7111615f433f8685173e12643e38d95179e1d9c17486931aba206c07a844d10da21fc0748a1f073e047224cc3b9111e04644498b2f112e2874441852d0716221c43686e9095e12621dcc22905cd046608c8e3b112d046671e88330d56106c20f86c50a461bac71f811903b6206c2b3887f02c615cc25284af1ca9046640d856710fe148c36286ab0dd60ee42b681191106110c71f8e430bee1f1c71e8833083a106c0748a1f06b20ef4021811d01ea0c24172823506750ee671f8e430bee107420d83b906b2159c43f81191106110c3e38a1f1035046620e8e3f0836390c6ae87c70ace21fc36286ab0a461bac71e8833083e128c24a894101ea010c729819b03aa046407187e49c87159c43f8e3f0d8a1aac29186eb0a9e1a84424841110da2fe472184b508fa2a9426c8e57111e2b8c5cf81810a6e1dec63f87529caf10742108e569c871f1c2b3887f0d8a1aac29186eb1c7a20cc72981d50fca038c2778e43147e220a721ce531c7e107420f8421092a03d4721888f1caf1a6c2c485f30b9d394e36286ab0a4639643754e438c9e1f1c2b3887f0bde1b1435585230dd638f4419819b03aa1f9407184ef08d2118c08c8685073e17022b3ce3f0d8a1aac29186eb1cae382c4368e5b0ace390c4478e531322220a705c41d083617dc7054e5b8d8a1aac29186eb1cae39662a78ad3161d395e71f86c50d56148c375849d09523956441886d1ca63922725c2c504e1148e291881a9a9f188446745238a4638f4419841b083e058c72588831a9e221c2bb8e5503aa1f1c3f280e911e1395620d841f03b615da725ce3d1066392c34383090d3e0b9c10d8229111e178c67f4e4b8a4638f40b188d30fca395472587c69cab148c3508e3d1066106c20f81cd0aee262c4434e4b94f2148e43f8e4b110632fc44586a11c7a20cc20e841f0d3e384429188f9110e127c436842b1c86223c3278ae30cf60bfc156833c9c971a8472a888f1c86392a72ace5310da193c350841b083e307c44384a915a615c2729c64f0bc61a841c58dad0b8e2b8c07a8e518436393e17f82e49c9b002439d82088a47107421085db0bc6148c4474e4b93da222a724c88f1c8717cc2e94e418716120271ece3b112e390c1818301112e390444789c3112e189c30b8e3d0d4221242088b9f066a1acc25d8b529c8f13545a94e3d912e0ca44248411033638f444381b9122a391626a8aa49c8738ec44b86a115c6223c720c41d04521a7461c8e3f997e222a71ec8970d56106c20f86ed15a615da54ac19b07be0f841eb84d102aa2a545b04e3b8842107c59d4e398c4e13c435b4e378c521ac270bc41d083e385a6acc2e71ab20b9271ac1cd067538ce29689bc9c63134451f887f0a0e221c2968e2f8356156a3d3c7a7012e023c28781cf1646301c40a4df59bea0b72597c41f08422cba716c681173d38ae30986210d82224a714c45106a92426296890883db160c0f64e2781ea121a657ccaf0e29389608182ea9c471a7c50e4e218d120b5270fc0ab1229327e5c382b5193d384620e841f093a384270ec98d19761be270dc2ad1c1938660dc87049c2f042424d4de18426378270ac7a7012e023c3b38815041a09fa709cdb70e3d12660ed84989c231a7c47c4e0f856a2452706c2ff0659382e1ba83b88ba708a42e94e098a2e140c00d4e078dd2075428785769c0b1b9436f4e03841e083432247338326365c04d41bd8e6606f2700c163106937fe14e86649bf72fcc06f86f697332e641994df381e2037c4e6c9cd18dd2bce28981709533088c54b4995932a2c82207c513081d265600a8a99053626540c78af29a2318dc6fd4a9984a200546f9820d15322d5c039801b0b260bec688818f013537f63208639003537ee31f801a9bf31af420486be9bef05ac0b780af00ed244e1ee89129beb03ac4c64df3828a) (ReplayFast.packedGroup 6 0x39d62f989ea9ce7014c0974e71951a220a737c6410a2e1b026afcd5f110539b637186d89cd717643d085d09cd317bc1d34add89f22b72648c6e51921399e163864111d1399637286be946b28d401f8da49cc718d42dd4e6180860ea272fc9ed115d397623a83b108f1396e2c486929cb3144470a4e5787ea0e9a72ac31f05dd394e2f785e910e9392622d83b907bd390e112809a9c7f05ac0b78187015e078271ec5111c7713fc6d94e3187220e9a56ec505093a2b74008801906a623e2715c49d1c12313270bc0110032006c3c94e158032004400d801c9c230d442dc4e0b8032006c3c84e0987020dec1f48e078032006c1a84e058032006c6fec0110f21370e288863b0d7536e6372890e9b3b0dec31f85bc9acb0ddc1a84d418a2620ca69fc37708f534ae00d8772992332444ab4d119136143c3f34cef916a143c3f94cdf8d7e18e42818844999b05f408f4cbb851a325265ac3590759320e69482f6971b14445b44b4d87021e3a5a5c69108de16ea5a4c55f097614ea5a0c20119892cbe670832e8ba711342e9408f811e3822399c08f0e652b260478ac89263023c4984ac3811e2b0a587c08f1bf92bfe0478d1095bb023c6dc4995811e26524f4c08f13d12a560478d9c85db023c1764a35811e35024ffc08f19dd26b60478d64927f023c49f4497811e125a4cec08f199908b6047822c9303023c5c64011811e004200cc08f003125e60478b4092ef023c5a44745811e1d124a6c08f1699251e0478b4a8583023c160401b811e006a486c08f133923ce047898091c3023c4bc4897811e2b72449c08f128d223e04788f29117023c4704887811e25da441c08f135921fe047894c8137023c04d437380ae0dcc69f486d8c7236ca424c073163205c2419c37d08f5206e0478aef003200441f48bc8900314541dc82550fad1f9668a89fe8f8f07fc3ef40618be601823b3c2ad049101862c48d1513d60182302c0b7017a091a2e9c49f118d10862298da2883f03d44bd441d86ea11ea20dc803176a22721f0c55b07de15721efc8a10fe2144c2808be08773145427f851116c10cc607a82ea82330094476408f811e206a04bc2b70661023e1dc88330232224c424841f0842023c30282ff012e0f7c26885150a0e1f9444381b1066a0adc159880107c21ae431e86df1116225c18185d305ea157c2ad8d03111e092c364857f1a550f8608c889310fe1af21efc11911261b0430983df0c0a0ee41f04411836e286a1f0c2ff0232224c43f86be87bf025c302808f077220cc08c88930822106c20f84a91c1615c444586e30bd2225c18085d3111e273c32781ff1a6619dc10e82bb0e7e2e1a04bc3b910660464449808f10da17bc04b888b07be1afc3608bb50c26200415b86770cfa10ac44386e3112e193c72443df8232224c26885150a0e0f843f2409790da0ee441981191126023c04b861307be1f9436084d10a0e0f866e1888687bf046444985151c55025e43685ef012e0f7c3f2841d1a1220021efc1191126023c3e383d78a0e1b0204bc59710da181417f808f0232224c1ef809707c20f5c322841d0fca1d9c3e3890d08a22c223e3c3b9106621b42f7860505fe2124208841f08421f1a3b3c3b9106617bc30282ff011e2124208841f08421d9c3e3c8870362272c520842b119628ec62d82b30cea135c0c086cb122a225c32586e10d2a223a3b3c8490822127425588830f8e03840d4890105ae0b7408d8d2505760acc0f486fa883b21b42f7808f083a023c08c88930a2a21b430282ff0772107c2108887121e1bbc3b386e111061a3c34a8479111e0d646df487f965e1bba2e9c5f50ba5107670888830842107c59d88970232224c28a8bb511161b04309841d10da293c44782290d3a17642be869119061682302c08f0232224c1dc88330c0a1f9428a88c31002106c20f832d065e0aec159819b10fe1f1c0d181b7110e2c3c70884a90aee220c43686e30bde225c08c88931092107420884210d822ed4309888b149e223c114869d0bb215f42d18db703fe325243fc3b910660cbc0cd808f0232224c30287e50a2a230c400841f084205c4037887f0956243c59d86ee90ff046444983d7026611ec02f8bb50709181608c8893065e066c0d481b10f8e221c2558507161d023e43f83b91066023c441860505fe1d9c44b83010606388c3e380e910921044469ca7913f21a240f48465005a32543d3c2bb18051d9e20f842115fd1816047888310fe0ee4419841f0842230c400832d065e0aec1598b3b0d3e1e9c44585e90c0a03a40778cbb0f8e1f9470b8767196918162f48421083e2cec44b83b910660cb416b86050d061a1c66f86ce8f4f225c41988c31002395c4478e0515c61f9434188d2811f046443f83b91066224c221808f0f4e03bc3f28e0708c213444618801176a222c2f487678232224c2688bb511160cb419782ad03362a540b8806f0ece385454c8613146a223a703c7a701de1f941dc8833083e1084196832f056e0aec15988011976222c59d8e0499770d6407487c701be03c4424841d0822106c1af886d00be0eec2578887034e1c5438086f7131a32ea702c11911262ed4493850f0ddd31a615d83328f4f110c2328605877220cc4248411083e108416b82dd065a0cbc34181e905a200b415d82b316761be43808ba9112d023e43f84430232)) (q (ReplayFast.packedGroup 6 0x3c2c273c52d0a52105c78888a9103e214c43887e90bce06c466a832f05fe0c0436582e50436170c343858505ae2dec075855f09ce299a749c71d06623a4c44f887717863c663f781b118b53a4e38e8f0b1e2212c464289871d263c56776801312ee04040cd809b178e02741f0832f06060c0478a4f1787c22f1c3f48c490e0a340c36686550ed132164098819102e1f6440f838b0bce06c468986550cae35f454881af07c23212749c1131dda3c2417f83030602252c4cb82e90d1e3c4c00f80530252066c5e3855b0aba0f84268847906b20e041be8e931e2e077c0c5818514de0cd400880ab0bf61c6438287690e4e112406584829e2f027478acc49173d3a4e43887e9114e10b466a8e9312a53c4e416878f09a2241a784cef5130e00ec029805901360c744a587731e121e4a788c4a10fce06c4787c32f1e1b0bfc7114f0b86620e5c1528bc309613c261c58d7c9e030e2c1d4482d86aa20b25e1c6ef121d2e6602c8f0095a3362445e471d97321c742538f051e0e14b45688bc29e0f36244554f059d8233ac6c4882697872f0c02f89871e0704a464ec1bf1d212f0e6c487b29733327407a871d094e116c5cc8e331dbd2e6638e8c9d007a040c0828331094e03d477d812517320b845e1852d05ee051437786bd1bf22c3470b4bc3978626f404d8b0385ee0bd40a2825704b6385c58187929df738cc4544b999df614b420b805f0736365c04d809d0c9e178c5cc82ff170e0b9c3ad821b071a171a5ccc64f0a5a2b8c5cc86c7055a352410d823f128e084c3c94efb9786365c04d4bc3813a3bb44de88810c9e2e7c5e186d30d4e1aa46434c9d8e3a017c2538efb193a3bde22d8ef71dbd3c060e581289dff0ab41964efb8e3a017c77d81289dfb230c4024efb8e3a129c0cd81cb037e3be64c3809b0026002c00a87931def14b42ad8eb989a23afa721c9971c860b925efc4410d022f7a363c67f0d8e170a38ec45b0962042434f82e905d6088417f8331072e26fc75c871d1db93bd64ed81289de7209467587ee9d73116c2588397054935ee00580530252066c0e581bf0136089474c82e4854b042434f8d6d05d20bac75c89bf04420a94094805300b20d546bd809a9de31f9c68b88a098d731ac5c34eef852e171a776c34b069a214c29684809dd71c9c07e4ee9837e059a773c0a10e613b9628b8db29dc71fbc770c38b0fc13b7e40f87e919d62262762c2b5066939e601d8e7896f33b146be841516f12bae009814115d6026a76ec78f0f3233ac3cb4edb8a0605aa76ac2a91cd53b3e4558e3311410cc6198884110723b545634e1389c62ada563c837152f14b4114869d158d0cc6114869d066220844428857152e1fac17582e7024e0bfc197832d055a0acc11f8ecd03f237d254bc3311da2384c25887ad04521a744d282e70e660bfc4618807152e298400e4e13845204245108ea11a3e0bfc00e871d865e014c64e43319d9e1c7441487d9036208a434e82eb0212207c2968e13095a0cc2709cc5b102d29a653087988e3b08a434e871d1da20e5461c8e1310ce1fcc456887b117606c42f68335065e232c62d809905660ab417f85271d422e740938a689c271a741148e131db306c4513ca27065d3b3e114869d1d9e20a476a881f1daf14b456343318662207276ac2290d3a280a563ced30d022b1c17543318a5a0cc44de4ecf829e3b44709871d09621ed4114869d134a0b9c39982ff1186203c54b8ece8e3b042438e8ea1034e3a62709ced1186e1c74258845b1c253b4e114869d144e263a709c69d04523b441ca8c3902260bac173812705fe394c1968ec5055a08fc0fc82d505ba1a0c34382cf05a2263c4388e13114d3b46114869d00be17d412382ad144e0cb238ec2290b7e11f408484a714423a8468f82ff065a0cbc0cd81b90252010c029871d0ee53b3e5308780835f06bc6c24ecd833e06b43804cd585a23352756c4d509ca3ab261bc303186d032e63780fd01960b5a765c52d18a52dce20a8b729d930bdc0a28a5b1cde385a763c6410d813b161a58d7d10a53b0e6758ec19b121fc26facdf505a93afe37786be9d5b17f47564ebd80de1e5a68fc69d1a3d2c0e28b807102e128a61af8b0314511c762f7842b05661c72484c8a712121fb275dc69d1ada220a75cc125157d3a0e34e888300d6072c4ca8a8d02ce140c28b814108b22f2462280109cdb113c6d149a5820626921bfc37f00712afe0e58892937f115408680d3137e2f3a4ccc5911d0501062a18109094a125402086e31cda26641548abf12193ade08484a112160e5c75ac05f025d3ace0a080d293770ea44dd80489d630d7c52f4eaf8a223a5a6e7c3a7075a0e446e7804899230c544cb8c909d2f004400d8e969d5b026448a412b809a072c0954eab870211da38ec71d07553aa611482ec9d4f014c02f8d6e9d4b151c3704ea3870208642dd4ea184520b9274fc059026107160eb81c501353a7621183ac9d3704244bd4e9985fe0cba4b8c21512e13a5e00c87949d2b04b4099810700b2026a749ccd10e013a460e5809a9d1f004400c801b0f113a3612a8b509d172bbc6d14e89900e18e470a4e878a2a11ea55fc88f157d3a1631e85ba9d0708ac2ea4e819ada24344704975844225d273fc21700ce00e273ecb3f1c1139ee026813280b7016c73b4e7980b6026a73bc1cb0265) (q (ReplayFast.packedGroup 6 0x14b470f80f505d20bfc6be88d91dc53c3e40f88711152220442987e90bce29040d88cd5055a0cbc74982ff0d962384174809d00b2040c5568b86811f35b404f808f1d0f365c4b4805b01352de602f8a3d0bee25d44a88f1f07323c3a51ec103025d023e04f8397092e023c45388b71b2621d2396c5e70716389a047c08f0dde249a047c09f072e125c377808f0a2a3a1c23a844f0d7618d4704408f95963cb4047889f1a8a3bec07a8a3d16f1023e3778ebf1bf21af42818635011e004400c872c9e5b21c44548d490a47193c2914e518fce3b8c7654e279c4e3942795c7ef1b261f8224bc109092d2e3627f8b8c9e5305f42414f27899a1162568cad1113d3c96779889e9603110c5808a36809b3c7c441804d1ced3ba609e8ee89e470f8446489149e4304bc09689870166026a026c883132a01343c94f1f8d3e0424097812d0166224a78dc2cf15ef0fdc64449b1836214b419a8c37065e15741f088c913612736350852d154a139426a8d571af230dc32a891503720cd44dfc0ab0ab9253e1bb8038922f182470b48e587721f9a198cd89107d027e04f8829013e210445a8331137e22b445f894f114612b443d8897117e228c256887b07162a442f380f5024e121c2428c470a5e1a2434285c50436239445f887b0716179c44a8867047e091415685f90856245c6de864b0b2e31b41fb8af71995225e1c585e710ce044c44b87f30362335419782ff05ca086c2e286870d0a161c16b8481090a03ac29789cc912f1ed444b4f118896030c2424b7b83ca17124a7c09f108222d419889bf073222fc22d8ceb09621fcc02f88410f6a253c08181051e220b8c5bd87811e32203c78e89751e353c762fb8f1b9aea22ea78cc20d047e3c5615f82c701352dee78788bb16f609141098f139aea203a788c84100be253c0818f110f02285417f89471186203a788c10500be1ed478788bb16f635d44078ae90426026c112824496f70edc6ba880f16ab084c5f3494f973204a40cd81bf129d26fe25084a711460e5c45a882919d61fcc34f810912b61ed44df8b990f02014c6d88129012a066c4a7ce991c8525065828b9e9213242444e472d9b261dca152c225047d027e152883910ae221419888b11042250407a81090206049c1cc88a516f612b444d8443137a14cc29a8f110fd603bc66a82d705ba253c34182cf005a355c37c8b550e5a3b3409c8335013e055a788cf0d0bb6177c45789751e1e0072786c14f107222140898f0d003a08844a388071e220bfc1808a150d1a3c4c11f81f7055a095c19a82cd013a1cc2789c1f105e93c46197832d014e0abc3984f0d829e215c00f8f0d06021b2c3648f0f115e15fc34585c3059e0b4439e4f0f86f239fc6984f0d910a0cbc19682ad014e355439888af0afe33725bdc8a510e6179c1c5864f188d25064588941114a1eb442b888516f612b402f889b0252110c0cd898717be1fac0778a81065e0cd44a782d705ba2f0426d82ff055a00b4343898d03f20b9412487630436176c32a85c297bf2e645ef4b7b914a215c44288730bce0e2c5bd87eb19aa3944299853519723c0c197832d033606b4094804307560ea41f6802d14ce171466e81e516a93c0e17f86cb18ea0b92756c31d129532e666a82dd05aa03ac3418687059e355c2e2873d8dee1cf410e4b7b8f5a225a4a0c4a7072e1a7c4ad89bf003a014c094819b1e1d139e55288aa854b0cc4273881116f6149429688370d3e042425084a7106a0e5c24d8441054a25025bdc4e7066220f45bd80f5021220dc7568835095a32e44174ead937a20da5bdc4e710220cc441e8ead0fb62dec41b8f03106a12b441785e70716394624086810d0a1b4472885c49e07384c41b4b7b89422dec41a4ead89ce1e7444b4b7b9e1a2dea6d8c0531e052f7e0df809a96f70cc425383970d3e2f7c5bd89418fb6138c4a04b7b8d3e35b44c38e23063a2e6404d48979732261c788831d01351c7610086f889cf1c741988113112e2dec27380f50212361420b85290a6214b445588530d421ac4552855316a60cd26c2ce1f029e361441288171972207a6c2ceed1b0a223445e86a1154a35e44e18c371bbe3ab26c2ceed1b0a120c24386890d02112c20a838b0d9a21e432a8ca305aa0b5c3908db09b0b220445588710d422a946bc8d57186e139426a8655122a06e46c24b7b894e12b444c889f114214b43508b9e89cf225c38e8331072e2dec2588f090a5a139c4558aa50aa60cbc17f8f109e133c6470f8f09117a345c3f74f09930e044c6428f15186e032c3928f0905fe252c4cb8f1300a604a40cd8bc70aba0cd40558b869e332e644c38f1105fe0c7404d8a8f0f653c465cc89691c852dee1528f10912f1c741988b7b01ea04240818105024e225c2568899113e3c2e2968e2d9c5a120a44bc4b11786387c20b852d1152207c43887e90bce06c466a8a41055a0cbc17f86cb155a2e1c04e82b5112e268c4024aad90a637d40fc823f043608842e187930b0e2ab270fce1f1e3221da70fceed1d26120c24386810892105477186d10d9a355c0d883030caa0cd42ae83e11c3d3a4e43887e9036206bc61b832f06023c5a5bdc71d06622dec25384ad1132227c43e884f0a5a3a4c3f381b11a060cd4197855d07c230dc4d8c301015631244d889149d27261c4b48b99123d2dee38e83311d26) (ReplayFast.packedGroup 6 0x1a743d6805300b2125c0818105003a026c4d88a14837b013441081bd116620e404f82e111362a9426886a111623c7c452847b06b20fb443983751cbd0fb62f3838b1cc227d2170c6a1116220e46ab8aa50f5a221404f84ef0fd63c7c452839908860b8429a83ed121221ca1f6c5350226179c1c589f5155e010c07a80cb07563c0c393832f01521c620dec04d104206f43f588b11072215c442809f0e82226c78f88a507320fb4439805f160622bc3778d75100e1af432086390d7e13fc70a43ed99aa179c1c5872d197214cc4fa804307520eac1f6802d14ce17042e28655198127d6396838b0bce27d407a8c470d9630d419749f59e0627364ed81308e8333540778a8105ae0b7427684db0d061a1c34482cf1aae11940168a8b0e0600244c687350ed21d047668655043a0cd419785c3170e177c15a820a837b2f0c04f8f1f0732013445288b110421eb444d844305c214d40de890992122de445749098bbe017c51e8f0c837b027c02688391042226c17085350886053c08988730bce0e2c24280f51e0604bc02183ab065e032c054872503790b8639689bd10e603d475a404d813e01341708a75107e20f4350809f1e3e20dc2968b9e85c3013404f82e1011e24244e6869d157e03d462e82290d3a22ac5528a2709a2154c4c28d790c9239aa4e6ca97158d139e11484978d3a0baa170c04d013e3cb417084971e0a044c273852d139a017c78480f51b092736273852d025e03d42418681183e04cc0cd83350cde1572273c8ab1a2e1fa2170c04d1e5a027c743868f139a11d423b84d10a020b8401d805300be35bc70484e702060b8c1a8820f1851139e784852d09cd0b863478475025e04cc17089f4939b0134796809f0226273401d805900be319407a8987013606fc09649cd809a3cb45638c6b01ea14b45688eed13993196563852d1b0a3bec3968c6498d7027c0974abf957e04b24e6cecf090e10544e64c6590f236244374ac79e0e226224bc4970fb22ab668b8826892f3b0c778404d813e013424b8a75811e2b1a24bc09f107a3cb441b852d0e5a2ab4417404d892e29d40264c5d8a5a120c3408ed2960308a434e85f31a2a25aa53ac09f011e242654b89089363164476a490984521a7476c87e8892f027c026869d1ada023c114869d092e14544c28e6b03260b9c1548e76892f08a434e8ed704521a741738e8305fe3bf2047c2290d3a042424b8a2112b639cc1a9404d92120134047869f013e29d42968eed136222343f781b10aba0f8461b8335065e02ac1808f231892193460f49b18a5a177c7138415071626c43f08aad9df23ad253aca7512120134047869f0d1e027c40f88a90fd206c419a82ad155a017c09782e3047e07e437789cf0c261af2556c7e90362177c19782ff066a15fc42985971d26335436585c304360b940818aad00a635ba556c2ad155a32646704a7592120134047869f1dbe3c9429685df1c4e3bb420a8b01011e1a7c0268a7500be3b7c296809f1dee31944de492580be2c0a484c04d011e1a7c1cc809f1212249402f8f3116070dd42fb83be924b1a7c4928c85103d249634f8113124a223445488770fde14b40d781b11c3e335461b8c6b065d249634f8eed160614b449287e11dc6179c7134b038d3e1a3c34688a70fd23aac0d88a41065e0ab417f89971606016462e8103020a0b8c3c9809b041e347262ec94b1c8604043c94b038d1e3aac34f812f02060b8c3c9820f047d2426026808f0d3e0e6404f8edf1e4a242453a805f0bee0efc4ba83791dba040c098819b1dee213c43e8b0193621f9a53acedf1e4a3944776892583622f1c4d8404d811e1a3c04f8a75124a013434f8b01104a3c5c40f4b018d3e013402f809f1602227c77d80f50f623172580c04d1e2e1a7c026805f1d220b847648a499aea2012026c69f013e013444f8efb01ea25a4790803b025d0136026852d1afa03d45818e90809b1a7c6c8809f10e22264581835f147a3a44524803d00992496047869f0732027c580805f147a3ccc34f8f1712493cce45b85f7077e25d41bc87909e2f14b402f8e911df303d47164b01813e023c3478a7516012a6e54d83830b652c06047869f1df2227c45488770a5a3ae45804ef99df22c0e02c803b0d3e25a404d8987063603d40818123160614b46be4ef98d3e027c492852d1e6635f2748c09f0262072c0cd869f12d23be26bec9bd090e35961c5886e98bb25a409889871d2124964538ebf0a06145c70b86350dde1af2047c09f011e35f402f8e87124a3ce46b6839900be317445487ef0a5a06c4197855d05fe108c50a82e90776040c6b24c5d8bbe15fc62e8eed0fd230dc0d88a41065e337417f82e711c2086c04e85c30d963c5a79ccedf0a5a3c942ef8e271dda10544d887e7137a03d409882e91e6f066c74c49259d0e042404f8d7d00be0bac10d808f124a125c1c48f250afe177c2e24e879afa35b404f8e869e6b0d642d34f3381ea04ba787cd75100535f66b6809f072e125c6be809f1ada3c3a524c8a9149220126c8c825102e207c2ef8d909e1f365c4b48e778136016473b408f9ada027c0478f0f1e5a0e647978f31916e222442d87ed1362229a797c05f0bee25d41e083bf06f2254408181310176224a796c09f1e3d249608489249e1f35b404f8397092e35f66be8f0e990b14b464288249afb))))) (q (q (q (ReplayFast.packedGroup 6 0x153c32785e3066a23d4767c09f0cf5386675a850d16d5280e34f8a02937338641b089b89cbf068c72f4d7d865a0cbc15d82b31af93b2e39f821c9d9318ec5b24d2b803200446954a178a16285a761c1790e612fae0d18bea9d770d241a785a09d6b26540b8816b00de05043cc4e9182823a440b54eb18f0614da749c02d13193a4627e850d0a6904ee63f8bd68217042c09d80d29a0b34142334c3d856e30f2743ca8d1d7539e6257888f025a04cc0828e789d070d2c1a785c09cef110c7204e6789b21aca731c38b0c9e1794615867b0cee17041f8842f0b0a2452730c72d0bce0e2c3658c469c1f073c0994b0987ce2c22157c2af1c1d36266c486c50652116c51888209cbf06cc38a4e3f828238fc6c180d300e6115c29a4d898d8a0ca422d8a31009a1eec46d86c50652116c5188d89104e01343dd8eb91032397a1c1c2f714b61e6c0a288831cce2daa01ac0350705389e28b8e268eef1ddc5314e5f860606dc628855b0abe37bc51d852d08622e1c39280ff023e046c01088ec8843140c2104e1f91b62082697cd2f065928c60268a310f7a20e441a8e1f197a20fa72cc2930b85387e51888350dde352c70f4e518c822da2713c63b0d81387e0268aa10f79383e30f8e0e9c33187c5eb4dfb84362ce25ebca9f05ae13645eb4de38d9e0cb433689c299c31d541b447ad932a1eb470a8535140e01bc1f24cd78c72095413f4c9f8a06378a635c1f305cd2f7e1b2846895cf137c214855e95c3145c2818e9684f31b0432086391d2e05140b6827905f528c60268ae114621f2444d884f10fa22840db83351de20ab461b88db13862b9c309826503f2200c13f88e9049e25a448f4a3195c2013451887cd110a215c45980e905ae2be434482cf05a2136427582dd143e270c016859f131a2a2c3b187350c3e082a518cbdf197a03a44318a3109be29625efcd890fa52ebe34e822912092e261688c6a95c3013457087cd113603a475c8a5895c33ae45704b418146008c64a4ae7836e0b5416e8c97059e0b440728b870dee028c0478723175e047a518c1b714da29e45188cd717112b860268c371b0a2fd45708ae70f921f9c0db88db19aa0cd4681830102712b9e6758ae714b12b860268d8517ea30dc57087c9036e236c19a855f05fe0c041568ce10156108c17b81451c32200c5a08c9695c301346c28bf514b226fc07480f1193e2f7c3dc8ae1132a25a44d18d911e6e387a5efc1fb0df22f7a64fc04d14b203a46c28bf501e20b544c68bdf1bf61ee25efcc9f17bd2e2634482cf05a2287c01286f715161c8c3a8836b074a0e7c2ae8ecb1711335e34482cf05a2335c50f83670dee1c24391804b00fa2ebc6644e1f94b60bdc0a28ec71d2d38664b489a3123e265452d8b2305ea21143cb8641005e23a26fdcae11d7d3646575817100de1e52570c9950a2e140c29a8e970f2a18e412a8ae09b0b0d341a4884f143e1efa56bc1f915ad125e0298381092d35f60cf826298bf193c62f4d6f8d022f046244d1d8b16398a667c0ef0e61310e2278c42998318e412a8a0704fe0b1c03a472f9e561fa2131c7150e02333c6fa41398abe33840558df50e321c4c397870f027205640ad80eb07e6098c0324cb98bd618942158b5c990b17ac2d04c6b81be0b5a632c0f11861304e06f8c1298bb106420b86d2986b084c1214be7857e376a5efcc37065a0cbc15782b50e021c545ef84df0aa631243684bdf94b203c46fd8b79931a2db60fd82d495a314b46804ac7932a113c228835505ea350412a80109003113c228890910020954360864116c1242617a890905f52afe5b28b9310112a5e31c83e894eb0de42de42e18c9e0b82529c5eb06be0e9a513cc7b18921b3a4fac6d30da21aa463d49bf81be2db2484c18f0299041e08384948a6b05046e3801880ab015429a489789fe39623a0c1a71c3110b609e816a83bf00d41c241bd828a3b6a04fc0a90e61023e05389be809b013442088b5011e1fcc0d8809f0d3a08a4513409f809a210404f842d011e1fcc45a88bf0e823c7c1cc805f10521ed4097813319c6040c0ef80bb07820eec78e8377101e06f43c04741917e21ec1cb890b115a20a40d885e7065e0e2c66a8a4110ce225c07a848508821a24342847505ae0b542e284d101d6079437c8ce0811f0134420809f085a20a4484869d0452023c55f81031da20e5461c88bb1786230467a880f0e82014c54c87808e8304cc0e587409213053c41488b508b61ed445f8f1f115a242443d805f00b628f40998ce30136066c1128335055a0adc11f880f041a26c610987809213219c08985e70716225c07a84850d121a1422582d705aa171401481e50e3d159e16782d10e3d10b602688a3009a20a402688b5013e10b434e8229011e159c021805f10f60e5461c88bb0bda3ac22b3c04d116a33ac3f9809f009a2104099819b03961d04529442d809a22d467587f30f6a225404f8113117e3c7c45684430ace010c02f887b0bce0e2c2408aaf075614bc07a8551085a118c637812d0e4e2f7c14487188acf013404f88b51e3e22b42b384d109c23afc46047418f6a220a2b3c443146e0d64097813301ea066c242855f07120e7421183bb10f514d61bc849784322f9a1f6c1b10acd0b862e1867f173d06f61108f18809b027c02681bd011e0b84114869d107230d451342e18452) (ReplayFast.packedGroup 6 0x37940d9811889db05043c841f58c1e07d42ca415d860603b40718bb7035231446c4854f05760572068c0d11e4d0fe6008801b179109e6312826882eb184c5c841578be613b2076c0cb01da055c1fc88c31b1209e42a7832f0336317458f8b150a1e25a40ba89a31d0e2efe3d88a8d013505d619682b305760cbc194880b0d3a08a4053873105d605d408489bd1a912c563eb8bbf162a1fbc54c89a3063a026c34e822914c20bac081878e963f055c62e8b1e87f33624065815704f203b446187f50fb21e6c441850f1519029e197832d014e3b0a13cc0cb01da1edc6c4850f02ae09e415b87b9134626541fc402f87b600ba6b6c6991d0134ee34f8e9a82730a3409c4d2f978e3c8a017c08b005d1dde3508776813f104c04f4cc187ba3302604c34f1811341634e8e5a8e6735b43994cff932a3722667c00b1b6131be00a8f1898331a7475440418d3201025d7c04f1cfd2c2e2c48e7486e717d41b94afd8d321a4a56ac5f315a92a262818bb4944f075c58548978a0e225a4ccc6971d49262634c8e548ed71a644c4466f8d2a2bf2216c69d1331077e20381de84f31edc46187b91b12143c199819b04f10fe646187b90f6e0cbc0cd842c81db03b40ab80cb1b120ca41fc88c3065a17bc2f185db055a34ec33789470d922ed431e82150a1613ec2de8cd7002200641a846c98bb623145448e528cdf0ab46a28a890ff913b62c4897087f3176c2f185e90fa21f3c2c489711a5d03b606581570d9236241948c5d065a0cbc15b82bb0566066c0cf80ed01de0b5c3418ae30d9e1924336866f07f213b2233c059047d0fe607782d7059e1a2416e832f033e0cb415982bb056e021c766873b0ed6082c01183f9005a119a1fcc85b116e0fe476883ad10e91dae75d8d7c89db1fe46a2826304521a74482880881db0ab462e88130f361fd4389871513461c1c27680ed01ba39e437b8049102e1dac4118bb5042a142c27d8cd716d51dae2c1835f0b4219cc1d644ed93461e6c27684d1147e207c2528e9489db2ed441186c11026317430986410c722dac25c8a2709da0d946824467976a134423346c98f8a0cb419782bb0566067c380876b0f75055e0ab82ff0196362436286c90bc617a45d78e2319b60e6456587ef095e017c5918f32975f1edc5d7850f13821b025dfccdb132e388c63787d70fde1fa460c8a4d177e3b8a364c2ff199e0c0c1808d890a9e33fc711899719b635bc15b8c6f1b2239c43ff82b7065235246a287f90d9136463ee87e30fde1b243f44d6f8a9e336c5e68335013e19ec33e864f0c261fbc28786c099ff1edc5918dd912d233fc3dc89a31642296c3ca8e970016084c320809b058e284267fc7c5056e0cd404f867b0cfa19243278625175d333e6c48cdb0fb22094287864f0bc638646ec8c3d17f2208a637c50f0a1613ec3eb8a5b16c12afe55f8e27101130663f68bb50fad2fe65c286c0936b0b4416b415782ae26d417f8e2319d20bfc66d80ef05ae1a0c5d382cf06022e1c39f821d17f2178c76988a907f224d25fcc0ef05ae1a1c5fc83f9126a33fc4544bf98696171476949b599d21f145c3876b8f7e03bc16b83f91369055e17f87bb1c46336c40f882519d2178c40c881306060c046c4854f0ed60cac0ab476b8e261dac3278e630e3319dc33d83f10865055e181830110321c543888b870e4a0bfc4cb8d89066a0adc3fa89a305ee04d40138c6f1cf2398440b4027888624d45e08157004e0192260c03d021e026a0aec7190efe35bc5dc86cd098231ec276815d08d1130622284db09812f5e0d68334977f268c73c43f99bea3a4c16b415d87f20572065cd890a9e032c431889115f22f5c0748bf918d228e45d9c7770da22ecc5df4bf99122218c180830311a703a44694bd78196209a5dec1a901c6046a57cc0cb104e224457c8b1f117a1f4c4318d890a9e08a4196832f1da20aec159819b177a22ac1ca8da9117235f4398817902ea26f25dec4a50212288468f8ab30f512c7e6c4854f0c9e1b3c369832d065e1a0c0bc82bb0566333c16b4af98fa6224443182ff1c4622ac66d88bd0bc6209c364caf90c9e0bfc33f86c90b8636547164af98bc6193c2218303060236242a78bbd01e2037c0778af905762e1c4c686f90b0e1a2a57ccecf0669032e6198c190d42116c065811301d20b5c57c868909d62e9c4fc8d8508ca31fc0168bd68197032c60c46698be62c7a065c30106060bfc6c88aa509b2270c63f86a117f236242a78ba71da61da43a98de30e521d643bd85ef0cd2032c1c786cd155e14da769ccdb10bd378e35082ff1386188418083031b222e9c55284d918fe2fe43b48c81190e1ca419a80a9019619ec32486cb137a2ebc7118cdb11512ebe3e88baf0f9d364655284d90d422fe432785e31d062e9c6408ed2977b110c16b82dd0d0e0b3c16885c3043a2ef42324c19983230ca634c1b318d1306660c88130d422fe45d38303154a31fc76a84d9066a06cc6434c19983230ce3508de2885b10b46c84c1985fe0c041818c19186538663dd87d90fea073c6ec8a5b1c3130ce55284d90d422fe45d38c3310263202619c6a1174e36242a78ed3066a1cc404e87bb132e238434e88248eef1a9c3548776977f1b3c3688653177d1dde340877682770b5c57c868909d604ec61989f89dab1a843588b5309b22a92769c6a11b12)) (q (ReplayFast.packedGroup 6 0xcb40d18ed682332c340f940098232009c41481b30232009c00441b38c2603a4013811910ce225416b8a59136e3a4c0d9874907ea1dbc5f5832b0745002641480e9004e002408c88c114b2183626886c08367009c08c8895036e1d2208cc11901d2002422d81130366110c30681a9036e0b5c52c8d85136e2f04749877509ea12ec76d48ef8bc6170a306c1b302321d242cec415082e314a0d9c59d05fe044c0d986e313361a6469086db05ea0bdc3068d291c2e0bbc50b81f28367167401388ef065606dc0d981a3023203a442b888505ae296434484d1143e2f044f88e930ede29ec1d148ef9abe22044774d5f9abe04645e387489abf0bfc2ce899b110a23be08c874981d2009c77e459d801204642ce87f11abe110c47781a9001222440138901051a3bea2cec14f1abe04640748009088623bc43182ff004e0b5c52c8687059e0b444fc89b7178200b47498a8b0e921dd43a88307052e0a4c1468335036e13d425d89bd01ea3a8445e85c31cee16741b54d5f8012224408c80e9004e357c45981b71dfb0cd4146879b1df7339c5364d5f801222ac34c88631122046407482ff0a9e150c37082d70c921a2416782d1143e2f044fc879b1d2600b4469876f0dee2a2c14683a30e461d442cf80ff06d604742f783a50cf52ef6218855e870719ec2ae86491291046601383831032046441081b71abe0cd414687a713e104661c18bbd0d32206417f86e30dba14944dc87d90886038c79481a90f4e314c480828d024224d41cf81189d2b17a461e4cb18db61afc58d8df90d7a181c1f44c039cde0fa23a3c60d0546198a1f4c3e90e8d2ef6004882693731b8c6f4474780320fe22e4c7f10a1a22ca140c06905010e0e00482ff004e209c40c881f1336208404c841117b61fd41468b2113e205f45de87d916460e0a004c027001220a401380e910ce225409d41158322132c2a440098012045465e8857110a172208ac009104220646584009822a03a4013845b02260b5c54f8683059e0b4427589f90f3636144db86b1005a167c37b800915161d1c39d8751060e0dac04289b904152f4e20b8eea91df0604794460b8c1a182c59e80d115f91e6e0bb8bd2822b204c40c854f004e23bc7338c7f194a1d4c3b6877b1abe300c640853912020cd44de87d9022a28fc49a83a30d5a1e6a6afc17d030226f2477c81310321a6417f881f0a861b8432488ef066a399c63f8ca50ea6397c19a81a90fb20a4c3cd8d5f0bc63a526afc67f0cee170c30986ad0c4218a44128ab110461fd41ac85b68f371e6c4f686b11046184c31487f5042a357a74ac5e90bde209441188171d2a36a2477c79b05fe0ab415b87f511de1f644418a5b132a376459181d300d62dac3cc843910a93be673388d69def296c33145c981d204ea1d0c5c90b860e841c64ed991023b62778c62918c13bae20a8ed598a62202658c1b717b60a3476a818119613b5627080271da9300e6528e6718fe320460189149dc706dc5e349198996246276fc64916753b7634c8b3b138a246276dc9bd01ea1daa76cc853122923d627588f488672a7436d43a380fe0a5c33c8677074610ca47ac6310d6d23be47a868111dd3b561838ed50e953b5e7338ca519013b5673386b30d6e2ac45f986a307ee1bfa769c4eb06ca2ac2652c4eb1949399e3528e669d273a4c4fc4ed1974e1a8444845a598121692762cb8717d63b12767c1f31ab13b0e10f81f69d6b01bc1424ea982de05ac03588869d4b360c0398534880f002c78a8de0806b101c01a4e9b96f23a1e0788e5b84020b725bccb790df109e60138ea510061f2474d87e71cb6398c287887d04f2153c19682b3014e1b4c3278e87113d3a9613c88c29d37009c13c889d109e21f46be881c9d2b20941c9881e980b13646024e8181de0b7273fc01300161e5213cce630a9e0ca417f8e5b004e1f2444e881d1cfe34443f382f504963a0440182031006351c13c4e8192d2268c546891e9cff009c40e889d109e21f473cc3011ceb0c0c67482629cc71b14194804d1b121f2272dce5b15f2398665f88a09cb72be444e4de58bba379272ac6131b4138fe44b86be9c33202c4ca85350f2134be32a8d2e9bcb193c61e4de38c6a21124facb0513e933166628c96937303a44dc4dc987f61d926d8c4d91b2b11142314acd959a059a6c8c5850b8135be07a8449090532be25d8449090131761598bea97f3077c1c2840505012ece2fb8c2497230e0423d45e58c9e17942e04b1f806e0d4258ac6fd1dd528ce52d8dd91d2d276e58786c082bb38fc06cc5130a0214d2013c0cb01da009c6c4815d163e317407480d901ce1f642878a330fea276c75a4a33902631a415b8a7b0666066c0d181bd17f2208c2f48c3d0ca61c0437c81fd0b06168a0aec303060228cc076811308b6361453c815d11a528ce17f802701961f645918a330fea26541c1c38304261e62519c0cb1b12009c3ec850f05fe37645fc88230bd20bdc40c881306020c0c0768113056e29ec61e867d0c92193c412869d04520bbc07a8d29162a175c40b8a33085e07f46574711827a05b2013c0ed03520cbc07680e3176e06a46288303004e234c16b815d8d062e9a013c81906060bfc07681a918a2038c19a82bb056e1c5438882f7026a009c0ae4b1f976e03b46348c5d1b12153c06586ab17652c5608d811d1a0e) (ReplayFast.packedGroup 6 0x17bc2158b5d101618e4320825384a62f441cd801113ca310c0188037095622c42fc842b0ece260a5e8cb9307022794008425397a20e6c42f87b1116e0e142f5847b13ca11e425584a11c161a442288355116222a42fd86c10d7e276c21586130c12202c10182530b4619f41ae867f055a351415c82b10dca149c45f8c5b19421b425e8cb931c16113c4f28c430b620d6436084ab0b5e22c421585ef13060ab412480430759260e360861317a111ce2398be91a3a113c4c14dfd88b6223442f87ef1b6a22f44f28515172611e47138f529b6b18a463f86b10d6e19f435285571df91506156838106f61ec410a82bf058e026c2a087ef1bfa1f4408087910b1a09440fb8237156a36d47044dfd920220f22a0c2610f62265470c83510a8204040ae4aff95fe2fa2673c995063e296c5918dd91bf92d060048329111a217c4058d45065a18a42088b3d14361ac435b877517d61a9414883fd09e52ca6446885f01c206a45128a39066a1e6c1468ce7024128960d480e114720b5c19a830306020b3c16e8b410241266e446885f13361fbc0d48a3906062a9419a84f109ba32024cdcc3305fe002444f8509029e153c446885f154a270c30983fb133607e46ad8c7f10161d9452d84b9097a12ec7158e0911522ca4512499b8602223442f8c97170e2fac04e8335056a266a642ccd1192d31765c3832f18ba0cb24dac62119091f0627086a50dea2ac43a88b3700560daa1b7c51306de349a3cec9950f3a1f047ad89b507021e8c0a08eee8f83144c280848b0f8126d623c8691089e122c2dd40d781ae26d277ccb891df13d6e4ca817102d601bc0a087a29d6b017c2fa82449c3f12f434547c1932a14d43e08eb50f45291e02f84a1148d23d630f88f51cce1d8a53ac5f714e9381e1a2833d03ae21fa691c1451d512f5e63f8ca91c7224546408bd6962f0ddc1b78e069373246417c4667976617dc49289df041e0d4a111cf5b0445094e2d385a103f2080c2bf87791c3e202a111c4a90a0e11ec1b784751eae0ddc1ba835908a2261445d8781137217a44148cd303f2080c4078253162e184415382230ccd26e6254850708f60ddc23a84510f020dbc7ab83750d1e261469186390c12181c40788bb105235d445f8e1f03de39aa4c1c63b1ea925b628384a912da260c21a8473189a26e27adc5071eb53d7e2bf85dd0b41394672887f69ebb17a46844f5b8dc61afa7acc68705ad3d5e6218f5588ea3d4e34783e8950f110454382ea891718fc31b8b68823f122c1ca4047808e06d408f4e518c7239427a8cc79106d3d3e51888409e9b1a8c30d86ae9e970bd43a386da9c5316244f188c713be083c71449b98ae2062c4dc4f499d5e1afa75cc38114fd04e60d88cd51a2e236461b83351a061f4c75c81389e8f009c3e447498d321d227a2c99500e601ac037887f105a37644bc4f438cee19f4328809e9d5f13fc7574f418c3e1adc27287629b23192c6c84f2199520cb4197819f19013bee43f8b0c9bd7095416082829ba326741278dea9ac7358c2dd47df8f9a0ca43e287bf19ea1ee43ef8683135e262c6c084e90f9226343db801f132a05743ca47df8f7e33d43dc8d0d0f8a0b5416b820703fe3bec35286a10faa3c8446b87df1ba13c8606080df01b61f243db89950f2a3c840378dab00223cfe12a885c9df7360435886f90b323bea79ec25d05e93cee3108cf29e730f6c1f386449e6f1b34369828d18913cce30f8ca298df08846374f31836e156c0c08bc713e1239e0db84e9154a2f6c14688e70abe2f1c0c080ab13e128a61af85ed125e037c07885a514513cb631786b69e57113c28084ce9e4f07640e2804c9e4b0e2c2f385c4999b05dc6664f0386521bc21fec3fd04d53bee064868a9ddf357c4434c1585263bba59ecefb0402325a1a6c34b069a121233cc0090652228433c86f10012200c427887d0d8a0ca42a78d470c52240450d87a71186068c30f86b10d6e1a943b289f107fa305233cc0091142200c79280091006187c34c884f10fa0ca42a7831f0db619246a386290cf224043588f030d6d10ce34c843316793c96208889a9e470bfc4614cdf9cde337c35e4f21842601bc5f3800b06fa144c69081710f5e026a6d5c5011b55253e109806f129d2d0e03780391686095413e4ab58c6e2ad2708c215135a0d5c7084f1d89d228ea641c31f19061daa78cc8f105ad3c5e10a8d1c8503084c140494f80ae253a78ac20f04813c361a58349108636f442f4f098a26140470a4f078d320c7c7138b931bb22c8c1fc4f058ec61a946514efb931a3bea781c6a51dfb0fbc3b24efb85ae035c5bc4d3d840634f2611c49d184533461038cd09daf1a64112832505dd169626f84d308be169270fc22303ed357e0b780af02d5348602782130071002601380091052219c44a8d20937313242a648f18d0627b20d9c0e311e100260d9800891a70f0c3d083ba836706a46af4009801206cc4dc8e1f0dc6236c0048857110a234a749c31f1961387e4dc81b317bf03a46a58a58942f137c5ef49b99372285a6afc009065d26e63ec89b9036706cc41388631122348600488d3865a0acc19781a311a5285e0048e1e8367002422d8113036603a453c832d0d060b3c16889f9136e361435882b7005a167c37941b39032204c00481b293371ec4441880a8e930c7c17341b3865e))) (q (q (ReplayFast.packedGroup 6 0xb14522892f11fd16964128253116e07fc10388c5111a217c41e89cb0b4a1f440db88db17b6035c14686f7192a1c24666818118b6012a2d2c45d113e13b445e8767104913b64128253118a05543f788b7111a217c3108f631a16202c4e18c9318fe1adc45f81f9040e07fc27288d709da3d9406b87af17ce2efc3e8445d84a622dc4628d03117a2f5422e85a502aa1fbc45e845b104a153c3628a3103f2094c45b820310160b1452287b10d8224be31c8d231c0916965cd892f06ca3dfa22ec82504a622dc4628d03117a05543f7845b17aa153c3628a31111a03a406f80f10fa207340b58171026a2eb44c1845d0b4a11841b28c0914f6168a4c1c8b7104a080c405806f00e6260a681c4e114d52f561298bd50fa222fc45b8d03104a29ec7ae4d0382aa1fbc3d8880b1eca26540b88d83193a1e44631c21317cd2f5645f882504a622dc0748bd51f0222f25eac4e11a1d0556412815519d6227a568c7011efa24520aac253116e23141b088bd104a22340aa87d101c206ac08d88cb17aa20f453d8b270d7e1b0410182070dca202c45f86390c823dd46818e051812068663189e482ab3d9c4548d27095a21dc42f888d104a094c45b8d71107a10ac1b088bd1cca22fc568852d0aba06bc0aa81a104c60b5c3418dde9ae306c4520809918b60acc29782629a4f094c46288b706c222f423d8c4306b2209453d85a70406202c36086390c8238121b0c6211ad5094e12988bd1a4e1fbc6b88361113e1ec46e6847907020dec53e8dbb0d423cd440588bf1bda24ec59082551ec137363f78691089e11446dd880b1212094412a87911c0a382410c8dcc9a4f35c412988bd06c2227c412888d10be3ae41ba8d270fa23d144058629167a3d8c7a04f458f6213b40e8899d10fe093c17a4eb99ae2094c45e8361113e153c446885f10ee2b2c2158f451d72202a7a2c6290cfa19d415887879ec631fc4e186b709ca1d4c3c34eb98f623d146c184ed132a073475c87909ae3094c45e8361113e20f46b8838106ea0dec43b878d04c23e0c17f8f1d0fde376470c4f1d83623c727c1c83d06c2227c6b883750f1a236419787ef033613b2742c2b3065628ec62d84d5030224526b8c361113e20f412988bd0a9e1bc423d84790d221a3c227844d1d0a21dc5658a7f0f1a10ac0268d710c9219d430982150b753a1641284ad0fa233ec5a085f7042a2572129c361113e094c41e8f8308f611e43488e8510161e3420884ad0fa13a1610a8e849f07094c1b0889f06ea2ed43c6c83d159621dc215854f111a202c6a288c308222d7450d867b052e1f4430c8741009a1e34362865892b3083c4ac49c7838a04944a24925895a2492129c82506c2227c5da8b930d8218ec7028bd110c227943c8837510ee094c3e0492397a20f0e0a28df686c30d843e88009107a20947c187ef197a22f45c986c1138e18ec702436186c23e0c3f7854f009a2c3c491845b0785248e34c87b100a601643c8890d14290f0e2a7804d107a1ec41e1819b193a0cd411282ad124635121e1c54f025204cc5878109096217dc1e189750f2126de07889b7005a0b721b0c45b1f061fbc2a78a271f061fbc0e6804300be014c02c8877159610ac1d6836102e23e1445e8e27176a01da7c3c23d0b653e161948825111a217c2708e4b137e202c78acb7911e9289e51381cd0f6204a4099810509622b0c2fb8f149f0733ac4124a278f621a7c0848a2712b625140e289ff0252014c3c84f818012399441e4f7f904a223442f8b9d125e1d8c1b3898d05b13df66688b9c9ef731ec79b86769ef30a5c33d4abd894e2af25d9c4ad17653dde3148cf105ad1f0618487c113ed2f5641281ab111a217c19a8a39144a1e9c1598bd513e13dd607a80f911521a7c4bd4f73932a1ec406c85130a021e44702806f1bd513b64ca816b180e13b27b8c13d05ed3dbe06c816a9e2b3c541248acf842e2b3c3c84f6d861238d278ac2211e293dae035806f10fe2c8c3c84f69933a3744127815f05053d9e22684a108e93cce59e8f329cb7039472d4cbb85ae0b3c16e81b702360484197833502fa028c0118cba9ecb202c3d8806f00d601cc70c890d1bb11c36386878c9a1f18846874f638d4a13543574f61909a38127adc68d0db93d4e51d88769e6b1a8418788be9dfb2a9c4054eef868a3ade19f8313158538ae71b880a9c1718bc64d4495821212942a1849500820e5a6a9c027113d34c63098f349943239c46c44678442119c6b64b0f82062e646b6498b99d63adc44f4983828a38624b8c6e90d851f061108d5880ab176c2a783c312e204fc44f80550f8104fe1ba85151a4d015602a805f0f6207347138e050a06260c3c8820f12fe34b409f8ac29307050c6fb497180be176c3d886350b16367c4ea85b5113e083c58f87c1039a2b3a3e0c54f159623142ed883d001233ac3e087d10fde260c1e187911316162c4b8880b11860bfc591498b907a00243e88ceb0fde1f044628acb1c4e01544058a1b033606f470243c380be0de410b8baf14ea354c69883c3094e0e6202aca891cde015470547c18bde17a4446885f117a31fc4c58ca50f81260e462820f0b1a003c56585db107a33ac3f789710b7216d440583710c6a286c705819b03791d9e41e86c10ece21dc2568d3f11ee1e442568613188611ec587837510163d7445b47678c26) (ReplayFast.packedGroup 6 0x22fa080c7ef092a040440584391e4604ec02a88b109560ca409f87b108e6126417a82f711ee095c48c888f0aea1d1c76e86ec88e704fc45e882519ea22da21cc4d1027e2a9c45e41018fde04fc45e813b00aa22c43d8847302020bfc24a84ab0a0a147448681d908722d3a080c4950276015445887b10956141459088330f22040417a82f7049e03344478e9f0135126609d8055116212ac5c888f70f2111ce09f832908e61264376854113463bdc59d454185fe0c7c45f813f186622f224cc473027e22f424c82ff0dae147661988be893311cc02a88b10ac2158c24c853f099222fc23a8d5288e71fbc09d8055116212542558472893338144bc82551371125609f88bd104a2c4444f4473827e22f43f7813b00aa22c4446885f0f6238e44d18f21111e0bfc17b8a5b12ee381448c84f90ae904fe239889f0276009c45f813f00aa22c424a87ef039e143c7b28170892b2094239889f004e22fc09f880b00aa22c43718927116e223442f8d7d05fe1a647a54473827e202c09d8055116212ac28386c10c72190449c8e04827f209409f88b7118a117209fc49500aa22c4283813b095623dc5c88791093204fc4638375089e11cc0f889088933015445884950a0e04ec25588f717221e440f18499056e1b8c45f88250226223442f887715960cd446183010606147404f8ee7196a37f228eccd51d9a1c746fa4499892a01544588507027612ac412888d10be243c46a87ef0c26147445f8541116e126402a88b111aa18d4283813b095625b4463844f1c09150673c88c28a3b125402a88b111aa184c283813b09561b14111849980aa22c450d8acb0336303c5ae449580aa22c4412889f0276044c01388bf0dc6217c50d8499059e0b4446189b7092a1a6418f81770dfa22a436e87270a4a146607e89bc89330154458882505ae03bc28e413b904a1f44446885f0a3222f409d88b7118a3cec310820703fe1ac433f86a50d46035c2d086b707ea235a09dc499107a146445e88250276015445887d1133622fc2a08c83042a1a5c2a18c23072e174c2fb8ab515b9150641e88bd1a8a20943e889011681146609d8499107a146402a88b10dc622fc28387d1104a223442f854110162ed445b85a50fde06a46be8c511ce9169602a88b10a0e1b0432086391c0a1ec469145418276126441e87d104c20adc461833505fe06a43f782f711fe2c3476782f48a3b37a43f7451980aa22c428386be8933126441287d10f621464070893f0fdd146624c8309067e1f4402a88b10f62066c44584ed941a251224cc05511621ba437388bd117e1a84715805511621ec416288fb1346222a09dc8250fa20154458889f001220f409d86e90dce22f445f8b110fde07547258d5b101504ee44f813b117a1f445ef882482771f4441280e9111a217c09d440380be042455e89450389056634c83150dca1b720aacb471346071202ac1590fa20554268854f104a100c45e8055116e126444f88c515021fbc22e85030a2e202c702863909da013470c82551eca2b7a276c4ed1015126602a88b7080622f40aa85150fde126441e81b1104a05643e8815509a2223442f8d7d01322904146898b04c622a4297855a8933100c45e815509fe14447028515104a015445b81590fa2231422e85a51015117647182030c4a2c9202ac403117a055402a84ff0a22381431a8d9f10ee10ac2c581590fa213445658a3b0336117402183ad06b23e1c68e445d89fe144470280a11a3a083c56740a188e204ca02ac403117a05542688825113e2a043f785030a2e381431a858b00aa21dc2fb89d50b6a0d640fc8e2108c101560aa8403117a209444f84d115021fbc28185171c0a05643e8805514b203c41cd842b147602841ac845d1a3902861d68a370142373a22ec403117a0554412889f09a22a043f785030a2e381431a858b153605643e8854f042a08f4513878c880705542688efd0d5605643e8815509a2153c22e883d009a126420184090a321fbc489851d0362190c5d98f528a3305542048ce68807100c0ac87d10a9e1174129804c8807117424c81590fa2153c026883d0d560554268888d10be24bc37884030bb617dc43b842b14761acc6c381a70d6e31fc352862716a6245433d82970659100e0aa854f0f62258412485bd058e100c2a0890d16361462497c15509a229ac45b4499925e209222ec8250d5605643e8849908ba24be0fc82151e7622da22ec2c502aa153c143845d0816147c3b3c4c713ed126656c815488bb0b140e6849908ba2b322d2c2550c720b1466b828300660834541879103ae016409480cd1b8d01564128055159513b63d8863908ba37aa0acc1591396227c2d281550a9e20f43788b290ecd05660aa8159125e13b445e41599396227c0aa84d109da22f428a89f70fde04d40d5815893070c2417a492f904a0384074892e8b4b260c3f785a5107a2ca659488248b4b05542d288bd1396227c28884ff1c0a1af41848b0c93973bcc4c1c5a5117a055426888250a2a2a8444f492f913e1d9e28a87ee8b4b055426884ed107a06dc46d87a7066a2a941598f3089db209465e889f02aa134467d87ef0d6e184c3148f73101511764ca87b11ed5094e02c8d6c82ab05542768a7b117905564128253118a22dc64984ed117a117444f882504a605543f788b70f6207e4101880b0b4a)) (q (ReplayFast.packedGroup 6 0xb9246ecd3b114a2af4439805f0c9e178c10d82251672170c0e288af0cfe17dc57182ff11ba03bc09487eb020a234471a48dd8d0e0b6c0fc88dc957b193c2f1838b18ea22a2554c229025620e254cc33b05ee04f4468412b8b4a369208ac8b3022a04ac4578157100e2a5e4618a8985fe217a095c89b022a22cc6c485e908ba201c54487eb116a174400487cd02561ae428187b318052a2600487cd01de3a0466c81f910e62a0e114888e82572a344b388f3027a0bd4127809a822b22cc44d812b115e35d408a88068f5b333c244c105013504564598d89116a1a6418f885d05ee296c3a381f5138a1b843498c03022a115476e412b9136362445a86990f5a201c15b8335118605dc44d80090bc622146c48a811e86184c3f582ff116a1f3459186c11c4e140c70a858b12d2217457e825d0e8e096c22c83551676026c084848902552a0615b8335118605dc2f180ef035a0b5c4f8868714b3194472c47ad9136362445a80090f9a1eb45da8d97063e1dac17b8d4d0b1e040c76e47ad842a39bc54487ac944f304c0788c0885031d1c44682809403095c76149e985962ae2484c01704a2265448449e3889a173c349499d9bae26724ebce351ab1273643f809b0f5e0cea005c00b1ddd100e005840282ab002c0aa49c78016271a4e5c00b1ed126e60058f2680ab002c02a499d80163bea4cdc00b1a45265e0058dd09317002c58b4981801632724b9c00b163d25be0058e0692db002c783496b801638424b3c00b1d510fe600583f892c3002c563495180163cba416c00b10591f4600587d0927f002c73841c580160712393c00b0e4d24c600589e885db002c176492f801624fa48fc00b133908b6005822c9227002c5e4490d80162602426c00b10991d160058744902b002c40a435180160d421abc00b06ad0f8e00583e2920b002c4a843e580160f921aac00b06a90b0600582c087b3002c1ec48f380162432470c00b11e5235600588e08ebf002c3af48878016221a441c00b110521fe005887e8137002c04d48d180162b0a0b0c00b07fe1024037813d02c21d14424828711a2093c017809a881f0df420748c58a622ea42ad48bd81c22f92458c00b07c60f641f287c70f2a22f400e86ab116206c41aa835108ee20b425684d114761dca458c00b1161027e00583290f8e1e54362804d07b20f8c1f288bd013d1f1e45b88be802b343406b8cf5135e1acc35b82d5002a1a943e348b7865222dc00587a900121e5c55284d1105922fe005878106aa0d5c57e48bd8a9e12ac44b8f54916f002c3cc87a306aa0d5c3a78347116e289457e8780916f002c35587a300121e5c458c3e51c9220b2454c38b0bce193c6d680f51c9e317a2dfc5bf16f907d62df81f48e8f16fc3a340559c520152334c66900a9227e2df8f4a911f3ad402a488d8b7e2e0a445c5bf1e1921de6c7805490bf336c02a483d9b5201520abc15700a920964b780548e5f16fc397480b960201523f7cd1f00a91f9662280548fa3306402a47b5920a01523d9ce8d00a91ec675080548cdf19bc02a47ab9a0a01523d2cad500a910b6216805489cf139c02a479f961601523c8ce6b00a90dce1b980548f1b1f9402a406180c20152393c93100a91c7654c80548baf175c02a46d79872015234ecd1500a91a6e67680548d2b25cc02a466392d60152116c22d00a919864b380548cbf2e5402a465d96a2015232dcb5900a9190e5bb80548bf32aa402a45b78b6e01522fac9d700a917ce4f180548be3280402a4227844e0152115c22b00a90e4e1c980548bb3197c02a45d58cb601522e9c65d00a916462c88054845308a402a45d18d2a01522e7c69b00a917362f980548b9717d402a45a58d3a01522cac5f100a9163e2df86628b13176402a45418ba2015228ec5d500a912662e78054892b16fc33044738b7e231221cc5cb00a90e662e68054872f16fc2ca413f8b1e015209dc58900a9024e2df8398812316fc2fc40898b7e0e5a01fc02b075100f62f4867a8077273c01685a0802b0394618401385fe2b8a005c03f007a0bac01e803f13121ed400a800b00261a7434f87ab132e0bfc18487a301121ecc01d8af1003900ee3d98055002a002c00980910f1e024c089803b15f21e5a049c015027d02460a7854f0d421eac3cf87a5004e2a9436886cf138614cc32a8dc881131ed400a801300161e8c02a868f08721e3c044813b0a1e23fc32786d3118614943bc8da31cde2a5a044c7b5002a004c00587a3012602440448d891786247a21cc7b5002a004c00587a30872013409f4439802a04ec01d813f947239fa01dc03b007a12ac4e6413b802a002c009809f804e1e5a027c04f1869015604f883d0872015445886e90276076c09f8133159204b221cc495087222f402a88b1013e20f409d81db08e618a45a3880a892b04fc02a88b10276027c41e81db19ed11ce02a88b10276027c41e81db0d62270c79a8b33117d10e604f883d0f622b0a09fc13b00aa22c404f883d03b61ec409f88bd0dd23adc703413f904a04ec02a88b10956227c4db809f107a076c446885f0202392c405410197123c5204fc0550276044c09f88bd065204040a784391016351404f8acb00be22c42578e0e813f18a446183350cee19f40bb8297013d10e60808055116204ec0e789951d221e4403781710a1a142444f802719ce) (q (ReplayFast.packedGroup 6 0x3c2423c46678012226c0898329020226540ae801d00de0e041428f0914fd0a1612a86370509197603d8b810fd620840708857110a046c54f8335065e32a4278817d190116262f486b10cfe16842d186b71c72214401684ef19c1123e2fb8a0e82cb075c58341019042201c08088b51ab601ea080c165100e04043b581030b12123c457883d1016017c1ca45898212139a080c165100e1624080865d080620e232ec32900f61aac37885e30cb904062c4869902ca201c03d8093020233d44a888ae820301ec4428857095a226c4db81008b130594403866710e6179c03d866f107218a42c4838b1a762292337c07b0d563c0a333c8730bce0594403865d80f618a434c831f15aa35b44f988388b1301ec358867f0b8a086c3a4448f840601ec235c62919e505963e6807b100e221442b8629167a23d442889c30c3e1ac435b889b0fd622d434186a50d320c7c16a8763146a07e41f7883916ba178c0b242ed86ea2494049844d08ed059603d880719ea22bc31486ab027617342f986690b72101432389c30c0e22d42e8865b167e1b84247839482b30dd4612891108f1054e3f5887f03a20c34185899500d6059c57582f1003a04561098b56815b04ec349407b904222cc08a865d00f613fc05686c0823313fc1ed8922815b0f6c1f38645015a113c27f81191886279425b85ab0d3e1a4a08cc7ab10e611e413485ab05da2292056c37513c901ee32e8153022a22cc03d8839015a04643f587cd01c2201c41c82dd158e080c18489f71306246c457885f1ab207cc0b28b0d1b3d046618489f7130623fc08c8d58815b1a7c0568a350fd502b634f814f061227dc58e8b31029901ee32e815311660454403807b06b202b47048159115d02b603d83591072201c05687d1045a22bc364892a845b169411487ab08a21e320acc203125902b603d880706b220e40ac80ac82cb229455e887282b311c4237815902ca08b42378269012622942c5892510e60bb63498699157a22d2116c359115e080c49441598c6a181c30486b91d4e002c67181c511a20c4411282aa815b09a405686130c6a3d7c45740ad914a1aec48d8abd10e635d40ac407b907202b403d41658bce177c43981599b3e22ba08fc6351b3d02de1078d1c815b02b44e383090676059446840ad88ee1a3c23580ad0266016443f88d4815b1a3c0e281d70622235203dc839100e02dc23c86910d1e114403d84ad0cce34fc457801d015a35d42e5407b88f211ec226843d10e6114434789c7023e28d403d411f914a014c094810511a215240ac88b5157a08b4114885500662c4a03dc07b003a27a443f8a14816f20e440383dd08f21a443478451089a02dc1ec883300a612b4439811f114a271c09481050a92056445a8abd045a08a404686650b1102de1ee866f115e088450a8315062219946ba8790815b088450a82ed062221fc4bf81c5015a02dc55c488f838a04c2337c63b041e2fa232ec1531166045433788390cba225c3608bb50c823854227888f0426083400e88f7095a3632447c6c10c82184c5da82c513ca22bc1ac8f5f0452223c11f8053070919be08a88b302a6197444b8839176a22bc35f891b061227dc42f8dfb1ab1197641c83f384aa260a134ca470112242a0d6c6991aed054e19481151166054c0d687eb0a2a243c37788ff0ba209a44038861115e2e4c3374269916623fc28a8e6f0c72266c70a41e79cba0d64659851c835b054c19481e70dde06b444b86b911621ecc32e88af100e092c15b8625040609a20d6c3f307ba0f9c45888af10c2201c74481ac916304fc2e886350b9a19a434a85f512e6114434943f387e61b02430c6251eb90fce2e88857110a0fcc33788af08ba35f440382ff0c821c74744844f10c22bf44e282738872174434989c505ee0bd41cc85d9029209cc027809a90c3213417b466f8c7604ec47e8e1487e7176c2f785e910e622bc2f9863d0c7604ec4ef8e031c2a218445841e7829e0ca435e8613159e201c15b833503ce2e0444b87cd009a174456a85db0bde17a443988af095a01520f3c2b7029e0ca4461833505fe2e04337804d0f99054e0f386bd03ce0ca43778153100e06b63608f3f112d054e2f1845d056e230c457833502a607e40d688ff0fd506b60bb81a9035a1f345d9887305fe1b1444289f11c4619443b588a501ea36b20a9c17710ae221416e82d5059e0b4413687eb01d606b40a986f70e2a0a44133426d8a2a25b20f3c5e310ae22143098ac90d722b64403845d056e230c45783350cee19f40bb86350c76192c14b80a91c2a12e42278915084e0fcc439826b04da231c25681e7040232543e64ad98c26178c1308ad8959b21740fa8afc9593184c2f18ac9159a1a6456a880715b318f432088af1d1215fc0d04ad5856e2e3c4614acf8c7238fa566c329009a1f34070890f0fd52b262f18329110a0b5c3418687059e2b3445a804d0c9e355c3e685c30cee087415d873f18b90456459889b022a2b2441c8d89116a2b3635e86990e92365c6bb888d04512b2e43f82f695930454563c30915530bd44fb800b1a720a6449848dd8c6a1aea08ac8b3022a20e448d889b11ba1f3407482d70d0e0c244fb885f1ab2178c3278bdc91bb045441c88b312362aa444d8d3b114a2af4439805f11ba0cdc12385f7115e35d40aa8806866f0cdc4688ac3820a) (ReplayFast.packedGroup 6 0x12046dc8681183e2252216c4ad094e18ca026c041003a037c1eb886b082e105420985a504520134393888118a621f45438c990ab10136020804d01be0fe618f885e8083037c1eb886b0b96105c20a8041174e1a042d28229090222041c984a30446198429e842d027e1d3c1b983f88a3b17a433a42238b9e0e4c28e404187ae21ac111887d082e10543068ed507ae21ac111887d106200243e28041112918361eb886b044621f406f84170e4e3baa1ebc3d71062183400e87b30f8a1d84448895f0ffe17bc06f841508261e743098625111217341d383590d291d861eb88310c1a00743d987c503b61d8443e879d1c9618a43ff47b381be1d8443e8413082a17bc1d3835f11120d640748c8b10491d863d983d7106217bc306801d01be2fc43e688890f0a1ffc31487608f9b18843b0c8910a0e25c21ebc5ef0c1a007406f8bf1179a184c15b87ff0ec221f43c288890c420f5c4484785842a19a23b0c41508260e9c1ac835f0b6e2222306c761082e104c3ce86131da218342ac4761882a104c3b083591cd11d8606f87850ec222223d9c6130f3b17bc5f847858f0a21f420b8419082617b462d85590cea1344309862111221aec47f8bc503621f8a3c2c41508261e1452988888f0b037c3b0c5cd0276106420985b30c2617bc33a473b89c22fd2319cbd310f9037e42383c5082e1054209879d0d0a15fc2c380df003a18cc43585e71c8222041d383ab004a1d8439d836d0ea21d54545877507960f1420b84130ab2335427b476186b2105c209855909a2138443e844d08f118ce319887d0e77037c00e87b30f3a15fc44484190826178c5fa867b0cea1344270861311222ed435d87ff056e2f12319c79d0afe22242be841908260dd42f18e550ce90bb625682ec81bf153c3ce857f0b0e19fc34384190826178c3e688310cf619d415b8847079a0f2c1e282d505ae00a410587350e761ce454587610f0a037c06d84f30d6618ca3e6c5e30f6622543ce86870832104c37387cd0f8a0c5433d82ad119a29cc3f147cd83b61ecc44a8b35062a1b9c560854511a11ece3ce867f174d1e762f1841508321702375c1b7066a10dc35b86730abd10de04c84d509ca06dc5e3833511b632ec7828e85190203943858425809633321c7c6390f650df62af855b0156149a1a0c8ff1cde21b2160c96108e90abe21284e50abd04566fc86bf0c7238ea026c04d003a04543de8841055e20fc7a78831105604e45e187da8273035c45e80e103560b5c09082dd0d060b3c0118139175614b44c78cc91bbe27ba09cc79b1a69045600e8139036e2f1c08a82c10fe6219c0708cba8583045400e8139036e2f1c61b88db066a035c14682c10fba3bb445e80e108fa04840518dd48583007409c88db05fe28c415781b7178e04541608a2502ba1f5c75f8a5b077105760db833511b60a3461b8bc702b90b063f888631449045600e8139036e2f1c15783411182218c08a8c3711b60cd4146815d85823b1208ac2af0682013409c88c1003a06dc4068009114205744ca88b700de36ac5e3837d0022045426889031156113451d8879093e30fa08ac25500de301c0b7813d03c202e408a437d80122284037801d0a260df4603847914fe1ebc0f08441089a0e6c04e843700a222ac20780390a5a184c31f81f90902120c45c89cf071e03ec62a4341827200241a08bc311450d065e18a30858306dc19a82b5178e32ec0728cc482730abc02687d30faa398c09c8bc30f6d04e6026801d0f7e1f1409c87d4855f01341a086eb0f3a1f5415787b91cc62a943ef84d10f9e270c4ca815d0c2620b4160821911060ab447442af8f8a1efc00e82af154a0cd426a84e50aa606e4547861f190d0abe3e287bf003a2a9426a84e5186e0aba3cec6eb00121e7451888a28f3b007402686eb036e0cd415683410f3a219c4e1861308221fe44ca815d1bc222da3cec01d0dd606dc0268bc7066a0ab446d828d06821aac15b80990f3a203c4f8899502ba33343e3804304262d0a3cec1b7178e0cd446d8aa50606391c4e146eb809a0d044208f4f1062007441587bd0d423ccc3fb8aa5138613541fd86eb03f21a844f6879d10751bae3de80d7105620c416a82dd059e039463f88d68683013400e83410fb61fcc3ee89c3003a1edc55284d50fc62f6c61b8b52868333ec68b87d485830cd4552819b09a2301a140c2c104f909be0e0891f0e8a376a0a9c26f0581040616382bf013501ee0e282251432251200ec281107204040a98309003a01ec4d1809a80f7061417b401d850220e408082c506120cf442f8a5b003a023403d88b517f624ec2c780cd1db901ee03d86ab0d8a1baa0a9c28110720404162815306120d020a9c28110720404162833b050220e403d86ab15e90076080828110720b140a7801d02a60cea00ec101132a247c4cb814102be318c00e478d82823dba364cd5f110e05aa32ec31f0d32227a140c3290cba1f34026807b02021aac378831f0d321dac4a387491b2e199c11481051ada35dc00e894d050119be47488f31645199e081876a8cbb1974457807b110a215c333839b104200562f4862100123cec358820703fe19fc2d080d7002a0fd464446678cba22bc03d888510e6208479d80d718fe27b40ff867f0d4a35fc4da465d8cba002444d8101042a199c080821506ea17dc2dc8ab50d22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64c228829d02021a746b441198232230450788ad012626e43a58335065a1f540dc81a7124a21ec1c58c150829283e08c88c11052219c13485ff0fa926e64148867115a024c3a587d5124a21ec1c589f1141e1acc4dc8dbc941f0e2c341867f05aa0b5c66e8f2500523c440f2873c93e31a8c18386b08e9720a437ec8670bff31fc37543078bfe17f44b0411990520ca44f88a05101e0adc461833505fe05dc0cd885f060e04643198a41121e1fca08cc8290a0e283c08c820f042e1fcc3c080e112ee1f52183c86705ae0b7434382cf05a2080437e874b14b20c1a507c507105204643f980e10faa2ecc507887a823304647138b931b65283e13484ab115a04cc23d838b0086292a502c927176a18cc28349f18bc627c422887aa93e317bc2f1887b0b4a08a434e85f2922b1b041ee8914925324a40e449ef871615fc1af85c1185a17824f4c695013526e643383f5135626e422f8857059e0b5a4dcc3f50b2e219c451836d04d21d4445680930dea249425d84bd1c8221ea4d5c02d00560b72423c84717123a6a4c7c5070d7525c666887e318ae1322405c4e70206202a4b0c5e70716170244ac8950659257e0e9809a90db21b419a494d90fe0bd2496c4fb0a162112483c525120e150a470c50b0d750d1618c88e111a207741a2492990fe248e0ee800a83930cf419f81c911a124561f3851a8927150c24947718392077404d44f789ee1bd43b848b78c1a22da488c53f1089240e34b85430db923f602e824291eb243419e81dd10fd0326668859905a21a2c06482d6879b16941e648ed849e212c178809b017602cc0178039080a0a1a46fc0b3013523764ca816b02e2050475e48d78d422b8a466c22111bd22de2a786be8d93051436448b589f6142c1e248b383b2224a458c4cb0a9522be22784f9118d21a66fb886902dd22965c98e270031227e1b4889b8eaa133244bcc270095060e07d8182912b0cd40bb86290cee21b414b88209123370c28388dd07d122263248498808301047824139808204e200ac041002916260208588910f010454048858082289a440c041144921f60208c5c8f0f01043c3487380822b42436c0411b6921ae0208cba90af010477c485180823d02423c04111e920e60208ba09063010479b482180822f5a40cc0411e41201e02088d6900301046be47ff8082321a3f5c0411cbd1f8e0208bea8eef01043bb40a78082029a131c04104c51f7e0208dd48fa30104624474180821d023e6c04113dd06ee02081ba8f8b0104766473180821cc23d9c04117c50af602082bc8f3b01046c0477d808235fa3b4c04119011d960208c4a8ec701046514753808232523a7c04114091bee02086fa8e7701045c3471580822452389c0410ec91c160208ba487ab01041ea46f580821bd237fc0410dfd1c0602087528cb701043b445cf80821c122cec0410e29021e02080868a3b010438944cd80821d8a264c0410e01128e0208b528833010442844178082299a20ac04113e1104e02088ec87af20f41148a2107290f3611487b485b703a416d43cb9a321f9c53c87b6878b2da400c801b0022027a01fc021007d0dce035887e81bf13243494085899a1a4a041c7b900121fda040c651056219ea02ac0410efa1dec3ad8753071a3642020c04101be206200ec43b03ba0072020c04107ad0136251849280831d3c2ca83cd07960f1404280830102015476c85cf072617c4115804109461e7444a865b0a86124c229845506aa0dcc026405580aa167443e40418082224402a873b10f9015602a83d78832222202ac3d700aa105c20a84130ab2134423c8441089a120444043d7882a104c1ac837510d60e9c1ba83d68833010444884190826188428e405580aa20621ebc5ef10d501560208891079a0f2c1e28085010602041eb80df10d612a43d98bf10bd22fbc02a85f309a2085455387fe8f670f5c43580df008222441e683cb078a021404180810c2618845f78595027626aa3cec0411da115c62ba80bb0ae11d8624e84748e9f21ac1eb88188083010440c42238b2208ac11147278a0e1afa378cbf11ef51626310858887470a341d146ef87ae28a2373c3291c950466373811887870f6c1e146e984c22002373c515176901562e6805488670c7c21946e38a0239b234ac08d137119862568d3e8a9f141c68844b18a9e12c20f0c54f03c1147e2a7851e8a37153c28d44b78a9e12da319c54f0ddd15e62a786f0887f153c21f443d8a9e10f22a5c54f0a9515262a78548803b15e400e45738ae600722bbc577003915d62ba801c8ae315c400e457b8af600720ecc1d9003907760ee801c8387070c00e41c7838e00720e4c1c9003913f627e801c89f713ec00e44f989f200720edc1db0039127624e801c8adb15b400e44a5894a0072251c4a3003912be257801c8acb159400e456b8ad600722b4c569003910ee21d801c8a8b151400e453f8a7e00722a1c543003915862b0801c8a0b141400e450d8a1a0072285c50b003910d621a801c8a13142400e41cf839e00720e9c1d30039143e287801c8ac7158c00e44ab89560072283c50700391836371801c8a7b1b9c00e41d583aa0072259c6e9003912a6254801c885b18ec32f404d80360064008874e8083010400e83d710d6013421687c51dc620c406f8bc703561f8c393801d082e106420a88810966) (ReplayFast.packedGroup 6 0x1a405787e10ffa04cc15b8a41095507be048887515d211743fe41cd82ca1d2443d4165801e20bc2f186c50c9e009c437826910e205943b98053102e073434a81ef0e661a340f88217042621d46ba87fc83e308fc12282ad012219dc1c08a5c83df086c1128ab913ad0736094813301ea3c2c25541558c9e05520b2c00f105e009c437826910e2193c42185e3128e1ff40aac8c3056e0c04181867b066a19dc1f880a90c321f444a040c7840630ec471892b139e031c78d412382121daa03dc2250135003e03d800f047208c40918ad4801f003c0848af4801f003c0aa8233045e223c081807b026607340b282170f321e4c709878e82cb08bc0b28133039a01ec4478103001e25cc119812b012607bc19b88d1048e02441dd843f07b60534565400f846608bc095809303de0cdc468815508b601ec00781f1041e08ec56c81650622359c155849507ba0e1c21f83ba847701ec10781ef066e23444a28246846708bc0ed8132845f271c0f7833711a223ea0f7c07b044a08bc0e28add15e905560aa81ef046608ec57c8796847705541198943038a01ec095821700662bd456c81050212234404d824710aa0b7c4f98569121612c2119c1ef1286071403d812b04d208cc11d82170066084c57a8b1301ea0414468809b048e215410d82df05c627cc1ff843d07b60f742a4858f0dc10ffe1ff8403903e292445343ff94a61ff443a887b12ca292a0f7c07b03de25fc468833786262b0a11dc23b095608cc57c812b04d201ec1f2879307fe08bc2df833712ae29fa1ffc233048e086c57c812b04d21e4c3b98a5301ea2bd211dc23315f204ac1348943038a223c67280f511a225fc12387730f26086c5294233825609a40498af91286071425689d319ca2414468897e82ab04ac03d823b0466100c2fb8093121605542568cfd15d60eec21a83ff0612075c19d43ff90fe10fc1ec83ff14ee285221ac12b0806024c25683bb19fa076c21d843510fe139c2b28a77142a0f941f18f5495d733f403d897303e21ae40eb894c82ab08cc2fb8155113915362a6857282ab01ec0fc812b139e18940aa88029217024c01b821315d6242a580c1db0ecd2bae2568661162605941dd83ff087d242e44e8f0f103908ce03d82330256242c5808b1700f604ac57587969603040c18482e4921701ec1198af91636242c58087810d323692485cb1b15f204ac044890b160e01ec58f8aeb0f252c7e095807b046622a258dc12b00f62c5e10b80909627076c585c4ab02652c1e03d8af916021dcc10b8944960301ec107894495f3040c57a4945812204aa447c945111d2bd64a281c502512bc61ad871495d7083c048423180f608c402c887f05c91cbe39787f28587178c3278ae30cfe170a11ac05f095e04c203dc23500160b0c03d44e7868633944684235846a139c1128ad895bf0e2c6054add85be0cea56cc1c502ca12240964ad580b221fc19d44e7866e139c11f4a4b949621e478584b29497292c568cd93096508d64e38ad111a20cdc082823502512b464e3833b10fe016411f82df02512b1656288ac95932ae4562cb39114d2ae629682e0951f295c6c988ba95031e4c53fc7731b261e02539c4c30a91299e50c882c94a70e2c79286850909292e4608879157a22aa523c8291e2622ea273c05910fe01ec19d44c1907a202c1e684e710be0e5402c82a9098128c63cd841493c704fc30389e30f21186e28389e50e4e0e142b68c0684e72b3413942818d6617b427286b10c360a0406487629453127422686970925289e2fb8158944b083c14e4a19842e0e046b14a138c3e08044034a0f83b2275e0e3809a93971a3c116822107162a1a4dcc05f148e24944d8c0931015265e228835492532c8c47983210646072c575477f8956141c47b4767895e2b12161c2c30389123e10b848e8a6b14d42ad46ff827616d235cc05f095a04ca29ac0a90ab1023e296808e82eb1b040ba82f4898f12cc49443f38dfe2d7a1b9c6ff0efd0c2e1ac835f114612ac284847a850333cc30d82d519a6313c02041dd8dea1c1a0afc2b318e504ae114812a801b005c006815f0612296c17b89a3109a051c04d8db30e8a20a476388c103ba0cea137c0cd05ed057e1848aef04de0a04414815f11820bdc4d18147013607745a3428192121e02137c21313ee131c1378db30812102c509426f9052054c0b088bb02be230418687f282c3095431b858b050a09fc2dd82c90ff5057e0af88a307e638f20afc15f02c22b1c35c82c519ae0a1c20587671b650586460832902c620a20afc1f909a220a429081550fa9054e4ca815307ba0f9c12a85350f0201bc109828082a7054c4ca8cff132e057c0a089b104dd054e0b0899702a610246d984c509863a2c1b9816682a7054c60b887f058a26e20a9c3290616054a0b0c14502c236ca0a9c15313960cea0b0c995028205843c049b9932a0a1c0378b230f01045608a86bc9267140c772484999a20b72186c6211e7607fc10385e90d621a0c33f86a30d4a0b5c2d086b71266036c1fa877d19110c2e420887f00d60c2c48f830d0e8a059c1788145109236ca0eec1d103ba07143f98cfb0fa91d2e18489d713ed00fe41488670b4a1a7c2f388ad07160b5434382cf05ba25842e28295007e1cf214ec5f712b90466194822d0bc60462116c5a504521eac1e685cd045a)) (q (ReplayFast.packedGroup 6 0x388c01f40a1807e1a7c084895b001e02843d18a2116623c7c11484a70112019a050c10900a604a434f88930ed61a52033cf1f094a042422a80d3179e063c3b588b080b72e643ec403f807e229c05e805b014208842ef857f00ce20141ac81cc814302843a4805b007e229c114857f024e0d642ee81cd8c4a1682093c0a10cce201402d80a104a625cc1a88127047e298408088f31585049e40280a104a6016c118803f0452049c3f489810f5a04cc57483b70121049e0508229029e049618f82f505ee24640f7405b807e02f402d8402817b0fe4050405b80b608a4033c0a10d3238941298d6d03262984637879280b7207c02d803f00ce024402f87a1014212bc1dd843b1ad9016e033803f0122017c050805b095a226467587e9161e251c5aa879280b7019c01f809100be1e8445383bb017a1fa409288991a0622ac737805a824b0dbc02dc05b087d02f6007803f114e0e6c050869910a6053c6758589113222ac3b58e930ade1ae2033c0a1001e20dc0338d6d0116016405e8c6f15d208e43c940bd817a00fc0508d6d114e201402c8871001e20dc3128cb903b204cc25585e1113102f60508d6d00b200fc05e88a680cf02846b6805f007e229c007883700ce02f61148247058e207c430880480cf027402f839b10a6024c2bf85dd077e0ef425684af084602f430288990492086c0fc85c30b8a19441c687590eba1c142e787410a56157201fc0a10d32003c41b831f0cce35b442f8a1501261e4c40f80670fd200fc091cd55017a3572033c0a10cce1a6418f8a150f26207c6b68baf070222641298d97130204cc1bc874910a612c40338ae9100a048c42388aa8247143c4b640678702019c10b8699046e16a42d788550d2623a42b480d1086502860078837115a07343f480a1114e048c4dc839510e220f42f189a504d204140928793041e1634500809b1302016412b895909560ab429141259372178c0298381042e2ebc04d82251b2e193c34681f0814317a405081cd0fd2003c41b88ad0226165c13c881f024a20141018cf5192622ac30988fe824b09a44d28995020a1e4c080806f1a82084c6f0827d1b56245a050c1cd0fd2003c41b88ad0226165c13c881f04d22694092812710c220144ca879300de084c60380a10071073640f800f106e22b409182ab114e07342558d17148222ac5028d488557003c41b88ad0246214c15584ab11b230dc180809904c50aae00781cd106d09a64c38269095604bc096805913ad09a60078837055609a43f442ab930e26945cc8ccf01363ab43c942698ed622b468b88d911560bfc4a5826912ee04a4029809e84d31dac34a87af1c8507364568123039a040c4bb812f016608ba0e6c8ad0246073408282690f26014c099819b0d2a0cd404d82ad044a365c11f8973195909a6091800f128e09a46a4833484d3066c12bc13304ae016404d42578442365c12b868d0d1e07dc1078ea6839b07344a582ff065e066c09641cd9ce61e4a091c027113100fe09186c50472031c2f181cd04d200fc3b541cd818e0b5c077889905aa07e4362876b1ada041404e81cd148206c446c828d082a060462d426984a6214c343898d1ada1d2410d85c3063e1a6432486e1035a09a432887c484d3149462d81d90ac604ca0e6c2530956003c099819b03b20cd404d82311a9100fe07a8119007e007c0e6879282330e2c1a684850d12112c16b80eb056900fe43382ab04d222b41c58cd502321e0401f80f5090a0ad434480eb05ad00fe11081e319aa0e2c43381131296256c17f803f065e0cb40fc819f055a08fc02183a913562c5415a411999aa0e2c433801f00a6046415a80f502510ad66058c47090a0a5415a411999aa0e2c433819b066a0cbc17f828d023203d46058485056b1cf43448cc282331a541728e430436071c5478ceb0232228a134c26902121a7c451895b19d61e0425288b315650aae3f982ab115a042434f895b1af61e02155c7f307160ad415542e3852a1cf215ac2b506220b8c021805307521e041ac82210e661a3c19b894b130e0e1e18e809a866f03d40938aaf08ee228a15ac19b1302073c19a832f0512261c15a80f518ce121a171c2e302510c4602c869517320b8e09980f5155e121445186890956238c08c88ba85570e2c3f9880f128e1e04029821300de00e41188ee906b2260404d8101074e108c42a42398472040c117c987045e026c069831d0d1e0ba211cc059020608e4152c695025108e602c816484670b3c4db86f282cb040c34c823905d1031e063800f105e040c0b2823310f61a6411dcd6d05d2016411cc2ff1de908ce081891d0d8a25dc34a822f828e261c04d4165801e20bc4378103004e1dac43d40c782ca21ec0638773039b08843a440c7818e059443d8253001e20bc2f18817039a08cc3fe41cd839a059443d8253046208ba119c86f10f6210c08982b7110e230c42387e1066a21e40cd8177025204cc08484b10a1e18345d18f4284630afc152422f818e21bc0e6816510f61dac09180f5020a21c44de809b02021494034827d03df1d1c59d41cd83f207343b98217042607ba0e6c1f9045d031e0b2887b04a6178c22d81cd03f2031c3b9822f841e08340f7c875145e1ff2063c01f042e084c40b8875018e1ff20e6c16510f6003c41785e3039a08843b98d6d102e07bc1c08039175e) (ReplayFast.packedGroup 6 0x121459d80f51dae223200bc0170b1a083c1108c2915fa0a745008989089a0e54088883d032a163c59d4067820a086c01f847d046e2024126809302261fdc2f18257101e03b432782e11006171c23f892500cd095e0828221043600fc23e82371012093404986671ada1dac3bc80f50246019a082c2371012093401f8749101e04142fb88a90ff9041611b880904ae1a344f58269054a0414081809b0ef2083c50042a5930e0e1c1724269846e202412b868d13d61d2440781130fee016434a89750ef203b44bb880284af389439980591a3625d410b8778849b16942e682291c4a1ccc34e8d1a846f1fdc11b87fd00be093411485cb10be386c123424d846e1ff402f859702261fdc3fa85df049a203c13c845b1bf62ce4327825303f207fc11f82ad066a0cb401e80a906023b2c39d425385aa334c64982cf05a226ac57b424d807e11f4049857f0bbe08dc3fe805f0d32199c18f87491ada1dac50a821b01ea1de404b8803137a149476f85c2846f1fd401f85ed0ff209343438689059e0b446db86f904a61694114823705d61d240fc80f5101e324c24185331071094e52b82e312c109363fa803f0ff20b5c16a802903f207fc11b857f14ae0e2c4b08f1105c508de3fb85a50452217c39982ff00b23bfc11f42358d9e1b4c33f8bba8447172c111422f8b1a0a720f8c5a50fc907be31089fb1369076631a8ec8839b0e2c65784851c821c0407d8cb6838f13fc4ec41af86760cf41798770832f17dc2548c24831717dc63e413f9ab20bda098c31310fe2344549412f827e1842085c60d0d7d025e2568377191a39ea03cc53f09f615da033c03f14a6031a02dc13100f2016c0ec805900ce04a402c808b18de04040ec8103012e1e641148ae900d2042c05f40798fea00fc23e805b00ce208c03c881d026204bc089827910521a642f4862508fa168461e857d0afe19240c4c2290f2104c6033811300f209e46b68828825f01641ac835f102e12bc21d88d2821710ec04840a1843a01ee3a1865a80f3016c255807900b201ec04d8105038e04b203dc07900a6017c02d84ab00ce01ec050879908a23a9a050c09502020894106824d03ee2fe449b407b8fea01e46b3882900ce208c02d807b12ca209a03dc05300be12ac283847b070a1014360407980b612ac033882319c604cc0ec809b1ada20a465f88270a0e11d43478d9680cf016c0338053042e01ec40e84ab1d562e4409980bd089e2d2c282850903b2004431b807880f701ec033805300b604bc050810a825f12ac097410b80ce014c02d881d004e20a409481d911e6390a084cbc1176202be3808cb68143071c094406780ce00fc23e811301da20744dc8395102e2af441e40679052019c11086670f31019e02d88290d3238943cc895b1ada01640ec807b1616207202dc03f08fa016c07a8067014226e41ca8817107a294c10d8daf0e9220a2050c03f014220a4296805b01ea120c3408c1f0da20bfc327885e814335b405086991046016c02c80af0452198c04b81f90fea17a431285a3187a15f43248540815f208c01f806700b6040c23e8093015e205c52b821b012e32e43fa40af80b212b44e983c10f32088430240a1904600fc033805b020611f43d080a10b9635b435c84ad00be02e405d83bb06b20ddc4a9879903f2119a050c8171046016c65c80910fea08a46b68097820a040c02c8a6118de1e62033c81d00b6040c033809705be02840578a68812f019c089805b103a00fc03d82791052208c07a8097020628543cc85e9137a14943708649187a1fd4530821b1a6608a2050c7f500b600fc03d882301ea0bfc05040af80ce016402d881d007e01ec41180f5012e041450a8c6f05fe1fd4050c5e90c4a0adc62c8b6f1379019e02d881d00f60414033809a80f7041408180f5007e11f4050805f0bee202c4ba80930f32085c091807b0489028623e8395102e2aec41e4097903a1a64719882880cf044c13c8d671051016e033894b05ca089404b87d900b62604057409780ce025c4cf80a0812f025c6b68196815f00fc23e812d0252017c258409780ce252c04b879905d21a6411780a180b20a9204bc1b1007e019c3d882e50436014c094812f095a205c2f380970142390c05780bd14ae208a05ec381042e00e2050c6990bce00fc1c5818b0dc219242e34097807e23243d8881310521a542968d131c860f840d786570caa05cc38a405b8fb2016c667809b0f32114408540678ed6019c11281970142019c11082250f32014c18e89e90251019e18d8067012e1e647128699032e028648e818f01361a544bb4097807e256c3f78699032e20a418e809b00b21a5409884ad1b26205a033c06711e6016c0d88a61012e1fd2033c0530252062434a831b013500fe01f81090d3e07342538067011208a44ad8a2103de0d4a033c03f0142019c05e4197903a009c41440a1817a00fc084869f03e2126c0cb81cd0942049c4ad82350f2e0f8c050854b0f1e2e644794235807e04240f740a1824e138c0508ceb007e009c084869f03e2126c483882883e300fc22a869f0212256c48981ef80a602f417f8ef50141073605e81cd03363a6405041cd817a00fc084813100be016450182250452073404d4127817a00fc34f8109094a280c1128229024e224c04d8235039b065c0448aec824f01640ec8130817b))) (q (q (ReplayFast.packedGroup 6 0xd2444d836c81f70e2c7208487089203ec38a443f893a23e221ec7c9093a1f2a21bc05b0f7510ce219855e886b14a4620443389761572212c1a703721672206c4d308c11016149821c8807143c5da43ff90a21ac45bc868304020b521f8c1c312bd0f0e052804887832b8c2e1829302090ef615c89c88777083c11743b78c5619d203bc077106a0e764978237846e0c2454c43538d7e389c35e85031bc5045e1d383a9084e045c137c74f0909062623c835308f501de0c4826f11fe0e6c28a839d00ee2e4c5e883b7078638221dbc51517a22e4c4f28479114a006c1aa439d8a2a1014206886508f6288c1a9407787361454322839d08f211ec22684b71446267403b80b11ed90e761cd851503be05c46ee891e83132044137851500ce06241ac839d11fe184c202842b0bde0eb433e8043055a0edc6a18b931c122f442d885af10d2090c0a182210f450e761ac851500ce113c47f839d0c2620ec2f583b78406169a0c4c51513ca11e4348868f089a23fc309842b0bde19d4324839d1076080c4e78188873b389c5c98b6884df1454033826f11fe17bc1ce8b931076204430982031a7a169c1ac84790d1e08a44f1439d921e23fc28a839d121e2da462185630dc50e76202840d08f615b40b843859736201a1b7c0e91bcd0d4e22684b6869b06ac51d433f89d2295219cc4cb0322152219bc6210bd2326a189ca0f0ae50c4625488ae860b180c30042eb83722ef2172c3690056009409042e3801209e2085c50f02150b8633a828f05790b7e2c68692856b184c2d785ab111219d2155c5d109310a962d08c0d0afe196214fc89b06d50a7635182998d4a13320c6c677054a19d2041c4af15f5019e033830900ce1fd40c68aa901061f5c07780671656203467584b2831b019c4c1818d153208de4c18339123e0a7c3a5418d867a0cfc14c891e81071fd4041830900cd04c611485cb0261020e041880f00ce06344068237101217a4310812b0d42019c19488d70c9e2e7c0c082aa846f020c4078067031a2034350880306521fe411b829d0b4a1a7c46b864f173e20140c08c1f0a660aac31386170cb61c043a6876d060a01fc149828d0b8e0e2c38c42ab8cee19d414682a581560af214ec237101e217c32782e7043635442e385c30afa1a4c226880507161ff41ba8da0846f178c42f418d9006020c407818d046d097e2558474831b06342d2869f04bd09be259872684bf20142f1806706521fe412f84d10a0e14b455c89d10ab614d414981770f99097e32785e30d821afc30984b3135219dc29689d1183e02ac214828d1c5a05f43e8418d84be0bd40c68b9318d5097e2cb851511fe389c55f844f08f22f442d580851bed08de0418237101d063603382f513ee144427f8b650c1e1a4c2288b09031a0ba211bc067101217a411b85a50d3e193c402825705ca03d4716852d098d08de404809590be37ec17340838d32019c18a8a15001e1ee451a876b01061f5c4068cfb0a7a240c694843281071b9465840678fea019c3dc8095101208dc3fe85ed0106203468680d713da3cec310867f0d4a07fc3be85a084af086c4d982288107019c3dc87f5012a20243fb82370ffa17b4041880304ae097c0a788ff0a2a243c309826f101e18cc4e0829d0afe193c52685a1073a19d214ec5a50452278c3228405052a1e443488864852b1274626426f916e06dc62d842b0a4a3b7c33a42378fea08dc40680670106200c3fb87b9012a202412b825f11fe1fe41cd861304d317a406b8c930f4e25c410381ff03461bdc19787090849097e3fc87d701c206a466a8a3905ae0b7408d81210f360cd416782071756028c37d425785660cb419a8301035206dc45b880e846f0e6c04a880900ce1ee43fb87f50ff200520ecc297051e0cb20cac5c10b8a0a5410e40ed889a1d8204ac09500ce020c40187b90fea1fdc3fc80ed089e22043eb819503b223fa0cac7f70ff2203435089c30f4e184c313887d032a325c2e681f90dfd03b63fb809500ce020c40187b90fea1fe407681f111021f5c11a880d0d421ac43138194846b18d447f40ed8fee0254362859700ce1ee43fa80ed05fe0c7418d866501360f3404e85e30c9e2b8c36986830d8e21f416a82d70e720794072820a832b1ac446b861706060c044108b9f154a12ec21b871281db1fdc04a80670106200c3dc87f50ff21eac2f1864f01da065411b829d0d261ff434f88051b5a25841c580f9046a161c2e38301043a1cf439f87e31a4908de3fb864f0bc61fe42be858d0b861de400f810505660c04196419581da1eac0ca82f503e609bc17741958fee02543fa864f00ce020c40187b90ff21a3434f829d100a1ff46d6888101ea3acc3eb40ed8fee02543fa80670f721fe40fc87a7192e21f204ac0670106200c3dc87f7101e1a6418f801701da085c3e3845115fa2cfc2d682f503e6097c1518989012a2cec0d6810d1ac229cc2b040ed901e0c7c34c80ed167e065417a81f304de26220cac7f5101e019c04188030f56178c57e857d0d322cfc00b831f0f721fe43bc801f0702065459d81ad046e097c17e819112322ebc04d4237812a3b5c08889990a86123400885790a2211d20cac6490b1e170c144810581ae1cf41678cc281db019c0418803101e005c348844108a2113414e8779100a1ff41ca8381107a16ec1c58e410a4a) (ReplayFast.packedGroup 6 0x16de2db8066809f013c033471d8e3a019a3e2cdc100cd1f0660380668f73291403347af9336019a245c48b00cd1e8663780668f27276c03347799686019a3b9cd2100cd1db65f3806681b3036403347619e2e019a3acc96b00cd1d3e55a80668e9b337c033474b92ce019a3a2cdc700cd1d0e6f0806682af055c03347419cde019a39dccd700cd1cbe66080668dd31ba4033472b9b3a019a38cc93f00cd1c264ca806684ef09dc033470599fe019a37fcb2100cd00be01780668dcf298403346e395d2019a369ca8500cd1b4648680668d8f30bc03346a99096019a353c97900cd1a565a280668cc71d140334655902a019a323c94700cd191658c80668c8323a4033427184e2019a31fc261153918f652d80668c732a3403346379422019a318ca0700cd183e4d180668c0b220c033406b80d6019a034c06900cd09d613a806684f709ec03342bf857e019a12ac25500cd180e13086468c0318e403345fd8c6e019a2f0c2610c8901be037806684a3094403342c5858a019a166c26105990a0e141806680e701cc033406d80da019a2eec63f00cd1726320806684ff09fc0334287850e019a2c9c63d00cd084e1098066841b083403342198432019a163c2c700cd0b2616480668a53140c36443d78c622de414e42a986ce201a13ec2a90b1d09660388af2814f029c0c080ae849f1b9c033421f924e019a0fbc593043e09640fb4151849e019a09bc27d00cd031629486a9175a23141eb8b9b0ab61cac0a880c5026d17063538bfc85830b04033456b87020d42160c509058110f657f8066880f2d242ae43ab9dc21fa21c8c60d11210d8e34c821484e719d433d88390eb61c2c1c883a707560d8c051804884db37047a4425b881e1ef210ac215001a1ef210ac40f0faa1eec18f82150f9e17a422e806705ee296c590825b1d5e1b047638e97089e271442682730109096e3e785e9033e1eec22e8067081e1f5418f8b210f9233ac3db8969164628cc3ca8641080d085620787d5063e08543db826d12d22c8c4b687c910ba1344570825b1e7a2cfc04d8795088211841ac8bae842b1eec0cf8ceb03621f2419a82ad056e019c10a8bb519ae3aba1a2c1f911f9067e2b580670b82067c3ea83450f7a0adc70685c1033e1f5435e86bf087a181c4aa4345868a07222b5c5c10d7a18e42b5419f833e131c3de433d90fe0cf22e0c60d09661f540cf87bc826304c442f456b887a1afa2b2c5df1972080c129443d89f6142c74b440f881e1f4c0cf8f470d8a0ca4319890f0f6e236417f86bf0d7a2c34757440f8d42067c3df8cab0d6630dc4e184a309ca0cb419a81b90aa61ffc2fe8d78833f10f43e9856500ce1a847a386b31386134430985bf033e1edc2e082ff146626543648ea500e61e540b88d410ad6103a2e0c0a70da116fe1808c32833f1efc21e87d3033e0cbc1818820833f10f43e987bf033e20822b2c43d1ab61f4a295c4a9118d10f67a385070d8210f47a385070aca1f3c19486130c6a18f431d8067078a0adc29587c30bde19dc32785bf13220e5221ecf470a0e15943e7845b0d8a0ca43df849d095210f41ca87c30bde16fc615838b1b22179462f8a050d8219fc18080670c2617045ae45bf8aca20f43e745658bd2159422e87ba8acb3d1c19480670ac218e42838ec7078a113c30987270aca1f0c25484748acb3d1c227850708ea0e6c25c80670bd23d1c22d87bf0ac615b421e856914de05242df867f0b02159433b867d0ca617022b2cf47089e165c15689e50aca077c1098be710aa026a2e0c427085e2c143ff86d08b7f3d1c2f481a08b63270c46b86270c2e0c0418188210b5f2e7c55284bb0e2516b65da80668b571a7c21f45a98a0e158476386130c720f142d08359038d08be2268451132e0e5434e822e8aef0adc2088a410f6d15be42084110fa9159625485071b19158628386c0851f0a3c33e429f8c4217a42158499051f0a3c33a402b9cce1acc35b8ab1166e1a8c1fb802b053d10de40e8009086d15264ca8509180e3a943c445358756332c1d3453389f63a3a295c44f118d084610880668a4700243e7451b8f96002444c4505842a019a273c4e70a161722273cbe10a1e2d82253c6290ced12662f78aaa892b14bc794448d904617b440b448788ee11d41ac84d1191d11fe35086530d9e0a3433d444b89ca2fda1b9cdb106e62ee2073cdef0c9e10d46c885c118be171c33f86850b0e0a4c462846308c22d9c073867507ee201a1ebcddf0a6a1672030c3d7045201821eec38b184239da1a6c525084615da152c0090f7508de152867683eb0c8417a41f38b9623f204ec6bf1b820ee2006c4c71922003c56383090256260c4fb82371ab2003422581f307ba0f9c31a8b930b16134428d809d1b3e1cbc0fa87d5069a21ea0fac3291b5e07d456887cb10a604e20fac84302721f0a006c00f061227dc6ac821b1306324409584c703ea11cc04e8ac5001a2ae4523400d958e003c18489f71ab2086c648812b08e6131c4c181f5013a089411b87c1058a0cec4e6819b0f5e2b24006409d861227dc56382370d3e2c7459880850299003604e800f061204fc10d812b10521f5443387f3117600340708781029a007c57484b9012234cc09088cb0736192c0ee804a88972ed416282151b4e102c493830913ee08dc66b8aef0676061400c814c8893)) (q (ReplayFast.packedGroup 6 0x1e43f68d0d01e602a42bf85df015e1f9c3ee85a3007616843588cd106b2227c34080c308f60e6c25080bd0fd1065e03c87ed0fb2051c68680a90afe177c05787dd032e07ec2d086b704e70fd438941fb828e01e431087ec832f03cc03c87ed015215fc2ef80af0fce1a9435984d1097612f434582d312a6094c1ac8e4108f612743f441478fe2065c0578273116e051a0cbc0af0fce1fc403c80a90dd209cc5668632828f02bc3f380790fda02a42bf85df0fe618cc2d48a4d093a12a41d540f380f23c643f640bd9dc2121203cc7d900f214143ed80af0fce02a43ee80f303f631fc05e87b70dd6065c06b8c7f0bc602bc3f387dd0fc2022451481470fd2039477081650d6626bc35b867f0d4a0b543138f250543079440340bd815e1f9c32386671ada01643c780690179051e16b86890d0602bc3f387dd18fe2a7c35884d10c4e1c4c07684bb1c821fa2079c0790fb602a405787e70fba1fcc3fa87f118fe270c35085bf154a235c31385b1173e13540c080990e29001600280f280db0bd417b81510296051c04d86a7020201b414341fb8a0a02bc3f387f10b2616b454a872f1c9107762f180fc82cb32bc38983ef1cad03063988b3d099101e63ed80af0fce02a43ee85e3056e230c19a8895033605dc3f880790ac21f6c15b80a90bc60594060867a82cb1f6c2bb80a9015e1f9c215816481831f6c2bb80c10c560adc19a80a90bc6194433584250e2e165c05787e705da1f8429a81c5871600fa060c0a90fb60adc19a819b118605dc3ee85e3015e22543f880790fce19dc32787f3018215dc555816585da1f82060c60d131d01e62f187dd0c2618d431d86770cfa2d8432786510c96108c25c87f316ce183403c40a98fb602bc3f387dd0fb205940e281dd03f208040fd82030fda19a42e6813b0be6184c4ef87e10f1e030437c82b7118617bc19a867d0cee05dc0548297099107763ec81dd053f21843f641dd8fb211ac3f882d505a20b3c16e85a5015e1f9c3ee80ad089e265c00f898d0e3e044c2bb87a710fa0e443f941c5838a1fb40ee80af0fce0a7c3f886e904e617a4150854f11ca0e3c31942a18d8234c423c429f838a1fb43ec8f3b03bb02bc3f381f903ba0a7c3f685f313c10a7e2f481dc84e702bc35e82a10d7d07763ed87d9038a1fb410381ff0b4a077405787e70fe21ba43f28693077215f436088090c2606845b041dd815e1f7431089ed1a1a0cdc35b86810d4a0fd440387130e02227c06b829f013210943c3842b06b609ca0e2c165015e1f9c09d85cd0f0a055c4ef86130fe2265c4e187f30ba21a4a0b2c71d152e1f6a07ec2b7112902be05780fd015e009c1fc87f281fb04ac3ed404f82922134080804f0135039e37086dd111a163c48a860c815f1f6407387db004e1fcc05787f100121edc3ee8b89038a26dc0ee81650dee026407e416580be078c16782d503f207ec0ff81650fda1e3c2c98a7481fb039c3ed80090f6e2e240e2803f08861c8c1ad81a7084a03f44de85550bc60acc638435b866a0cbc14684950b39077607387db038a26dc04c87e10856179c07387db00121edc3ee803f1dc236fc6368a911b220d6c0ee8048838b039c3ed80270fe61a6400487b7038a0f76257805f1b2e283c041cce50106026a0e2c0e70fb600243db803f088602bc3f887f30c1a1a643ee87e11dc2178c72083dd155e05fc2c385851be60422057c0e70fb600243db81c5004e31843f986991b2e00fc6b68a0f0106039c3ed8027038a1f743f08ee11cee2abc35b86b11cce05fc27586a3015d071607387db00121edc3ee81c50fb22a7c5c486b30c42189c30b80f10d0619fc35282d50056201c0f28f25007d0a9e0bf80ae838b1f6435684d909d626dc5c4841701ce1f6c4db80270fe60c7c34c80090f6e1f743a4876b1c4603d43f489bd0886149434586e1059e0a9c42b85fb0b1d039e3ec800d0fe21f74423800d0fe21f74127819b038a1edc2bd86a109da1dc4270855b1476233c2f18ae701ce185c4ee44ed801a1fc412781c50f6e03a40cd84ec8af700343f8824f038a1edc074819b02361f742bd860f0ee115ee0748db109c231e42ad8a3b0bc62b9c02a80f8838b00340ed81c502a23b046f687f2887b1a1452c41f187ce11640f84211842210f214ac49d052a15ec1ac8e9c8a77083c115824281f305fc29d40d581f2035408d43ff87fe187c5bc83d70ec5219606b886490d318f46ec801a90cb32143cec79d1ba60a7210cc2190f2d214600d8a9b0a8e3d6a3e3c7d300122282337c7c3001221ba00dc01b0f8d195617b86410cde1d0c17a813d0ca9212e31d88e0888f1afc6fc8d9b09f62da206ec44701ba118a291c523113920563008b8c8f8f006400887958f8e1e52150c60111c90a6e150829b026d148e291883a84db1b243fb406784da019a2d4c5a900cd15262a4806684c3098479c407784c201da118c23100cd100e2018066813b0274033415382a6019a407c8ed00cd2036494806690133b1c033480591ea019a0b0c16100cd200e46e80668ffb3a8c0334115822a019a30dc61b00cd1fe64a780668fef3a9403347f5940a019a33cc2610cf10a161428066871f0e3c03347ef959e019a24bc49700cd1f5e484806686830d0403347d184c2351a080c10100cd19be33780668f1b1e3403347858f0a019a3d2c7a500cd) (q (ReplayFast.packedGroup 6 0x20a402188c100be26e467e88bb061a00ec67a87f90c8e1e0203dc82900c2210402188c10dfa0052030c0431182005400787d510520bcc67d892f0075010e0068043002a1f544208009114615bc31981148087010c00a8829001e18cc03088bb1372228c675803b0d7e366c49940619052003c42080150c66018401d8ceb11b2228c17f885f0aca0452030c8290bd2117435f86bd0c0224ca021c00d00c222ec43d85ed002a20a44208cb900f6228c515835f00121bbc01d8a5f0faa07e4021803f046211f44c084b1026501ee03088bb10f60054420863319720452030c00d10f6018403d80150c66051a03dc8a3001a210400487d5007e0e2c00a882910ce179c6758c53007605e415b842b1b7a3644555809901020fdc29340618b4a20f41ca847d007e0182022c83d0b9a08a409d85a50f56277c117401580f61f540228015035e054c006884082a70024451898f0b26286c0d48152835f01ec3ea8015008a20a448d87a7035e05fc01d41af8faa0024451840311860bfc11a8dd91c4e006a0bfc0e1147224043cd828d082901ee00a8045001e049c084807b1146141c4dc84ab0efe21ec5c88781139611d2084c00f0b4a04ec11485cd045a1e7c0cb8e250d3a2d6a03dc12708fa024c022807b10f612bc02f85f712ea0efc1bc81ae80f7049c02284431052178c089801510ce0e2c7208aaf1b2205fc08480ef1be600ec1678b6d0805011645d80450faa07340ea82111145011645d804500f5084600a850710121b043008db3089e097a0eac1cd002a183c006884100121f540938a0f03aa28b443d8083895e017c04141d5905203bc01d8cef0e090736430882882a733bc35f407b905200542f489f91926228c3098560808b20a445d8207040607fc00a807b007633bc26388410012228c02284a912720d0203dc8671052035c37b8723002a0384006884103521e9c51c833502361e6c14686fb01fd011645d88290406141c0fc804500e61ee40b8816f057e24c2022c3410c36310a00ac82910ce230403d87d5002a21ec06b8c7f008a22ec79d833713da33441ae8298808b20a4460807b0faa035c4338597008a228c4238a79046627e2022c1d5007600542848045107a03b41ca404583aa00ec2cb807b0faa2304414801518fe21ec2f78153008a0b720a9c03b0a12116c41480d710ce039407688ad0716059435986b707ae18140e98704808b1424460882918fe035c2f7886705ae2a7c3418689059e1ac41fd8629039a054c37988ad0dda3494022819b0529075603d87d5118220a400a8c7f01ae21ec43380e1195238e416b8a9f05ba133434186890e4a263435882011a4a01143098785033a04740e680fe802b01ec3ea882911820e6c00a88bb0bee075401d80e1165a0b5c451868306ea1ac456b82dc83ab230403d87d50736005445d85f7073a210400488a30a1226b42958691144a265a00ac82910ce00541868f3b108200ec101815280f720a4460807b03aa22ec18681fb8076073c3b341d580f6017c25785f7032e25d4346848f035f28f43c0407b835e20a409388c110ce21ec16b8a9f0d061a1c16784d10d620fec0ea88bb049a178c1c589f1032a32bc03d41d590520c3461d803b039e1c120d7c829118206bc43d81d511760c3401d830b066d075641488c1024e06bc43d8867049a178c1c589f103aa228c73b8aaf194a399c15341d5849a049c255812d1b2e261c34780f508ea04640ddc509007506be414812708fa2304257805f0ece04b40e78d9700761694077830d0126228c58188ba832f049c23e84af00be26c44a8412d941e04cc09680590911062e070803a82f3087c319840282c305e40dd41478d7e366c71e40f381de2e6a061c403007502f60ea803a80f3142c404403b8fb200ec03c800f0f6d01e601d830900f202f4061407980f20a7a061c03b05f20544162800d127606ba05ec113007601e43f6812b001a35d46ac82c5044a06bc3b580cd024902be1ac8b75056901e603c87f1001a00ea03cc03b01e60b142828c7f017a01e405787dd0186184c313827f02a21dc40a387f30d4216ba0a3c53d15c9030e06180bc81e702f431480c380f200ec4e187f30a7a197205ec0c30fe6356c05787e70f56113c22880bd0fae2d32064c5a50d25030e03c803b0a7a1a6c3b88bec80f302bc3f38597007601e406187e10192058416287d901e617745b0844f0316051c3d5418b81861f8403c80f30bde184c21586750c92126406480af007605842ee8b611ec6165c194830f13321fa41ca818b0b9a04ec155418b885619d4147864b1b7e31b401280a508920af427289e7055d03ce03c803b0fb20b1406480c30fc21aac05787e70b2e03cc3c2828704fe1d1c0a3830f00da299c3c7840b0a3e130c6e586e0828f10ac2f386ab007602bc3ee87f305e61a844d48e45173e193c23f896f0896185c33d8b710f6e13340da80a30eaa34941b68a5e81e709444a682c904fd032603c8504818701e428280af0fce01e40c5861311d602bc3f3837508f202f605787e70d22113c22882110f1e1ff42ee85fd16c101e665587dd00f21edc3ec80a981ae396c1ff4079801e00ee01d80790fda189401d80790fda02a46b987d8807701e43f687d9028e065c53587dd00f21fb443287b71ba632ac3ce80a90bbe02bc268803b0d5a0a0406482528077) (ReplayFast.packedGroup 6 0x20740db832f0bd20bfc37f812f01a20acc14b8a410cee00ec4b4861316460d6c3cb412f8156005417f86ff036e044c0b981810f36156c070885d0c1e134401d82f710d214a404d8803164601cc1ec80b9101d034605587a70829033e068889c815702ac067889d04f203461c7881c819f02ac0688d5b019d034661980aa819f213c05580cf103a141436281130d420bfc09785b1079a09b431e88691bfe0342097c11314fa06dc01d833510d20ab4068c5dd0c6d033e20780ab0d42213c35885bf0c521acc26880cf065a0cd4181819b1042200c01d40cf8156189c30b86a1109e0aec33686cd160a00fa055c84f0156033c2078279007e09342f18154819f02ac40e80cf10c22272067c0d105fe02ac450815d06521f4436280cf0bc6193c19a81a90a9e3662067c5a50f6220f40568491019e07c40ab845881a3230c055c81d02da00ec450815d065202ac44e841b0a0a04bc45a82c70ec21fec14240ab81a2213c2cb827903520a0419a80ab04e905b6450815d0a1e100c40e816d031e01cc3dc876d02020fc4388418f91420574194850f103a0a8c20d826f0e12213c35483c50c02063a137ce0d1bb1057645086c5109e0ca4137881d0c660d4c13c815d0e9909be01d827704f209bc52042778076213c440881c81a30ca406887d1103a09dc068826f04f22274362884f065218cc15d82a300760a0413a42a3914209bc151816d055a0c1c3dc87af108909d643e80d7109105b613c81f9041a084c04f831b0076050417d815104ea0fc40b6431b85020b72183c6010d810a8e1378279055a2284194831a84ef03441378279055a2284194881d054609dc183831b916a153c39d828119150c1e35f88a084ef03441378279103a2284151884f036e22042af855d00761344292852d04ee1b0c44c85c908422112151c3290fa109be15688a106521f44097c6c5043e16b4282873b0c6622d2068c12f01a217a444e40d18d8a228406886350c76211409785e302af04ec1e685a50cca0214151831b05f90346450812f0bc617bc0ab85f510de0de41e685a508fa18fc05680d105f504be3628329025e2d8c31986bd114104be4508329103a19f433d86130c92193c1e6889d08ba04bc45a86c0831f0bd417d82ff031e2004080803b0e86050404f412f84aa04ba08bc4530d2500de5298307071607941374007800e000c1c787a7006e00ec0d480e114720cd450d82dd0f360a3410587370b3900de1c8838f10b6002442783cf078e0d3c003834b029e00dc31486b709e61dd4022873f0bc6065201bc009109e0e4428483d10692001c001834b006e12a424e83471086214c0cd85ef074e045c19a82d70ce633c21a3c78d0e121f041a343918012213c1c7885b11b6239c17f803b08221c241c88b230eb10e462fb888b0b990e3e1c88865071e0e461a48336871f23c416b818b1a1a053c00482d5071e1a9431086b70e260fd419b438f9a1a1acc358862d0b32387c389437f8a121c2459187950f820fc41b7c15105e90876306890e83b31a941e789ed06de035c35886130c520874072838f06fe0764149878511de1a1c2c386f305a90e3e35286b3043a039425e87a7079e0cb419782b303461f8c3a98c97131a2ffa10ec3cf0d4a27b4358862901ae1acc25d84bd0f4e0b5c16e8687059e1bcc011802d024204740d1838f065a0acc338866d0ce61f8c3ef83ad0e7e120410e85c316e50e3e35289ed06de1ac431482d70d0e184c1bf81d9052623bc3c2437f879e32ac35289ed06de1ac431486130d6612ec25e87a7079200241bf879b082a16c43c2437f81ae1e9c00480e506fe1a1c167810515161c1c3a8836d0ea61c0c0d1817d199a1d7419a8483009619c43368673074238c21bfc68b05aa07ac379437d8a8600521bcc899072620f21b7c1130652148c35284b90d62184c31486b3195632a4268803b0e1215243fb81c30f120d6e080874280ef038407480770075031626980c4868318342a6430f889e12ac27c84748617376401d42d38bd639342d38b9d0ef90b260b8803a82d705ac01d42c18bfa1ff215ac10d089a021406942af8a0600ea155c6a1183d0a9e280803a8543089c2a0429f98fe035c3598a9f0d6e26bc33f86a501ca189c16a82a10b890a6e2c38b7a853306ec07642958f8e20fa140c0e301c22072136c8810075097e6848810847308cc171881106de20ba119c83b05c62272117c5810c3a168a0eac6ab09a213ec273892d03aa2adc5b5422d8cde20ba108c51b106d075627d850b1c2d073e3e987bf108d07364088e01107d06be0808213026d01c6038837e82f32044430883a82a7084c3b640d981b209b20a3c4010bc104ce226849f1b89045635f84fb1ca21af2052c1cf007501e63e280790a661afa03dc8791b2622aa01bc5090e120b0423a899700de1f0423d83f1006e0a6a030c6010035010e0da80a514d900564148867002a010c46080611146318467588470c26188401d88bb0c0a1414163864080c3010c460801500c22104433807b0faa00fc08a887b026600ec53e81b11482236427486a3055e0a341be4133802a010c4608061108201ec3ea803f022a11f41ca845b10ce04cc45d883d0472077401f847d072a20f424b8647150104ce03d87d51052010c4608cf50c8e26943028781039601ac31c8e7b08e21dca08ac07b0faa))))) (q (q (q (ReplayFast.packedGroup 6 0x216c01782b7007a11f450d87a70336230c17f80af1172243c360826112d22c340a38340815f068c31480c1167a1ac435b829107fa0a7201ec02f056e216c051803b00120004453803d117222547298d5b015e005201ec993114d00be051803b017200bc01e800900021424089870901b202ec3c4403d815600bc051803b001200040db88db066a0bfc1568709164637643c4821300de04dc14386091d1e102412c816f030a00f2017c0a3019606dc19a832f05fe0ab4055838f005d032e1c780b90156028c01d80090002044c28487090f5e1fdc3d480bb8f820fc4190837e8173028c01d80090002032c1c780b30a1202ac38480d901721ea2059c1b7066a0ab419782ff015600be01d80090002044c194863d07be21a43a58073027a05c40f080bb016600bc17a40cb802a028c01d80090002032c0db8335055a02ac38488b91386036430987430f11032e051803b00120004284870901b21e2405cc06f0f82054c1f840a38146216c03f40af8002113442d81dd015d028e0d480a3066902ae0048001022600ca051c1a901c228e416b82ff051a1a1c16e81210f36046c10380a304c603d42098415069617943d8407f8352038419a87a7110228e41598a3080fb17742fe801a806701f401984ff0d82032c05c807d006613fc360807f0b26216c43580e1015501fe03f84ff0d82184c2f480d719263aec1978335056625c40c080cb18b609a2065c60d0fdd01fe0db81a9043a00ea03ec03309fe02e43608613002a032c2f48c931d76035c668887d00fe01f44b840cb802a00cc27f80b90d821ebc2c9885b04d902e6207806186c60052019c061016a006c30086c10ac200ec0d882550c020cd419782ad05fe00cc17c86a70116053205ac5111011018647f874100c102ae3d7803a812300040048031033d01d63068014805f1c2406c87a900de36ac12a82f117c200bc3bc403d80de04dc3bc815111bd00e607580db100d00c60158039000200240188699007a0852015c001005600e4065801500121f4c01ecedb007d00e6000843719d600ec01580090652149401c87d3019615e400a803d11860bfc560403d8e12203456080910f520c8c4c0806f02ce0bc40d74039800200c436280391186286c15b80990302105414b85550cf6178c1fc4039800210dc675803b00621a64194803d0072145c384831f0c7a206a01ec43701560004675803b0062002434c821500ea00f42aa80b50d1211841b3898d165e0cd205ac001086e00c40048699042a33ac01d80ab007a10a42aa85e9137e0bac03a8c65017202d4159833305fe0a5c1498d3310bd02e6000800900621a6410a852f007d02d643983d3017100f64df82eb19d600ec03a86990a4a157c0d380b5007a192470686e08173167438a86f7088a12fc42c40b5856613244db8e1c81570004675803b0062002434c821500ea0ca426884d309be154c2a880390bd200fc221852f01560acc15d852710e6185416883050ce902ae19982ff070501d65f984d10e3100e604885ad0a4618e401c406d811604040348213050d00ce141864504fe00cc03a4039813623cc7b84031804e0052015c00109c22fcc3598cab18c22ac44d786a307ee00c4380843705aa167c01584e10bde28ec215832b1ef21092018c4e1195631845588349065e0cb40d384a2800302ac00a8699006200e418f80010f92199c46a8e23007e024c3a4876b142a086c07a879714a6048c43740018062000401c80ab002a213c05a80b900da22842ff881c80db141418f86990b2601b432a82f70c1e246407340b98822000205ac001055a2f6a038c7c919f62072000c0b5114200c401c884f03ba000428282511199000640e80b5114200c463f884f03ba178c05580150d3200e4038803b1c7232a440c84cd0e021cfc6fa80b9003e00040758797080a0b5c33386830d0e1f2435885c314b21fac336833481731ce42cb884f131a082c16b81e503d60f2c2e28127032e3592038c0ab002a01c401c40b58156005401c831f0d32183442581ad12061b743058910815f17441c9849280e30c7c384807116460862038c31f0e12376431e8605164621143cb85dd00e202d431b4031807200c42ca813b015600542e8848f01a2037c42280b910ee02bc3cb40df807202ac00a85d50799034601c803101560054216865f0bba19e43e480cf80be202a05cc0ab002a174401c82290dae1754018813b091e16542fc832907b61a4c06f8457098a1a743cb86690b721c741d883b3075e180c29d82cd016202e464f857314a200ea057c039027602ac00a85d108ae1a4a018c0390b9a02bc43780ab002a0ca41e68229107a042432485d5072a17bc01887d1019e230c33b860d10960bfc30988508063173409d85050f4a19a45ad80310c26300412140af90de02ac00a85d10072173421585ef0c860adc28287a5015e19a2067c8a1056e213c44a403980722274430881c810f147404387510f160b9411b409182a207d2029c2dd0ace0b5201cc0cf0f92034408580ab002a014c01c80ab024a0052029c699041a08842338193020100e63cb8053042601bc11880390f5a260416386e310aa0ed4048410b8156005434c81030475034606787c9015600542e882291ada389404580590dce1e843cb40cf913a033c45080d10156005440e810b007633a40bf40d19142) (ReplayFast.packedGroup 6 0xa0c01e83290006096c3bf84ab0a0e027c419827d1ead0326729803d0652000c12d84ab0a0e032413e80b51ead032642d8154811f00f4194808f0952141c064800304b61dfc330809f0506218442d81c702ab230c17f83290006096c01f815510bd071e01e85070652000c12d86610efe027c23984a90bb6310c23a847b0d1e262c43b85d302590326194803d0a0e12a441185e9050a1b0413e80b50c260f1422781c706b216842be857f01910a162548de51d2a19242d282290bae26143c8428398861e4a047c03d011e103c0db8329143609fe0b88278811f00f413f805b065209d401f81b108fa0cd47768c3711b2023c180826284ff0ca401e827504fe0a0c4534275831609d2141cc370a5a216c0d888d914820f8417f8301011e20c4697885e84ff11f401f427d8c02158213cc0b50d7a306c13bc601078909d60b886be83bf077c164426f881e00060048000828f0df406c843e824b03440a34123824a048c04d401b80362da2136c0d101d60542135c00f0f9d0976282872b0e9e2dac12e84ff0b59097602288270a0a1cac3a78b6b10261a84227864f15c60c0c18086cd10421494153825c84d3000440981dd056e290c4138677031629ea133c329043e16b40b8850683df20ec1af81ee84c301ac01d425d828a133a12cc0b903a509466df8836849b053417e414781ca051a125c1bb08f5090e072822b0e8e0bd211dc2510fae051417d423586720bda050c627014108ae072801482af192429281568443062c35f421d8d7e205435e421982821e8a0ccc17f033104e6324813883eb05043a241f185ba0b5407882cf100d07ae072885e83c3063c04d40bf997a1ef202ec1d100ba10ec03580be82a704f40a0814502021f5c3d1805702a5076610682130f45054e03781530136074421d80be83ab026c08088fc83a7055c13e815083330abc5b44169863a04f40cc414f8aea15c40e1809a829b053c0a6403b82d200ea0e1c1c3007507460e9803a8397143c01d41c18a1a00ea0dfc4fd007506f60df803a835b070401d406b80d600ea037c06f0075065e0e8803a831f072c01d418b8a2a00ea039c07300750616289803a82ff145c01d4145828a00ea09ec13d0075050e0a1803a8283050401d41718d8a18ca0b7c6c505e505b636286ec82cf1b142a5415d8d8a199200ac6e10029055e36c801482a31b7400a41478db6005209cc6df002904de2a28014825f14f400a41278baa0052092c3190029048e18b801482230c9400a410b864e0052084c547002903f62ec801481d70c5400a40e78daa0052072c31f0029037e372801481b7174400a40d98d2e0052068c6990029032e5db83728183000c09c40bb8d1e2a1a059c5ef14bd02be1a4889e812f1114206405180a2025a055c309027d00960128896814701a43b9407f8b160b0201ec2e3000100de0008834805f1afc39386bd1bf218040ea40178cf619dc215862910f1001e1f8803a8007001c0018009000228e4461832f0076066c28487090f8203644164007801200bc089803d033606a40038001007608d471381bd0035001e03f8e5b00060024000803d035200ec284832b03360bfc003802f10c6005c01b80ed07022e4450c89ad115611e425486130bb61734220868f10f219dc0aa8e410c92252400a401783c6001c43180d70f4e00bc00480010226005a01bc50901da22ac4cb882d0a56050443c80d305fa05a407a824b00c6099c13581f90402184c31580370cd101fe0018009000200f40d4803b0a12066c17f800701561f04363403d800e00bc50d80ab10c60bfc0048001007a0054440803b0d8e18141c08bae807b286c01e833505661e9c3628414807b0bfc00180090002044c3cd80e106fe00ea001c7a7005e002400081b717b6236c159803d10d604843cd834b00060d242098dbd008900f6208800701c202ca003c0070bfe02bc051807f00760024000803d01ae001c0178597022617bc0ec80bb05ae0b5407281f9018201f46b183810de6078c3fb83508183001c00480c0815f028c03f803b0012035c003802f0b2e12e405781e30bde02ec16b82d501ca1bcc060c2b710d902ee63f8683135e1ac4313871280ff001c03f40af8012000401e8007005e053c22784b918fe02ec3138713154a02ba05dc44f138602be00a853f1e5611e40a1856a81470024000803d01ae001c01780a301c2039401d87a701761b2405740bb8012000408981e3002f1be443e8017002902be003802f001200040518c7f03b2038401d803d022602bc35886b70d061c4c16a83eb03f2006c05d807d0c0e07741e640bb8002299c33481dd0fed02be01d86130c521fdc53340a38012000401782dd03f20b5c34186b10c2602ec06080a3093a21c4344803d000e11e405783810d1a163473e8351109a247469b84ce81831a4423685ba81770b5c34186b10c26028c16e81f90d0e0024000803d005e261423d8475127216d41bd83811a56176c4cb825d1852184410d89a1045502e629f8014815f002457e8693002a16c42d240a38012000401e802f0952107201ec4d10a12062c54f402f805e21840178411005e028c01d80090002044c284803d0952127405788b90d82394c45b8613056e230c33b801505fe193c591896902221ec2057c03d00120004254802f10b6394c07e403d814600ec00480010a12)) (q (ReplayFast.packedGroup 6 0x17413581cf0f7509ae02e81ef027f016c045c86100c5017603181ef006e002413e82330f7e1884045866f01ca09ac09f81750202017213ec03f04fa016c151887900be07ec0418e8103f208c2151c5e913de07aa13ec25f00b5020e507808282eb05540ba425f8c4217a475d8b89192627b46528cd1053907be03181ef03fb17a4312825e830703440c141119da618bc6f78c1d14163d34357836703fa1a94403408d89560344096808d022223520f7c1ef022b20fc03a811483df018c408830d03dd060e112818283df07bc13bc1bb0c1e055404d806b03a20b22047c23b0426023c3d141ef806e09dc415806303de1622045c35f180a022c2758ada84ef00dc03181ef105e00dc355882b102207340a982770f7a27e476981ff040e343442b4277814a05aa01ccca9007109ae2778a6a84c7039437f4233833e1f4a106cb2505b504d603a87268233072c35f408b86be17b46f385a70b4230340148583110a1bd439a820880f305540a581350591018e08c80631172208c03c808b19f609aa08cc063117201e404584e9107606c46b5855f0ce60cd2045c06311720464350808b1c6e070600783090d2a01643b8408b8116070408c408b8116208c41d80030f9e0464119805f0419022e08c80631172208c03c885b10ea022c41d800f0f9e03845528cd505ae13c426e82cf05ba284c18486f30d2a066c692408b9046046443a80030f9e00fc0458abd0b49046608c883b049f04bc00580eb01a21dc411282e68233046403188b9104601e4588824e8233046441180030f9e017c03188b900f22c4444e820d99fa12bc10682310259083610682130f11046603c8823023220ec00787cf01c2098c03188b90c5233c413e4263823220ec09782c510090466068808b80c622e4411887500061f3c01f807910b6394c71c881905fe217c17480f5023101e603188b90116356c03c408b81a2022c07582559b2e08fc0cb82cb0675068e06880e503460b9c07a821b15bd022e031883b011601e445c824f90b607740f5413781a204bc05e80eb0686234409b81508383018c6ad88b88117208c03188b900f2216c4234079811601e40e0806311721a8441180030f9e216c01f82ab0c9a1acc6558c3309ca02643ff41c18116208c00187cf038209360c781bd02e907060458079006208ec0e082a704ee3a3c0dfc0e50c7906be17f8694811706bc045807900c605ba0d7c2031075022e41d808b032e06b40bac14b0135022e41d808b04ee03ac37f81c1054e06ba045c063117201e444e883b1046003c65e87ce80f3208c03c80030f9e029404581bb0499022e411807900061f3c0ba81be80f320ec05e8695011622740dd883b017a01e443f408b907602f4045424d847607020dfc0a50dfe06fc0e0c16b0592050413141bf837e07040d7ce8f0d4e09543c482f900de04f40d74175865208cc072408b80c622e4127882280f301ac1644063849a01e4006883b011600c446182ff1436066c0c582b70592018c0ba424d80f2003441d8a5101171aac006883b003e01d441180030f9e0a8c06880e5024a235442f81510346022c3a380b902060932151c00d10761aac00f8285839601d435f40799046003441d80790d56007c00187cf01a200fc072847d05ee217c19c824280f31aac006883b003e01d403c42838336065c0d6811b01ea390a13ec2d7104509de0c280730591098e03787888497178c32784a6847f2b2c09e809a84071b440d681970cc60cf20efc1970135071e17f81508347034407282e8830704441734155821604fa0a5c11106dd04fe09e82f6826b01ac04d413188de39f2083c4a5026e041a06ac37d02a1033e1b48c0c812b20dc001881e80f7209c43c842b00f602ac41f800307da02640d88a4111b21f4c2ae82b30302218c13185cf0eae228421580951476232c26885351ece0e2c45540ab801e1f4c20f88bc80f7034434f807a813f11542478354812b17bc43c85e91172178c06787d3104e000c098883e811f050417b4059844a04fa029c8b9003e20fc029808f04a627e402c408f907e080c162800f015634e41848225067605bc3b84059801e1f4a029c053003e04ac41f4053917215fc6db801f107e218c00787d300a622ac34f83090129014e2bf8a5712c2195c082401f807a007c45c882700061f4c2f4803f08fa014c544857f0126014439686cb12c1014622d887904a612b402f81f9040633f411886470f52338c028809a80a7209c00187d310c617a422d803f065e066c0298a4f0d7221e2029c5a5065a0ab400182290e66016411f81f910020b5402982530d0e36da00fc08f007a007c0c58329013e123440b882304421b040b88613026a03b440f80d5095602940ef824a81ab0adc5cb8de51d2a194c409840f16ba109c21780d5160a071c6b787fe826b00f40c586c104420ca4064844f028a11d42b18a6e81ab170415b8e9516ba0ccc3298427034627d2064c0b504ed007e194809f091a205c4098823007a03240aa81710a0e1b0413e80b50c260f1425c844f08ea12ac24e8563081e207c26781a901aa293c09a8d29029631440e385c118d21c743cc801f05a6160c2d0835d0e2a2c140c141c785fe1ec20aac32904f1032619482b7066a06a402d825a813f00f4194809f02e209e45288220813f0ca4001825b007a141c25580c910c2) (ReplayFast.packedGroup 6 0x341c10381ff06ca183c04b82290192136c04e80b4819320ac4df8a3f1b2a201c41b85fb02ba175a05ac06300a600dc1b280090bd200f4415802d14f2035c4c688070ede19342e083a30319025e0298037001200f4415825b012e2042059c6230c2a1ecc34482cf05a237c450f84db0551025e03180091672025c53c80b18d060b3c1688ae305261cf204ec0e3033a01a63cd80f70b82201a029c00900c632fc03480530012007c41f8507095200b43608c431ca1014e04e8052813712cc36840698012018c0348cbf003d01be0b582c9028201bc3ca4069813a014c41f8507105e0024031802d04f21b0406480ed089e20dc23a8a4f0ad215b42b1871d099e21340a481010c1e026c034885480a700b405880630bd2002426380528163209c259850718362f64361408b8d42022a04ec09d00c502be164816b00de086200cc17f0031022e4f68062805b00b4045409d997e0022045c09d01160034413409d8012007c0bc408d81620b22042c86301821f4a033c82b0182096a017c9c3001100b6004896500c5009607580d1058a25ec09589f70676061c12184cb019a0532008c1a5036a155c1044009802200b4031836100110046012802f011a0026008800901d61a540d681970306026a017c011001200b406f86bf013a134404280671c5e14941364025805e0094046c827005a0024043c0d101550216008800901be1b4436981d7024500be0088009004a209c450802f0fa603a407582830d2900be007800880330abc4224011805a022c012882700c60064004802f0c5e204c00787bb002210ac33a828f0f0d0046008862f1ec6021410283371a1a329c0574085802218bc1de8f63141208bc06a808508961c040d2828f0b390216505855701a901b60d681de803300240168063004a35d4413801900a303ac0688254809f138c07180dd070900960068008803318bc6b54009809e00b400c8063001200c422d802f0c4a218415b87bb036e2d74215843108520ccc74a8297010e33343cd8025004208dc386804a80330064027c06303fa002200cc13f00110046270811080130144004802d00c601b40088031016a034407281bf0dfe183c17b801b09960214115824308720e64027401180b606c419a82bb05660cbc0188ceb037e02d417f85e90dfe00443608613007e324c10381ff19aa232c4648ebb0e06319c403875718b6033a008c4ff0032004445f406d80a2002403185e900da02440c580b50d82184c30080d107d2113c04681a080db00b40368030813308ec04c81f507c9026603782130c6101b60c5807880a30024016806d006e0144089809901a2098c0df80b3016a006c1cb8116813300b402880e70131042607a87b08133018c01680510132036c089800900da00dc2f4818b0d82184c728844f0212172c11481e708f1042625b8474813300b4028806d006e002404c80e783562044070811b01ea03943d8409983161b047288109028a29ba028c06d001200b4031809908fa0144059c0d101ca08d4121405188fa1ef401b85e901b608a40288e25105e10ac05987910c92049c33a8b8d0c261aec073885e816708a406d859106ae060c0c986e70135026601f87bc80db018c01680090132204441580e900da138c70988bd124214846f78c1106ce07fc5d5406d822608ec072819f037e05d417b8e5100da006a04cc02d00121ef4408803f1c2604d204bc367040e254a047c18f037a026a028c2291c4a07645414049945a03c42f4835f0dde304c04b80b303fe334454588390e0e0f0a004c08f0092000c413808f005a018c0248009036e000c3108ca10bd215e4409815502ea052c08080d1024a06fc028858f102e035411485cb068901462158c5b02ae19d2024c08f005a018c024815f0fa617a401f847d0392209c0f58093013201420e4c03f0bd2116c41381eb034621e412984ad00be1ae40fc8ce3046207820afc02d0056023a04cc42b02be06c443188010132319c2ae4049811e00b403180490af2072422d87bb0bd2188467983370d6229ac10386a50d4613940f780ae839318840e440498092016a0e4cc61006d01262f486211a0629ac19b8f3b0d62139426a8349040e1a8c14e80af0e1612642158099056619d4024878718da00fa051c2a7003501b60a0806d07b1023e016857900c617a441f80a3102233ec0e4882f01ca06fc092860f011e19240ba858f04ae0b1c0f9420985c219f20e4c02d00c618842f481ee8147072401b883f0af20d8431087bd0bd2028c41781ef885619d43248124814708ec2568487132e05d41bb80a28393340c41f403380661eea0cfc0e5061504d60df819900f3093403c40d59ec6282c2d385a309ca160444d82e4811b15f42bf80db0d2500be2f48062805b00b4097802f0391017606c80d4805f00b4091812f124500b6017813503de01740018827033e017403181ef0352286c0d48003066a28e41468ca91a1a204c31085e91c720cdc410841913fa0f54016808d199a1ce43c583a5073e082433a829b0cb1067e017845b04d6018c2f4819e84d709dc017419f8c5e1ac43528f2d0c3e3aec1398e0a811b0cdc1a4858880bb01743dd8063005e01743e988610f760c3413b405d811a00be02e8063005e07bc43080370012016c0cf402f80ba07bc01b8009033e00fc23e8075005d01760f780370012))) (q (q (ReplayFast.packedGroup 6 0x1a0c35886290049015e01d89c30c52070200ec02d003a024c01d84a9030e049c02b8997031d01262548148803b00ec00e8ad314e10076254812f06fa036400e812302a100ee007803b0fa6209c43180510182021a01dc051009200ec038806d00b21eea036c4e919f60a0451f881e807701442748aa70075012602488270d3e02ac028404982660144038804900b334644b140498d3e1eec0d580e30091014600581fb00160144413802d0fa6218c05e806b114203a409b864f0eee1b3c17f805906760b2c11f4051805a002c1948051026e1a841258b9f15c60ae415881810f9901ae0dd80348017003c0054051807a0b140de82411a5a089443f806d0d29002e184805100b201b40b7800a809f06f401e8097009d013602983e88077061c01e82c5037a037412080e71a5a0d5c112868d13fd00d60c3804502ce11e40598996805b00ec01680350b4a024410a812b006e204407480ad088211941ac89f903f2050201ac0350077075c02f815e806b00b40958037052a027c588812b006a013405f802d006e027c14a822d1b0a17bc0a681530712001c01d81cf194a31fc5c48e67136e07c4266880703d21c2c16b89bb08be0d6403586b6807700b401b8001108e00ea05fc02d025600dc04f8295006202fa026c02d025600dc04f8295006a042401685cb01fa00dc2d28229029a01341c48211155e361442380f5037a0bbc08581d4821304ac0168037013e0a5401887bd045205147a840fd8b4a04ec07e82a0806b00b41378035025600dc41f8b11102100d6098802d04de04ac01b883f102207344158847021208a40bf8157006a06f40e1875f04810426016803704b608a40bf814d028a19241c480951b162abc17f8108826304ac098407180e222820aac08b11c10136111804c827b12cc08c40db8966064a035c613034100ee016803b006d010e0de868302aa05d4358810100d6010a04fc2a5102100ee0e68035805a09c4080813d007600d413d81a0809b036c09d837d0726027c02641ef9bf2060c35f82af16d5013e027806282a7036c07e8152826300b401b802b107e20ac40886a1108e04c446741ed8d82035404583e883d7062c7b341e7811603141e241e1831606420a9c22702a5065e04b80c917c100be2268197021a2f3c01780d28107020c0c44197856a0f8a054ccab015104c63098196801304c4004409f813e0022061c0c30011077e12e800883b3099c004407f80fe002203ec07d0011075e2608008839726e400441c9888e0022099c133001106fe3b08008837b1414004411f823e00220d6c5930011007e00f8534834316dc00441978f0a00220c9c21f001106462d68008831f3714004418d85be00220c3c3bb001102b605680088307366c004417f879a00220bcc311001105ae00f86f282cf289c004415f9016002205bc0b700110576176800882b3056400441578b9a00220a9c7b50011053641e8008827704ec0044149883a00220a2c5f1001105064128008827f122c00441358e9e0022094cb910011049e5818008822f3474004411192ea002207bce09001103ce4ea800881cf257400440dd9aaa002206acb930011033e5c28008819b2cfc00440c98bfa0022062c635001102d610780088167085c00440af803e082a04ec01f06d5026e00f836c812f1774004408b8c760022042c37b0011020e1c0800880d316cc00440678b760022031c5bd0011014e2c58008809f0dc4004404586ea002201ec5f7001100be0c88166805b0114004401f8b2e002601680090116007a016c03d00c600b40078036805b019c0168053001200bc68b804e80cf003c031402d80a600b413f800880c7018c01780530012019c006802f0012014c68b808480c72044006800900a62ab4017c03d012e00dc029800904ea018c04b802f009d018e04b8083009f002400f883e809328344bd40438c260a1a01ec0630012014c2f48049005a116c089809b009e00f440880e9142e03140598043041a08e468381ff040e166c034860f18f61bc433a818d04ae19dc2a88cdd0191026e6c28812809f0124004806300a617a422d803d018a025c27181ab01c62dfc4908a1d14c6232c3448367118a31ec36787cd05260a341488b970cee013c2cf81ec812f003404b406980c600240298a17018a01240d28068812f00b4029800902de080a024c0490f760124004845b007a003c40840498012018c02985e90092138c50e8bf301ba03cc0778e13142e118c5318685118a31ec43986cf14b204ac01f825a8093002422d803d0092025c40840498012018c029845b007a025c415825b007e0124719882f01ea017c4c3808f0251025e04b800f001a1f4a04bc0090d42014c6a7806281071884031405380a6025c0418037017a00b403180090136398204bc009013a014c01e80971022097c031409d805a020c04b800900a600f441f81cb015e08cc052809c815f025c0048053007a00b4041883f0396204441580af0c1e02cc11c815304c20e1c17b40b380c61ecc3448a1f0b3e27e2057c02d0106183c003409d847602ba041c083012f00b40e040838012014c01e8037012e2044077800900c6014c01e882b006e00b401f8a2d126a20bc1b3805f01060afc1128231048e07e42e582d901622ce204bc00900a600f4415803700c600b412d80e3102217a40598239164e) (ReplayFast.packedGroup 6 0x1eec65387bf18fe010439c8721001e010c16b82d5005200140574013801600440db81e10af2003c009801d18b6149406881c711b5004e00581bd009e00f409a80a302b10046005801300221ef440880e1002a3ddc011883e801b034400640238016003c48d81c8802b002c40880130022003c00a80371622045200ac00b0022003c0118015107d008e48d8017835a263a00ac00b005a1ef4009881101c200442f1882b05ae0b3c1688a9f05ba31fc6548e3909a205ac32d8049004626ac394882f02420474780819d01fd004e00580110f7a20ac0078811002600dc00a8847002e20fa00ac00b0f7a003c0088811002600dc0ba800b018620fc0e882c704e1004e016800b0bc620ac22d81bb006a02244178147106e0e2c6c881650026005400bc91b023100560058aa7107d004e016800b0bc620ac0f0829f107d0046005802d0bc61ef4415800f002200dc00981ab01c62e2c46584e314762e6c08d805501f238ba009c00b002200dc3de800f0026002c408803b107e03440cf8aa303d9004e0058011006e1ef4408800b01d2004c0c884d1002e0662009c00b12c620fa008c00b0f7a003c008800b00262044005802d0bc606ac465882b01c222f406b82d705ba03d434382cf0402034407282ef0436170c324864b002a201c29284d71c5d004e0058811001606ac67d883f032213445c68a3b023e20ba008c00b0f7a003c008803b004a062c068819f03d90046016800b002620bc21581e1107e15e40de87bd1056003c0688047005e149462d8559002206940da84d509ca185c38a82890b1e0492023c0d1019200b4005805300ce03341ac844d04a100be016800f03a5004e00581bd008a00d401e8063054e04fa007c00b001e096c0098a43001600b4327882b1022038416b868711de0b7410080b0801f002c016801304b6003c0d480010006204c62881d9004a208418188d6801f002c009825b102203840078037162200940c9819102e2134445a801788d20d640df400f8016096c0078025035a064c0b88560801f002c016825b1022004c070864f105633ec67c84d1001e0b5c024868712c20072009c00b005a005c12d8d5b004a00bc01b826f013e20ac0748aa109a21afc360817103ce1ddc009830a805f002c01685e30c9e005c12d845b005e000c134402f8016356c012818b1056204406b8035003a01dc16e820100370b5c01685e30c9e1a0c34382cf15c623bc52c873c802f002c00b826f1022002c00b802f00360a52017c00b018605c40c9401b805a002c0de8017006e096c327826f0d561a846c5816302da1b3417f8525005e18f4185813f0036013c039876d050e001c0a78101096a043c0b4402f805a03a43278d8b0f36178c4be8a65087a1f3200bc02d0016096c0f08025002e01ac044801d001600b432785e31d061a84366852515c6116c2d5809518560e2c4b08d910b8e05942c386b50526028200bc02d0016096c0f080250c9e0aac04a80170006077c01e802e802f002c01681e1004a193c1558095089a1a842f186cd0a62149434f81330112007424d842b01ea19ec0238016805f1a7c226818d005d00ee005882b01522042012c00b104e000c41f401d8016205c001882e801b00b41f3825880170034005824e80330bfc09c400d801a002c00c84c7005a007455e88788033356c012400d807e0032007c02d0d42193c6c58b9f195231fc71c800e801b002c00681c10032131c455400d805a178c327800d0016009401d8d5b0466038416b86830d0e2b8c4778a591d060b741008104807704f414c802d0bc6193c7418d5b0fa62284074877700a22a843668ae30976060429b84f50e361dea012c00b0381003e0c083f2801b003400584c70032209a006c02d0016003c40f80db104e1a8401281db00190096016800b01b6209c350801d01121eec5cf80570a4a16ac40e400f827a209c0078019805a18a4350824b15c62e7c4d382b10572060425d85cf1d61003e09e88270d4202f4016800d835e2b8a005c00f001a002c00c803b00c1002e016800d003a002c03d8dbb00490046016842b0bc6316c0088558809b00b43278435085631dc33d80810c56186415c87650e2a2dc40bb8c5a802f0af4016828b051a0b0a006c00d001e00b4026801d0c9e178c0b7807100b20174778801718ee1f4c13289f880b305bc00e8059040501360068086805f00b434f8089010606141538b6b009a01fc01783e4810700b434f844d0112020c0c4882d010a00bc0868bcf009a132c0694087805a0074007864f0bc605bc741843500e20164101805d002e31dc15882b90c5218ac30c8b7109ee340202cc059005901c6016801d104e205c3dd842b18ee0cfc314820280db050c069405d90f21f0c42180a8803f0e2c00f40599a2e01ea028cbcb076d00ee06f81ab04da149406f8d4b0ab5006606f822103de37e435f818309a20abc00c8aa11d2d007600680590076093c00e87d3104e0144450802d003a178c327886300ba3a1c53c80b1198d017601d81c080a300743e9803b00a201140bc802d104e178c32780e110c600f402e82d705ba1a0c3438201078101760cb81bd00c5007600e805980762c0202bc02d09de1a845718b9f134e060430b862701c606cc065401d8076015c00e805100b204bc58887bb036603ac02e881e80b31f2440e828105ae)) (q (ReplayFast.packedGroup 5 0x40ae801900060c3c25588f7025211ec23a882d007e0d6407b8441016a0e2c1d38e4103ee108c29283128013002423b4003801e000c0d88a1b0006003c0088001001600b40ae81b1066a0aec197828d035a222c4658019085628ec62d843309a2060438a86bb0b9e161432581710f0625842034011800200b4007801502ba01ea001c001005a002c008882b0bc6000c02681a3007d000e000802d001605740448015107e00442158191043a13445c681710ab206fc292835908e2000c128400f88b6007400f8021031600d40098001005a178c15b83350372069c0078018804300b4000801d003e0adc2f1801508b6209c0ae833510f2069c0dc800f88562aac040862b09920714007401f800200b42f1801503c2057443c803f157a068a00ec001001600b40028015002220fc2f381e103d620dc1c5842b152236446df8081003a18ac1fa83bd0abe05842ac401d8016116c4158011106e1bd43a8801c802b00040168cab194e31fc2f1845b002e005444586f50ea2031c00ec02d0856007a00cc001018e00b200bc03f000100560e580008027016c000401180160004016815d105d003e3aa870b001e26ac04d400f800a0ea44dd82011279001608980008007036447c400180160044001803700020244015809f04662c44005802d0022000c048802b000208cc01b809f039e1efc00785e31712399c63f8ca503e2001c002838b136e084420b885701b20df40f285c30c9208aa003c02d1cce133439f8b8903e20a6c42b80f10041001601682330022329473387bf18fe13343ad8755171207c42f1800f136e105c42b809d03c60a6c0f28ab1071a170c2688651014e26f4037819b066a0cbc0be8768800700540168007000a004400782330026000c03a898f0bc60adc30980cf065a19dc05c8018802b00b4002845b0022005c0018014802f00b4008800508b6204c0ee4007800e004c0088005001e104403040158f7e0772003c02d0022001c3df800508b60772003c00508220042002c00f002a00140098075002d00160168015000a003c00e87bf0f76178c6548c7f1c72133439f8df5000e02243e181470f960e2c14d803900433d640ca4007802205e403e8006803b00b40058011000a005400181a910260cd451c8ca9051a1e9c63f8e391042133437a8ccd0f3606040bd870b0e1e0084032804b02b603ec26880ed012900560028011002a004c0d6803300460074003c1bd000d008e00881b1147613440c84007808a001a00ac011000a13a46508f1d0f86011435b8613037a001e01e8062800b004400781e1002600140dd823b00de052c0034013804a1f4a002c45b0026) (q (ReplayFast.packedGroup 4 0xb2001c003006100061ee80008013009c00440078bc600b2002c0090016001c00288111056004400b8ab7001e134403a86bb02aa03140068b6880230a1401680010016005c0528abd0ece20ba003c00b000e001440880090006002c0008ceb002213440cc8053018a005c23e8a3706b2045c07980b700d202cc258823d147a0f92008c00b005a002400b844319d620ac2f186c101aa184c0458b69077a12e4008882f071639042158dbf1b2214bc0408af08023000401e805f0222004405983e30206115c03640118002002c1228249044a023c04682cc800f002c0028811000e000400480c301de06b400880750d76134451f803e8023030c005882b001f00240778b89136e006a003c00b0002002440880071c2600fa003c00b000a06b43608099033100160058811105620fc002884700110016005883f1022003c008802d0012002c00280011056178c5888b8918fe329473380a5000e1334380827107121c943bd810102e6041c29c8519106d0046001800b001e20fc0e6881102da0004004802d0d42193c2f18b11014a09c41568b9f069a19ea007c00300160024000883f039a20440078b1100f1003e004800b06610026001800b006d000e000802d0bc6000c18784ab02ba0064007803f025a0e2c1128abd01760344004400f805a) (ReplayFast.packedGroup 0 0xa001c0048003002e034400080190346)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479126 : (runProg 6 (evenMask 217) (s2479126,get4 s2479126 0) p2479126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h3 h27 h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h91 h92 h93 h94 h122 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u90 := (R (R (R (R (R Z1337 u74 74) u89 89) u92 92) u94 94) u122 122)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2479126 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,Z881,(R u101 Z1934 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z306 7),Z4116,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1125,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2924 57)⟩,⟨Z520,Z1562,Z2362,Z3325⟩,⟨(R u7 Z725 7),Z1758,(R u57 Z2493 57),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4027 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 (R u84 Z945 84) 91),(R u101 (R u71 Z2000 71) 101),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z339 7),Z4138,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),Z2253,(R u57 Z3106 57)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1594 93),Z2380,Z3415⟩,⟨Z762,Z1828,(R (R Z2562 u58 58) u178 178),Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u84 Z1018 84) u92 92),Z2064,Z2799⟩,⟨⟨Z387,Z4167,Z387,Z387⟩,Z1210,(R Z2299 u173 173),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u93 Z631 93),(R Z1656 u94 94),Z2412,Z3505⟩,⟨Z787,Z1869,(R (R Z2615 u59 59) u179 179),Z3947⟩⟩,⟨⟨⟨Z189,Z4094,Z189,Z189⟩,Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2853 u120 120)⟩,⟨Z452,(R u91 Z1386 91),Z2341,(R Z3263 u125 125)⟩,⟨Z682,Z1727,Z2464,Z3663⟩,⟨Z809,(R u101 Z1896 101),Z2650,Z3968⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4011,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z885 u20 20),(R u101 Z1939 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z319 71),Z4120,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,Z2197,(R u57 Z2928 57)⟩,⟨(R u91 Z529 91),(R u93 (R u91 Z1580 91) 93),Z2368,Z3352⟩,⟨(R u71 Z739 71),Z1765,(R u121 Z2516 121),Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4033 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 (R u84 Z952 84) 91),(R u56 Z2025 56),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),Z2260,(R u57 Z3117 57)⟩,⟨(R (R Z593 u74 74) u92 92),Z1606,Z2385,Z3430⟩,⟨Z770,(R (R Z1842 u44 44) u164 164),Z2570,Z3922⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4082,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R (R u84 Z1022 84) u92 92),(R u57 Z2076 57),Z2806⟩,⟨(R u1 Z396 1),Z1222,(R u101 Z2313 101),Z3227⟩,⟨(R u93 Z641 93),(R u37 (R u1 Z1666 1) 37),Z2430,Z3609⟩,⟨Z794,(R u37 Z1875 37),(R (R Z2620 u59 59) u179 179),Z3951⟩⟩,⟨⟨⟨Z285,Z4102,Z285,Z285⟩,(R (R Z1098 u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u56 Z2860 56)⟩,⟨Z456,(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2345,Z3306⟩,⟨(R Z700 u74 74),Z1734,Z2478,Z3670⟩,⟨(R u1 Z819 1),(R u101 (R Z1904 u69 69) 101),(R u60 (R u56 Z2658 56) 60),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4019 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1958,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z327 71),Z4128,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1143 7),Z2211,(R u121 Z2942 121)⟩,⟨Z541,(R u91 Z1584 91),Z2372,Z3373⟩,⟨(R u71 Z746 71),(R Z1791 u3 3),(R u121 Z2529 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z999 84),(R u56 Z2031 56),Z2773⟩,⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u56 Z1186 56),(R Z2270 u124 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z597 u92 92),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2392,Z3469⟩,⟨Z774,Z1846,Z2586,Z3930⟩⟩,⟨⟨⟨Z180,Z4086,Z180,Z180⟩,(R u93 Z1054 93),(R u121 Z2100 121),(R u56 Z2813 56)⟩,⟨(R u65 Z431 65),(R u57 Z1245 57),Z2329,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z653,(R u101 (R u65 Z1692 65) 101),Z2437,Z3632⟩,⟨Z798,(R u37 Z1883 37),Z2642,Z3955⟩⟩,⟨⟨⟨Z291,Z4106,Z291,Z291⟩,Z1105,Z2154,(R u56 Z2872 56)⟩,⟨Z460,(R u93 Z1487 93),Z2349,(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R Z704 u74 74) u94 94),Z1750,Z2482,Z3742⟩,⟨(R u65 Z843 65),(R u37 Z1908 37),Z2676,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4023 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z909,(R u37 (R u7 Z1974 7) 37),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z332 71),Z4132,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),Z2221,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R (R Z568 u44 44) u140 140),Z1589,Z2376,Z3386⟩,⟨Z754,Z1817,Z2548,Z3902⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4072,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u84 Z1008 84),Z2052,Z2788⟩,⟨⟨(R u71 Z368 71),Z4156,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1198 56),Z2276,Z3198⟩,⟨(R (R Z625 u5 5) u29 29),Z1652,Z2406,Z3491⟩,⟨Z778,Z1865,(R Z2591 u122 122),Z3941⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4090,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1062,Z2112,Z2832⟩,⟨Z444,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,(R Z3258 u125 125)⟩,⟨(R (R Z675 u30 30) u142 142),Z1712,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨Z802,(R u101 Z1890 101),Z2646,(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4112,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1112,(R (R Z2168 u74 74) u122 122),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z497,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2356,Z3321⟩,⟨(R u7 Z714 7),Z1754,Z2486,Z3747⟩,⟨Z864,(R u37 Z1912 37),(R (R Z2694 u120 120) u124 124),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,Z882,(R u101 Z1936 101),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z315 7),Z4117,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1126 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2925 57)⟩,⟨(R u91 Z522 91),Z1563,Z2365,Z3327⟩,⟨(R Z728 u143 143),Z1760,(R u57 Z2497 57),Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4028 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z947 84),Z2011,(R u56 Z2765 56)⟩,⟨⟨(R u7 Z340 7),Z4139,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),Z2254,(R u57 Z3110 57)⟩,⟨Z577,(R u93 Z1595 93),Z2381,Z3424⟩,⟨Z764,Z1830,(R (R Z2563 u58 58) u178 178),Z3916⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,(R u84 Z1019 84),(R u57 Z2067 57),(R Z2800 u120 120)⟩,⟨(R u1 Z389 1),(R u84 Z1213 84),(R u101 Z2304 101),(R (R Z3210 u94 94) u122 122)⟩,⟨Z632,(R Z1657 u92 92),Z2414,Z3506⟩,⟨Z788,Z1870,(R (R Z2616 u59 59) u179 179),Z3948⟩⟩,⟨⟨⟨Z247,Z4099,Z247,Z247⟩,Z1088,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z2855 u120 120)⟩,⟨Z453,(R u91 Z1387 91),Z2342,Z3293⟩,⟨Z687,Z1728,Z2467,Z3665⟩,⟨Z811,(R u101 Z1898 101),(R u60 (R u56 Z2652 56) 60),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u20 20),(R u101 Z1940 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),Z2198,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u91 Z531 91),(R u93 Z1581 93),Z2369,Z3353⟩,⟨(R u71 Z740 71),Z1773,(R u121 Z2519 121),Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4065,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z958 91),(R u56 Z2028 56),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z344 7),Z4145,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1177,Z2262,Z3158⟩,⟨(R Z594 u74 74),Z1614,Z2386,Z3443⟩,⟨Z771,(R (R Z1843 u44 44) u164 164),Z2573,Z3924⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4083,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1023,(R u57 Z2080 57),(R u56 Z2807 56)⟩,⟨(R u1 Z401 1),(R u84 Z1225 84),(R u101 Z2317 101),Z3231⟩,⟨(R u93 Z644 93),(R u37 (R u1 Z1672 1) 37),Z2432,Z3610⟩,⟨Z795,(R u37 Z1879 37),Z2621,Z3952⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,(R (R Z1100 u30 30) u150 150),Z2144,(R u56 Z2862 56)⟩,⟨Z457,(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2346,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z701 u74 74) u94 94),Z1735,Z2479,Z3689⟩,⟨(R u1 Z821 1),Z1905,(R u56 Z2659 56),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4020 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z902 84),(R u37 (R u7 Z1962 7) 37),Z2753⟩,⟨⟨(R u71 Z328 71),Z4129,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1146 7),Z2217,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨Z546,(R u91 Z1585 91),Z2373,Z3382⟩,⟨(R u71 Z748 71),Z1799,(R u121 Z2532 121),Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1000 84),Z2033,Z2778⟩,⟨⟨(R u71 Z365 71),Z4151,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1191 56),(R Z2272 u124 124),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z598 u74 74) u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2394,Z3471⟩,⟨Z775,Z1848,(R Z2588 u122 122),Z3936⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4087,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1056,(R u121 Z2102 121),(R u56 Z2815 56)⟩,⟨(R (R Z436 u74 74) u89 89),Z1296,Z2330,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z663,(R u101 (R u65 Z1698 65) 101),Z2439,Z3633⟩,⟨Z799,(R u37 Z1885 37),Z2643,Z3958⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,Z1106,(R Z2164 u122 122),(R u56 Z2875 56)⟩,⟨Z462,(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2351,Z3317⟩,⟨Z705,Z1751,Z2483,Z3743⟩,⟨(R u65 Z849 65),(R u37 Z1909 37),(R u84 Z2677 84),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4024 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z917,(R u101 (R u71 Z1988 71) 101),Z2758⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4133,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),Z2222,(R u121 Z3039 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u93 (R u91 Z1590 91) 93),Z2377,Z3388⟩,⟨Z758,Z1818,Z2551,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4073,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1009 84),Z2055,Z2796⟩,⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1202 56),(R u37 Z2278 37),(R (R Z3205 u122 122) u125 125)⟩,⟨Z626,(R (R Z1653 u92 92) u94 94),Z2408,Z3495⟩,⟨Z779,Z1866,(R Z2592 u122 122),(R Z3942 u90 90)⟩⟩,⟨⟨⟨Z185,Z4091,Z185,Z185⟩,(R u93 Z1064 93),Z2117,Z2843⟩,⟨Z446,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2336,(R Z3259 u125 125)⟩,⟨(R (R Z676 u30 30) u142 142),Z1723,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨Z803,(R u101 Z1891 101),Z2647,Z3965⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4113,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1118,(R (R Z2169 u74 74) u122 122),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z500,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z2358,Z3322⟩,⟨(R u7 Z719 7),Z1755,Z2487,Z3752⟩,⟨Z869,(R u37 Z1913 37),Z2700,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4009,(R u1 Z15 1),(R u1 Z15 1)⟩,Z883,(R u101 Z1937 101),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z316 7),Z4118,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1127 u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨(R u91 Z525 91),(R (R Z1574 u27 27) u29 29),Z2366,Z3328⟩,⟨(R u71 Z733 71),Z1761,(R u57 Z2499 57),Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4029 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 (R u84 Z948 84) 91),Z2022,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),Z2256,(R u57 Z3111 57)⟩,⟨Z579,(R u91 Z1597 91),Z2382,Z3425⟩,⟨Z765,Z1831,(R (R Z2565 u58 58) u178 178),Z3919⟩⟩,⟨⟨⟨Z156,Z4080,Z156,Z156⟩,(R (R u84 Z1020 84) u92 92),(R u57 Z2070 57),(R Z2802 u120 120)⟩,⟨(R u1 Z392 1),(R u84 Z1219 84),(R u101 Z2307 101),Z3211⟩,⟨(R u93 Z635 93),(R (R Z1658 u92 92) u94 94),Z2418,Z3545⟩,⟨Z790,(R u37 Z1873 37),(R (R Z2618 u59 59) u179 179),Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4100,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1089,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2856 u120 120)⟩,⟨Z454,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2343,Z3294⟩,⟨Z693,Z1729,Z2475,Z3666⟩,⟨(R u1 Z814 1),(R u101 Z1899 101),(R u56 Z2653 56),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z891 84),(R u101 Z1941 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),Z2203,(R u121 Z2936 121)⟩,⟨(R u91 Z535 91),(R u93 Z1582 93),Z2370,Z3359⟩,⟨(R u71 Z742 71),(R Z1787 u3 3),(R u121 Z2523 121),Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z961 91),Z2029,Z2770⟩,⟨⟨(R u71 Z361 71),Z4146,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1182,Z2264,Z3166⟩,⟨(R (R Z595 u74 74) u92 92),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2388,Z3445⟩,⟨Z772,(R (R Z1844 u44 44) u164 164),Z2577,Z3926⟩⟩,⟨⟨⟨Z178,Z4084,Z178,Z178⟩,Z1050,(R u121 Z2093 121),(R u56 Z2808 56)⟩,⟨(R u65 Z424 65),(R Z1232 u120 120),(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),Z2434,Z3612⟩,⟨Z796,(R u37 Z1880 37),Z2633,Z3953⟩⟩,⟨⟨⟨Z289,Z4104,Z289,Z289⟩,(R (R Z1102 u30 30) u150 150),Z2145,(R u56 Z2863 56)⟩,⟨Z458,(R (R u91 Z1392 91) u92 92),Z2347,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z702 u94 94),Z1737,Z2480,Z3690⟩,⟨(R Z833 u145 145),(R u37 Z1906 37),(R u60 Z2661 60),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4021 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z903 84),(R u37 (R u7 Z1971 7) 37),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1148 7),Z2218,(R u121 Z3036 121)⟩,⟨Z547,(R u91 Z1586 91),Z2374,Z3384⟩,⟨(R u71 Z749 71),Z1813,Z2537,Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1002 84),Z2048,Z2784⟩,⟨⟨(R u71 Z366 71),Z4152,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1196,(R Z2273 u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z599,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2401,Z3488⟩,⟨Z776,Z1856,(R Z2589 u122 122),Z3938⟩⟩,⟨⟨⟨Z182,Z4088,Z182,Z182⟩,(R u93 Z1058 93),(R u121 Z2106 121),Z2817⟩,⟨Z441,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2332,Z3246⟩,⟨Z665,(R u101 (R u65 Z1703 65) 101),Z2444,Z3635⟩,⟨Z800,(R u37 (R Z1888 u5 5) 37),Z2644,Z3959⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4108,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1108,(R (R Z2166 u74 74) u122 122),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z493,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2353,Z3318⟩,⟨(R u7 Z710 7),Z1752,Z2484,Z3745⟩,⟨(R u65 Z856 65),(R u37 Z1910 37),(R u84 Z2683 84),(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4025 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z938 u3 3) u20 20) u27 27),(R u101 (R u71 Z1997 71) 101),Z2760⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,(R u71 Z1165 71),Z2250,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u93 (R u91 Z1591 91) 93),Z2378,Z3390⟩,⟨Z759,Z1819,Z2557,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4074,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1012 84),(R Z2058 u120 120),Z2797⟩,⟨⟨(R u71 Z370 71),Z4160,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1203 u20 20),(R u37 Z2281 37),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u93 Z628 93),(R (R Z1654 u92 92) u94 94),Z2409,Z3500⟩,⟨Z780,Z1867,(R Z2593 u122 122),Z3945⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4092,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u93 Z1067 93),Z2126,Z2845⟩,⟨Z447,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2339,(R Z3260 u125 125)⟩,⟨(R (R Z677 u30 30) u142 142),Z1724,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3651⟩,⟨Z804,(R u101 Z1892 101),(R u56 Z2648 56),Z3966⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4114,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1123 u94 94),Z2170,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R (R Z514 u3 3) u27 27),(R (R u93 (R Z1499 u89 89) 93) u125 125),Z2359,Z3323⟩,⟨(R u7 Z722 7),Z1756,Z2488,Z3753⟩,⟨Z871,(R u37 Z1914 37),(R u37 Z2703 37),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4010,(R u1 Z17 1),(R u1 Z17 1)⟩,Z884,(R u101 Z1938 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4119,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1128 u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨Z526,(R (R Z1579 u27 27) u29 29),Z2367,Z3351⟩,⟨(R u71 Z736 71),Z1763,(R u57 Z2503 57),Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4032 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z950 84),(R u56 Z2023 56),(R u56 Z2767 56)⟩,⟨⟨(R u7 Z342 7),Z4141,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),Z2258,(R u57 Z3116 57)⟩,⟨Z581,(R u91 Z1598 91),Z2383,Z3427⟩,⟨Z768,(R (R Z1839 u44 44) u164 164),(R (R Z2567 u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨Z159,Z4081,Z159,Z159⟩,(R (R u84 Z1021 84) u92 92),(R u57 Z2074 57),(R Z2803 u120 120)⟩,⟨(R u1 Z395 1),(R u84 Z1220 84),(R u101 Z2311 101),Z3225⟩,⟨(R u93 Z637 93),Z1659,Z2420,Z3608⟩,⟨Z791,(R u37 Z1874 37),(R (R Z2619 u59 59) u179 179),Z3950⟩⟩,⟨⟨⟨Z284,Z4101,Z284,Z284⟩,(R (R Z1097 u30 30) u150 150),(R (R Z2142 u58 58) u170 170),(R Z2857 u120 120)⟩,⟨Z455,(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2344,Z3300⟩,⟨(R (R Z699 u74 74) u94 94),Z1732,Z2477,Z3668⟩,⟨(R u1 Z817 1),(R u101 Z1901 101),(R u60 Z2655 60),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z894 84),Z1957,(R u101 Z2745 101)⟩,⟨⟨(R u71 Z322 71),Z4123,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1139 7),Z2207,(R u121 Z2937 121)⟩,⟨(R u91 Z538 91),(R u93 Z1583 93),Z2371,Z3372⟩,⟨(R u71 Z745 71),(R Z1788 u3 3),(R u121 Z2525 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z997 84),(R u56 Z2030 56),Z2771⟩,⟨⟨(R u71 Z362 71),Z4147,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1184,Z2267,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2389,Z3446⟩,⟨Z773,Z1845,Z2579,Z3928⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4085,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u93 Z1051 93),(R u121 Z2096 121),(R u56 Z2811 56)⟩,⟨(R u65 Z428 65),(R u57 Z1244 57),(R Z2325 u125 125),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),Z2435,Z3613⟩,⟨Z797,(R u37 Z1882 37),Z2641,Z3954⟩⟩,⟨⟨⟨Z290,Z4105,Z290,Z290⟩,Z1103,Z2148,(R u56 Z2869 56)⟩,⟨Z459,(R u91 (R Z1393 u89 89) 91),Z2348,(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R Z703 u74 74) u94 94),Z1749,Z2481,Z3691⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),(R u60 (R u56 Z2664 56) 60),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4022 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z906 84),(R u37 (R u7 Z1973 7) 37),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z331 71),Z4131,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1149 7),Z2220,(R u121 Z3037 121)⟩,⟨Z548,Z1588,Z2375,Z3385⟩,⟨(R u71 Z751 71),Z1814,Z2541,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1003 84),Z2050,Z2786⟩,⟨⟨(R u71 Z367 71),Z4153,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1197 56),(R Z2274 u124 124),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z620 u5 5) u29 29),Z1641,Z2404,Z3489⟩,⟨Z777,Z1858,Z2590,Z3939⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4089,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u93 Z1060 93),(R u121 Z2109 121),Z2824⟩,⟨Z443,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2333,Z3247⟩,⟨(R (R Z673 u30 30) u142 142),(R u101 (R u65 Z1704 65) 101),Z2450,Z3641⟩,⟨Z801,(R u101 Z1889 101),Z2645,Z3961⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4109,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1109,(R (R Z2167 u74 74) u122 122),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z494,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z2354,Z3319⟩,⟨(R u7 Z713 7),Z1753,Z2485,Z3746⟩,⟨(R Z859 u89 89),(R u37 Z1911 37),(R u84 Z2689 84),Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4026 u90 90),Z35,Z35⟩,(R u84 Z944 84),(R u101 (R u71 Z1999 71) 101),Z2762⟩,⟨⟨(R u7 Z337 7),Z4135,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1167 71),Z2251,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u93 (R u91 Z1592 91) 93),Z2379,Z3412⟩,⟨Z761,Z1822,Z2560,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4077,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u84 Z1017 84) u92 92),(R Z2061 u120 120),Z2798⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u84 Z1209 84),(R u37 Z2290 37),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z629,(R (R Z1655 u92 92) u94 94),Z2411,Z3501⟩,⟨Z785,Z1868,Z2594,Z3946⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4093,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1072 u69 69),Z2135,Z2850⟩,⟨Z450,(R u91 Z1384 91),Z2340,(R Z3261 u125 125)⟩,⟨Z680,Z1726,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩,⟨Z808,(R u101 Z1895 101),(R u60 Z2649 60),Z3967⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4115,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1124 u94 94),Z2188,(R u57 Z2923 57)⟩,⟨(R (R Z519 u3 3) u27 27),Z1553,Z2361,Z3324⟩,⟨(R u7 Z723 7),Z1757,(R u57 Z2490 57),Z3754⟩,⟨Z873,(R u101 Z1933 101),(R u37 Z2706 37),Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479126 ok2479126)
