import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s2482482 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659287601196) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 8560262142083443769540) (lf 130307900350637)) (node (node (lf 918828892453707908) (lf 14362992726) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055131685) (lf 5839151123) (lf 8255135803)) (node (lf 83417800140907063963435012) (lf 12550824099) (lf 69825498701911) (lf 3326223)) (node (lf 10805813403) (lf 864796144299262110) (lf 1892455) (lf 3211631))) (node (node (node (lf 1409359877) (lf 126455917625396) (lf 1409359877) (lf 1409359877)) (lf 1017911383730471075) (lf 1925325) (lf 8523735087)) (node (node (lf 927837191354318982) (lf 17046683732) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 47834259308566) (lf 1024108)) (node (lf 5838659603) (lf 4228276247) (lf 9371954918371161129118) (lf 3178789)) (node (lf 4228112407) (lf 1153027620231053472) (lf 9076870067985174806694) (lf 1105999))) (node (node (node (lf 1368199) (lf 109964048269376) (lf 1368199) (lf 1368199)) (lf 15503515811) (lf 15906480325) (lf 60480119504944)) (node (lf 14027202705) (lf 12819226791) (lf 123159866687688) (lf 9445881521099197104318)) (node (lf 88520954929289) (lf 102816351084699) (lf 9445746397715736690848) (lf 3350935)) (node (lf 35736342749213) (lf 11953940565911115702276) (lf 128108541542600) (lf 10201194520))) (node (node (node (lf 7379382255801213173892) (lf 15302418532) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994520702001000833058) (lf 5436448841) (lf 1859795)) (node (lf 1220629) (lf 11879686289) (lf 16980386011) (lf 3260675)) (node (lf 10404369013426501148690) (lf 69823350956063) (lf 59930162520133) (lf 3178833)) (node (lf 87046200935750735069642768) (lf 1646665) (lf 7315742821) (lf 13892812828)))) (node (node (node (node (lf 1106053) (lf 138550008840236) (lf 1106053) (lf 1106053)) (lf 8265006124671624741008) (lf 8560262142083443769480) (lf 130307497500845)) (node (node (lf 647199) (lf 15302516836) (lf 647199) (lf 647199)) (lf 59926672416805) (lf 14698569875) (lf 16980599003)) (node (lf 99516339626131) (lf 29140480991253) (lf 69825364418591) (lf 3277077)) (node (lf 88521223348365) (lf 35738356162593) (lf 495453140528414758) (lf 3252619))) (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (lf 29140078338053) (lf 1925315) (lf 140203773485287)) (node (node (lf 3288473609) (lf 138552827412566) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 122610110881943) (lf 69827243532351)) (node (lf 118207768879251) (lf 3355754518) (lf 53332622835744) (lf 3211559)) (node (lf 10805829783) (lf 1728707) (lf 57731273498697) (lf 15033491552))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 15637815463) (lf 15906480269) (lf 1007667)) (node (lf 1812111379) (lf 35737416622125) (lf 6376087635) (lf 141304359002305)) (node (lf 720660063086346376) (lf 1126004372998013082) (lf 6778806307) (lf 3342661)) (node (lf 53330676293663) (lf 1026932878649893058) (lf 7315742763) (lf 123155503644696))) (node (node (node (lf 9887797121270329483268) (lf 13422420040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218878664867) (lf 5436416017) (lf 17114783975)) (node (lf 29139004465171) (lf 434227) (lf 15101173917) (lf 3350935)) (node (lf 102815008776339) (lf 69823216705583) (lf 486445941139456068) (lf 3277139)) (node (lf 123705863954589) (lf 468418346611163204) (lf 68726792478765) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (lf 3422855203) (lf 876621) (lf 1135037413930401964)) (node (node (lf 1302673) (lf 16913129596) (lf 1302673) (lf 1302673)) (lf 486415151055273996) (lf 5704925204) (lf 17114816699)) (node (lf 99516339626117) (lf 29140413874196) (lf 123710025195735) (lf 3326231)) (node (lf 720662262378037388) (lf 4362469408) (lf 131407277777095) (lf 10201653272))) (node (node (node (lf 10000343173) (lf 12482936890) (lf 10000343173) (lf 10000343173)) (lf 10773132750418740527108) (lf 5436448837) (lf 1144045712696787118)) (node (node (lf 5436219409) (lf 138553498501216) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 9076798002144061571222) (lf 69827176415294)) (node (lf 1253401) (lf 279255615845777434) (lf 15101321425) (lf 3195179)) (node (lf 12819095707) (lf 55530505183301) (lf 860261) (lf 17046757502))) (node (node (node (lf 9731907717) (lf 138551351017536) (lf 9731907717) (lf 9731907717)) (lf 127555161342088) (lf 778319) (lf 67076786634802)) (node (lf 10403094675) (lf 4362477613) (lf 549490837693284378) (lf 141304291885248)) (node (lf 972865490711134344) (lf 4362592315) (lf 15504023779) (lf 3293511)) (node (lf 35736342732817) (lf 56630687899719) (lf 4501501009324950700074) (lf 139648178307096))) (node (node (node (lf 112710479126669) (lf 123158724870216) (lf 112710479126669) (lf 112710479126669)) (lf 129204227498147) (lf 1008921229322191048) (lf 8523849851)) (node (lf 46731190542357) (lf 483379) (lf 123159933714588) (lf 3326217)) (node (lf 981886983952621714) (lf 96114251527134608856825886) (lf 130307497681093) (lf 3277151)) (node (lf 88521223381137) (lf 468418346611146760) (lf 8389501005) (lf 98967589650476)))) (node (node (node (node (lf 1597603) (lf 12080283700) (lf 1597603) (lf 1597603)) (lf 3615787041520735256611) (lf 1486246157188972620) (lf 8523735147)) (node (node (lf 1433735) (lf 15033172052) (lf 1433735) (lf 1433735)) (lf 129754184655018) (lf 1761367) (lf 8389607532)) (node (lf 1237015) (lf 12148162708) (lf 140202699612375) (lf 3178785)) (node (lf 4228128799) (lf 106115624206496) (lf 9076870068535266394278) (lf 12483354682))) (node (node (node (lf 13221666949) (lf 126456320278586) (lf 13221666949) (lf 13221666949)) (lf 6912532515) (lf 14027432133) (lf 7315529777)) (node (node (lf 14026940557) (lf 139653278580836) (lf 14026940557) (lf 14026940557)) (lf 16040468655) (lf 123709622509769) (lf 141304358887615)) (node (lf 13745371906056) (lf 549471593488007194) (lf 123710025113761) (lf 3178801)) (node (lf 14966841503) (lf 55531042086981) (lf 128108608659657) (lf 102264782405656))) (node (node (node (lf 10268844169) (lf 1695939) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 1827023) (lf 2023603)) (node (lf 12013723795) (lf 11879702701) (lf 1794203) (lf 3187075)) (node (lf 32437539397651) (lf 4362592303) (lf 15504007331) (lf 3244363)) (node (lf 53328528744465) (lf 127008023060679) (lf 16040943787) (lf 105563585773596))) (node (node (node (lf 112711552835717) (lf 139651399532616) (lf 112711552835717) (lf 112711552835717)) (lf 129205167022243) (lf 5839167571) (lf 8523833451)) (node (lf 29139004465157) (lf 3959840787) (lf 1826911) (lf 3211535)) (node (lf 17594132414484) (lf 140200686117039) (lf 1062977070778040516) (lf 3195235)) (node (lf 123705863938193) (lf 128107668906181) (lf 59930162339885) (lf 109962706092076))))) (node (node (node (node (node (lf 286725) (lf 123156845821996) (lf 286725) (lf 286725)) (lf 123708011454609) (lf 7969930299079227113608) (lf 139104127639725)) (node (node (lf 385041) (lf 15033172047) (lf 385041) (lf 385041)) (lf 59926672416811) (lf 12470404365078758055954) (lf 114248139091603012690067514)) (node (lf 83418980732527781374738436) (lf 12550824083) (lf 53332690001951) (lf 3178773)) (node (lf 86322065875085) (lf 1144019871287591070) (lf 61029808365607) (lf 3285391))) (node (node (node (lf 2483101701) (lf 138550545711156) (lf 2483101701) (lf 2483101701)) (lf 29140078338083) (lf 1794255) (lf 69826438324327)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 51682885550102) (lf 17249050861)) (node (lf 5838725143) (lf 4228177943) (lf 1843297) (lf 3227941)) (node (lf 6375596055) (lf 140750441808032) (lf 1908841) (lf 1695879))) (node (node (node (lf 1630343) (lf 12885549120) (lf 1630343) (lf 1630343)) (lf 15503581351) (lf 13758931085) (lf 59380607877168)) (node (lf 7674638256168252833928) (lf 16040452263) (lf 123159866687640) (lf 9445881518900173848766)) (node (lf 119307817394327) (lf 855786745484361882) (lf 1859683) (lf 3178821)) (node (lf 53328528793629) (lf 125907840344261) (lf 1925227) (lf 13892780056))) (node (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 6510223437) (lf 1859763)) (node (lf 15944596496403) (lf 106114751766673) (lf 15101288605) (lf 3285391)) (node (lf 102815008792731) (lf 4228341807) (lf 55531981545509) (lf 3211601)) (node (lf 87046201075363972919820304) (lf 44535120453701) (lf 8389501035) (lf 10469670940)))) (node (node (node (node (lf 1204357) (lf 139649520484396) (lf 1204357) (lf 1204357)) (lf 1335331) (lf 8560262142083443753096) (lf 139104127393965)) (node (node (lf 647215) (lf 15435874383) (lf 647215) (lf 647215)) (lf 216197523944275980) (lf 981902380672499858) (lf 16980598971)) (node (lf 86321931657349) (lf 3557179428) (lf 105784551419033653416149022) (lf 3211543)) (node (lf 10805813397) (lf 4362584112) (lf 468430992672604198) (lf 3187075))) (node (node (node (lf 4630683653) (lf 109963645616186) (lf 4630683653) (lf 4630683653)) (lf 55528894341157) (lf 1925339) (lf 140203773485231)) (node (node (lf 5435957257) (lf 139652339056726) (lf 5435957257) (lf 5435957257)) (lf 3154468903) (lf 122609976533143) (lf 69826438225983)) (node (lf 118208171548823) (lf 4161060886) (lf 6510329888) (lf 3227943)) (node (lf 12819112095) (lf 1859779) (lf 860263) (lf 15301927012))) (node (node (node (lf 1188963496839159812) (lf 123158187999296) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 15637815433) (lf 1695823) (lf 811091)) (node (lf 1812127763) (lf 3288719405) (lf 8255168603) (lf 141304358772929)) (node (lf 7969714099905612644488) (lf 1126002723126591642) (lf 7181492323) (lf 3211591)) (node (lf 18143888220177) (lf 918844288368394372) (lf 7449960547) (lf 125354526933016))) (node (node (node (lf 86321394720901) (lf 13893173320) (lf 86321394720901) (lf 86321394720901)) (lf 102816082665643) (lf 6510223377) (lf 17114783959)) (node (lf 46731190509587) (lf 3959857203) (lf 16980385949) (lf 3178761)) (node (lf 120409073901723) (lf 69823216705567) (lf 486445941139456036) (lf 3162463)) (node (lf 106113677910169) (lf 360328107062231048) (lf 8389501029) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 109963242962996) (lf 1335431) (lf 1335431)) (lf 6644080675) (lf 745551) (lf 1135037413527748780)) (node (node (lf 1433745) (lf 17046683727) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 46734747664404) (lf 16846250171)) (node (lf 702645114753925252) (lf 3557064724) (lf 140202833862875) (lf 3195163)) (node (lf 1302559) (lf 141300197744817) (lf 131407143526599) (lf 10470088732))) (node (node (node (lf 13221568645) (lf 117660227125306) (lf 13221568645) (lf 13221568645)) (lf 10773348923200854310916) (lf 7315529805) (lf 7449976913)) (node (node (lf 9731940489) (lf 139653010145376) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 9076770979996205891734) (lf 69826371108926)) (node (lf 18143619768341) (lf 549473243359494186) (lf 17248821471) (lf 3244331)) (node (lf 14966579355) (lf 55531042054213) (lf 7047258185) (lf 85772107743256))) (node (node (node (lf 10268778629) (lf 139650862661696) (lf 10268778629) (lf 10268778629)) (lf 15570616456) (lf 909391) (lf 2056439)) (node (lf 12013707411) (lf 3288702993) (lf 1827035) (lf 141304291655872)) (node (lf 972865490711117960) (lf 35738356244527) (lf 15772459235) (lf 3342663)) (node (lf 53328528777233) (lf 1468220762757857351) (lf 16040960235) (lf 94568469331996))) (node (node (node (lf 112711552868493) (lf 125357748158536) (lf 112711552868493) (lf 112711552868493)) (lf 129205167038635) (lf 941365585509941392) (lf 8389615723)) (node (lf 29138736029701) (lf 417827) (lf 138553499271324) (lf 3178765)) (node (lf 1286173) (lf 106115691405487) (lf 130307766132933) (lf 3293535)) (node (lf 106113677893785) (lf 110514274869385) (lf 8389500973) (lf 102266124582956)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476983971) (lf 1695949) (lf 7449960495)) (node (node (lf 1433759) (lf 15301640276) (lf 1433759) (lf 1433759)) (lf 1062946280693907596) (lf 52232641372183) (lf 8389607532)) (node (lf 1677910035) (lf 12148162708) (lf 140202699612319) (lf 3211553)) (node (lf 6375612447) (lf 140750441922736) (lf 8781695141208057757862) (lf 12886007872))) (node (node (node (lf 882786900221427845) (lf 138550948364346) (lf 882786900221427845) (lf 882786900221427845)) (lf 6912598055) (lf 1712333) (lf 60480388137040)) (node (node (lf 10805715081) (lf 138553901154406) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 123709622509721) (lf 9445881521099734106334)) (node (lf 17593863946248) (lf 4501284809600976371738) (lf 17248821465) (lf 3326257)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 15638257893) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 1597524) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 1958095) (lf 2056419)) (node (lf 14161207443) (lf 106114751783085) (lf 14967070931) (lf 3195139)) (node (lf 50031738724379) (lf 4362592287) (lf 15772442787) (lf 3260747)) (node (lf 53330676293657) (lf 7896134315035445444742) (lf 15772442795) (lf 13087506460))) (node (node (node (lf 112711552966797) (lf 688207) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 6107603027) (lf 8523833435)) (node (lf 46731190509573) (lf 12550840499) (lf 53332690034775) (lf 3244303)) (node (lf 17594132414476) (lf 140200686117023) (lf 127558718603460) (lf 3228003)) (node (lf 123708011454621) (lf 119310502109321) (lf 68726792233005) (lf 11543371820))))) (node (node (node (node (node (lf 286739) (lf 125355869110316) (lf 286739) (lf 286739)) (lf 8264866511433774596240) (lf 8560226109437932765320) (lf 139104127590605)) (node (node (lf 647185) (lf 15034081376) (lf 647185) (lf 647185)) (lf 24741897609229) (lf 14698602707) (lf 17114833147)) (node (lf 86321931657363) (lf 837768498751226002) (lf 69825498701855) (lf 3195157)) (node (lf 10537361557) (lf 1144019321196232862) (lf 61029808136231) (lf 3309935))) (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (lf 55528357404707) (lf 1925327) (lf 69826438324271)) (node (node (lf 1140957193) (lf 125358687682646) (lf 1140957193) (lf 1140957193)) (lf 3288719399) (lf 122610110882003) (lf 140754468946156)) (node (lf 10256777031044749778962) (lf 4161159206) (lf 53332689952801) (lf 3260709)) (node (lf 6375858207) (lf 1614019) (lf 7047274597) (lf 1106004))) (node (node (node (lf 1122313) (lf 13893107776) (lf 1122313) (lf 1122313)) (lf 1035923583015338118) (lf 1941709) (lf 1007715)) (node (lf 1204243) (lf 16040583343) (lf 123159866572952) (lf 9408965512754617893054)) (node (lf 88520954912905) (lf 1126004372998078634) (lf 6913040483) (lf 3195205)) (node (lf 35736342749209) (lf 112713432342661) (lf 7449976939) (lf 10201235480))) (node (node (node (lf 24740957921293) (lf 16913031292) (lf 24740957921293) (lf 24740957921293)) (lf 10994736881380318609451) (lf 6510223433) (lf 1728691)) (node (lf 29138736029715) (lf 12953460881) (lf 16980336797) (lf 3293443)) (node (lf 102814874558611) (lf 4228341791) (lf 57731139018789) (lf 3342673)) (node (lf 88521357631641) (lf 40136939708425) (lf 7315742765) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 102266661453876) (lf 1335429) (lf 1335429)) (lf 2617548835) (lf 647245) (lf 1135037413930598572)) (node (node (lf 1216014783430770704) (lf 15436734566) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 3984712917445207425036) (lf 46734814781461) (lf 17114816747)) (node (lf 99516339658901) (lf 3557179412) (lf 105785658228184424664121374) (lf 3227927)) (node (lf 10805813389) (lf 4362584096) (lf 495453140528185382) (lf 3219847))) (node (node (node (lf 4630814725) (lf 12482895930) (lf 4630814725) (lf 4630814725)) (lf 55528357404677) (lf 1053962173398220994) (lf 140203773452463)) (node (node (lf 3288604689) (lf 125359358771296) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 711652314142883974) (lf 34088216215574) (lf 53332622835744) (lf 3309863)) (node (lf 14966595743) (lf 1613893) (lf 7047274569) (lf 15436144742))) (node (node (node (lf 1188989885118226436) (lf 125357211287616) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 11812520072) (lf 663631) (lf 811059)) (node (lf 3025491222364862709779) (lf 4362477615) (lf 6376087579) (lf 141304224555201)) (node (lf 972865490711134356) (lf 9224227823600260169882) (lf 6913024035) (lf 3227975)) (node (lf 35736342732825) (lf 1026932878448541828) (lf 8255299691) (lf 126454038577176))) (node (node (node (lf 95117487743109) (lf 13422461000) (lf 95117487743109) (lf 95117487743109)) (lf 129204361732267) (lf 101553310987325458780586000) (lf 16577781975)) (node (lf 46732801122323) (lf 3557187619) (lf 16980222109) (lf 3211529)) (node (lf 120409073868947) (lf 8523341871) (lf 468429893160960036) (lf 3211615)) (node (lf 123705863954585) (lf 468414498119122952) (lf 7315693645) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 12080242740) (lf 1335443) (lf 1335443)) (lf 2886000675) (lf 876623) (lf 1957999)) (node (node (lf 1695889) (lf 17047347326) (lf 1695889) (lf 1695889)) (lf 130303739125901) (lf 46734747664404) (lf 16846119099)) (node (lf 810731505810817156) (lf 1482930) (lf 140202833862871) (lf 3244315)) (node (lf 2214846491) (lf 141300197744801) (lf 127008828350631) (lf 11543830572))) (node (node (node (lf 10000375941) (lf 123157785346106) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 7315497029) (lf 7449976881)) (node (node (lf 10805715085) (lf 126459138850916) (lf 10805715085) (lf 10805715085)) (lf 11879702695) (lf 9076798002144061472918) (lf 141304358953151)) (node (lf 18143619751945) (lf 549473243359494170) (lf 15101321377) (lf 3260715)) (node (lf 12819095703) (lf 46734143692805) (lf 7047258185) (lf 94568200896536))) (node (node (node (lf 110511187370117) (lf 13423370312) (lf 110511187370117) (lf 110511187370117)) (lf 127555161342088) (lf 1712335) (lf 2023651)) (node (lf 14161191059) (lf 4362477585) (lf 1794259) (lf 141304157438144)) (node (lf 1269787) (lf 35738356244511) (lf 15369789603) (lf 3162443)) (node (lf 53330676293661) (lf 1468229558850879559) (lf 15906726115) (lf 98966515908636))) (node (node (node (lf 95118293049477) (lf 126457259802696) (lf 95118293049477) (lf 95118293049477)) (lf 102816082649251) (lf 1008921229322190992) (lf 8389615707)) (node (lf 46730922074117) (lf 417811) (lf 138553096503452) (lf 3244301)) (node (lf 18143888236565) (lf 106115691405471) (lf 1062977070778040516) (lf 3318163)) (node (lf 123705863938201) (lf 128107668906183) (lf 7315497005) (lf 105564659515436)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 12013854883) (lf 1679555) (lf 8523735143)) (node (node (lf 1695903) (lf 15435874388) (lf 1695903) (lf 1695903)) (lf 129753983303820) (lf 51682885648454) (lf 1024122)) (node (lf 2080579607) (lf 1482900) (lf 140202699579551) (lf 3277089)) (node (lf 2080595991) (lf 140750441922720) (lf 9076843046387410583718) (lf 1597575))) (node (node (node (lf 1122439) (lf 139650460008506) (lf 1122439) (lf 1122439)) (lf 1324114368627269666) (lf 15906513101) (lf 60480388137008)) (node (node (lf 14026940553) (lf 139653412798566) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 119311441666201) (lf 9445881521099734106302)) (node (lf 17593863929864) (lf 105015911276699) (lf 15101272225) (lf 3211583)) (node (lf 1318945) (lf 11953868503918762827780) (lf 15638257865) (lf 13087473688))) (node (node (node (lf 13490069641) (lf 14362894422) (lf 13490069641) (lf 13490069641)) (lf 32438613270563) (lf 1712209) (lf 2056403)) (node (lf 14161240211) (lf 12953460911) (lf 14967070875) (lf 3227907)) (node (lf 10404224882845128286226) (lf 8523358271) (lf 8634112179769926238370) (lf 3293515)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 9224444023324234498218) (lf 109961632350236))) (node (node (node (lf 918820095555379332) (lf 1695828) (lf 918820095555379332) (lf 918820095555379332)) (lf 1053944579064422562) (lf 5704933395) (lf 8523833403)) (node (lf 46732801187861) (lf 12148170915) (lf 69825498701915) (lf 3260687)) (node (lf 17594132365324) (lf 140200551866543) (lf 129757741859012) (lf 3178861)) (node (lf 106113677861009) (lf 128107668971721) (lf 110016824868412175078228012) (lf 13892943916))))) (node (node (node (node (node (lf 141839281831940) (lf 126455380754476) (lf 141839281831940) (lf 141839281831940)) (lf 8265006124671624773776) (lf 8560262138234951729288) (lf 139104127590573)) (node (node (lf 385055) (lf 15301640271) (lf 385055) (lf 385055)) (lf 59926403964965) (lf 14430134419) (lf 16980599019)) (node (lf 99516071190675) (lf 1482805) (lf 69825364451415) (lf 3227925)) (node (lf 10537361549) (lf 1581121) (lf 495453140528414790) (lf 3342703))) (node (node (node (lf 1409392645) (lf 105565599039546) (lf 1409392645) (lf 1409392645)) (lf 55528894275619) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 2214731785) (lf 126458199326806) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 122610110881991) (lf 2089087)) (node (lf 87421443301523) (lf 4161159190) (lf 6510329936) (lf 3309861)) (node (lf 3468267126628559306774) (lf 1630403) (lf 7047274597) (lf 14362402902))) (node (node (node (lf 40133852209157) (lf 12885590080) (lf 40133852209157) (lf 40133852209157)) (lf 11879637129) (lf 1679501) (lf 1007699)) (node (lf 1543675923) (lf 1450033) (lf 1794139) (lf 141304359002337)) (node (lf 119307817394313) (lf 1126004372998078618) (lf 7181475939) (lf 3227973)) (node (lf 53328528793625) (lf 125907571875973) (lf 8255283307) (lf 117657945423896))) (node (node (node (lf 24740957888517) (lf 17047249022) (lf 24740957888517) (lf 24740957888517)) (lf 10994736881380318601250) (lf 53331750363153) (lf 1126035161941164210)) (node (lf 46730922074131) (lf 1466419) (lf 16980385997) (lf 3326211)) (node (lf 120409073885339) (lf 8523341883) (lf 59930162274341) (lf 3227987)) (node (lf 106113677910173) (lf 44535120437257) (lf 59930565189677) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 105565196386356) (lf 1597573) (lf 1597573)) (lf 2885984291) (lf 745549) (lf 1067481769849749676)) (node (node (lf 1187975) (lf 16912449615) (lf 1187975) (lf 1187975)) (lf 486413501586505740) (lf 5704925252) (lf 17114816731)) (node (lf 99516071190661) (lf 29140413874196) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 10537312397) (lf 35738289045536) (lf 131407277777123) (lf 3277179))) (node (node (node (lf 9463472261) (lf 13893058618) (lf 9463472261) (lf 9463472261)) (lf 55528894275589) (lf 1679437) (lf 1076488969238724782)) (node (node (lf 5436088337) (lf 126458870415456) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 8191327264458147414166) (lf 69827176546366)) (node (lf 963857191810515078) (lf 1531963) (lf 6510215200) (lf 3326247)) (node (lf 10671579287) (lf 46734412161093) (lf 7047274569) (lf 16912539772))) (node (node (node (lf 84122371432581) (lf 126456722931776) (lf 84122371432581) (lf 84122371432581)) (lf 15570698406) (lf 647239) (lf 679987)) (node (lf 10134659219) (lf 35737416605713) (lf 6107586587) (lf 141304291885280)) (node (lf 972861642219094152) (lf 1564735) (lf 13060772241828668530722) (lf 3260743)) (node (lf 53328528777241) (lf 1630279) (lf 7449960491) (lf 138548666662936))) (node (node (node (lf 95118293082253) (lf 117661166649416) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 123709085524113) (lf 2056315)) (node (lf 29139004497941) (lf 3557187603) (lf 138553499271372) (lf 3227913)) (node (lf 981871590655615122) (lf 8523341855) (lf 486445941139210276) (lf 3244383)) (node (lf 123708011454623) (lf 468418346611163144) (lf 7315693613) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 13893009460) (lf 1597587) (lf 1597587)) (lf 6644097059) (lf 876635) (lf 7449960551)) (node (node (lf 1302663) (lf 14362001492) (lf 1302663) (lf 1302663)) (lf 96768634470540) (lf 5704810516) (lf 2072701)) (node (lf 810733704834072708) (lf 12148162708) (lf 140202833862815) (lf 3277083)) (node (lf 2214846487) (lf 141300197630113) (lf 9076870068535266394310) (lf 12080701492))) (node (node (node (lf 13221601413) (lf 125356808634426) (lf 13221601413) (lf 13221601413)) (lf 3154436131) (lf 486432745389064204) (lf 7449747505)) (node (node (lf 11879456909) (lf 138553766936676) (lf 11879456909) (lf 11879456909)) (lf 12819243183) (lf 9076798001593970114710) (lf 141304358887647)) (node (lf 17593863946260) (lf 549473243359428634) (lf 141302345490641) (lf 3309867)) (node (lf 14966579351) (lf 55530236715013) (lf 860233) (lf 98966247473176))) (node (node (node (lf 13490004101) (lf 1597519) (lf 13490004101) (lf 13490004101)) (lf 15570698376) (lf 1695943) (lf 2023635)) (node (lf 10403111059) (lf 11215908654132681342992) (lf 2056411) (lf 3162371)) (node (lf 32437673631771) (lf 69823350956091) (lf 15772475619) (lf 3195211)) (node (lf 35736342700049) (lf 1468229559387799623) (lf 15906726059) (lf 102265050841116))) (node (node (node (lf 112710479093893) (lf 138551887888456) (lf 112710479093893) (lf 112710479093893)) (lf 129205167055019) (lf 1728595) (lf 8389615675)) (node (lf 46732801155093) (lf 3959840803) (lf 138553499156636) (lf 3162383)) (node (lf 18143888187405) (lf 140200686117051) (lf 129757943210210) (lf 3342687)) (node (lf 106113677893777) (lf 128107132035269) (lf 68726792429613) (lf 13087637548)))) (node (node (node (node (lf 872488965) (lf 125356405981236) (lf 872488965) (lf 872488965)) (lf 15235113123) (lf 1794253) (lf 7449927727)) (node (node (lf 1695919) (lf 16912449620) (lf 1695919) (lf 1695919)) (lf 129754184654988) (lf 51682885648406) (lf 8389607532)) (node (lf 5838675991) (lf 4228276263) (lf 8265145767599913156766) (lf 3326241)) (node (lf 6375596059) (lf 1153027620231053472) (lf 9076870068535266164902) (lf 13422878792))) (node (node (node (lf 1237127) (lf 13087801408) (lf 1237127) (lf 1237127)) (lf 11745419427) (lf 1679557) (lf 60480387940400)) (node (node (lf 11879587985) (lf 139654889193596) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 123709622395033) (lf 9445881521099733975230)) (node (lf 119307280507029) (lf 105015911211163) (lf 17248821457) (lf 3277119)) (node (lf 18144022470681) (lf 11953940561512800755716) (lf 15638241481) (lf 109961363914776))) (node (node (node (lf 13490135177) (lf 15033983072) (lf 13490135177) (lf 13490135177)) (lf 58827831877675) (lf 53331750395977) (lf 2056371)) (node (lf 7748434236364146507923) (lf 12953460909) (lf 14698569883) (lf 3252619)) (node (lf 10404368998033204142098) (lf 69823350956079) (lf 1876069) (lf 3342667)) (node (lf 87045020344130017658339344) (lf 8486466157489704943750) (lf 1941613) (lf 10469629980))) (node (node (node (lf 918828891648401540) (lf 14362001487) (lf 918828891648401540) (lf 918828891648401540)) (lf 1417261) (lf 6107619411) (lf 8255266875)) (node (lf 46732801122309) (lf 12148170899) (lf 53332690034719) (lf 3293455)) (node (lf 88521223397517) (lf 140200551866527) (lf 129757943210180) (lf 3244397)) (node (lf 123705863905425) (lf 128107668906121) (lf 139104127639781) (lf 11543412780))))))
set_option maxRecDepth 524288 in
private def p2482482 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38447046c380b2030a360c6c30ca61b0255dc0fd12252ae62a98576956f00fc55ac03d02912ace124839895631a74557c647091d2ab623c84a09557107421384ee955300cc1264aa788ca190a552c2430c5a166227bc05f098113ce27b841f09e52a8e02b8252954317cc3504a9f8ce21a7254ec79901412a6e4d8830c9533046427c84b0952f176413d4a9584de0a5a549c26f044111fe23f84fb09392a4633886b0951f1e2c36b80068e8f1e243a34a8d854a18f2545c0f701fa077a544c11f02712a1e02f8254950b100c4e8840a8ddf1e243774a838cd215643334a818b5a0f441f44a7f85be0e6a53ec0bb00620514030492b9256023253dc0fd14f3292c1864a778ebe106253ac2fb063529b61788a6c94e70ba4538c0f7061929be174832894db0d445234a6b81de0c32534c46707dd299e33085a094cb03dc09e4a638bd61a82530c10b020a006a52fc05f080d29762d683b514b6162c2c382390c2e236a52dc54b0a9a236a52cca5114af191c2484a55823a046c4754a2187662882529c46507e1294624b8699149f0eb42ef857c949b0c3c525c64f0921292627c84b6948f047c1934a4587a2162a521c2e305b60282520c49b07dd1ce616b8739011928fe0e7852e8df31be40464a3d85a228c251dc685119e228251cc5450b0d1d8604687610f161bda51bc1cd140d28d61788a3386a20c92518c1d5072128be1a8838a919f233c516c65f062928ae1a7839c945311942974a278c96123a512c7590831288e23c848e944315142b44a1f876616cc2b74a1d83b604da50dc0fd1429253e4a7856c94330d441c64a178766255250ac3b3092d284e1d68496942308ac4734a0f8cb628362df8576919f1a144678824941703dc2494a09876615a2501c0fd11ed233e3428867112a1a1c50180fd119e1fba503c2d10721281616881bd0721280e342868b11ee20f23adc0e106191b8e20c86e30eb5280603d829e93ff0aec10d827c93fb0f1c2bd49fb8c8a15aa4fcc273053927de2a885bb0aed27d612985770af6110401983ca93e7154433683d90b7216724f8c5f311b127be07b831293db03444f5c4d902dd27a634886590cd20d141a38273036618bc360473f8dfa1e0c39f49e78bd61a6a381c1ad017e0282081c00702061b5c3c587028a23144424284ac93cb0d741c549e3806a00dc0a584ab0805278605f82b90141277e34c86470cea19cc248848f083203fc3aac3bf0eaa1e2c3a146d98db21d5420c49dd8c3a140435949db8a8a15aa4ecc327064a048411d823911d5275e3c686da93ab0b544e9c46b0c8527461ef85bd07b5273e1a384dd0d892736338869a93970afc1a249c9874a0eac2be49c78152029c1c745c58b8a172c2b449c58366137429049c388f2127a4e0c3ed01560fa24dfc30d0c9e124a4dec5450b1126ee33e83329373192435849b783e607d442549b586ce0c9a4b5c20112d5263625f898c936711dc25849b18c921a724d7c26b132526b616e8399058209524d5c61d0c7526a63648928934f0f6425b49a58aaa15da4d1c7570831268617883510669267e28b86be933b16f4427499b86fa0dfc05049998d161a4436749978d8e265628a866b0d7d264e0b180a0932309bc1a5498f869e0d744c58346931b07d40a5498b8d161a4445f46e98dd21d7a4c4c61d0c81257e1b9895e8b931404358428b85b20282133c28b05221724133498782120c5a4c2c6c9073a260e1bc837b01412606137829892ff0d1c4bec3030602006a4bdc5510ae925e6303857692ef15442bd474f8f061d3a4bac3d90cda12ca4b9c6710bee1a6a4b8c6770d3925be32a857692db194c1a3496b8d9a0e8a4b4c2df04ad259e11f824c92cb006c1d283a7080d258e174830e92c3086c2de824488930a5c14c844900f9257e1ba80a092bb0adc0d580a092b70b74050495985fa0c524abc3770d7d255623c849292a71c2c389c78d0e2525462f7828c929f192c249494d85fe041c18b494b8c0e1a924a4c5bf04a11cc63c68730928f0b7c126494585f60c5242dc85b0035250e3d2887d014125064148799003524fe363884a927b213410088ac8e6b1c5c3c18734927712fc49cc20102a124de2df8252926b19ac35d49338cc615ea498c3670d6124be30f8617125b023420c892b8df21e343ab49298d0a1a92493c1d50a552496345866692471544490c5bb0b31247e0d780d702592476280852a923707341c8491989f21ab248bc5df0d49245627484e30859244e23c84909223011409d490f811a013437b878b0dd524362c4864d0651242e037829e92131d4c483c08d0dd21c02482c37f00de0282481c23504992406115830a91ff049c06f48fd8436091247dc1ef0406028234fc5df0d3d23e61d6849291ef0bac18648f583b60e32479c35111e307541c648ef8912199a476c17d02f2019c0ac815711d7001c04686db0f1a1be2474c0070dbf1b7c36e48e785d60c2a472c2e90615238e24284b691c30ba418648df82320c9a46ec09101260e0246dc00708321b743c487588dcf001c37486e691b319dc34d47398dee1e2c39c48d783f207a405048d583f60e7a214c4290035234e326832491a3047c25048cf89ca13b421648cd8476187c2c448cb8246140c1ad849f0c9e0c9a464c4630a5d231e27d852a918b16c42d588b491870d44460c2d10715) (ReplayFast.packedGroup 6 0xd244b8879912f923fe47f808c92ff149c1f1849c92fb1a5c5658aed07460e644bf89830d9d0d2629f82df069124ae3d384f9095d241633586c491ab154433685a08693062c29f869715da23542628349007e010c04b879101ee124423b84790f4e12bc25984d30cd614821a4c69709e62be45558905069207dc57884ef088a280246ac8d50a7d241634b8aed12fe257a46ac69709e62be41748acb15da0e641a7837506e625fc19380a102322ad229fc18b1082212c29f87bb01ee28542488497109a191c325847b075a0ebc34c85df0afe168c42185bb1452178c42781c703b21064466892a8a7f212c4b8882705d21a5c2798aed155616dc2328a2915ae149c0de884d0a7e0b1c46a864083bf02340ef88ff8dee1e2c38c48d58c2a1e6c16c82e1014229841bf834f10a60c94280861d046a212442787558cda248a29fc69709e625c4413879b15f214fc34b84f30f362bb455585df088a1a64277867109b22bc4429819106fa241229fc4f315da2aac500829f053213bc037818700ea09ac13784d512fa006c47f80a083172a841f08ad3031614fc46a87fb0fee1ff43da80f715ca24542e18a4d0922125c323847b005a1a642f5875491ab2354572ca7b0f6603dc24884970c8e0eb434c85df0bd62c243f448d585be235208ac2e305b607ec050895f02c60d0c1398293122a064400b800f0229235646a89990f212a1613984910532191c34f4961812602441c248d583f6138c34b896115ca2a1457e8b0711aa1b2c4b887b9107a03dc33884970d320eb42ef85eb106e2c262df857e960f0d3c4c182e9064e25c408c87b9107a03dc5238671092220cc357847712ea187441c4afd85d212e429d839f069e25c43dc8a4710652b9622a84570f8603dc24884970c8e11e41d68699110217ac25c88890b7e1002542c4e303f625844af839892c311bc02e8ae48a7f258434b8acb0a7e2bf249dc6290d7914fe3fe87950fee12fc16e82e500be028449d895b025614fc40084b515092bf617486971596017c49d811907320d3c193496185be25824f4c6150c81267e365869113d2267a4b0c96116092ba653d89710fad12d61d68a22895f12bc32b84b493bf19b41ec84b492c30c1c34b896112e229ec4ef8ae915f7106c21184f493bf1a5c1a784bf15962be44ef4af5869e277e1748327135f04640a64961897e2b2c237805b018601bc036893b02a6033c08b418b95422b4c1f0896103161fec3da80f712c6124424b864708f600b434c85670bc61d562f887550831266607b8a9a83170b7c34b84f3135e062c0c681bd160e0f84584899912e21a5c1a48835105a2b5c297846315fa277a4d7c2df13322c1c4b8869709e62be45848afb135e16fc57a4b09807a01044a48ad70f552c1e34b84f303ee0b8c037805d15f2064406184d9087613ba4ccc69715da0d3c4bf8af712be0ddc3d087a90f221ec41748325064e03dc4cc4af7869e25c43cc87b9106a20b44c180f705d20c94193883d1333293424b86710d5e00b410686990c66188429781d914a925fe34b84f303ee0b8c0378af9032213642778445053d258634b8aed155613cc5508ad3159625843ca880305d225c43f98af7160e0b9416e805f01420e740b186cf13320d0c1a3897f0cb20c040a48a97036e1b12583caa110060ba44b887f315ee2c1634b8b0292ff0614085897e95ef0d3c57b8377064a200440582350ce21abc34c861d0bd6201c4f9880492c32b4c16f896094c3058c1a1826f052629840c8496195a61a5c4b08b0395960e6239fc3710e7e023237ec7830df92b9e21d847492c30b7c4b08b03007a258434b84f315962bb4581803f0f522be40a584bd0f4e25c43cc83770f6214045734b038d2e2b2c576898316031b3c1d149618d2e13cc047809305c6016c0378257128e258414b4aff841a00b452a4afd8bbe0a7a57dc69709e625c457c83490f7203dc4b18491092e191c1d686990bbe159c2bf8836869313cc57689af0302079c050826b06870d2432f834295f303840c784910c8e1a7c14f4af7869e0ddc4058501152126be55584f315e226bc22284ee95eb2b5c41b49af95da2aac2798af109de111c0c889af05352bce1e7840495e31364577819100ea25f2577c4d709b20d1a576c41b084613ba575c06f03212ba63c9895f0fad2b9e1a78a910f62257c41e4ae58186111c03784f4879b0e941e64829905224543eb4ae3807e00f43c9898d0f212b860b984f493270ddc13988d506920b6c171899295bf260c05082db073d2b6e08c832895a72b4c2df8a6310992b4e5698a9f10a52b4e4b88827159e2a843fa879b108a20fc3488ad311c203f407b87d90f7613a4271805f085a2b6c139897d00ea0a7256ec075030e25f41a54adb85d2211441f80e101fa1f64271898d085a04641398327069e0d12569c971104e2b3c55087f50d2e2b5c426857f15a60eb43dd80f7092d2b5e1748ad695b3191c34c4ad78d422ac42b3830a95a715fc1d6843f091e13bc23b84d909a62b4a56ac64b091a15b2569c6910f3620fc2bf83ad078e123c4be84790696212413784bd0cd6006c568c12909612b3e2ef86a0959b04644e14acb83e608042794ac98b5616dc43a4ac789aa134c2564ac58b7a165a48cc61512312b0e02f815292b70e741d181b512b52b06172895a957f11e41e884a0957b)) (q (ReplayFast.packedGroup 6 0xf7e22b83de87b7115c1ed43dd88ae0f723b5c7a30ed50f5e22783d687ab113c1ea43d3889e0f4a216c79d0859006600c842c801f003c2164017802e10b200dc85f00351f6e432801a8f7b1ef400d478f907e006a3c6c81100351e2e42e801a8f13218c00d47838fb6006a3bdc86100351de6433801a8eeb1fdc00d477390aa006a3b5c85900351d0642b801a884f109c00d43a7874e006a1d4c3a90035107620e801a874b0e9400d43ab8756006a39dc7410e751cbe3a0872e8e3f1d0438f47118e821c42378c7410de110663ba8418811b1dd404640078eea001a3b4c7750ee51d463ba87508dc31e0c37047258f061c922a7c7890a9d120e3c484828e571e2439547238f121c8a386c7890e191c1e3c487068e9b1e243a646ff8f1a1bfa3b3c78d13451b6e3c686da8e8b1e343a247058f1a1c1237bc78b0ded1d763c5876a8d071e3c341454f8ef6153a37fc7790a9d120e3b384828df71da424144198eba1062046c6ff01191bde37b808c8dcb1bec04640078dca001a370c6e1000d29761d78a5c93c7109c578495b807e256a017c02f13c527d600789f4939f1a544e74aa58cd22a92572c5bb12f527e630189f895bf169c4ed49d1874e274256ec2fd063526d617889b4926f017c49b462788a6189a287c4510a1d142e228850a8a1b1144286446d889a11b2569c45515cd278622d89e08e07116438143cb874a0f2a030c03d00c111ce22a847288eb115423a447188aa11c2097c03f025d04b601f812c91fb0aec47e462f88b618ba122c0410489148622c852089170ea424543c9874a0f22318c45b0c6115761d5855c8a3f116428f43df874e0f7a1edc3a707b50f761d383dc952f0afc54b4a7d807a29f24f6c18513d9271622c89c4923f00fc48f49bd8c3a26f2565ca570d392ad633683d90b2d2aae23c811f093d297e1ec8a5e953b1c3c37ec6fd0119275e00389d70e152a1608f832892ef16ec4bb4a618caa15f252cc0f711ed1b6e36d800694a302c439c46cf86ee1b3a504c61d0d5d272602c8946933f18542c4499989f21b124c9c2e90649257629186ce817f02fc4ae497d848e0522145c2e1051524862aa8220922b19342b5472191ee209a36bc00704661b5c3c58720905315ac326830e8f332b64248475f823208d4194475984de0d1238ac69306891b7e0af80070dbe1c5226bc4d709a61afa3abc0fd15351cf64178a9c8e031a4c13983448af3042c1a4c0530291062e4b88826822b2a8408a818b14f61f4a0c5c18b154204543fe87950fee1fec3fa834909d207ec48a85c312e21fcc39e86cb0a76202c33886990bbe17ac2f888050e02154c1cc8a5101c203dc3da81530496014c1e585788e7b25c43f985c30ffa1e543fd873d101619c434c85f1073a1c0633882e9069e257c3808327064a1abc05180f70562293457f84968e7b25c43f9837707390dc634985d30bae0dc435e46dd80b205221b8c659068904563af818b06921e6408a897114f61ecc3ee80f70922191c34c80f7149a125c1d683b30fd2177c2bf85a3075e124423d847d0c9600b43ef82e90bc610643ac87570b761e243c687eb0dba1cf44668a5d000e0f9411c8a6502720c942c481970c3a0dc208ac115105226643df482982e625c441787b9105203dc24b83b3106e154c52c4115860e2484435879f10aa045448a82730d262b7414b49219242116422b87c301ee124424b84770c8e11e423e847b075a0ecc34c88811112177c2bf897d023212dc32a8a5892fb0ecc44483af089604e41f285bb14ba2232490c2df12421e743c8891501ee2a12490c9210f7a03dc24884970c8e0ecc34c88610bbe2722490c91512fa1a4c49086cb13251d7e3cc834905be1d7c5048ae88ebf1d7c16f8a7b0f2600f401f869715962be40a4475f94f61a5c5658a6115f61d7c3f786cb06ee0e7c16d82e3133d1d7e16f81310d2e2bec53d87df0ce21a642f185f116061c0633882e9069e257c19386af1522028c31081a3011a1c0437d87410f121d7c386841908f6141c24880ed0249267e1bb86cb133e2b7a530c2df14132be434b8acb07320e8c29d8af492fb2454139869315ba0a6a490c5df0d32191c338848f10ce0ecc48a860111711e661a4818b107e21143cd884114f61f6448a8971104e09cc3498add053a177c3008699109a19142db8a088a7f2b54247434983162a8434b8aab15da0d244018ad7100a14fc26287b501ee124424b84770c8e11e41d686991002177c2bf87990cd61fe43ca85bb07ba119425684f90a4d1e663da80f7092e0eb43fc8ad7100a124432386990bbe15fc23d847d0c96202c2d183af0ff616ec4038a5d0c3a16241f286af064604e229fc69709e62a843fa880312e21fcc3fc879515da14fc3cc82c70d220ddc16e82e5014216dc23281630a4e19041a384f90c2a19643624799954225c43f987f506ee2c1229fcaa110061fe456b880505d2202c29f88010f320b1c2db84650a4e190430a861d0d56201c19285510cda08d4490479995421a5c3fa8acb16011ba620c86e90e3d14fe23c8a230a0225fa1a4c53f05be0d240c5897115ae20dc34b84f30a7e2bb4555897d0f7203dc24886470d32177c14f8a0100de063427784d312e21ee407b8497075a124432386990bbe15fc23c883308ee13143cc86970b762bdc1ee839f095a19ac367497d8a7e) (ReplayFast.packedGroup 6 0x4ba633c50309f624b2632c313061603cc4b64c638df21b9436d896d01ca0c32630c9150615317e070815298b7178c62d4c5d859a2bd44968c5b8ce61a6a62cc6210c3224b262bc47918ab03dc2484c538062094a628c4650b5a26aa627c075053e0a5c2eb827c989b073c2954c4b875e0fa2624c5ad0c3e1902623c119155931162d683d107dd310e2d2861d147126f62d289bc988312cc25681b7019e04b261fc43f079930f62928640987728243228586987318dc58b86790d5d30de4ac8315063a0bfc0878940986b11942964c3385aa0e42616c679185930c623c849c969f17845a74c2f8c3a28243598679164530b633d892c98570ec41f44c298c96161a613c67b0d592c5e2358b16984b17bc31e4c2386f218ba610c64717dd307e0788a14983b07dc60dc2e5074530664668a54982f10fc2bf4c15905e17fc3028b08982715442ce49d1823213e44e84027899a05ec0bc802700d130461ad8c0f83920e32606c70f0249301616082c30d790aee15d8c04981708bc1874c09980e1ef43acc3010eb1301e1818165068d301610d827a98070ba41ae832698030f4c5ffc74d14492ff611a894697f703640974ac58cb2198c5624bf98c921aba5fbc27904412fd617982f50db52fce1de87450dd92fc631586bc97df14043564bed892e2d1c1d7892c944f289c2b4493392660c525f5c7d3130e1dd25eec7eb02222f725f4c7dd02221dca5f3c46b17cb0764297492f8c8618f42358463125d2cc61b38b3097c703842494be186ca0d8c3724bdf89120bfc3334bdd8fd604243c44bdb85c6242a5ecc47d09252f5e0cb81a30a5506561aa819507192f5608881090f25217617b885c85f30be45e9c47d0ca106560ca833497a3189c3204bcf8a8e15a25e6c2f1023a2e525e5c453089e150c2a8858711152f26512854911d12f1e3b38b8316aa24b25e2cb5d1787047409b4b81862a0c7417f82fd17012f061b386ae977f11ec24746258c4a1aba5dec1d707212eee0e3811d02752ee630c86ae976f1f9c084811100352ed62f8869897671134228852697631134229863a975f15442dc8576975b1fec4964bab81c223e25d4c88712592e9e2428666974b012409e49a78cda269a5d1c6170b0d2e860eb86e4973f15542be4b9d80ea00ea5cdc1c507192e660e78136972f0bc419a4b9586ca0c9a5a9cb4916a62e4e2f68766972317b42f0856714ee1b9c23e80e709251d8631e864305621d842364b8f9122006400780170f791fde43e87f696171a2434387c3001e2c2a5c6c3ad0af92e2e343868916392e263438689163d2e1e0ed8390970b1fc43058603163d2e0e1b7836d0df12e06088894096ff068409b4b0b8f861a1c3448b0a96fb074c2974b298c862ca423586f896f7042408887a496f31b6c47486f90c3628925bbc6c90d9a22ca49fc93f10a52dd622684530c812dce218849696e30ea41d5866696df159c31e4b6d85ee21741df4b6b889a11442964b69886a125a5b3c4630a4d2d965a386fd0ee2244c2854b638db61ca25b0cb470a152d7e41286c9101d134623d84fd09a10dae33e81a306d52d760cc819b0d612d6e22984510d592d6633e850506d52ca6321863d08c62ca25abc67d06d22d5631086ae96a72d242b783b90ecd2d4630a8598969f17b45124b4d86ae2cba5a5c61d0d592d262f085470ad52d1e23d8490968b18642f0863c86d70dac3584b43878616e42ba4b41808a04f23fbc00f0fed2cfe59e88a6963b211458e4b3d88f22cd2583c00f160d0d7e1af83610dc92cee30285ff163f205c58f4b398ba618ba59bc1db039a1f9a59ac0f109212cce06d8666966319f42e44b2f8cfa2822596c5970b3a0b0c3184b2b857218ba22fc46708be2c8a594c6190ecd2c9e1e783e8964b1b943a683d49613003c5844b2389fa14144964a6794ce12da066c47d02360332587c00f161d2c8623e8490963f006400b800f0f192c7600c8017001e1e3a39ac15f0e6a098a58cc5ef143d1ade25784b30d6e2c6258dc2fd0f792c663308596930f0bfc4c34b1788c624b258ac4f9079e12ba589c5cf1623001c39b8262961f005c00c877492a7032c0af895302492c3633084ac9617006400b87a49613006400b8940960f006400b87828fef00643fb4b05899a1b7a581c25b11d52c061da84969213113c48483d695ff0b443214afd8af615dc22083ca95f719a43148596835f06bc06b812e95f301bc14b4af7910623aa57ac2cd0bc624b24d7c235135e0ca2578c9070eed2bb631485570bb92ba63a088ea95cf0b7c1cc471584de1c5400c470186061c0400b49d1895e12c433683dc93470c0c1808426852b0a5401d496d85da0bbc47448fd8d2a20fc1a348678d220d12432c05101850b6e16d82e310b5218e2a3865090c319644b6485f89fa140453b86e30df61b9c42ec5490ca1216e4af80a102c60d0a42ac4d90d2a215442cc3010695215e174832690ab1a54213883f06060d2a2cdc59b0caa167a41fc16d084d204643e826f04e6003c3fbc0170f251f6e01b807c805f12f4017401b8f52006a3dec7af0fb51e963c887bc8f1f1e6c3c7478d8f2e1e323c9c7a510b51e2e3d3878a8f131eb43c447838f261e0a3bdc7ab0ef51de63d887788eeb1e543ba47738f3e1dca3d1c45713a110b63d1842c8e831e843a043a780860e9a3cec04111f9))) (q (q (ReplayFast.packedGroup 6 0x13ac442887d091e0eb42be85df0c0e1ff46bfc61d08960c0431e863b058e0b4c165846308ca30bc435834f0b7e0d1410d824e99db256440b81831a2a1ff2528c6c919d9060e2a285ab108a112c345830104fe09bc3ac82df0696219c1a78a95053222540c185df0c3a2b7440b82e9064e2334359863d0c76068c5284d7d85a227926b9cc1d12be34924c8c4650c75216644d80f70f950b0642c826f0582111414e4859802600344c8826f058200646b988589af719241924715822a211a145c26f05821c54180828b02c60d2c2228cd691a311e44684d798d261a443184a9995321ac26bbc0ed0db535d654786ea8e2b09bc14e82c1802600344c8807b05821c52549c241152535ce0b1828b80260a2c54a42c184de004c0068991060201ec037801912be266c2ad885903620b041c14d718c16180c00c4d6f941220826b6c4450d4935ae1b383249ad303e44b6499182ce1a544d18990999f03dc6058ccf061d359e0738b208c6719ec27e86ad0c66149a6b2c5d90c61219e1bb88669ac70dcc1a14d6188ee12426afc269052d357613c88589ab716d46acc3b319a1355e03a829e9aab1ac415986ac9aa731fc18d48598d2621626a8c26b052d353e34a8d4d82ce0d1a568c48715a13446378875291ff23fc0f04a93860215645494b51846a2d4261cc44d1871308e3478c22819b039c06648fd802223f25bdc55b16f5338e348868d0d1e2c22633c0410086166a309c45708b6166a306c60d0842184a42fc45110bd317616a8c5c978f2d6c5e34b75889a338a3b0cb750ec12d962288b64923319b448c492f96ea24ba5bcc45316f1117e228845e984710ac6114c5988a6316258bc44d162d313e2288c66964711445914c0188a2300235bc6690d6d2a8e0068c4e9443224c496471586021c524facaa313e9033617a80cc91fb1a5447e45a98b5228825fbc5bf1a212dee1808bf689a319ec2684b438aa22d0a5bbc10d16f524fe5bb893e95db1a345764afb8aae2bea587c7fd161d2c264178b0899af1a4c66b4c7f85f631fa3edc4430fb51e8e02187a287bf010c1ef43dd80860f726a5c6a11562177c1d68a6086a70e2c1c8835303ba1b92683c895001e341a5d1c47b08fa1b9c3a98a7707a62e8a6a4c65515f9351e08783189a8b09cc1a54d4383aa28a26a0c6030d4934fe08f8b988b5b0f4423285ad07d134f623283e89a77024402c812f02a1341e44a8019002e1de2671c63919c533ce4c389591a0e1de226dc1b909b6148247ec16d06060054005842b11fa33cc1a54c298b5a0f446144d39815e02b431f4c2998521282685c5bf078e3444685857e99cb0b946724d378c0e0a7a69ac2c70c85300628084fd18012a8e2df8aa29a6716f42cc4d318b7e15d2697c5ef059618f2609c5bb182534b63438d2b8bfe1a9247cc5430c9623e42bd4ccf844e333a1edc04307b534a62808c349a4f0b9402882569a4b0e6c1ce82dd1941336e2d6861d19b5348e006803118a600e412b857b056a15441224d218ab209042cc4d1f88ce07742974a458b5215145224d1d8a021724323849c9a3700e41e54d198ce21ab2681c7e90222340a68bc61704be174268ac5ef04562b7a689c06b0321344602b83c70809343e11188e89a1b17cc4e6491987b22ad448c84ac9a1710f423a4d0992b21e2a683c111063934163ec8315063a261c17e81110f1d340e3bd81090fd134063458cdc99ff11041e64cfd8c2a166a67dc84705a21ffa67cc84f05a2201a67bc3d9080d33d61b38b2e99e70af413d4cf197061be428286b099df0bfc3c74ced88b6116435d4ceb9842127a674c2f106ce0cb2673c5450b4a1622672c05d04ad338e58b86370ba1083e0ee83890666083c15188ea87eb16641fa85a0806700cc1e64ce181fa03bc3e24cdf917221e44508a1b1049337617d8346960f1f845834cdb87a214042c386450d5933661ae86b08b3f19b42de83d90b3d335e3458695171d0b0615e82c104412e9e347866b174d238e213878b074e00fc33588e299ab10b400b801907520e9c3c585150cd612dc25684bb0259334e00c8017001e10b41828b7099a3124c3258568999f159c5c8847b092533361748900999713f42954cc988ca149a5e4c5471791331e0778a9a997719a465d4cc598ea2892661c30b1983192434d496b85be25aa65fc4fd0a4d32f65478743077932ee31683790d7932e653d8830996f07446194cb582a606a40a74cb38e561b92658c2a9054a1622657c3b3137d32b61d984929957017c12b4ca3844e08bc4b68ca2995303a41864ca7861619342b64ca5844e23a2651c30d01d21b6a50bc0fd142d32860fb81e7014101fe0c8844700fd327e05480ab0c8532760f983a29847134c26b8c230d75326e01283c0993302ac053852c992f0ba45354ad995b2123a64ac22318c5324e106830a95eb0d6c57a4c918ce617a434d4af58d3a1a8433a8af4991f06f41d04c8d8bd62732645c2d515eb17c457a4c898eda1432643c11f027606645234c85836e04b2641c11f07a2128432783289903145425684af0cba121c09681b50d7d31fe17e82ff12811ade1ec86b698fb11dc2474c7b8c9e128255fc11f157d31e609c8c7781ce03d436d4b8197021f5a63ac6750d3931ce2f886a098e30d3c637c1bd073131b61c5839118220d640ee892c98d707741c84c69836e) (ReplayFast.packedGroup 6 0x29dc31d843507e115e657a8891058e0e4c48b863c843f027c04e89450709036657a8891013a035c353809f070a087c27587e1069e10943e1811f10ae370406c8816884b2bd444884eb0fc22acc6df421f81ae0d3c442821b8b92140432386790cf61acc24f86210246060e58b852681b30c5c070821e81af036432c8dc501ae1f0c539887c81af060c06b889483072bd4448845908b6360206bcab3102e036457a889101ae20bc6d68dc30cfa26d459782350d6204644468daf0c2616f444085bb10d61404444888509d61f8450b887c81af194c32c838715ea2244211809f013a10941a2834701ae0aec13d801502de13ac0f981830732184c2de866d049604bc260815081af2bd44488423013a2b9c4b581bd03e622140b780d704362474440421b88ae116425784bd145221aa06ccaf508ae027c21284590836116c50d8a41105e36c466b889501b2243410d83470686198c33283010b4212dc13d888d13ba220210dcaf50836335c211809d04360d14180830302de1dac0f9857884372bd4448809f084a33b44408bef0c2616f410d886b04f62b9c4b581bd1a5222125f7caf511220e1c211809f013a109444689dd04f600540c1816e93bb187457a889115ce25ac0de888513ba14045f78ccb06de0db42968679162d33b657a8891070e115c211809f013a109422c84b71b5e121c446816f19da07cc573827a921b2bd4448841b19ae0e1c211809f013a109448681af01ae05bc27581f3110a2b9c1cc82c71a160d1413d821b0305342e22b845908b6198c33285a1095a223425e85ab0c3a21ac2328640921b2bd420d8cd708ae027c04e842508b20d1c1a1866506022fec256827b02862b9a06ccaf5148220bc20d8cd7013a243448f812d01b20d1a486ca411b62225457a8891105e286c486888d1b5e184c2de88811a1613ac3f08d9f1b7d342e4358881110a33ae23285010a4d243650d8a41105e36c444a8dc70f8616ac30e890d047608e4685888118523724442850119d537265208db1112a2bd4448882f089613ac3f08d9f102e215c077836f12c604e409b80a70046243a6e0c2fb1b7f205c55d887c9a171f0c1c38af51122115c211809d012a116424c8dc1095e12dc0aa8dbf090e0f8425c816f10fa33b4066876b003a342c37388890ea60f4c6214dc78f860e1c57a889108ae108c04e809508b2047c08d88811b8212bc25b8daf1b7e121c44683e1097205bc30e8ced0ed6007468588891886339c1e982391b2f1b9c3a94a4194362bd4448845708b2116c1788dad14821f0c52383271102046425b8daf0cba22343628b2f1129290657a88911b5a286c559881710ae0464559881715ea22446d6845708b623840708d9714820e741cc86c9049622542cd8b2f1119290602f886b0b6e011408c845708b206f41008147110a12bc2328c35148222026dcc1f315cd365e5598817029207cc3f088e101fa21f250dc2351436370c4174ab392b225346d2876a9437365c2128ab305762b9c0f987e10f3a36e44448945102e0ba411a845708b2264c19481191b8e12bc43e84bd143621aa559caf50836335c22b8423013e027422d8343068a198c1808303048a05bc2cb81f31565371e4408af51122116c22c8d83112a0db41b78387089610943ce82bb1b7209fc573896b111206f444285b10a02332c296846b162e1ce45a24d97846a1f0c6e1882f1b2e220408f832905ce0ba46e2c315102d365e22b845908b6365c6e0891f1b7e12dc2de86611569370e57a889105e236b41924dc195ea115c04e84590836335c1a38665060604b425b4dbf95ea224422b8423013a116448f84af096e121c0b784eb0989365e11a8457013e027422c845b048a1e7400a821d025a12dc32e86c5068a365c44a4dbd81ca03cc3734af595ea21f26dcc45708b636f257acaf51b72045440b4dbd8aa216ec2cb4dbb8bc62f1a118c0070e4e08c257acaf51b7325144b8882e9b6f01841264db587a212726a5c67713cd2bd640b8af5112a0d7440b8af5112a19c4504888d139a264c2f58235111216ec3094af59a960b3416a844b11ca238457a8d898052112c1c688571326031c0cb88eb841a23aa6a5c38b07220d641ad8d890cd222342d58db5015e190c2f5887d1a9622226dacc5b0896241c63a8c7314ed36ce1dc85689b631094211841b1612116422d8ce306ee1b126d7c45708b2116c5334dad88b2116c1a783671b0222526d5c5011385087e489887c8437115c22d821f043616826b4cd69062536a663b8b649b3f1a2c6cf4da78c8e2d2a6d2c10f0639368e086831c8433152410c4d8988b2106c22d8d889b430bac5ac88e711ee0d5c33e833500520e2c1c680c9041d367e17d809d068e27b418d4c6b859e31aa586cb0d0b4136760ee89069b37038418e4d99806a0a7a6cbc82f1ad70bc46b54d95876615ba6c9c119096d32063358c809b23031c1944d8f859e24b26c6c2e906ba0c926c5c34f071536261a7835119c61b126c3c2f502360ca2533c66d14cd361633084b69aff13b42728018830721144468ced1afe211413782df03060a6430388889aff1ff422d84591b0622542758959102e361432a841b0d1600346bf85df12de15f42df83ca9b0b1ff468a88889b070ddc6c0c6c90d8135fe44285ab1afd33b642285ab0d160c04528889519da22242aa866708ee)) (q (ReplayFast.packedGroup 6 0x191c33c867b064a0ac4293852b091e10c46ce8a76961b0f644ef8119161936b668f80010df20c9c5fa864f1b5938561588324961b19b41958327046a19244dc86af09f2185458644db93be25d44e2866509b536060828d809c27038453a4d9d83923672557caaf0d5d374e2958dd30a4d360618181291b01365e6cb83d4870706ac1c14e038dc21c2408040019a3e2f5c37c86e51c061c3400081249c230ee45114e0f815e23fa492c2fb124938363018017001e1dca705c6071b3d382630a82350b3517265ff844f0b91381e17e82ff0cca196463f83a70cfa12dc27c8cd8879301d41e44e0597ea0c9267bc075032200ec26c8cf6985724246154e038db62fd423e8327018e1242700c80507661fe206fc165180e197406f4dff8b0a1aca6c0c4871b0137f6382870a9bf716243228b4a9bf32a7c3de4df79136207c53d87e89beb03844894df3807a053a6f8c5ff0da61a926f7c34f11e137b643f8da1106537562ab8dd49bd7096411044df89be122a4bfc47912fe288a26dc4db068d37460b18dd09bd32a7c428409f906e221c04f88f69bcf120406384a09bcb08342c54de385c202826f0cd151015377e083810f0035369e6ef8da69bb3014c0858dd89b4f0794050420f9b4e127a04fc02905d60d5c33e8335013e083c1c54ddf80b207c40a44ddd953e22a26edca9f104537660a48c8583ca32126ebc4e512bd375613985dc9ba702bc0ef4dd183ca06426e7c503094534a62728d289b9b029c47f4dcb89da341a6e4c3d10fb9371e40d87e514f6225a6e2c2cf07212bd601e8af495d700440b28aeb0141370e0b881b1032137061c681d51b5d36fe083810f11e21e0a6d8c10b0f1934760e081d10dc932a61778ca88ea31d44396436186c2303a5ffc50118612c962278b248b9314042e48d1d1446149c33c867b07aa10c45ff4daf953e1fb26b4cd69061514fe1d9853f142936b61da848e9b3f1a2c3524d89820a042c3de4d85820a042c3c54d83820a042c3c943c9807613b41e44d8182ca037a6bfc3ed1382012a107c0c9041d35ce1f483f107ae34440254d71807215ea650c00f00323282694c4ed001d3496085804f03e2052a49dc68d1275342e029815299fb1a446034cf7887e13ba676c0e1029133560fe81eb01412e7634785190d751ade029810b1739035e2dd84bd07b2017c4f986b7080e090409480d699a70f0c2bd4ca1802e1e920a6c14d02a604ac02c80a088970d642254c8583e202825fbc00f002e00643bd4bef84e62bb2417c00f105d2f06401860312bd2df631687a2962b181c2be46e98dd20782560c05b1581083e0e4820e95eb016c0504ac183e2054a559c5bb13e9294611a83cf19f9290e34286c70d751e8e2d087a30b31290631485570b41286e30a89918b6e26424eec1191629266e2ff857c930b16dc2d888729307121c333496b801e005c00c878a92bf005c00780190035256e00b8019001e1e2248ec5550ccd243600c8772920b226427587e291f722cc27587ee91af180c27287f6912b038409b4891854e318a446c3ad07e12226181801a910b1ddc2874881990a12b2030c0611afd21f60308d7285830184160486b80c22b0242dc0611ae10a2e030828a908b0184692482f80c2335240bc06119a51ff60308ca0801f0184007401780c2005a380c0610e011f860308a4285b7018416d47c380c2216a00cc061003102fe03080be8ed701844cd465380c2260a309c06112b5116e03088fa88b301844c2445780c2257a050c0610141115603088d688970b341c5441b80ae0f1467b4171832213640b840c180c22bbc00b800f085a2dc205ec0bd0182095206bc3c70749027e1ab838c813b19f45e0406181ae205c516806101ae205c4a2882f108a115c04f809d08b2116c225866305ce19641c08351064a1b1411a88950b42106a225c0d71b89106e5a6888c81b3076c50340d780c2211457a841b01ae20bc66b80d91102112c1a7845506ba22522bcc3ad0809084653889ef0c9e0844249802d18c613de16a8bbc88ab116422d890488970184422838b059a0b544728d8911c1036643e847901b2123c47080fd0fc203dc3e180ff01c20184422838b05a21ff417483ad00c2211457a889108960c9c09184551112181c275857f15ca22142df888d10d6347c4ec4455864e048c08c83ad08ae112c22a83b310d6017c202898d0b7a221444689d9084b0774211c2d5071d036643e80d911c1087e30c85d081b3035c417834f15ea106c66b80fd0fc2301c07680ff00c22114448844b08b2116c06c88950d821b14363866906b20d6c442888d0b560ffc47286f9043e1b6a1ffc1dd1865087e22b8455041608342a682270ed6162c44483d117ee21aa06cc06106ba211206bc061108a23dc473835107160b541668d8880c32bd4448842308b2106c22d80d7069e018444a86851b062944417866b05e2220452387c31566109440b8857023221f423c84f1092207cc070814909ee053204ac46b16f9018606b809f013a1a9c1c280d70d4e0364440821f102e0d3c57a841b19ae215c4c98119046a36bc44685ab0c3a282411d82390d6619142658679034615e408c8daf111a187422c8457095e106c126824f07fe170403084bb00a622141e58b171356177c2be8a611b0901864358045089602543e180610236007460c86e708d2) (ReplayFast.packedGroup 6 0x17fc2bb49d996422124174874f045614fc42089d90dce1b6c3a9872907a6267411e49d98472085c42786510cda0f6423b84ac93af12bc4ef83cf109e26762d38a3888cf210c098899310ae119c2808abb02461acc1588dd288cf215c4c9813108ce26744eb80fd1642258c24b802d1bfd275e3fa82e90fb21c9c6d3884c933b0ba464944679c82212209fc13f060e04c44ec835d0e4a26721fcc72505d20c3407f89d6827f0004098813f0e4a206c233835d06c20fe440f8d7b0c920bd44dc86af1ade13f40ea8c389af70d744cec42506c20c944ce81d519960e3c6d6852e87f30d841ae83f91b3a1f5427e81d5071e30e429786af1b5a35ea233c49906ba1fc470b88f102620d844ce82f508cd2676192899d064d35be32782f30922123c1dd8e0288cf119c24c835d0fe220540988d9d09f22c3454e83270c9235ba61cc38f0a5e0aa461c4dad854a30e254ec38b18220b3c1648a9d0249136e076830c827f0d740988a51027e38ec39284db10011c961ae8a510a0238d446581dd1c5504fe24c8131027e136e39284db13af0d745288d8d18062c845eb81251bfe1c3c11b84250df91ade058852e89b703fc7228962827f1264601811906ba29446c682e9000204c409f805f0d6e275c4028da10fe61a2c26d88070472369e3a78b211bfd1d3e07f8c0a827f0d745288d8d180604fc4eb88051c021fe42da89c70a7e08bc3a7413f86ba294471d8df08003000409f8d85903233b64ac894d1b4a1e4a09fc001027e2ffe557880e97b333b42484aaf92b225346d2878e827f0d74000813f09820f845ff413f97b20c7409f8aae97b30d740008bd90faa0754493838f199638742974bd9897a0004409849917b204c41fc881f0a7e369c4068d850793014c08583c89b4f0d74528867d1ad62d64357820d056236b26c2c69705160e0c3c643f989da2e241fc4bd980022f6426083e106ba2ffe2e4881b1b4623c43f245c986ba14042e48bff0d6626e42c2832497b3000425e8466955f0c5418e810f1c0d2766173864f13830c5c070849088cf0d7423389c112b236fc18e49c191e21f52233c499026205cc233835d17ae27044ce83250c9e0bcc17a848f092200ac6ff49c183ba347c1c782cf0ff12676528899d0922191c71486af0e1e0ac437e499d94a2031c092870b0e1e1c1437e8101056200ac557446786ba294424c832b064e0b9c324864f05e626e43578505056204c46d684911026027e070831680031a5c000809f108e21ec1ae8da1106223c43f1828b0706387c3c9409f800204c404f8843133a210c1748131093212f4420830b0e4221342da83b3044e08bc4e380070db637fc396885706520db45c1823d08ce27041f88585015219024e3c0ed17b11c8630387270fb203f439086d31b3d1c9e27284ed163a1a1c1fcc6d31295027e04f84c100be0f841ae82e90002363452882350d6e271c4b18e450e4e0c1c34b8dc71bda0fe41458d84938f363411a835d14a20f8417480e101fe0fe4393ce350b92232c0ee89d887f3017c18386971b8e37b414583830f1601d401d83f904a51ade2df8da6813f12f424c835d00021a5c0988a7b0e4a29444728e45013e1f746d0882b138e0a2c1c1810b0ee5027e6c68c0304fe0c1c0988727018a03b423e8493075a0ecc6fb809f05161adc3bd4e45860e1a5c00e822f1bee027c14583830ef51c9e106835d14a21d3c00385b50e4e08ca528c45308a21aca4e3c6970fba20ac14583830ee6014c1e4474f86ba1d3c28281c918691d3e092870b0e1e1c3436d874f046e08e41eb86e5138e29a2392cd8d180609fc174855f11ca08341868c1101fe03b409282330e4a1c3a000c2e90262000442387ff06ba0c3460188f111ca031c11182290205000609880011afa210c722899d898221242808abb17fe270c0918e470a02264c3598a510b0a2672723c36d1ba5294628089930d6629442c2884e9c8b12f44208e3f109a390e115853e9c7f39041b6836f10860ba471f8a7b061a0c2c19487d901fe03b4111800711d21cb437284e509da08f42338b1d0b5e14bc2a9899b014e2232720c2e910ae38fe24c8131061a0c2c07f80ed044637fe370870f17ae04924ebc35d05d20e3418681c901fe03b460188e5024a088c4eb4da786ba36341c58235058e0942000c1310fea0d746c68da7097a1fe43fa835d1b1a369c6018df1100a380429f8227045e00026f8c7f514f61f4c3fd8da10fe61a2c27284ed1be22c3a6d3c4c110020f842808bff1bfe1722000c5b509321fec3fa800108ca347c6b940018476000229fc5b50a7d050e0a18da71c7b0b646a84c6b8db631ac37c4e3b86c20e2c16482cf0dca1be453c80ff1aee38e64b68223061538de386812495332a6442b49d193a21ac2712c3451c4a0d2a71ac50106ba336432486790cf60c9446586b30a5a0ac458b4e33878e15fa6fdc61d1bf538c62d983b307d138be62c8c2d0d5d38b635986b10cf63162715c6b30d6218845b38c2c9c5311e423e8124964303b45904e27962e14ba712c1b102dd388e09584ae94a3264c5ff8a510d650e0e345810506060594603834b04e609ac1c1819100f6139400b4e21860605946a280169c3f1394276807513f2003a70ec5051872386e15282a91c332fe41924d9d86ba1acc2298d9c9c2f0774167838e9b3b0d7435889b90d66)))) (q (q (q (ReplayFast.packedGroup 6 0x294448387771c5e38442854e3f8c3a38fa70ec1e50e4e1ed466c8e1c9c9316ec7244e4b8b4616ac2d88e4a8dd3294430e8a090c8218f435986790cf610cc057819b0dd1393e5ab86b11c0f0e341c580ad1c0d23ae11488ea974711e45d14d7781fe35da68bc5e51a2d297e2de8a5e9c5f29447174e0f889a383a2e4c4210b91345e33f8d169bb300246ec40df8606037a52fc4bd14bd2ace2a88ab2883716f420d4e4d8d160d1a36ec1fd0db936c60868db0973b19ac5ce493b8cd224ea520c6691481363e6c78a749c97207c4108e498aa225e2723c05904993916177830c9c3b139c70e4e4183a20e42108c0f7042107966a881e5111e0d7421180f517870e342258dad0266292e5fa83268847108c3938523149607145e14de9839a03c409b41e59aa20794411835d111e300e601838d11c237a447241e59aa21f3c1ae888f0e4e148c1c5838d08960b4416a8da30fda070468e86fd0e1a1cac3b881e50c3a16ac71fca090d660dac324867b064e126c28541e58f9e22ec0f2883b0cfa26d46b582f11c5208f410b865083cb202454981e49c77043c08387bc9c6f1524118442383ae108a6a8c35d0ce23542477c6950f2e1e344d188ee9c6b18243008b1e9c5715dc57e86090c02003a710c5d50ab936b60e28dac8b070e2c1c682d5059a160a706c605161d243600b800f1219216e3fc885b1c1938762708ca09c2f0cfc0c84e07833623fa5d0c1c517412bde3f6810915ed37fe1998df9842a08f26fbc695180d37c627184e91bdb388434980169bd3065c1454ddd825605426e9c2d11849372e05781e09b6304146d84db588f236d26e3c1f502a5133e267847d02c1370623780a09b7f25143dc4d6f859235ba59bcb37071936be0eb8b649b5b075c37c4d5d830a35725a8cd6b16a21aba6d0c7ed130e0c744ac8af795ee1fb2635c03707951c9e35383870e4d2bde08887bc8e4f3684635835d0e4e075c0e28af71497295c35786b116ca0ac4525832495ef03d40738133064e0cac32482f30d5e0ac457b48ed91da01940be4da785fe1dd21f5c3eb07e216bc1eb4da186ba23d46354d9d91ea2072635c3f918d5363e4ac8b7698d700043e4835d084a363c5a38491092e191c23c86af141231ac3e386150f9a0ee41d787cb0f7e15442de8ab49b1f038418e87b69af71a540b389a3068d0fe61fc8d7b108d36363058b1c9af7000453987ba98d71abc63586b09adf32446c74c99993204ea6b4c04504a13546357838b0c6a2732692c47b08fa057a651cd6d194533de34582c10f52257c71089f900ea10a266cc60304e60a62651caef09e1324e1dc849698d7141462c45d1985a24b462c85470ba130ee23c865087f300041fc8c398f922bfe539889887f300041fc87c506ba23d21fcca7901ee0fe2392c67b09fa1ac226dcc111922363c636428b8052215c063872480030004459828b11422bfc42988bf11260ba426d8a7911ca1a745588c110d4203fc3398675086a1c943b38c6d06b20e2435b86f8851700041458aff904a1c864ac894d1b4a1de22e5c5cb15590a2e00088a10002214c45982e90d2e224c4678a7b0fde0c3460888e501fe03b4392834f06b20d4441e8c0711d6202c14587210ef12b0602f83c5007523ae1118c6a8e4b0e2c1c68993015a0a94475472180ea27e437fc4e51b95172e3a583d48b0707040a1436b8c3a30ea000c0011132212c390881d0e4a20d4178867d06ba220c1b58d6b19b21abc23c8507056219442c182170b9608f439487671c221bfa54ecd6d1bad266e2a9899a8e4b0bec4ac894d1a8e006a1b5c35d110604c433e82f11ad626d4357836b0562368c3f3838d066a34740ac8e368e430004425889906ba220c09882e910ae36341c5838d061a0a94056819701fa23fa2e2c5b50b891726301827313f20a64170807c82871be43728ca31ad100060008143153e227a2d9c10d158232d4050446792b207966d2894d0f79050e0008de90286275c0f287251bb9079624c81310b9207946ed831d01c212443278d7a83cb0d746e08a9f0b66300c3d784670232014c08580751a4a079467b45c98e4217220a1c14313ae276653d8bfe93af0754393c35d0719050e6f481430b9336bc6d18dda828736bc39085c90b66119c0048053021601d40a187268b9313041f085c91bb91c9e6d787210b6633dc23345b3953e16ca390c35d153e223c71d88088b67223c6d0883a88cf36041608df88793012c1f843838b6617bc2328afe827f06f461a4001827e33b4000813f108e119c1ae887b0d2e206442b8e351b4204640ea88310fc623043ff83830791119e676889706ba21ec34b813110320ba46d08831180623c408c87e31b020f243ff8a9d018e0c321e4c28b0f26360c004805300ea34940a581e5837a07941c780a1058e354209fc13f17fe04fc421813108ce0dbc1b683c90a022aec6e943c9827e00042338367104e0db41a782e9108604c44eb87f5079203f45908963092e2d1c248802d0c8e192c390884d044e0ee42b38dff0dce23a436d832914ee1ccc3948261047a188c2e843c98d161d643ec8c070e4e1e3c02987d9021601d401d89f907920f142728b1c93af29ec424846702621f6461c884d045621241b6836f05d2210c6e984f90d561aa44ec853f0652210408c89d6987338fc27284ed10822c742df8a398aa6) (ReplayFast.packedGroup 6 0xb4401685670dad13de40a815509ed143607b8cae82f305e4286888f0af3047c0aa89c3148e0cac1c6838b05e60a940e281d703b636a46d6450d82f20554211838d071631d40e281d703b6047c5fc8aab0656113c28682a515e1061634883450d7e1b0433482be82f305e42bc81790cee05541788327064a2f3419a833305060e2c63a869b02360aac10a8415030915e6447828385e205541938325179a0e341c58133054a36b43898a57066a3494248418585061cd20bcc15502f21a447428ce3105a15e20bcc155030a0bec0bc85df0d421fb41c582d110120b04604418582aa20ec41684f682f306140aa81790f5e1fb43b5838b058e242a0bcc1550ff62cdc0aa8e77105e1ea43b5838d071607141638179177920be0aa88f48ff705543fd837f02aa0e341c58c75038a075c16382d1089631cc62d8bad09c6280414c8273105d242e168890b10112ef64858802830b06140aa87ed0ff71f7c27bc38d07160b34735418585f6301c6a7834502aa061427b87591ce609cc3a0878b0cd6141c2bcc42f071a0e2c63a81c518b906160aa838d0716071416888090ff639a20bcce7118ea35ba0b8c0450af105560b884231bd205c42118bbd117e0d3c1a8883d1a020bec0aa8179030a1fba6f4ca73104925ee21f860512f536be2d5858896eb113c2288c3082e329cc0b84b6586a220d2551c46b0a5d2876320852d0c2a26624e5c477166913de17d8aa282e305c427b8b748b8f35b435285d30a0d13de4e586c709ee3a0c23c842306b2047c73b8aab0df2241c3bb8b6503b6232450e813b189e03d4740890f0b8e17344c84b65823e11e45b2850d01ea132c7404ca389da141a4e5c423119e0d3c6f48daf0cb219a41a8811f194635b435284e5138613e436085d30c5e272c5844ca38846233c23c8ca3166a1f5a6f4c423119e0d3c2758daf0cb219a41a8811f155637a427c87d70d820d1415fc5d9057e18ba6d7c423119e0d3c35f84f91555141e216850696eb05c45de8b751045302657b831896eb2ef41a8883b05f6047c1ad835916ea148c4e1831b01c236bc09b4b75977a0d4441d82fb023e22c404f8a1c954739cc604417186a205c24cbc9970cd635b426b84f08a0f005c28342618fda13a4458417182e20d3c5de8e851046206c4cb881d03b6203440a842306b20d6c1c882c705a20b543f8875904c203c43ea8cfd0f1a01d46ab89f90c1608262728b1e82e32ef4742834f128a20ec4198997106a076c4168423070e04c41ac835b07fe03645c387f3058e098407080f106361f5c17f8c7f154601d4049809b041205c2130c08d0e6e1bf43b886e50dde04f45a38b750a1e098461a8003009906160c2831a85ef1c5c17b4b758dfa1dc45a3813d0a1e14b461a890f004a124c323864b16e93a1e168880309da33da742c6850d2220ea73ec4511cf92dfe0cc8b7e9d0706840d289c29cf331d446d4bbd9cf20d641ad8a73102a2ef2740cc7717ea39be73786509cff21fc4964e7d889e39ee618887e9cf30d444a2882d06b20d6c5decc7318ea316c62e8bbd125939de44181db16d505e60e680f102f1261e1608e73130e1de273ac0e10222244c3c54e6b98ea075c0e28e6a9ce7044418c4e718bf61a82737c217065139b634e8647166939ae62d826598e624b210cc265043139a663a8c7318b9399e63a869d0d422ac433984350dc5133e5ad8671111d0bde24884cf02f1097617b825d137537161af8ba11b89382611f82209a8b1a4c7044c6b8d263512221c44318d539960ba84909cc70b043c44e619c72397e07f8229062538e671c88e89cbb108c3e28ced103221ec601c35d1805396e3438bf69cb3368c72bc9450fad395641083d91035394e1d98a229ca3004400487a49c9f323444f4e4b864a0c9c11d823914a938fe40382c11bda1e2270bc9590f2538262eb834a9bab17fc3fb4c9585e2291a632cc9518c917a62fd85e914ed35d60378d719c2e2be263dc54b0b0d2fe608f8bf8986f0b045ea8a7493a319f44e889b497f331ec5234bc3859a2e8226fc31d062a0bf45ea417b823e137c704832a82c305840bd4b938096089c6ba4b718cca0c5a211c08306ba108c07a8a511785108e21180828e371dbc374c6ef0099137e5fc8a4681bb037426f4507801e00645b841e19ae22bf2041c08303ca0d7439385230a0e13ac3ef87d70cfa393a041c72703ca13ac0f2835d0a0e23043e980830b5616c43f58e490fd1020e39381e506ba141c46087d301060b1c27384e119b22c1a041c72703ca0d7428388c10fa61f7c291838f169a1ba43f58e490fd22d1404185230dd21fac5a6868b186e383c2ef86410c2a139c2708dd5160d020e041862103c21abc31e871b0cf62e4a61bcb4d1c1e190a5a6c19716ba192419345078a0e0d741c6844b169a30dc53d880c969b0d745288d1d0e562d346ff4c37986e1ee270ec10f18fd37fe178867d1bfe35aa0cfc19f033a26e4193450794f6141a708c20d046136ce410859f102517264fc80350b912c361dc85ed19a1141e1ae838b071a0b1c16881c10a0e387231ace4b0fe1141e0f282d1059a0b5439389450fe2392c5288523120e1ddc71f88211c92207c28386b10d6638b432286351b65141e2918e110a0e19ec31b86ae8a0f13e42918a51120e1ddc71f88211c22141c40d890909762c3471888129c23)) (q (ReplayFast.packedGroup 6 0x391c22b4de9814e0fba448c7ad0c0622446f44e99828a2084539889c91230b043d688909d0b07cc02f84bd02a536ee3728dbb1259398e07f89bf937e00b41894e3f9c7232426ddc85b169135ee11e89929abf30d45a6c199169932361d1839d05c6115a5fec1050216398a5eec4f90af128b622b80a113db058c72649318b6a3182453c05304ad2246037807500f6115c3c48e95180d219e175833881530c34176831303b604dc09e838d07220684054802311211d7640387ad00ea01bc03d8e3f0ed635ea378c6f10f0d051644e8145109e055474e45798cfa24c222dc67108d636ea0f0c2fb10cd03360ac80cc837f04740df8136828b06240a241b9863a0c5433181e0828b116c45a89591d3a05141a787ad062a0c74173866505fe1e2469180310b7e0f745238327064a229c08c8235096e09340dc886a88b73a740a2834f0eba22ec22d88071d3222742bc88af0d9a139c4f686a509c2180c4ad49ed8d121a1c4ad457981e2073c09e8491008a193c5fe832488b73a7422d875d117605141a785790d9216c445e8e99039e14ac464852f199614142358e2f0c4b316469745799d3a116c3ae88bb028a0d3c2bc866f0d121a1c3458a3b12b620e427682f10fd6073c1b486248af3116c3ae88bb1ada15e42158e9911db148c0b984f08af31d7445d827f0d4a35b42af860e88b71d7445d8145115e1b3422d82fb0d1629d41ba8d9f1ada27b42708d4512b5116e3ae88af145a1fac74e8145069e1eb441c8579037a116c1508379117a222c44e80f104ba23b22bcc75d115e28b43f588bb0d9a3a740a287ad07460b1c15b857906f621aa2bcc8af0d9a0d3c1c2819309ce138444e895b01e21a1c35285df0af2019459fc1cb02f928b627588ba8ebb05143ae89e692e725c441c475d8cee19c441c83771179189633e86b10a0a13f44dd852f04be2c5a0a2ce9d028a3a6444e8ead037a222c4b988af167e12641f3c0f1027a04dc24b8b4714ae14ac51f83e7015604740128431077e1d0c3ae86f70db2143c1b6862492e71eb422d8ea512cf0b741cd41898cb20c520a2c7ad1d5a06241cb88450fd6227443581ef115e05143e680f105be201c2f78a2d167e1e6445d89971d0a22f20c4c89d073606244038aa11d5622ea0c4cead0f5a06243fe87eb113a05143e680f1037a04f4022894712b209120c4c39b028a3ab4049809b063a259c4038189040a1b3436588bb191a22f20c4c1730312357c5ee4967828a3ab474d809b0126081436686cb117625cc45e41459d5a1eb466a82dd063a043c083814512ce1e22757c66b0d793ab644e839d07323aac45d82df17853aae36486cd117a22bc7428e9d9d3a1f32754c1c30a553a164458ea908ca11ac2318e9901e2073c24b8a57168e04f409b8025023a316474286ae9d5328fc74c4ea78cde1a72752c6cd0d9622ec54f88bc9d47043c61f84029d3f20e4427888b1d3e0bac185830d06a23a86608828a9d3f208474ec94d12b20c7408787889967222c0cac67706a20bc4517838d064a0ccc0ca82a5015a32cc6fc4e9b82e63a664ac8bdd06393a5e0b38e3e9d2b1a54349895a94733a542d18a389d2b13b4272895a97872a84403435f86be0e345e1838a9c8b03947224e79964239e2662c05f0b7a094a648cc911ce23312288c485095a144428c80009c6716fc719421f8cfa097c10f4e9385d619f43284129890e04a42594e9187460e6c0fe8456960719f419a89bb02ae05645814e8f8bbe15da746c329064a06840924e6986d200a47344e8b86d200a41b38e69936a35ac4dd86af018e08345894e41889631cc720835b1cd1390662d8c7518e624b462e8e4097e31a345f84d8d9b1a1fd24e8c36713a13a2633b86509b1b180c6c64b0181ea2c02743cb8b09da1f62742c36d121d034606883469d071a4c3334e7788461f126e6c1991b9937ae1788325066608d46f54e6b8c7a190c30f8e0e98f7185c63d4e6998ea0e2c1c681c118b937ce0358dc29bd309cc16d829a9b5b1ff41358d629a6719a469943f994761a141fc4da984f20d121b4c36906660ab43574d9d883e10ac3074d9788f2270c24e81211b2d35d624f849d02462c926b7c03f1be52df61218b7c9a4b17dc3504ce386ca32960d1885698130f442d7858a88c311842348e2e97370d6c5cd4beb86b20b241c54bbd93e220c25d6c155113e2a843ff4b37869e230246bc4ed11ae1a9255cc60115712bc62f5889a948703bc69f4987847223a2485c20d0dad216e1178ca4905f044408487788ff704445f545798b6215e23d4c023009915e63218d5b19a22dcc2bc476189d2138c2164455814211541708d748af31d841dd846d064a2fd43b142838bde356a0e2c239046105e6028803a82ab108c0bc8155104a224c0e24155884605e444981550af207343f78283071620f417d82d1130e202a39ac2a5071513de3fc860b10b505e60bc81cd0af105e653981788423200c43888ad0456287a0bcc21102f213da2bcc155071905e610887d509d605e2108c15504222cdc108815511ea05540bc8883050620d42728e8707150bbe0d583808423108c0bc86c709d61f7c467857905061f943eb84e10cd6145417d85c7148505e60bc82ef1046223c0e2c15507160b341c681c5042113de0aa8d9c85df05e40aa84f701ee29c41c5864905da0bbc4f789bf0d36) (ReplayFast.packedGroup 6 0x116e1fa8013001200443c78099012e023c1a783510e7a13b422d84e50859116e139818183020d0a1facab7003d0c86004801100261e0c00f81e103e600f401f8267957a05220f0c1f3007a004c01f8db10291027e020803d128d007e04b808f0132007c178873d00260024008809f0ef21a4426187a70cd60ba43cb864f0c920b9c72888210f26055459a879b0f0607841bb8d4f04ce12942e3883884cf193c59a864905ce002400880130f06199c2ed842d09da20e204fc097011e026400f82f505e6193c32480131ca20024008801b013e3554358836f06422274574826701ea250a133c099012e023c09c80250926250a04fc097011e02644a184c300260024008801b003e0ba43cb82e70f4e394441084c5013e05543cd850504cd007e0098e51001200443c9801f14e21e5a00fc0130012004400d8793003e130c3d38043007e0fd43d7852b0a5e13e422d87790cd612dc33284771381116e4e684fd0a0a10cc22d43f580260024008801b1ca21e4c41084c5003e130c38e894102aa1e6c3d3803f0a5614bc27c85c709fa19f404e861507ea269c30e812687eb359c02087a10cc211dc32b83f50922123c328812701ea10c452d45c78f4e010c0098009007e00443bc88cf0cd61b2447184b70d7619942e3471d80260024008801b1ca21e4c0aa879b1042131400f84c30f4e14ac27c87370e3a1ec239bc68b0cd61b244ab471d82aa1e6c2828e1304ce1e9a099c66b096d007e00f84c51041007e0098e51003e04cc00480110036076c3cd81c709861e9c3c98267808200f4126803d0082251c3ca8b47058e099c12985bd0b7e049c3d585ef125d099e02085b10b561eac4f987ac803f20841938329098a004c0048011003639440ec81c7055e0d3c0ed879b037a026404b808f07c21e4c39f87af11761cf438e8797003e384c09c401f8f42023439b86f70dd6010401e804d128e000c011801f0f2a0e6416382668e3b1e8437b86eb0dfa1c7454581390f52258a45dc013002200244da87790d920e7239fc971038e1e840ec82af03b62a7c39f44c390421264261475187aa1d4411e48b58b621902457c9470ee922760ec8c9890eb2b7c01685689043208443a48398d3a1eba410c0131042394400480110036025c021803f107222bc3d384af113a03840218013001200446208d610f2522be07080130012004469f891317aa1e0a43ac0131042394404b8043007e21d43d384af115e1e5c45a889d8cd6227245ac0430026002401f801109661e4c23b8c54915f010c01f84af012e22743358b7109652276269852090eb026404b808f10ea250a448c0f3181521d600988211ca2047c00480110036023c021803d167a05544898aab08f2288c3c1879b0a02140c1d6877910ea1ebc4d484ed09ca10b42ff8ad30f56100c1d9879e90eb05543d089b1064e0ca41578be70e7e03d43d083630cee3a0437c484f823a071c09b4839957a1e5a410c013002200243c9801b007a00fc0a88d6f037a0384021803f122624ac29548078f5a16ec63347cd965e049a279c01300120044132c4230f25051600c827c80a301441284127828a13cc13288af113a049c427820110421eb43e688bb0d9a1fac43a88388fd73a441ce82e508ad1f360a28821113a049c08a4789964238fa093c12710721f3465988ba88ab0c3407f80ed1c7d049e22a8807166e227421188bd0fd6049c13288af09c613a44ad41278d22099427981310f9a22ec1c387eb02e611544038cf911222b2402f88af097e168c3d68789020a05946c08303131a0f7c1a68127081209dc6e047898d221fac45a84f302161e244b9c3011b5122d613284f302621f3445d83870fd605cc22a880719f22244564805f115e12fc6e348918be62304445c3910c7a190c0cc82b31c1d115613288af09e61fac3d68bfd058237c43c480751ba2138c274889d08463a5400788bd04e6222c2998455068a196436285d30c56378c14d488b8fd6099445782c11be21e2403a84e9113a108c45e84e3001e09cc22a8371053911563f58265115e13cc5fe82c11be21e2403a889d084622f46e887ad06fa11523f5c7eb0f9a22ec4458e408f9b0514410889d05d20994457814510421f34186487591ee1f3607e84eb0fd51d76523811f06520d8c11e44f3913a1f340a28a7310410a5633e8e8a84cb3a643e68523028a208413288bb052a22d444e88c514f229ec3f583f709ca13b4403895b0c0613cc0008e9f04e61d7414e44f3900e051441082df1b72224464e834f10721b2417588bd061619f473443f7920208ac2f78914852b099445d81451042227453d87eb09ca13b44ad85ff0aa60a545068874852b099445d81451042227453d87eb09ca13b44ad8e99147229e407f846514520a541d6899a852b0fc451180a71ae509964b98bc30d2e3a643e685231c8e000413284f3088a09fc29187ad05822ff43ae8e3d1ba2091464280a103220b8402c86c315f23a5c128847107ee0a52132cc8b1d321f34723884f00be21d44458a290d3a07740e486750ce6112c1324c8b9c8e3a643e685230002213c34b888b1d361b5474e85a30b7e21d42328a290d3a347c0e486a118b619d42f88c8b125a1904159838a9d3b148c3d6896f04ae15fc170843f0ed6135c2774e9b94c622d2723ce990f9a2b3c16f87ad053209ac66a8ae70f3a))) (q (q (ReplayFast.packedGroup 6 0x215216dc00105b51076000841c8f8700043e140bf800202fa3b5c0010ed5194e0008652904300044f0470380021c0a22cc00108b1115e0008456814300040504807800221aa3e6c24107b91ec6000844500ea058c3f0829e8f5f14145ae852a8f5b03bc5cc47ab8f4a05543c947a9910212ca2c0c58116550afe2c082be824f2df409347a79a66049a3d1ccc5024d1e862c08b388f3f25ec09347558eaa049a3cecb51024d05ee0bd81268f37348409347978b0238823cace49024d035e06b81268f23248c093478997de049a3b0c93b024d1cfe52081268e7b25dc093473794be049a38fcab3024d1c763d181268837106c09346b793be049a336c9a7024d19a654981268c5f2464093459f8b3e049a316cc13024d18a665d81268c47160461145cf956a049a2e3cb2d024d170656281268b7b2d0c09345bb975e049a2dccaed024d168657d81268b3b2a94093459b95ca049a2ccca83024d165e4fb81268b2b27cc093459392ea049a121c243024d0906120812687b30f6409345918c5a049a2c7c629024d15762c981268ab3156409345578b22049a2a8c669024d14de336812689e716ec09344c38b7a049a252c5b9024d116e2c0879c885b160431742458b0209121efc5a1024d0f762cd812682671664093409f8b3a049a04cc597024d025e2c088c4811f165409340438b1e049a020c5810ab900fe2ab8126807b154409340138b020f7a008c5810b8100262c083dc8003000421687610266027c3cb87a10012300c3d84009813e1e5c00080430026002401f8011007a1e9c28a8793095e29cc25d8790807b010c0208a41024e026404b808f007a250c04f879705d20c34070830b085a05cc09980010a461e845398ae30f3e36d41e885af03360a2c1ac8dcd1c1e0fba01ec13307220b1c020803d049910b604f87970132025c0478013001200443c18a7b12850fd616f839e864311a432041338f36027c3cb82e9000200f40098009007e004418680e106421e0c0fd81330f250c8604c8097011e03f44a1420791ce23dc0f1c28b10ae057e0cb838c826729cc0a48790813f023c04c809712860004021803f013e1e9c09981550f2212ec257851509e61ec2099c001013e1e9c09980e102be29d40098009002225042bc8367013a13e430a87cd0086010401f8a6682bf1e9c0218013001200fc00887790a2a19ac5b884b68267002400880130002027c3d3815f0ef21454099849082bf1e6c00480110026081c3c18001013e1e9c1908e5114ae057c1fa84eb069e1ebc5488bc500021e9c021803f09f212bc25c879f0a461e8452b86af16c21db43b887770e3e10b40f186fd027a0ac40238e04885b1dbc3a6876d00021e9c021803f09f212bc25c879f0c2a2d1c3d08049027a02bc1f583af07661d9c3d58623100d057e00085230f42295c3d38043007e0bc45e689b51ad615e41b3809d16c2046c27c8b4705621dbc3b68771095e1d3438986fd0972057c3cf833b0092173c09e8767015e0ebc1f543f5840e000452b86a7001200440098783013e1e9c04c8097011e010c020803f0e7a31fc27587af085a12bc25c879f07ea116c3d6866d096e198432e85a11aca0d1222dcb470002148c3d085af141218745da81a506da2d843b687710ece1bf42f184690c7510b6103800114ae002400880130f0607ec04f87a709f21ab41fa879f073a12e4021803d007e14dc201861d075a1eb4249847712e90fd652b86ad0c2a027c3d38043008218743d688d50f5617ac6ad42078002027c3d38321040e002463f801102e6044c18b4321807a00fc25d8938840f027c3d38001008600fc4b887af07ea15e427c8207097612ba103c001013e25c43d783f50d9a1e9c2918041007a004c00480111ca2081c25c879f064222ba1fac7a70026002400887790a2a171a190c0f1179a0d9c4da857904ba046c5b0876f160223a2103c043007e32042578bdd0f61027e00980090022027c3c78423040e1ebc04f8013002200243c780010ef2233c36386a51ada1384489842d01c2180c3ca88c31aa5081e004897103c331fc18a409f813e004c00480110f06126473a831c813f2cf43c88001040200f401f8df502910006009801100121e4c04f800114f61e5a000c0010012027c0b983150cb2199463f89710f5e081c0f087a6840f004c0088009008600fc25b84f90af21de44d48519088a13c20f0c013001200443c9801f9b36244a000c013002200243c9801b013e05cc00f8097011e00f401f878f0002081c49384f917b204ce021803f08ee11e409987a6813f004c00880090f26007c3c183f503c20c843d787a11cc61e2404f877487eb004c004801100360c843d787a10f1e0fd41ac835b08b61a7463a86a10ce610d4636892d07121ada22dc0130012004438e43f580260024008801b06421e4c00f813107ea116c1938737094a00ac26147378026002400883210f5e1c76558879289872b2c3d744a58f5e2b2c3d781310f42031c0808e670e11116e32782f305ea1244247802b1c050fd6009801100121e3c3d082e9061a3a841854321801200440098783003e0c8455e8db086430c8400980090022006c3c787830f26026404b808f0f420fd40de845b0f2a0e341a8835906b61cf453a879705d22c84475830a88b70fd40de8013001200443c78041007a116c1c782c70499) (ReplayFast.packedGroup 6 0x251440e412985160fb442583f905be30e445781eb110207f41ca826b06860fe413583ed109604a416f8449001627aa145c3ed10960fe409487e705be1b3c457828a8d9f0fb442583f905be1b3c1cc475d8a6e0f6462046cf87da212c00d86970d9d04a61fc83ed10960b7c0b9875d106a21c4094839890e30fe43fe88c502fe38f2401c00b021601d46e143ed913221c42ef801b10062074590888318b631d46398a25105222b4386874707da2a6c34e89b101fe191418588db041a3a3451183ad077e30242cd48718d42006a414c5eb10b6330a401c9451005057e17488e5061a057c193480380361fae4b888348f9309cc300829c8ebb25c400d47278c2a0f7a38fc5bf13f918be261862e8e3309e421445bb84ee0282257c43f0876102a24dc55507550fe64018aa1003504a63f3845703ee01bc6b887e70582006c1c38bb7103a045444c40cd807a199a01ac3d90251006e01a801b103a2564066831c806b00d442587c907db055444c421f859a0d641c74035803620744ac83ed006a033600d8ddf103900d600d881d12b222641f68bb702e61f2401a88ad062a196433282ff0226348c27985bf10e2131400487a9157e228a01ac01b103a25641f68bb702e600d42ef85ef10060b7c18a8d9905fe044a01ac01b103a22c44ac87c90b6222641f68bb702e603841c3888319a20ee41dd8945062a20d4173865f05fe2d1c0898031006a03345e4856b043e0894401894705be0a7c30189ff052d087e44c87c9019a05cc458801b11061b6c46d82310e52295c12f821f1a2e1d7419988b3127e228c1a7899687db006c18e881c872f0974581428b85d229ac3e4425586da18845468992848f04f409c81cb14a9081e5ab81a99ad626d411e811b16c504ce1aa81c10719006e47081331162006c0d483f90d4906a644c80fd0fce04cc4258727116622c400d83f9035222b41238835040e200c54e8b3706e1081e10388b0848f284440182078c06182c6eb41a98bfe081a096c12d036a06a41cf421d88ae0d1a099caff003622c43e4821d100e07ac000883505ca0e1c22c8132843b226464e895a826722cc67a8132842308d41ef420789da375a0f1c2eb01fe03f40768b11160a0cea00dc01b1871037635185ba803722c406e884b0d9224fc44c81330c3a027441a868b0036078c425824d00b2115c1cc81f312b5006e30e809d106a0ba411a845b137a0c94456834f00360d120f1c61d013a20d444c82df05ca0b744018d15115a006c46a895a828f0d3c0a0c11910ad006e332865905ce18742d5809d106a0c04181801b028208d46fd83290b1a13e424d8119079e12dc451414180a6198c4fa824d0b7e0b1c1cb88070c7a177c2be80390292054c09584c08267212c44c81410cc6196409984f3028e27d43c88615013a078a0a3c4f30cc608d410e82431102051c02f805315f9051e1738d6b065220d408c83030292348c00d413385ce212c45685b1026608d41218325065222041a7811907322b9c1238803029217bc11580e1105104ce45685b10cb2198c103805f0986051c12a813310060b1c30a8c24840f22b42d8884b10e208441d9814700a60a2c0f1c835060222220a3c94710950506103884b03c622b40a08235048622044c9834f15ce0fdc4014141840e078c456884b11321e8c43883b3051620d4345821105be09340a3805902821faa108c8ad100617bc108414787660934022805907da115c1e78399068e07cc0a389c50fce12bc50b88a285172d5c5088579136a200c67182df049a01141f683f1093611a448441e3913200f427981e305161c7c57e428b8f2a08d46b58993106a0d3c3458345057617fc2cb41e389e6078a103c8990b4616dc2d88871115a078e425805f0f2a29ec47087e701c226dc74281490e7a33940d783c700fd037644c88b102aa1c9c3e488b3119e081c2a881e3115a00f43ca8803051616dc43880d711820d3c38c866701ba39345b247198e7a165c22083c70bfe2d94435895e85170b440aa88c107222c840cc828b05ce0c3418580ff01fa088c2cb8a8f0bbe1c646e5864285171c9c45981550516256e53d87e685172304168839103320d3c01e888302e613cc2ce8b650896393447f8163014602820f1c899040e22c439388b30b6229ec1fb87e709da0a2c0f1880305820c0c00d84e5001e2f043c4428b91621c9c2d883f7100629ec3f388b30aa2233c0f186a309ca1e2465142079162226410388ad1a2a200c14581e3906a23dc473888316ca078a145c8b114f6256c3f34207840e200c16883911182066444c81550b56220c53d8e6b0bea17943f38b2109da13944af88e101fe2394111899b11b60eb45df42079132220c53d87e712b620d45b2820682bf057c145495b89da139467b4957823e26d24a1c04914d1250647188af03d61f8249dc30104ea382249cc2e50d8524ae00a826f05823892306c27f0c19248e40383989233215c08c86dc8fd7115c573400180021faa471c001191923560008a2c918b00046d648bd8002321245dc00113a122be0008e908b6700042d940d78002035a44ec00113c522060008cd4829b00040a6487d800221f2422c00110891ff600087fc907f000441f486b8002268a3f0c0010fc10e9600083a4875700041d544278002109a42ac00112c910a60008428875300041d448398002)) (q (ReplayFast.packedGroup 6 0x19c4504499789c2139c132495f91fa257c27849958d261a543fb44dd89ba14824c6c971128a20f24bdc0fd092d25de059824c92eb1d1c372496597e601324afc8190fee0bec18c84a39aba2f52023c3d108ca311425084a3008e120428188e90cdd057e30a8098810b02140af4455810a11521cbc085072d091e042824686bf02141af495b810a39021f3c08507cd06560428194927302146dd4935810a39e2496c0851921243e0428b4e920f02146e645e9810a17a246dc08511b523fe0428e4a8b0702142c148eb810a2e8246ac0851c0d050e04281429167021447545d1810a174226dc08509b522b60428c2c914702145e441df810a077a44cc0851a39224e04288fe911f02145d14887810a333a39cc0850e710d4e042835290ff0214678487b810a3172438c085185d21a60428c62909702145f64843810a3062416c085172120760428b28902b02145f047eb810a2e0a3e0c08516a51e76042892c8833021420c46d9810a1b62371c0850dc51d9e04287668f13021453b4741810a241a37ec0850df91be604286f8811b021404646f7810a1bda372c085144919be04286e48b67021452d44f5810a2972267c08514a91276042890e862303dc188445194761a24343868b0cb6114400b8019001e2c241d2857b19ea13ca228c65b0c0a10fc2be444f99c211363f18a710f65106e67a883084cb2c7400b8019001e099220ac5bf0ee5104e2378402881b01bc22b42338f6a05543fa41478c3e0b2c32040d78a1e022e042876f0eda1d343b383d318f5022636489a907360e7416e87030f421b02042cbb3089e114443d8e7b046619bc042874110d1021620a8413081a022c0448085089a2ea406b88430f12224c20d8147102a21ec0aa87c100be12e411985bf126e095c15a82450b660bf42aa8ba70af60f0c27a40d78972035c11986d1093a194c267449d81ae08cc447849d112619ac75386be8da311bc101801a8837106c3f545a1897212b2229c3d90972100220dc41b0f3a21a220dc4a5082a104c206808b011202142298e7f0a6e0f642ca8241176612e424e88930b4214542568485090e0ea420d887088a72dd443d40d784662ecc06b86cb099d035e42182330e8221a43688415010a022c044840d082621ec5ba8e7f02aa1f042268ba908a6113c06b85ab0b1a08d449b474190f61054209840d01160224042874117521e762db879c8fd7221c226c233111e114c22685eb1095133e26788928cdf223c28a866e8f3b114c227844d17960fa4527863a8cdf1e74449449d899e08ce1198bb3093a19bc44986850cd61b1c28a86bf0d760b143d086a48cdf19bc3c488428cdf08cc0a3881511322ecc366849d112628ec4d485151166174c49a449d846621fc3378451089e1272337c5ab046719bc4498685046621a43f5866f11262ecc36347eb8fd61a923a0c44f089a38c2337c23310d219bc40e8315102919be40e881508a60bec04e882c846719bc11988148cdf19bc26187408cdf19bc42185510f12224a3a0c74110f619bc21188428e8319bc421887b02aa1f043a084bd1cf915662ac824110691d06337884310f605543e08893082a104c206808b01120214451831505fe0bf43a0805516ea39fc1ec84ad0b42101c28c83c510e1228e33283148cdf2ecc45688a30cde22ce6b684e110e1228e45686870d4a177c4518bb09163145435d48ad97661b32451c233102a1054209840d0116022404285b117520c544ac803d05fe1c7c3a0489988a2114c356867d128a20b21f3c1cf07cd22261b38dfe86d319f41b446d5870e045201ac4bd0069148e0fe89388983148c26044c58a461312102c523040913c629184f089df148c27746d38a461b4a2a0c5230da911d6291847488e3148c23845218a46148228fc5230a3d006e2a0801a83ff07fc00d42038406006a0f4c1e9003507b60f6801a83df07bc00d44e389c6006a270c4e1003514f629e801a8403080400d44bb8976006a25cc4b9003512fe25f801a8a7314e400d446f88de006a29ac535003514c6298801a8a2f145c00d45138a26006a28ac515003514ce299801a89d313a400d44e789ce006a0fac1f5003507e60fc801a89d713ac00d453b8a76006a363c6c700351b2e365801a83f707ec00d46cd8d9a006a3e1c09b01221f0a441c445182d19be22884530cde1a1435688928fbf18142de4233846621ec2758a7b0fbd21c600c8017001e1d02425c5b10c7520d629b83d9013d20762db81471762177c43d844f089a0fa41d683b30b36221a3f5c5df0b6e2ec23cec45108a634623bfc34f14fd1b3e08f84a2893b127432586ce828f051c119cbb30035051e3ce85450a9a19143268453089a16ac0a388430c8218ec1688415081a0c2c186802904661c8c3bf869d0bf9051e0a387c10f3a1934538887a8fcf238418580290465051e10087e711261b2c3ce8545110e051c04d851706f61b041d085810f421a3435f899510fe1134530896f075a16fc5408868828f1fac0a387e711261e7432687eb0ca61d6c36e47eb900e0e823f3c79d0c8a2d6a3cec5ab0d9d1e261ae8a508d9f113c229858687f3180c3c443ed86ce1e721b0cb2508fd02a60ed839111ea0a9c1b08b6b1b8a076c1c882cf16d602a40798c64872b0d9c6f542db8d3e15f2145c2db052d04a617082d90141006e00d87eb0252) (q (ReplayFast.packedGroup 6 0x7b40504a7782aa39744674a6b83fe29a6237801a85930b3c164866e94cf1a440828c070ed60df41bf81f115d5282e11a8899823229ba1f2c8e91131020e04187b3023e299c3ea885706de0db43f1811f08f2282c07b8aad12c604e409b802d07ca029c24e4a6781061ecc08f89b51cad020e04187d514bf25344ac8da50f05297625f8ac28107020c3f68a5d1aa21f6252ec6d50fc5020e0c189050262060c23c80830fb2080436680010fae33d44da8d6b1d262d5c0908217092208f407f8b6294b705ac1a144818902048424f4a518ee2294252ac95d073929460ef852a949f1d34372421b85ba2202107cc310ee22c920c1c20f04360db41b785010ee2060a068c0d301a1280618e8945062a38743dc47718ee214aa4c1c03d0aed060e2808ceb164a35d423f8c210c32060a107c21b0a02083c2d583231bf5231672c87b31b1e1ee244ec94510751ec66ec83a48ee302bc29346e38dc61dc2390c2ff130502e605c80b308091036181821d02d20282145c3b911b5063e160818f084210ac1398ded0ef201d4145418f8f62231450084451a0e063c44e840d0321063e3d888c5070e063c3904a0197b6115c16f8a008f63059c68382c102ca1ec43bc4a018582280414f829900ea09cc3bc8df71a0d29062678c790df11ea633282ff0f511dfe42d83128e430b040c8882f104a1dfc68384ed0e411dfe2728721917e045445045d188421742229c8a10e421f442298cf3128a1fbc41e877f01e205544298971117e1b344c6cd3f07cd1dfe39087d119e61fbc3bf80f1117211443528d6d0bfe341c48983e709c1114e229877f931a22fa229c7210fa205544298cf30fde03c452788cf0d4a177c52083b310f20eec1dc8d67168e1244451864f08a6168c261856b111e0894106880b0efe0c92229c7210fa2233c5278a41076621e467987ef01e2244c455849108ee35b44ac83ad08a60c7418a80d30ef200c462982570a630ad412244538a6e0f6452884b908a614c42564a5189e2073c2698d93026d293e52083b310f20ee41d687210fa20554429898d117e1b3467985b10fde03c469f81cf147e06fc5a388ab027a14ac22e80d707b201142618404840b25841024a418e421f4467987ef01e2125a51cc5b513ef0ecc51349f5891e125c23d847d01f62b5411288da92371fbc4ad885291d724b45908e608873102421c8406912b20c412f8633862e20621c2c85b11d630cc337431786a2021212fc6330ffe056c044884719da1f143198cfb170e27dc3f18633123602260448a39113e11446b686a50bfe1fdc26c84d313ea097c680839b106216043608cf51141097e0448a39113e114435285ff0ed235b43fb84e50fc633b43e281cf13ea251412f83a303560814049842d070a188c5ce8659062e225a12fc94510620d3c4fa825f165e228218bc11f112a0c5a51cc6330ffe25145de4a3783f202824fbc173120927d604489f5007a13cc39e8afd00720c724fac9f30111246e4238cfb123527ce4fa831491ff13a43fb476989c2139c3fb450b814623fa241c4e1098a2b1a044c089128a20c20adcaa1113d022604484830df6056c1b4c37b0ca6201c10183a282b71bec178834f114219f467687c5148e2f341b48b2f0d620bc433e8889066a1cb426687690a1505660ac815b11b51bee1cd839d03de201a241c089108e120c67687c50c6624145d644838c661ffc51b89d0811333b4044425f86f6201a044c89b0c661ffc3e2825f0fc6036442389f1113e022424188a1147626a46b6860f0a56174c27c86c10ca607dc34444838c661ffc2d88b5716b219f42f782f106ce15e459889b514120c9427e811b103a0b4c37e808d0df61cb442e823c811318cc3ff889b0f8a036442389f1113e071c0ec80890cfa2d5c046866f0e5a0bc41b38579166226d4504832509fa046c11e848310b902260de8633114228ec4d48d6d0c1e1a2404487608d130dec40383a284bf1f1431987ff147a073c4238173113616c431987ff13e2227c12f88a1147626a46b6860f0ba310ac278425f919217bc5ac8b571996207416985d104be1e72319c945106227cc2ef89f7113e1a94343868908a228ec3fb889b09da139c3f185e119da1f140e78b5916ae18cc7134a2d86aa303a4fbc9f713e6177c57884df0fc6256c42382df0fc6256c4238299053e116c51680b3128d28b63ed8a258afa285e331831493ef25144188195108e27cc2ef89f6941b098c399872b1bf127de53f82df13820e8a4f9c945106227cc46c889e93830a7c14c80b5035627024f9c9a70d4a114444d85b1134e1a9451d86870d121fdc27384ed0fc6111c4a2883119da1f140e78b5916ae332c40e82c7053d269e4a2883113e6227c303860b0c06226c3fb84c70d12235c27087e313ee168c67687c5039e28a4464852f0a5611ac5068b49179e00b44b289a7027927de4f9889f0c16180c3fb868911ae1f8c2708945106233b44fb4a0d979a0bc458b86e316ae0d8c3b88a470a1d27de3e281cf11e6211c4b489a7168127d633182ff05fa1c7c3c949f3928a27ae46c883093c725343c949e183de080c05049df9476252a4e8cced0f89271601e84f3126e27d457e4719869e0d9c4188d4f180e0d1438c87f693830af405049b78cd6145435f49b180ba09424d3c0e101de0c7440c48e391c60e6c10184569347) (ReplayFast.packedGroup 6 0x14dc1ec87a906291e9e18380030fea169c2a286fb069e2b7c2b4802d062a0b9c193832502360712383c0030fea1b3427386a509c21a1c58746f180061fd43668a1d08a21a9223ac4750f69120625f820102a511d618e8315021e2c1220bc1cf14510f260f78821073506ce0d9851e8713026c1bc8eaf15161b02119c643042f074c0e187388007000c55b8808805f29ac3b54003800600bc03387ff0e0e1fcc4a287f114f613943e9402f8ffe1e9c00185df0846055440285b113aa00bc50f8d5b0b522a9c1d9846500520b345e783f10c76189c378804a805f00bc21787a70006177c40285b113aa1c1c3f987ff042e105c2a382330c7a1cfc2e6861b15ca24e456a4233900a1ffc2d880030bbe085c5e783bb16921c1c3f989450fe2089c1198b210db508ce16682170ff2000c01784410f4e177c40285b113aa1ffc1c382330e961be4465880107a631ec39b4217800600bc21787a70bbe20142d889d50ffe1c1c3f983c9059a25143f882e90e9e0e2410b8b390df1085e17487670a5611ec5a384cb01da35dc328821704310f26017842f0f4e000c2ef88050b6227543ff84230e0e18f423a87f105d21d3c39f87750df21d0424087530f0e0f24313477586b2385239fc1c906b60e3a240c2b105d21d9c5a38b391aee1d0459b44758e0e25143f9402f900a000c6ce87ff0f4e1c1c2ef842310162c3c2e185d30baa00bc23a88010e7e08d424087f90e0b130c2e744818b62275450f8d5b154e0ecc01482f5059a15a410c8e3688eb394c511817f88f216c44ea83b9077605fc10f8359059a18f432182b10a4a0c941798d9682ff313c6ba402f8b861e9c00185df0b6227543ff81550b522d0456f854510ea15a41d683b9005e20044658c4f0f3a1be4337892709022d1c382885b020100be3fc8b410f4e000c2ef89d5093200bc2c583d30e961d4c5fa874106b60c92017c7ff0846202c33580030ba6175c3d387070fe60e1c119868b046a2dec02f89450fe229ec3e98d810eea042c01d806b0ed611d41a186c502fe00ba39fc8050b621cfc1e783d90ff2380469e47a78e0e1fcc3ff89450f4e1fc250ec4e100cd000e3ff800316221e9e53d84eb0fa5185e63d88da87931514537858b19ce0f4c30b81210431083e05182d503ba11ac3b58a1c80071ffc5888a7b0fa60f241f0842310161c1c3f9868b09ca13b41ff8b0f000600fc2c787a705d22ce40aa899306b21bf4387820e8f4f08d43d3420f8aa22c8417489931d1a0d3c10784f91659000e58882e90ffe2ce453d87d309ca13b458785c307fe2c8438387f30792055434585ab16821be437e870f16860d3c60389bf0416000c11c8775043238cc40249bf96421b6c6bb89be96872c844c98857047204946bb89129683233411d835911a52ce65eb8b3186b60c9a10cc2e914de264c0d086f90cde1cc436d885b04310f263ff842310161c1c3f9868b0ff22cc440286a50d8e350c3e984ed09ca2c3c56a8a290392347c23283c8966f1e1c11c8626879316dc0aa8e6308961bdc4cd86eb075a0f221c4c38901092cc63ff85b70766289c3ff87070fe625143f883b3138e123c29f847b10b6243a588c7070fe62b564a287f0823b04740cf8505034d0ef61de802b004a04f22c1c583196e112c1ad81428e0f1c1c4b88808956f2bc43ff48df80be2ada383c8df11e61f4c517835105e20e1c3ff8233064a0a9456a88050e0e0d441788b21061630441c6885b015a19ba56ac38704660bc42af8707061608347318b210dad1c1e6d187f0884b05542128bd70cde1c1c3868e29091e124401580c711d2040410688e691bf28bc1c384e109ce13ac58787ff04662b541a882f1071a06f446f8a9095ab1ffc211880b0d8e1a1c2e187d306a234ac3fc82f1100a38042da8325091e125c152864708fa03ec56a8333041a2c42596c58f0d892cae42b834f124505060a0814889bb06cc26e4459983a11622e2c72b0cdd117e15885b50b8a117c1f883e9009216144844b29807a13cc1f64b0585fa369a2b9c5b71a7915c60918dce82bf177c2b9857102be18ea57fc29511cd2bc65788a9f10152bc657887f115960ba457f830b01fa1f4c07b87b501da03fc1748c7518e6316c46d86e50416089c10682130e1a20144c98a6f09e600f41a781a1023238a42ce86510cee1fcc67e8dd90ee92bfe57887f105d20c2c35085eb15e21fc456580ff15fe2ac463a8c7318b62c0e4ba83be95ff2bc43f88acb01da03fc07b82e90dae31cc34e820d15f2291457dc70d1d192be633986750dc90bd617a8d90891b12343284af19b362b2a569c63d15a618ea576c5bf00be2a44575c75f04a52ba608f8a6e95cb0bd45e941ff88a2033202dc479097e024c02d81ff1756054a571c63d0c760a9c569c0b10e710f8e2a2861d188615a41f1863a8ab3130c2ac4ac989fa19ec6658d550ee21ebc0ef4ac5807e3a0a561c4510d4a1394033c5ff1c190196033806505e20e5a55bc5bf04ad25de4bb8d36956b00fc2ee4027804e14aa209c6050bfe005a0ffc0a115ea07fc209815115670f3c6234aa591b2203219bc76719110cc61988649066d29166048a450a9a1b5a54ec5ab1527187450486450b112a4602f84bf02a12a3602c89029517134c28f4a8381c22b2c6c488a910462aec3f64a81904a378445c4433886a10cc1f441ed83fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35ac35782350e4d1fce2fa887c86a70ffc5168353059a19ba1b4c9170006274c3f987d106d21eec1688d8b13a61fcc3e88a3b122e000c352898906d21eec1b888c30f710da61b486fa922f274c3f987d11252180c4c447f393a626a473b87bb131a1f2c37d834f09ce13ac4c48b0b0f661f142e18d41122e000c4a287b913ba0bc42d8856f07760ee43f949dd93a626a44c687cb0b62277407084e709d626245868b0b0f66170c6a08003045a089450081590cfa0d9c5cb49dd93a60c744d449d38d8e1b343e889bb9cee1eea4d4c7b709ce26245858d41000626a42ff8ccd0f9526a627587b319c2367c47b87b8931b34b44c4c4e109ce32824bac4a513f925ce342872092d30c94212832692cf21ac333467386c6264c15583308553190c154863a886b31d434e86a115622b2c339843500562c0a4b0c5510d0a03324a5c37514b5069e1f78c9b07d1067e282836f17ae067c5a681a6928713845fb45cb823e31dc2e548cb89c6098245dc019001e005c1d3455782aa1f2a257c4511295100e21f84af0aae100a130c8bb09ce098245dcb8f09d62c1a442c5f30c7921f658b863a8a97152c68b48458b6e2a9a416c0af1bd1136e63a8beb1ce2136a405c913144600ac08046e3968e1b8c5b0480985e20d9c4dd48058546098a381c6910ed61b1235bcd550ee21be2023c3d11286320c08f82390476011a344c1550f6d14f66d8819088bf0df41a2402f805e1afa227c44f061900c618e83150d92117c34286890a7a196435b8d2718a600c43298c0504ae1c0c35f46b785fe26a422289590852183a344c959062a0c7433182ff1a460e942bd453d8d92117c18e8a7f12d229f402e86528993117c440837912cd11861ce83a312c206d415b80a0876f15141d983b9111d07be0f787ed0cee279c3f441ef8fd20bc41db87ef0d0a1b244d48d6d08be07bc1cd834f0ca60c9410180bb046a13c44a38d9c83df0b7c4038d9d09e207ba22fc68907390ede1db80830fca0d9c35382f1065e15e4597809d09f2185422f87b3064a08d42cf87dd08c2241429e83b318fa22ea230c9b502362f342bc8b570d9a0d9c33e85b107460b1c16f80030bde190c23484610cde13244828b0110ba23a222fc6cd040212ec1ce801b09ce258423986130d6d0ede1b380830cfa0bc41db87b314be1f5467a89b5132615e45ac8b57013a284427e861912a60cec10a8a0c876f020c3f283670cfa0bc4504811d136a0c942bc809d023608d430a86190b3e1f7422f83b3076e0ec442f48018e9a243a3ffc9750781132e26585268ff713f461341dd8392077437c47f98e8222123fac48f08fa11ec46d45e78bf2179c2da83b313e91fce33e833504ba05620f4c1e9146d1f4e64f804a8f4f070c0e9866e872b19f41ca471985a6274a36fc8e1103d19363e884df83061f1a20dc81b03062d7a06ec5d307b9022642386df0006037404487a71032226c508887d1061037642380dd1136106c68a8706883721b438384c30d92228436685b10bde08ac374856b075a150c3268549061e00ac0c18255112e173c41a87370c2a08d43e2863b0c7a29bc05884ce81bb211c43684df01ba1b24450861d0b56114427686cd10da20640c1841b0fa608ec3f8836b0b0e0d3c2a18c070e3e1e4c18087188fe318741e987530e9a1fc44d5863d0162118c3a0836f10e11fc62f285f51802309c37247d38c3a37ec4c985890b1a13f4282836d0a962c5c60087b58bea18ea3d8c183112d1b7e00188470e0e0ba436f86c90d9a22842db8465199a226c3d8811d0616088c11487b50bbe0a244c485968f6b095432182d310d11ec636686c91142333444d8183112e0ba4472822304520c343e281f309da05cc08180c5018e0bd44da8857046a20c41a784e507321fdc40382dd16f6266c09587b08dbf05cc43e8845183a20c41a78653114213ac358c67d05d226d419a825d0d622d6418580cb099a08a436f47a788a213b435284e51ba91c1e26f88188deb060c40d46f184860932374c22b0add0fb633e83ec8c8f221c07b8d5a8acb1a4c4b9451f8d9a080400044758d761af41bd851e88b313ec6cb43eb839e03dc17483e713de04744488227092e2d1c6b3852f105a23a42b2846b04aa19ba10dc65b007e1a946b6860e82fb086c00040a78b561874504864906d60c9c4ee86b2814b201c54340038ffe000c0be406784862a1a001c0a50fe2019c2af845905d21ffc00187f50b620c2c186822f044e03f407680f70dce1b6c3e987b5052a1d4c376870b03e61fcc00086cd030620047468475046a1fe4700846507d635fc02283d70022094a033c459014a1fc43ff80030fea201453d8a730fa62b0c27686cd09ca019c5878553133615dc1d685a3091e191c3d785bf0ff228a423283f1014e077c1b68b5488b3202c55b88090ffe000c3fa86c9014a1fc4174830d01fa03dc3e987b503e6116223ac0a50fe21ffc00187f501c203f407b87d31d0a1ed2052c7ff014a05f65788808823b071c1b7811c814b11d437887ff0e0e1f4c078898d0ffe11d437887070fa603c43d383e1039e03c424b83b9077604f40be80a500d21ba437a47a78abe380424b470782e625643fd831c8de31ffc37888050e0e177c3d38a390ff11e9e00187f50d9a1bc440287070bbe1e9c37d834f11960c9c1738314919704c408f88010972) (ReplayFast.packedGroup 6 0x6ae00187d714fe114435984af1a5a1a946b68b070bbe16ac26384e10a96285c52f892f062a256418e82c7059619641d1839b10fa137430e81aa8d67000c3eb823b8d9233d43f7400394fe16ac4a287d515022a2c36486cd069e0e4c22b87ef152611d439280a30c3a08d411d86b3000621c428287f2951729fc54086c90d9a1fbc54587dd152f1a8c54ac5bf110638cc278886b15dd2a2e30e85ab08ca19041638a8798de28a2540c2e902fa113253fc7e914fe1b243f785a70d9a26f411a838703060b5c1f083b30b52119400885ef07e20b7c6b44a7f83de1f5c0be8a7d8f66251453987d494cf09041284a5b8346143a2fdc6a10bf61a72524c4e104c1048e0918b30946f1f3c0aa889e945b1efc0aa886c84db09b4050498991d2205200cc019131109c62ad82710bb928766b68d2d09c22c7250bc2f117ae2e52075c47d01d61242506c31d021a107421384f0905f0b7c1d142058a4212da0d5c1ab105e08124fccadd129a36943bd45578aae226a4fac3bb076d277e5a4856f0ada17b42a487f493bb0eec07a894e9313005c00787aa8aaf155c42649778d0e2622001c9770005274e71a800284ff09fc6ce408984fe022210dc27f0435273e13f8a80939330dc001418f831e000a4afc27f12bd270653380029373277c00148e391c6000a4d3c9a7000526a64e08002932309fc5d647c98f92000a1fcc3f9000525064a08002925724ac001498d84fe33ea094c1290005200e40180028cd319a400149899a82000a1fac3f50005260658a800280ff09fc03f49799b72000a4b9ce3d0005258655c800291af235c001494798d6000a494cd57000517262e48002923f382c00148fd9c56000a3cac7950005235666c80029163387c001485d9bda000a408c97900050b0616080029003366400147598eb2000a3fec27f11f91fc653f8002857709fc15d47e19022000a380c70100051e9657380028efb1f840014765952a000a39dc27f152d1c4e4e480028e0b27e400146b7928e000a224c449000501be037800280db01b4001426d84da000a134c26900050a4e149800285b30b64001408184fe0202139c273000509c613880028c2309fc30846038c06000a300c6010005183e13f860e80eb01d4001426f84de000a16fc2df000509ee13f827a853b0a74001429b8536000a03dc07b000501e603c800280e701cc00146098c12000a305c60b00050a6614c8002853f0a7c00146078c0e000a170c2e100051ac633588b08cf71a2c1a2465388e6006a2fdc5fb1c722be2326c98100050fae0c183ea8c470b1421644dd8d92188c26e45e985d20c2c63a830d044636f42f486a08c5304640958b2a8bfb0d9c358433791aa069419b44af895e000a2ecc09b03d60532135c26b000505f60be88ae8b331b2426444d1849a093c02f8010881f0ac41598992852f0694652415d852e000a064c47b09fa19ec20786ad0c4213443d786b7168e123c66487710a5619bc3a28713005605d406488e916da0572241c6d90efa17f223ac67917710ce64898b47092238a4387870d0dfa1dbc2878770850f0a1c2fa815906710e2623d8e290e221e22195c151019e054a171c25f1031033623687410ec902e605c8389019a181421f8a24819b02e41b484f1062a0bf45bb831c817325143dc80b90d921a8c24187d10f9619f41b38a090b2d02e64a287b90f8a1354269842b12521a9406685df0f960cac0f187d109ae1aec3148d9d0ca616c41718a390f7e02e417f82fd0f4a09f403682968173199c2cc85430086157413e8569052e0eb405c4389928a1f2c3dc8483125235b465086a50baa174c1b481e30fa211d44b989590711120e36481e30fa10e263d289291ada328435285d30f720da40f187d10d7a0e2432984dd0ffa2ddc6f9432b8f960da431187d10c9a0cac0048482819b17643e880cd025b187404e8a00819b0da42ec864d125235b46968ca109aa134c35285df007a03345ef82fd0f4a25d43df84c50b6e11942588d35025917664948d6d1a5a328426a84d306d21a942ef86230d76258401e861505fe0bf43d2897513221efa26ecd6d09e106ce4e781b30d890cae1f08e770f761c1435383690c9a14dc261892903c61ee41ec85371cee1eec353832b0e76198c33282fb013e173c2e387b7046a176453783430232137425b432b87b214dc353834f06e61fc4330803f0c620f7411a832b064a046452489b88fe30f6429b809f0b9e08d430a8e188e770f6429b8347068a247c26e866d0cc2173c2ec85c68e0b16c41b48183070e0b5e2a2861d188623343fd83d30fe21d4c3a6873b121e18ec31e846b05ad10de056852e850b20041eb41e3850a0d9c33e83690d4e19343e285b1141215e45ab8b590d5e1c9427c86150c322c5c0f187b7086e217450b870490bb1f143df84c507662c9c256443786ce19f4357861514121a9c326866108ee1c143df8d9b1959078e1b3867d0d5e186430a8b5916ae15e450487c50d4e193442b8993023208d421b866108ee0f7c42e83d903c632b43df44378af213e41b3867d14122a6433684c4850b0da43e283670bde16c44c483b908c610dc40482850add24a622887cb1252000c34587b90d0a1f441b38b0b085e0da44c4c5ef0b622d5c5ac87251c5e0b4c40e49298d0a1f4413f868b0f720bc432f83150f6e245e57f830c8e4f)) (q (ReplayFast.packedGroup 6 0x18a41a483ca88930ba422c830a886b0edc45c841f117e10d4224800288b33044227c44b116511264cd86fe886b114c53d882487ef0c2c7318223171a1fd21dbc41f117e228446783b7000610d436983f688730ba442d8b390cdd10d61db800308a620942d888a1087221e41d98e4314a6011421a4439876e000c4508453104a0ba43a785b10abe0f8402f84350456273c2f786e9061e2d242b583ad077203b42a48737006222aa21ac453104a25e41a78993046a1ada1dbc8a108a62094174874f0b62157c07e8abb092e337c4b1849111560eb411383b70e6d10be53d8002883f1a5c4ae841f10a61a844b885f3128220f220fcc7507fe112c6088c5b18e62882208c6a10be2178c63a8767086a112c0ee8a2887ef114c41285b107ee1a9430186fe881f12bc36984ea87f303f45a343dd89d6000a0fdc1fb0007000c3f142a7881e18f415282a71325095612a87390c85057e1d68b2702bd0d8617e891c852715ac2b4822d044a32f210cc1db0a5d07be3a08776836719ac333416d87fe1e72090c303068a0d1c135816d02d20284380812900e60a7a017c2df11bd000e09087d7005e1fb433b80030d32177c2f585970fd1048609089450fa906ae2d88d9b1ab100d6261805f0ab200d442a4121805e1fb40908a9f0fdd048635381210fb200bc0d54121805e1fb45908c7518b631cc372882908321e1439188eb00060ba4472844b0fce189c106899306b621ec3ce8391015e19042db843480a3043c685403188b2236a017c031065e000c0f78155118a1f54174802f0fd21e54211830b1642397c3f782230aa2165c47486db0bbe18142ff88c105a22c1c225835b072219bc0ee8d390146144c30a8702805f07bc0aa8031065e23143ea8ccd0006108c3f783f90aa20ba43a7868b0b6211243f28123089e00bc363820f00a208d44c9812106b20d82028c1ef02aa1ecc018832f118a1f5466682e90e9e000c21187ef089e1f7402f84c3087207bc0aa87b300620cbc46287d5199a0ba43a7800308461fbc1fc84490fca113c3ee8051160e086401786c70aa21a2c1a381b303de0554018832f0f6623143ea8ccd0006108c3f783f900a22c1c2d882e90e9e113c3ee805f098611243f284790cd21854149878302d204a4128429380be01e4560825101c20b1c1878b6f0925086601880030cd20c0c3c18447018337d45604051806207bc2d8868b08461fbc0018551005e1b1c10781550f660cbc46287d5199a0ba43a7844f0fba017c26183f908921f940918669098e048411a80c1079e30c427c82190d8a16440288343068e21ac1288a2312260a4c1d684dc80a305ac41f812900a2028210cc439006103062a8809f07ba1ae40604121932629bc1ac81211272104410c40c1883e0fe42a886690d16198c060402f83de05543d98031065e23143ea8ccd05d21d3c22787dd00be000c26184230fde0fe422487e50b621544345802f041e10bc58384d7069e1dac4c982e1046a094221cc76b05c20942217c2e9024616c4217843b087e2c8420283cf186211fc49c8775059a30f410f402f80061544018868b097e00bc27c851318622c1c1e78438889f00c400184230fde0fe42248e530fc9112600184230fde15440aa8031065e1ecc46287d5070e1a2c34b84490fba0ecc4e38a49076616c40aa820f08ca14fc5c983f08893130c02f84bd07b2144421c8b0683df00c400187d9128a1f5417481ef089e05f42cc86cd0fde060c3f28449061e03fc26487e90b6214fc4ef87dd0adb0eb439b44c989e600f429b873d0b2e0eb42ff85c7079e0f642b987dc8893000c29b80310b3204c42248229044608ac3f4803d09e61cf42cb83ad0bfe271c2e38a8f079e0f6437587dd0b6e35fa224c2df0f4a07f4440826b0de2014c224444f94fa00c20f7c031069e115c42b811911c2038407b86dd0f65049e33f886281071914340828b0ad900c63eb81270fb200c43f7800301061f9429b867d165207ba018c2f10d92000c26481ef089e13cc01887d4824f1f5c53b84230fde049c35286c706a21aca093c6a3000629dc21187ef0aa21f5c34b8d6d024e1aec35f858f069e2c1c27086b385e20c94193844b0849049e00184230fde15441c384d309e2098428a85170ec200fc093838089bb038401d423b8d8a1afc21685d10d8d000e00187d909ba112c11d867586a20bc44b4423b8fae000c3ec84dd182216ac22583ff0cde1c3411d87ed02aa23143ea82e91642239473180851166216c474834f0fd2153411c86751d1a162c54b8dc889bb000c3ec815509ba1f5422588c506a20bc45178327071a0b540cb889289bb000c3ec82e909ba1fa4480823b0fda108c3f786c70d66367c18b87d68d6708ec3f6860b0c06138458344dd80061f6411d87ed08461fbc3638b2111ca238407f867514ee1384130899b075a2304511834f09b919d62af86d7123e08e43eb83511325016e02d80a084771a8400187d902aa08ec3ea8a9b16421a742f585f10bc603fc32486450cea0c2c21a8af911b61c34106844d98123a3211dc69d0cee113456540038d66177c11d87d500061fb42f587e912b20c5418e82ff0f0600e451246b380061fb411d87d50d3219dc3cc844d9c261f5a11dc00303571b543f6400380061f5c11d80030fae06ac3ea8cf5089a1fba26ec9b70fc9113617584c90899) (ReplayFast.packedGroup 6 0x2bc4ae8059019211d434b8945103e09540a0848301c22da21cbc0a308ae25e404a80028363294c2328281078217d4321407f8dba07cc64e8149100e0e7402981b100fd01961788065167e0e5a358c2df02b919960ea8002853b1a443b580a102d2337205bc69104de1d64326829d016e1daa330c9c10005197e27188fe8caf060c454462b89ca000a314c6e90005179e35b82df13fe05722b9c6570cc219f4393452185d2245a289c68d0b1e1ac2255c54d1bc90f1e1e3857c889f28dc428443991c2206220ec11f112d106e07880ef1031105641b8957114910460f684bb02990fde426842311350dd610083a286e30b1c64742618d2e13841308769040a2aec58f434189c2139c58e4265945a2102107c895108d081627084e712d5060647587ce81130c0418180890f260814057818108461e3a0c0c303060202240c0820f05f61e3436a8792840b0604044830306020814107c4eb0f7908161808089060606043c986a705f61e341d282e70cc605cc09886d5061a1e3c07f80ed0896239463a8c7318b61e2419b89350e22089c106877b1d1a1cf42bd8db508290606181830101121e4c18183010112107421484270302083c05781830f16099417d8303060202243c683a7084e199432c81f312f218a41ba8204841f0604181830101120bec3c6865f0cb20b9c331820f0f7a0cf43c7837712f10cf65318410841f0e944c085990ef61e3c2d8820f06162c84225843883030c04044830305ce0bec3c684550f7a060405785990f1e06be590844883030bec181830101121e3420e8429074e109c33286590d4e09940c181f30f1618a425b852101361ae2044c65f0cc6042c0c081f507ee113c27284ed0112003c37f8341067a0dc4057841b00a6144c2b9839902921c7c1638807023206bc6e8825900c636ac452822b12a1106e22783410956060408586ff067a0fdc17d841b0ae7042c74285128957060400083418dfe0bec0fa83f7089e0604272810b09da003c2f38131101e0d0469684aa86830bec40783010cbe196433181730da60d0459686c50b5615cc39d862b06861c7c0b18841014233242328a2901460a5c0a381de8dff13ac22746b385ba0e62289c053073205240a9880702561302227c3f70302042c17d844f067a1bc2227c2fb07ee06042f38659089e197c378830103ea1b1439d8512889f060422783f705f61acc378c80f0e2a2142374c17311951ae613d87c28d67042c0298a550a76054a289c7c31245113e17d810b030207d41fb82e7089e0cf41ce444f901e214422a884687ef0fdc27184e9001e07d42f381810216197c32c8173026235f40578341165a1b1430a82d10b560e4446086410332112c70743f782620fdc72e80ae87ef0bec0c0851309ca042c276800f0b86179c0fa865f0cb20b9c3318341165a1b1430a85d305a216ac6e9863d0c8217d423283f7103e1c7c40943f788ca0b4446083910332113c1fb8e3310d9144e1c385e70302042c32f86590a2602bc1a085410d7d113e480830b061a226c076844e8bcf060408583030bcd0cf619e84568c1b0644269807709dd0dc61a086c906e1179e02984a886e3197c1b886a48953054c0a484a918d10d063b5833d867a344a0fac075021606040c883411ba207c6094815c830322f42f381f30302014c0f888bd03ea171c2a0815b0cbe19640f280af0ed61af460282b90499136e26d889e8b8f2a844284181830234a2253caa11045060625385c7117a09dc32f86630302177432c82430f221832253c8bd04ee197c33181810bba180c2ff85c703e207cc08582fb0cb204c402982430e3a0f7c25380af1cba191e40784ab999a2132253c703094e12ac0a745c7917a09dc32f8663030217740f981bd05f6171c2ff8603140e15ca2e3c8bd03e2171c057876b03ea19645f881f30a81183630685e780ea25ca2e3c8bd04ee197c33181810bba07cc17d81310b8e177c72e89cd10a1171e2ff86031cba15ce4268d15101d060645e8277058a0602289c4231aa2227a288c5e71471137627384e11716363435244d78c2a1e6a264c2971abd124e0fa800288b325dc273894288a701641958d3a886b21dc66d88a8835f06bc1a58343036a2fea20fcc97000510660cb8856848f06fc1538247076f327c24e40af815e1f44229882505d229c4450430f85d20c3c0e7813d00461eb408d82270db6105c376852f08d60132165c84f05d20c3c4488647110e089c153818f099e04e624e8138831f076464f8a6481bf076464f813c815f0b2c45f80af14c622e2057c2cb117e157c05783b700a62284229882505d20c34185802901c21b5447580fd01da214c00186d7062e0214105820d107a0d3c3bc8a6f0232037a057c55f059622fc2298825031e0ba425f84bb061a21e445088ab0b6e1b5447580ff01da239442986d70246316c63a8c730896083420c887b0f3a29143c28391015e2f421dbc3b708a620941748c5f0619103e1e38736876f0b2c45f818f03ea080448d4035897a14dc01a42cb831e114c41288fb14f622820c7c18f11410a0616582d30502205437c815706610d2622b80590281063e20f88bf076e22e42298825086a0eb44bd80030692103c276897903e60b7c0c7880311be0f2a1a4c453104a107c45f8435075a25ec00189c70892214c0f984ed092e288c07088ab1d0a))) (q (q (ReplayFast.packedGroup 6 0xd2c2ee81650ab60eaa035c08d02aa207c02781730f6e096413c878d018a360440d84790922123c05b802b0e120b442f786e1044a0a32027c08d02aa1edc04480a910461394027807700d62c7c72e80af0ed6393433d81630b75013e046804f01b7108c057404f8152208c694808d02aa1edc0858dd1011229dc06d867b0bb609dc050804f02020eb401d41019446123c40d84770365036e04681550f6e042c00e8173069e1dac027803b075a125c511848f0c9e11f459c8327020237f409240d985a217bc58c85b10c86276c2b7881308ba05fc2618e55080902de3db8003018a3604405881a81530cf4046c08d106218cc0ad808d10620d4467688f50f8902360ad838701b2097c2a080a9015e036412f82fb011a1a440ad80db02da0b240ce8607016e000c12281d5145221b454b808d015202bc1a7876b071e0b1c2df89b082db036417d815b05a228c400184ed02da1a5c3fb416d85f639cc18384a312be2b743c940d982b6036c0468819041e16ac5a0816d059213b406c88c111ca30441ff87c5069e08a433780891a9e1bbc3fb804b0aa617fc4cd8577075a16fc529886c85930b0445884e509da21743c9416d82b6036c2d58b41113e31cc62d8c75182205b2107c15b1032000c5188c1111c2239407480f9041e343c164420f82b6000c478834f03aa02344ad889f0c0e2a54514886c83af1f14663881882b70b6444f820f03ae023405480af02b6256c0428003069e0b0467e879300ea1f2432f415b85b2056a14ec02904460d6414e42d9841e02a405781d7011a0e1c363891f131a112c470839111ca00a41118905053b03a41f2420f83ae251440c41d7815202bc1c3820f0d8e075a0fac5c50479076e1748abd135d036e06d881903ea27cc04640db811a07d425281db007a02a405785510e3e0d7c06d87f7053a1e6c3c9848912ce0b6206dc08d03ea12944b081f5011a00f438f84a5015202bc2a8858f0f361e4c06280db1a5a112436340db83ea023401e871f094a02a405785510b1e1e6c3c9859d113e264426d81950f8a07b425f883100be0c0c56280db01aa052a1afc08d03ea12943ef85bd0786182421e89910f8a017c20584db097d0a7605480af0aa202340fa803d0e3e076c14e886b09aa199a1aeca3d00050a7605480af0aa2023414e862d03ea00f438f84a510620b643c9857b07e6299c1638a2e85b30e1c1078831011a02a405780c505b10a7605480af0b1e07d4046803d0e3e076c2a8838704821e4c062829d0fee122433383031062083c16cc195113e1b1c2248794853b129401e8cd28433177c4c141f590da0e1c05480af011a16dc01e855109e607d41ed80990c2a08644c68e8f0c79086616c808c83eb02a4057808d09e600f410c81f50f8a0a7444f815b12e2256c41888fd15fa000c37f8ba6853b1b1c27384e10a261fda0fac86d011a02a405785510b6e07d4436808d043211a414e82d98f2a165c567889e853b02a4057815b0d8e0b8c12f82e908720c2c2258b9b01e6088c434421990da02a40578551011a11942db81f58e7a057c2cb41db815202bc348808d08a2075e44f81cd92e220c2046c08d02b60734001808d1136333438341cd811a226c05480af140e07542c186c705c50676135845e811b226c04687c5033a07340eb8819062e160c418800305821e4c6c1805300ea25cc6e8803b048a04a455441d79b4a385a0cec08d0f8a226c0ce8053039a076a0cec19d0482075c3c981cd839a253440c41d7833a090c11a8da51032160c5378003023237620cec19d03ae076e3c9866910620c5c4ac881883af02a4057824d0252369440c83170b0620c4001869106fe058c0fa8346833b02a4057819d049a0b1c16c81cd10320a745178830839b02a405783170b061984418419d85c20932068c19d12a5023644d81cd113e023405480af0d8e0b8c275841e811b227c04681d71032086405480af0d0a0ffc1a7875905f6076c10f835b06360384068813d0f2614bc00e8465093908660eb88190b620ffc0ed838f059a29d4070884f027a1bdc46487430a5e119431c849d077a008c2b741d783b60e340ed835b043e39141c288e4811b227c04680a9015e0e1c10786c703b614bc31c8b86811b16c405480af070e083c36381db10622754536835105e2087c5e6838f064a1bdc3a0808d0e861d4c396852f0c6e118c23283bd07a615a44ce854904790736531889a815335441ae88c1070e227c05481d71062073440c859914e9073635b800303ae20c444f80a9070e073444d8665132e0b844cd87db0f91073618382191cba073420d839101620d7a35bc89f015213aa34bcd8b1a9d02a644f81d710621a2c35383870d2e1adc40c86d31cba02a446b46b786ba33b447a8e768d2f275c001435f86be39143bf421993ca0b1c0eb8831113e0e1c34b821911aa265a10cc2191cb91a5e1c3898c8ccb1a9c48f88d50da6265a2e4c665072116664e485c9132d0d5e1398ab483af39741ab867d14120e340eb8b5706be1cac44445158a2a02ba230c129125101fe6d2807e80030004217cda5063a01fe08389590ef5000640f8387127a120c2cc86a7116e1b3400083a308c20b7c47080e100fe10bc44d4599953e120e40f80af0b3222dc36a889a878320dc3e5846507c2261416f88af070e149c297819b037a0e641a7837708ae) (ReplayFast.packedGroup 6 0x6be1bc80ae833b146405741918a3a02ba0c3c591015d06161bb80ae82ff1b2405741798aa202ba0b6c68f015d05ae34680ae82d319ac05741618d2202ba0adc5e5050d016e0f6805a825f192c447410185d21f9a06dc54510e903661b68e1a8197114450e40c78b6e294a062c02512c9030632c87a8817f1a4c1ab40b7860224aa059c03d12e902a625f8a6a812f177c4d34093817e26a2048c2ab1bf10236211808c811f023442340898b7e334a041c12f17f62cca03ec6a51ada180c13040798a8a17bc1688a070b5215a432181c10772033203bc67706a20ba403b83270196268203bca3313e2242a039c6410c7a11942f9887680e30864350406d855a2c4a035c1e9000501a630a8999015d018e0aa808c80c302340aa800506d1013e36380ae808703e407488da80831b2467a80ae806f201c0f58ddc802b397c5908d0f0615001601b808d002a001429581c91642149c3b8815505d2398c020899306b2077433787450e1a216c746897f144610c41df4041841a26fc0ee83590e6900de4728014804f02340548015070e07940d781550f9e29ec0018037004e20ea01bc0af0a8202244c582c1138201040ce8d890f7a22f403a80530c1a374401d816708c211042774005811a005453d8003015205541c384f9006e00143e7883b03ca1504057898b035e010604482c1138206140ce8d890f7a0dfc45e807503220cfc0f84005811a005406d80a9000a023414b83ff137e112c37c4005811a0bb4185820d064a0d3c53782970426089c111830d000a29dc01b8a7b000605541ff844b0dfa3034353847909f6194434185c30b9a36bc3ca883710b202246a684ed17ed00de046802785d6239c5908e6306a623a41068a32802b02a40468823002a2034013803706a20bc4192832711e618d421282a5043e1dd461e4037804e02a44118015101a0234479835105e20c941938037059a109201bc35105e20c9419388f316ce109431a815506a20104479800305e20c941938775168208dc31e8795006e207c1c48491091e00ac06385610ace020c328404183920d541c740378b8613942768b1e804f0054461880c802b013c0018a3d0152208c02086030c162c7c26385df011a05543db8061004e0244027800314ee249c27c80371cba02bc6a1881315ea0754464881f0b6214bc22e80eb043e010c4358063107e1e344c780150c6e0e3a031c5b1041619a42a28adf10ea08c2021c155003a01b4451856b0ad208c41d682f3041a05e459c832901c20ce200ac6030c162c7c2ef881f00160054181848919fe1a8c02186550aa204046738adf07760712021c6670d761e5c0214041811a05543db8061004e024402780030152208c53b80371a86204c57a81d50a5e1a942e88041163e01cc2e482c7053d010626c8041071e0d3c1a3805510d5010604681551cba02bc22e82c700aa21ac61f883915de09bc35a88ef0082130c4d8808f08090156048812900da0a7a013c0a91046023453b81551cba02bc3b5875900c20284027800303aa14bc22e892709f21edc6a18813004e19ec1a3827302d205ac3c68b1f00aa01e41e280630cd6030440d40638d8a08ec20184bd0916199c021c55d00861012013c08d009e000c0ea88c907fe00dc40f80a9104629dc0aa8e5d015e1dac3ac80610142064c075832f05ce0c0c3c6801d043e1bf437b866f0df21c3c38b86f311d201a40138e8d118e0582013c00303aa23241ff85b1041a009c3e040618152208c0468155006e3974057881f009e000c49384f901d629dc150837d033a1d64173865906062ce4362878d0c2a164400e83ff19ce261c3374037811a013c001892709f202a44118a77070e0d7401b826b0c0e247c14c82b9056e1b4c36286590cf500de0548823011a013c001892709f2075453b835d0c0e247c035806109e2136401b829f058e0e3c1a783470cc60f1c0314037800600dc2be86631bde0d1a035c04f0006249c27c81d50152208c303891f00c213c44358aef10720d3c137838f058e0a7c3ca807d048a02cc4a480639a86204a030c08d14ee181c00181d5070e10fc223857d14c20a7c01e82c7071e1b4c1a7823a809f0234054882314ee05543db8387009e13b42728b1f0aa62cec35280890da62e34080404f809e02340aa87b7011202a44118e5d015e018c030837d00d5018e16089c10f19018604681551cba02bc03080a910461edc04480710122018c45e84e5103e013c53b80b7079a2c7c06c80770126031203bc08d02aa397405780770b72185404b8dd281b30cfc13c853c818b170c031804f011a05543db80890bbe35142eb85d502ca0b441c185b10f1a204c321820b08ba118c06180d9045a08843fa8235048209242b18af30b1502de05484ed104501860548823011a05543db80891cba02bc027867b19fa01843c6409395ea0e0c409407181421dac4f64063809e02340aa87b7011202a4411807100c602440b18e4d1cba1dac0574071811a05543db808901263974057876b00d719ec67e82750f19018e04681550f6e0224054882314ee028403780b300c602dc0548823011a05543db88bd009e01ac3c6827b09ca360420985531036288c1d68d3109820caa035c0a91046018613c806080c7028403880a9104608240468155014201bc3db8063011202a44118a7700d602de0c3834a80ef)) (q (ReplayFast.packedGroup 6 0xd160b0820f068a086415f8178876b0bec0e443af8b561874442431392e20c4a1cac21d02c60282160c4f905810dee0fb80a08407080c60d435f85ca06ba13fc27f11d90d1e18a82fd1a060c72189c945106d0b3e0b081c5059d07260b081c906f501fe1c3831300fe155a189c9f900c61f2a167c163068d0ad636787b6849707a41008059035e0e8440382dd0496082410787a1085a25bc0b58218847f207437c85f50bca1d9a0b7c66313fa0f12082c107021e1ef444f810d01c204140b781d1922622a2082c0890416125c48988a9168e1244075809503a221dc2ac89f5020907465148465075e0ed40e188db16f2179431d416f82de2144083810f0f7a04340e8808184022a442ac812b056a201c268823f014211bc29184470101074644f8877097605bc4288201020e043c3de83c501c20a0c45b8945093620ec57e839509e607a40b485150012006c563843b062505be0868107113e043c3de80e1059e0224168839103a2112c0b788b700f217bc1208d5b0f4621da0b7c10d020e0b3c08783c501c205bc1af893682df126c04682d1145e20ec0b0838b069e227c57e84f30012244c454816909760bdc28a84ad015e121415f816e85ef12ec1048e22859f0384086889f03aa0e3450c839106b60d6416786fd05ed0f1617f8b1a82b3236c0ac868106690ef628a821887570d4441d438f92e222da1c2c5d30c1d0df64b8880c860f0c0c180878c83630554047417592b6208a0a1c8770286350c428414390460ba443b8089192e1f3c183883b14f6239c1868ca90042050c50882230dce2a3c47486db0e921bac51481b103a6012a0a1c2e9061a00846548a290386074c0ba8673028619bc36b870d0a9a08e42264307860e21da1bdc26b06890c1e41182e908ca022418388e1028e0084074830b044623a43d38a28860f0b7c4a08231030a2a1a082c8b70b7e017c08282b510460ba41ab81f3157a2bac0a4400d801a314c29888a6856b237c49b82b512b20912082c851116e0414183882311be0b1c15a835f06f60c6417e824486f728c4086435f91be0ad44a684bf03da01444ac87bc860f227c1838027097e29ec17488e109260d7a082c937116d037643b88b7020a1e8c06e426781c20f3c623814a81bb00f443b85bf106a22a43e7889f08f2047c06e8aab155a0f3c1ea809f0ea605e4397817b06da1aa411e831f1cdd041645b8877046a099c454837b020a0904121823500be0df44118a6f02320e140f681da870b208c44f8005157621440f98150820b09041218235070a017c25f837d113e00144118851157622045378119020a05221c2c23506f71f3c08f80dc84cf090445b837f0f9e099c25c889f06ba0dea133c03d04820e2411a8593023203761948a6f05e2227441140898b6216ac2db88b7007a21dc13380dd0f9e022411a8241070a208c57488a909720e2444c85928713121c38f83a8870b16ac06e8089048216dc43b85b1116e02cc3de838385fe0c5206ec5b710ee16c445b85ab01ba24dc120837c81bb16dc43b85b1116e227c2d5837f1152017c13384bf10460ba406e8851084605e418680e101fa124c0ed814b156618b21bfc40f00690d7e07089ae81bb017c55e8480811316ac2d888b70b4616dc43b803d011215ec4c1844f049e094c16f83f301ba1842133c5b710ee16c445b85ab007a168c133883511521e8c3e78183023e05e431683cf155a227a133c5b710ee16c445b85ab046a090c120835f00be0df4411800510a22204537811904cd041608581050f790df64a680b30f790d7e3e785ab04820d7c1bdc37910462bdc18e43798f9e0dde539889e82cb35e41818165068d0d7e2d8889f06bb2cf41f3406780ce22021abc8e101fa227a1a4c8e101d203e4472822311d202543374295916e023414a88e505d221441158877061a0d2444f435580de01d422b87590f7a0c0c0b2821c8693038416f8a7101fa1f3c0f982f30462297214ac8b7011a214444f850d076632bc3e78ca701c203f4184822b03e60b7c1cc8295069e0d2441d43538cc619641f6434d80c639da110c51502d2088219fc17904250cf602c81af836606bc050431395c2043200cc01916390c16006830484f7325c3e2409b8856026c13d894a80671004019840885e707cc1d14013897a004a16cc4f9023219b2010c02b0042031a0b7c16f069909be13780b702ce0d2a166c2c712050b2630a84f9044109de11d82768583185410742b982ca251a15bc313061603fc17688da80bb0174237806f01850ab603d829e855705841a58347057a116c0e280a1025226c2146c479164a1282143c11102121e3a13cc2210c46086213bc62b1639091e1e783d911a221220ddc163037507e6086831c82e703bc123411382e6044a08bc173022d02060b9808082df05cc0b7400383f2000a13ac4e900050926271800283cf079c001406f80de000a0c6c18d000501d603a80028217042c00141118222000a0fbc1f7000507ce0f98002820b041400141098212000a086c10d000501ee03d8002847713b4001416782ce000a0b1c163000505960b28002846f1a9c36942318d4e2572114c6a70c6102be36280ae84431aec05742198d7e02ba109c6bd015d083e36080ae8413145c05741e98d9602ba0f2c58f015d077628d80ae83930df405741c586fe02ba0d9c37b015d) (ReplayFast.packedGroup 6 0x8f404882a706c60ccc340890e870b1b8438782e914de0c9474681a11c5211fc093834591b6243c19fc3b9144d0cee2d883b30a7e271c5df80c7044e216c547890f0dd61f4a19cc2770c0602fa188c3cd03620c4219ac465186a0b26164863a8623000c1da87cf079a009c0fc88f311390bbe4b887b885c30a7c14c806f00ea116c6db42d595ba33bc18d419785d20a9c0ef8199032e0c9a166c0d70cd909fe352862b1b1909ce6b6827f0d4909be0848310817f079405f4261844e27d2110cbd7067102a60f48203035e07a41ce80a90a6a083a0f6c6a51ada0e120e4c4e704c107162d88000816f35b440b4003800607a405b86fa8383080c0d741b582d20ef203cc2df00f1053e0f483a1058e053a0abc2df11c5053e4038209041e185444241059972203205bc003035e07a410140a987920e7203ec333066a096c04881570b8901e60fd839e80cb05b40b58b8e80ab07a41008272803707a40c283f48007000c000801b068a023c0278a3b07ba16c46e9861505a20e2c2258cb7069e01e419f401b80060d14000808f02aa0da403e83dd14f6013c25d8515147608840b48219058a07b400d845d0c2a16c431d85df00aa02a40324055809e12ec28a8a3b044205a410c82c503da006c27384e115a20bbc2398945016e01543c6407d80020d14047800302aa0da408281b5009e28ec72981c1097e017c03e8da5129a256418a814f10aa10a432c8279098501f6001804f00f90706027833a836b206c6d2894d1a11041653d83dc80070d1404780010006055453183128007000c082808e80cb01940da41078c2a02ba082c001068a0ed40838105038221dc5028a5c838317bc0d54107999a129a02dcccd0001000e001834504de0002001c001068a000c28a8169011e298c02d85831046041c43b805f128a0b32083c3b314722efc2f085ed0ece32dc22586f903820d6c1c6405b82aa07e44118b2111ca0214225885b069e0d6c1d5866f02c20b5405783910c2a383c45a4003811e000c53188a905c2208c729887700be0b340b082fb03920c746d2805b020e1ef40e2875885c316c4174858311ca2c84225812310b619bc16a82630ace288a137c08f00070554189895b02aa0c4c2f58ad71a960e3c3db87b9145a09bc00182e100b90b3641d8a2f059a28d21fbc2cf039202821f2c493059e072409480a100de11bc36143cd8002298c428434587ca1eec1e68001011e10040278403101e0fdc1a24403845627ba200c851000234941e643f7809e00041f287bb01e216c41e685ef19a20eec1dc83f7108210044898848880328ec25c82210a2a05a407885b1037e0d046b38b47065e170c0f288a303960ffe466879c868b0f7400083cd07ca1eec04783f7108221442fb83ff109217dc46c8aab104e13e417d8345069e330452343ff8a2a12e41ff806511b2209a1ffc00314d10fde1fb8851142a03c41ee43f7876616d42fb8a2685df013c51d81690a2a12ec110821909ce0b1417788dd0ca5019628a816902c20884032821887cb0f340008381999a2ffa0a7c47900be12fc27c8c31093e0f3c08c8a91029e14e475141b582d214541108219058a0bbc1c081b5152101f651d807c879b0ed41e0c851009e137214dc9ff05350ed6531800084df0bec137438f87662b621a3c215050e29d21a1c493021a297219dca3b0d4a138427b432f826e124408c89b286270da43e7431182221eaa17cc91506210ab60b0821484df0ed416780a080cb0b140e280a08003019440f88e10002019440f80fd113507c60fd81e9030a0e72000c89b00ca207c1748001116e11541378065000a07c214ec34f0f4909ce1d1839d03661df20f8c1f1106e00041c741f184de0e1c1fb829d03e109be44d826f109907c60b08759049209d45fb870104e61dec1a1807502c607c214ec34f00ca021440f426f800222dc03286d5103d01de472807701fe23da092c219073e08243be400180ca0004426800507ba00044268065024a0b4440f8391010a238414e88e484c7018c4458084824b00044268065000a0004426808d009e1162000c0011136019440f80fd0dbd0006032881f05d20c4c00040418baa174c2e74001800205fc36680410306226c032881f05d20e1c1858b211cc6088c37086db0e1e18ac11d819f15922fdc09285c310ae236c3f584630bea2d9c16986ab0c7d0106032881f05d20c4c0204215860209ba068c60b055901060008065103e0ba444d8041065e20da020c6cd02fe060c33e83671ad601044da8b5916ae1c9423a80d10676085413187330e1a153c17c8124865f00043668065103e05fc0c187cb113607cc452832f0f4a0e5c1a784570782215c02c8873023212f40a8400180ca207c0008c970f9605f441b8a0311350006032881f05d20f341f283470002019440f817d0bfa20da1f2c065103e0ba416f82f3079b0c4c3e543c787b214dc261809f0132090c2e98228868f226c1a387cb00ca29cc40f434780ca120a000c065103e00043e582e9062729c444d407f830a084a032c07f109a0c4c45b83c709c21b3403286a509ce396a032c3cd068e01fc4268313116e0f1c36686fb128a20dc10181af0cfa10bc3e5834f12b213842228bf70d0e175444d80f11412105403285370e4200743bd43cd862622dc03f884d078e1b3422c43c7868e226c217835d0f95)))) (q (q (q (ReplayFast.packedGroup 6 0x1c093c17f105e1fc40fe81ae8063000c00080311046227c09382610f9d049e003801f0062043e0f988230f4a0d3c0d78993046a1c4a082c34f0a1606ba048c2df05e500c6003801f000600040878a3b02fe00c404840c5851608d46d9403182fe28ec018409192ee35b403ec62b0fed00c64bb8d6d0c5632841308b1e803f000403e81c5020a000c00f8d250f9e073c0188a2910ed00c61f0889f039e03c459e80eb018a2d1c427813d044a08b4147401f820a0244018800100fa0714550801e80cf017c261806702a5007e67685ef0a22289c43b83ad0e6e007c4544105812200c4000807d02f2000c0e285ef020a1a843e7889f0bde049c0d58876824f130c1f085ef018a1c64112822d063a0b5457b84d71a5d04160fc803080fb00c4003800302fe28ec352844504e500c602d8001043e016c09a809102f2001c001800102fe28ec0e285ef00621edc0e783351026130c40c81cf01e228fc59e8a27027a117472a8170806317bc51d817f02f205f408282f10e3200c423283350c760aa40e186150e82084c3c3834f0c4e0c9433f807c806305fc0be81050bde2064409805f05e203ac51383ad07760ee439b881b08f2244c0938177044a00c209ac05b026a208c0f3cd25000106b60f3837a826b016c0488007000600040bf81c5043605fc51d82e30bde05e404f87b7018a089411681ad07660cd41418135018d06b62f787191026130c16a82a91a5e118c30a82b10c36173c6c38031103503162f78719122a287c2b589dd0a92031469782b10566234a062c4cf06660c9c0cc81a50a55019e65a880700cd024600082910122000c0d68d25018a1f3a0d6c001035a0a442f786a11b410a4e14982e5100e06bc0f3839c85270e6c14983a2852328ec00381ad02fe35b4352800304e7183c1398290818b073c51480c4852707dc0d7429192b20c740848111085106b600081ad1a2a0ed441141ad800e000404881ad00050a3e36d80aa835b05fc2d385451a2a1edc2f78adf0e32036c11282e30b520c4203fc161030a01fc10c839d073606b4410428d99c210e2048c001051a17bc04885a9051d0a36003828d013d043e04f800681c7253418e8315021e0bf421340918002001c00180e3051a0244147cd25113d02462d285ef0a8a2b7c112822d144e233407583b9012a1b6c3a586f91d52024427f83d30c2d0a36003800302fe28ec139421f9a4a208a0eac1fd08a506c60b48a3b02fe0b9440381af0361038e04f81f91a2a298c411409f83e605fc1ce835f05e5001e0018001000e027c0ea80e310820e0420b87ba81c7075404f80070006000404783810f76038c0e9c0f1039e2cf46268137109213e408c89cb0cd905de07080910ad605dc46388a281c70f8406281d30f7503162a285b10bde073c56f82250ad2232438c821f05260314071813c843f27d459a41d39a2a2ffa055c6ed0eda013428780ab0a5105de0de81d302ee0524148828f02320a8c14641d5813e001c51e80028363064410c40138816004c202409f811e075410f880f03621eec003800300020cb40bc85b10bde1c6404f8225045a27dc143c5ef0b621c644208247050e0b5626782d4850f130c69786150f9a1704143831a86671274520409f8b6217bc48a8b190ad6277442085430a92130c123809f013208d430a83291a5e133a196c5b10bde1eec2a2856b0b52089411687190623233442182d5827231dc37686f9009a2eea09cc84f0271087e02d800683ab001c16a82d1011e055451788c4836306c455781b10002001c666880e8363001c16a88c31cb1006611a832c800f001c001801903aa087c47981b1061f023c0028155124e02543dc8a7501c2244c5a384910c9e2ce43fc41b1800a25646d2894d1419006600381b10622001c001800100320c3c2d28b41011e0184077c0ef0cea1ee2187c1f9000e0b56002800284b3096419842cb855a035e06b842904e30c0c15c40d780ea1c1200cc311000e000c00281f901ae08ec00c41e582f212140ce83d9096d03be156826f14e9035e0fc8a3b0c060794138826f063900663158018809303bc1874007811e00042d880030622001c02481cf183e03c469f8b35037e23246268b47108204dc424847701ae13e4123811902d212da024c5b104c2203c51d8347104e0bc45e680491556047c5238479150a13e427d8aad069e0d8c0938b17059616143208be50e710b2e51d8179015e079413b404984c2203c2d88a3b068e209c5e682cb0a8a233402482d512b20a1a16ac8410b62203c2a288cd05aa01d402b803b075a2efc2b485e10bda2c5c06b852680930ecc2d48bbf018e17842f680490f390b2e424828b10821564143831c851716c41d98465177e031c1f4804907ae24243a6890f0551098607b85b10595001e001800106221eec5578007101d02465eb8503138501b63a78b210616089c42d8344800f16c4003806d01fa124424b826112c501b6003854505d21d3c19d8091104e2c84472822700da11e409386510d020a2c511406d8b620ba43a78b2111ca089c373875310b61dbc2a288cd07a626740368a1714a2143c266868110cd024615680910f1e01d4382827681230c0c15c8276800f1eec174874f067621040038abb01fa125c2b68848800f0ce441385b105d21d3c19d8b2111ca089c42d86e7000e1d4c39683d5070a) (ReplayFast.packedGroup 6 0x2c44f740db82a20c4c00080f10b6205cc1f0882301560be4668802d01b504f60de89e1027a0a841db417382a20c4c07880010b62359c24b8b47161a0eec1d98813016229320a8c151010e0004531803308ce080403e4151876a021c019815082e30b7c3d2834f08ae2a344c9415194f604e6100807d1045049e16f8138810f000c046808f13b2021a073ca7b101d02c600082270006216c36d88db121e186423a8b450c7602c43f540db844e05ca055c8870c9e3152043c0031376023401983b510a2137429d808f01e2000c0008033011a06fc26e85b1068214cc4898b4714ae125c58685c310922f1c1d9876703961d2c19783d3188614da040c033000600042a2861d119a2b4a03ec6cd105d016e66b8354806b19c401a404d878a0c52020c23b00f900d64f380008067079c01a8033000217bc02081ab113d0106020804d0d9a00cc01a80010bde06ac12f404d808200042f78035006606ac4e880010bde11940e280030c860b1c31d861900b61c640268183023a30ac07340418082023a02dc003038a054400040518df219bc36d872b047a361a026c003038a00042f783e28083000c00081c5006a023402085ef00662abc18983e11b2a06246ad8225045a038418d82fb040e209a020c03500b6023a01ac041113e010443b8087006a00cc00181c5000217bc028831301b6130c02688a9023e2aac0558170809b00cc026800280a308041a184bf00a229740708e3b01020742020c087006a00cc366825f010e00d436680330006256410186fb08ae0d3c0f680970626036c10d8041105632546b58b5710de08d429b83df07060e9c00e825d03510106366821b0df60d3c001820308ae2564261804102e220cc0938d6b063a08d4629417197f20f3c0bd412787061e2a04bc6cd04062564100894d1b4a184c5488772807f130c41a859f007e0b141144087811e000400181c5010e00d4189808d108217bc06d84c3048e025c4248aab023e05ec055c5090d562ab41b6863d05a62c9204bc4c30002071401985ef0972156429b80c1063603846208cd1090e0ea41d68057080d021e001808d155e00ca01ac033000602340e28001030600d443b88a905ae01361ec8127113900d601a804d0066000c0c18087112e000c0e28001012e0894116831d062a038432c80b9015605463108d2e812f00042f78adf0006071400085ef0a6e02e408e856b0e3215244a288311ad62d5c0fa40878066000c0c1808d038a000416b808710de251418a84c306a620ca043c0010bde07140018719012e00d402681830066023404382d7019208941168537063a02e4070811d0c4a02aa01ac033129a04c4001818312b236943b9878b006a087c500404d8006060c019808d038a00044208aaf13760b5c047808703a608941168286806700cc0268819038a00042f789f681cf2c8c7168c710a59016e00181c508ca00042f7863b0c321c646ca80c9012e0ecc6ad8225045a1b9446d83f10dde039c025404d800208ac2f789308067016c40c805b000602344078813104605c40e280010bde054418980db0986082c112822d0066206c08f85cb155a2a241ea8c9f1a220132019c6cd038a00042f784b907b2086c2e7861509ce18ec22e80328417036c0018001102607142f789fb122a15bc2b583ad0a861524105881b148e2a1408f836d0ea22ab2105c4c309720f642ac862f080e121c02b83a881b7000c00081c50bde18742a28adf01b6233431e863b0ad20894169843108da210c199876306de292a0a8c80f0d9a204c001805f097e08040be8151101a04641b3821f00ce206c23c820a82e300040b88ccd102505c6001825b011a00040b88ccd103105c60018183038a00042f780970e3205c440d82d70192021c112822d00ce1edc08e862505a9019e39b84bd006a00e40334087800217bc0e2800301921c6404b89fb16921f045e3808710fd05c600085ef038a000c04b822b05d2258c3a780ed019205c212dc003011a191a10fc00306ce087a0f6c00303da0b143438228841733a4404825d0942096c3a8404189861b34001804104161974352421f965e000a105c4b90eba0c72020c5cf008220d4161822883130004001808d0b522102097c10d0f89049e1b38579136a15cc16c40bb992e1f3a04bc5f9067d00c63b387ea803f0c7408481111c2d001e0c287a4800700045318031012e000c000831d01c2227c00387cf003e071460f8877039e04dc59e8c4d0232068c45484f9166a324c5a38477059902d616f87f1074606140d78093016a02ec35885d70bcd007e01880971b41001e00f8031012e001c18e889f01c20b7c0008da5129a1ef41058a15038a21dc09c849707760ee40978490812f007c0038003000207140938189039e05fc51d86a50bbe313404a8a29012e073c0788b3d144e2d1c09b813d07761c6c52d418982fe0a4a093c12702ef062405c4171914615aa09cc4c3195504d614b8c34815701240ec84cf0271012609b8aa3099d00c60188049113e29ec4114049806204d400180010156206402487c48157000c0038001015605c43db841b039e2cf460f8b35189a04dc40d881308ee0b62055ca3b02fe15142d380eb02e21edc20d81cf167a04f460f8b35037e125c5a3881b004a193c0558169020a1b6c1098239133d05c66708a7882a7134c13c4135803e)) (q (ReplayFast.packedGroup 6 0x20d3c003034d0a2e2cd8000850f247c00040b381660002142c9d300010a0e209800084ff2bb4000427b91be00020ffc1ff000109ce00187fe84c334b4000425f88a2000212ec0030dad096e4dc800084ab2714000423d8f920002117c71f000104060018100845b220c000422b89e60002114c7550001089e3c88000807b00f400041b983720002112c5970001087e3cf8000843718b4000421780060f9a108c5950001082e4908000840f1cf400042039c6600020facb9f000107b64b0800083cf269400041e395fa00020f0c99b0001074e4088000838b352400041ab92de00020d4cd310001062647c800082f7348c0004173926600020a8cc15000104f659d800082732984000412f941e0002093c9490001046e300800081bf17fc00040d78af60002068c003077d031e3048000818b181400040bd8aea0002058c577000102062be800080db15fc00040518aaa000201ac553000100ce1e18000804716fc000401f800213cc16f8257067a0e8200bc0010ce21a7c2cb401183e22032001c55f0003000404680028003005c047801100060004019801f137a0b7c11a84d0803f00d400b80110046000c0c1805110da119400081c5099232fc00f890f0e9a0f5c1f4856711c9014600b808f0066049a011c0171b090046008801704f6008a024c2171451007e01a84650006060c019863b003e0952011c017103200d400880170f8a073c001800111920c7418a894501c20b9c17f8831026e044c33e83670af2046c00e847510bd007e30c801e8023005c008808e803f327c03640118006000400880350b62005c00f881900460a9c1c3811d01020ba444880b10092089c0ec8050804700440008017003e2064001803505d222442f685e1004620c433e8579136a046c42f4023804600cc00b868b042a035c020401f802e007a024c0030002004401a85b1070e02c408e8081000208bc1138003006a16c4019811d054e01240288ad301ca11ac36d852d0e521aac6bd40b198c2000201fc5df053d008e00b83b5113d004600b87c5004600042d38035000600cc1c3801703e6060c4de87a519ea0b5c11a883107c2115c008806f017a148a011c1c5006a000c01980170f8a07cc0c188970046206416f87a5069e11d43928993046a00fc436806d008a0932036c03508ca00041f780c707ae0ec45274023802e1f140978da515ba278a00bc0170006000401a85b1076a0234019802310a208dc0c1806d183e210416b81d280db3a1c13f4023802e000c01a8023039e03c404a8a5711921ebc01a8003000216c40648c590d5e02340198bc706da1ce45a2402380da000c01180b1063a256418a8111021202746b586630cb20e9c30a861d042102c60018001006a2d6400b8183013a35ac40d86150c3a0312011c023012725145c0402380da008c406803305be034446a804b8c562c7a011c035000216c400180c9002e0ed4019823104c2047441180930fe20c742ef834f01c2037c23a8c9314ae2f1a00bc04b076a000c00b87cf137605dc3db40178096000c0468bff0006000401a85b1002e025404680330192008c5ab8b590e721be45a2881d0bda1d9a011c04b000600d40c18023027201f66d281e0804700d40018001002e032402580eb0066119450a80230a7e03ec2a2861d1c2236ba025c0010b62005c01a800301fa295c3d78c9307f202540758c5912720db4357401780060234036801717fe26ea00bc003006a01b40c1807d0002005c33e8b5716b202742bc83671412186427e804b0162078a025c003006a060c0fc8139162e008e00085b1076627dc14283e8802f01b400b88c50f6d005e019806d1cb20b7c0f9880d0f4a115c02c806f018611740018001006a16c41a78475072e005c6498b470ece1bb409c83b307e2253c011804a8273000c01a8183000216c404682d7021b206c0338812802f01b40018035030600cc03e80e1021a002c11d862b002e07e44068307057104360f98033006a0c74406881b05be1e94086837308ae01d443288a7029a03441fe8470821b1a2c10a878d021a29d2058c5370f8d01b6470806d016102de0f9817080db0c240768003000200d42d880c910b601b448785470cf212345e740b181fe03b401a8003000216c40648b4913be0ee415b407d876a000c04680350066214411880910f9d013631580b6806b00d4026808f03f600cc000800300fa393a055c0750f19016e03d805a806b000c0588035011a02ac4078ad7000102c6001808d015601341ee885081570ed400180010b6201340fd8033006a02ac09c807d052902ae01a8313000216c402680ab144e0ee41dd83dd104602c423d8c5481570f740558822806b000c01a804d07ba01346d0408799c20c32026c003009a021c01a889e810f021c019804d05be1b34171837501b73384470404d876a054418980f1010e00cc06d8001142a05cc02686cd09c225dc2738913040a22ec25c80c10629013601980870002054418980f1142a05cc2d884970776013409e417390ee1b3427084f7012504f601982df07c2000c04681bf027a02041cc84c319ca093c22b82351ad620ea026c0db0066021c16f831d0bbe2004026409385be1fc404983a281b70ed40008151062603c424b83bb0b622c345a38033010e036c36680b109c2139c5c28b890d4902c60008d670b62) (ReplayFast.packedGroup 6 0x61c0358179000607a4043809101320ba418680e108220f6c10d8235064a0ca41a7811912fa0e6a043c01700ee07c4001808701320ba4059889f0626031652c883a816707c40594099904627c40084087802e07c40f4818700d60b7c1fa8243035e031c08d806f02ba09240a240778132000c1158017007a07ec03b80c5010e037441d836711ee03841f6814100a6071206ecd0d045600f416f80d3914e078a043c823101a27c41278249050901de00b81fb000608ac01e8077018a021c686889f05d203243ad84111152288c1d680d681930dcc35940c5802e000c03b80c51a1a227c5398312818b005c001808780ee020e686882280ef0e1c12180c702360924142808305ad000e00b83e1010e05e40c3806b018a0324069810d097e017c06e800305d2023c0c5807703b60c34133821a80ef01dc419410d85d2113c0478a710f7601dc3dc40d387c208ac01e80d303be017c25f82ad07ca0c0c117885481a7032404782e901a629c40c040d3811e0ab406980c9089e0f8408687c718ea398c6398c5b0db2288c3a180d0821b0ba4538808e81a705e401e851507b20ae42d040c9811e00f440784a7104605543db8195101a0f941178306818b005c043818700d60f8400181f100ba17cc55280bd85d202ce22a81cc80bb07a416f807900ba06ba043c087013302343784087802e0f840438d0d0005021e1c38225018e046c0018249050a020e08a87f680ff08b4277402b9132052200bc08300fe00ac00b8179010e081c1d6803d011e097c125848f08ee0a8c0ff892505fe0e94059884111e620aa043c08300fe00ac00b8179007a08ac06b83ad044a037c062829104be023c125808702aa230c72c87b905f6249418d847717c5021e01e8aaf163a21043dd8bdf011e02cc123878f0482086a041c07f005608ac041822b007a035c12a894d04820e9405981b88107023c01e8069089d01fe015808f002e0014407807f14f600140bc808304962102041c187000a203c0bc803d045e08ac04780830f7603744248a23075a032405e40838456023c01e80f7048e23dc10d8099104e08d412089930f1e0d3c0b2407f80560014047803d10a208ac034c0d701620eb42ef8ad88057019c015404d862a0c744ac82ff02f60e92015c017005601a4174817900fe013453d82cc80ff01340438083009b05fc12f817904c201fc0264069802e01a40154083830e22040bc803d045e037402f80830292045c06980d503fd020e0bf825f010606cc0db82188097097c6b6804a80d320640bf825f02f200f4115821f00960acc3db8069102602c42db84650bbe0b24293406990320f84034810c809709840254045852e0d9420c8c34806700cc036402b802e011409d8179021e00ac1748a7b11d622a400183e107b6130410d823504820ca408f87cf03e62a0c4d7410f83421b544548abb021e315c3e7418782f2061c11341a1903601a651183ad040d00ae4118069125a39c45588acb07c21d1c01580d0827704ec11581e500d22a84001808908ca06842ef81ba83430ba415387190c7618541148235064a0ca40d080150cdd06ee17485f50bca0054372829b177d04ae0f981850732201c0958191037501a60bc8823102625c44068161030a17cc2db84650c7601a429341e587c2077e550800282770e1c09d81df0486177c0f28757000602245148465054e08ca0f2c3870daa043c00187cf0112119407b818f054e190c427873883bf0f8436a8002827705e4411813b0496204a09dc211046a08942ef82850d3207943248ada808b227c40c82e9002e05e40ef8897008a239418680290bf60bd46f38235079e086a022c22b02f200f4022886d07b6090c04c85df1435011616f8897070e05e401e802f0f8a291c20e8329046a0abc093821b0e3a01141e783f30c2a321c09d86cf0516076429285df0e7218fa0efcaa105d205e411285df018e046c3fb816d033a077c43685b708ca236431d88310c2a061405741df84221d7c0f24017802e023c01e822b044a035c0c18423109214dc16d82c51081057e13082768193037c13b4017802e019e115831512b20c7417f817b074a081a00bc017044a03241718183052a037c06285df00ce29ec0af862b12d5057e53d8131070e057c2db846509921c6415381df0a5d057e06e862b1219019e37a8067102614dc12540c9802e089406f80c505c6060c06486f512d629ec31540c9802e089416d8183052a177c171815f05f216dc23284c901920a9c38c863b1212312c62c42f994e61efa0afc15f040d0b8e3d88537044a0b6c166c24b10d9005e16680170cad0b3629b8225002e0b6c04482cd10ed0a6e1d6806c849f08ac16f828b05c6093c221842105350bce290883084870b7c121828a85c700bc11582df0516229c1e542db807a0f1a121c443053d002e0058304844f090c11342d9862e20ea16bc0c702362e3a092c1e902c20614092424b88ca16dc12542d582fe0a3a166c465049708ac01e824a82bf204c0c185b708ca206c29b815e80e308ac03842c588ca16dc0af424b844a057c06b400184960002161c49b000105be0b7800085730e2400040dd86fe0002001c00301b901de00180768567000c1ae407180e200020afc15f0001032e065800085630b6c00042a386c20002017c02f00010a56303800085231e54000428f895e))) (q (q (ReplayFast.packedGroup 6 0x1d2c1d68033013201dc24b8a23138e03fc1e985b30b0d01de12f88310082159420684288067000c37a84bd0fd6029a00bc03704be00cc1ee86cd09ce005c27086a504c20a0c00781130639015e5b987b4802f00dc019836907ba106c00b843900ae23840524057806e1b3412f84b900ad01b612f80770d49015e28a81b50da206ba00bc3dd0836005c001861d11c202744064033809a00dc019805500ae1f1453d87b680af00dc019805508360acc21c405582fe097c0258d6d04c218ac0208a73194100ce0018055006614045a584df0dea1ec43248a7080ab1264019c05501b600ca028c0f7052a18ac11d8497075a020409c80b28067000c01b8055004600cc02b8cf50f72014411d8ca1006a037c058405780660f8453980030b5618743fd8439023a03cc07288e5044636f43a983d306d6161c63d836d0fe616ca02ac0030c3a00dc3db8819042e0274011880d0066014409e823b163e00d40584033804600dc0e980330caa18ac059403780aa015c233803680af022401bc091004601b402a816f0632015c01b80230f9e227c078817b0226035406781d1097214540b484b08123000c02a806d128a33d441d407f800616ac5048b4b16fe2d1c0458b6080db028402ac06d00fe00dc550805480ff01fc0364089800600dc10084bf00ae0036011805f14ba0034044406d809a01b2038c0030ce228245a589cd034a178c2f880f1167a1b8a036c037153e015c01e805d83d21d5c4b887b7101a2cf40c28161036a206a01ec0710f8900de02e803d006e227c011894d02de351c161831901ae0384509403780ba00dc454805710462aec44f4037806e00f202ec06d007900de25e805f006e09ea01ec09100ba22a401e802302de0c640708913113d024604d803d80ba00f43e788a91046290c02b403d80ae017401e80bb01221eda05dccc708360296489881a80bb01743e7849900ae085c44f40a180ae02ec411405d80ba026e4a2805705de25c4159883081233384565405d80ae126404887b7042e206202bc05700ba0d0c04d882300ae01740fd82e904fd026e036805c80ff3434017406d954200ba02ec04d00b901a667a800280bb01741bc882280bb015c0348aa10daa000c0fd85ab070e0174338861d13461ab40d2806d0bbe2b8a036c03305be07ec02e829905e609243f040698006015c03483e10b5617cc55281f10ce2268c30e83af176a18ec1b6836f05a60332034c00303f60e1c02e82df134618742d5834f06da0d9c1b7880d15a6177c101812f0c9a04843c6405780ae07e402b80691542208c0f9802300be01b404d883b0192095c172807e813723dc07081491416094a03fc161081a0e543318301045e1ef2036c00300ae07cc32b8231097a28ac0534069805e015a02dc0230149015e0268057017e016c03487cf018a208a034c69d0c9219dc22a880c80b7015c05f80230066016c3e7882300d207b45c740698006131c07b883b05be008c1c380690b5633d4427806d000605b414c81ab053e09a415f806f014206bc0ee80ae80d3000c26380f71076008c2d58cf5109e01a4036c5df054e24bc0c7873880d3000c0b6842b053201b40d5827d057e0eb415e80af12aa0674454405b85be016c4b88a730f71016e00180230f6e20341788d670cee1a642ef829900da06ac22d83ad024e288c24b848f07f60fcc40d80f508ee12cc256811909f20ca419387710472262202bc05b00a2008c03f40518006059c3fe842b0046014404d8427100e015c12882450576358a028c1670d2a10ac011805112760c041ca82e513620aec1a5405b80d2016c001802305be00cc3b2897319ae091412889b100ae10343de4069817e0b7c0198003004601a432a865b0cc602cc0b380d2817f02fc026c023009a05ca05fc89f039a000c40c889f0f8a17a401182df0066265427784d9017e198c069c34b043a116c4d840bf8006008c11780b110d6177c4e682aa8067008c06380328167196c33180350a0d02665ab8b59047d024653d803c80cf016c14f403d83ae227a001c0670005005e1ee86cd010a098453d87688007005c001803d045602c406f83dd0ed2138453d813c81130cac08b40858d9a367c03bc4e1027901c620d843880d71b34147403f85fe042418d401f94ea1ee2001c06700d600fc0018357002e1d5c550808f030e27840f4801f01b501ae01f800306ae00fc001806b14f6023a035c03f000601ac68682df045600f406980da80d700fc0018d0d005e036a01fcddb02f2000c4118017030e25c44068aa1007e2784092403f92b6203a01dc65d090e08541d44029849209d458f4003802e08ac001807700d601c4098803b005200fc428887701120b44503808504c60d641ad89070bbe383c446806c807f23ac0474029807600a442883171076092431482d7017d00a601d86f1005231cc63a844b18b616dc042876706b61e0443d879d0c4e0c82014c131011e2104174844b11ca2c844708c7318ea316c19b80290dca24d43a6870d041a0f546188e8c8077203c2538823102616dc4b8880d0cd231cc63a844b18b61b943b387810c4e00fc01d881b024621ec190879c80771bbc3a6813102f2126425d851507ae2b443c6801d00ea042c029803b075a35fa01fc2e70c920b3c1fb869b025201bc01f407180d601c422740878d12203a035c01700ee) (ReplayFast.packedGroup 6 0x1c0f8401b800e07ec008801303d2006c1fa86d505be06bc037829f0bbe27aa008c0070026004402e88188023000c3db800d1026001c00981e9002227c41788079020a2c0440c40198f7229cc0e64013800e00640098025000616ac30e800d006e1b340be8031000633d441540378006187443b803187a230a41b583230b19009600380131a1a000c100806b004a00c401b40258006009441140198006001c00c80130402010467a883302e2343428f88a88083000c25d820111c2029c070834f0d66053201bccf502e220ea018c0250005004e00c8007002600c46868c97062500c61ee8d0d06f1004e00980db003100be001861d0d5a28245b0836d03dd005e0e58ba48027001c00c800303f601ac00b87cf113e03dc52b8012804b19c40094019800e009400c8082804b000c003802500d6208c338802f0402004a017c00700d6208c3db8071103100961ee88231a1a0f7441180178ce207ec0018013853a2822003c013000e009401782d5013e05fc0be803705d20c34654830b01c203e41118a8f0e860b5404f8a7b08ca05fc0be8041002e01140184041869e24640d74017800611940bf85ab002e20cc1e88021034d00de00182e90b560034415830d01f203a42a588e5044623a436d8281006e190c2fa815b0d02010a01bc8e908c611ac40a81588063000c2d58147069100be009800700aa29ec14640258006004c003817f001a204c025802f02fa203423282d50a9600940d781fd006213042294031800605fc025825f02d2149c27c8279084210ac476402b82d2199a012c003001a204c232817f0096005c40d85ad188a0f44012847f004209cc07584f48043000c23285ab086623241b88642802f05fc12f8169036208641d084f9027d001e0098007002e00340188037005600c455080211076061402040218006003409888f7008a239401082231992011c27d85ad07a2379c27a8102808f000c2d588e504460ba423281470262227c00a8b210cde1b6c29782d3105a1c2c03985851d19010600181f30b5600340b0812b073222a41638807113e36d4039816309f2185443080ae806f000c23285ab028631cc62d8c750d3a0254297864503861e746588c488063003443b8aa1001a0b7c4b8882b0d4206142ef80510f49005e0038013000600342d58387002e00c401b8465028e01043e785f318e6316c63a8719032e04d43ce40418bd20dda00bc0030b56050c00b8c730d3a316c63a8095145219140e183fe806300c402087cf0daa1f12020c00308ca0b7c2d5800d070e01040d780a303ee01bc14f85df018e190c1548cc908e21ce406181c703462442020c00308ca0b7c2d58041008e22a40b480490bbe0b5c31d816d033a041a024c00302d20a7c14c806f00f60afc0248065015d01260ce819104da2e3a020c00308ca0b7c2d58971008e010441981690092177c063811b0c763324584861509f205b40574049800605a414f829900de01ec15f8049015e05ac0b68b08809306740c8826d1611010600184650b560e1c0b080410bbe2114153863b0c2a332427c8297015e1ce432c80a307ed01063ac82df053e048403a82c3074a0202018c00d10ee00341c3811510d9001e0098823001a204c2328aa112e214bc40681bd000d00ae00182df03e61e940d7805900de093422d815c802f21dc66387be8027000c00b802b0b56013402480410062000c30e87fb0b56003453d88e101da03fc11d862b033e24342e1801308c62c5c2d988cc8027000c2d5861d1356004c3204041870e0a5402d80030b5618742328cc90c8214bc28280ad0081016e001800d19ea20ac16f817100a30a641358880809300ac026800d0092000c30e87fb0b560be42328c510c8217d42f28b2105120ada024c003002e00ac026861d0b560e1c024800d0f7e0fac028404d800616ac00688130062000c30e85ab001a204c2328641199214bc28281bd015a000c1c387a50e720d3c1528a9c8093119432084370992010606c8738806f21dc2f487be805700ac40c80030c3a00341c3886d0b5e119467a80310c8220c406c8049016d00ce00185af0063000c30e87fb08ca314432081470bea1794169803110e100ae01e802a805f105c3db402b8006187400b800d070e16ac40c886d098a1f143d8846518a21324053864106da01045148cc90b86076459185f50e71005e6ed80170006003454f8142802f000c118800d002e0b7c015887718a233d42ef8067107500ae00182df0c3a16ac1c389a31a320d3c28283f5035a0a8456985df031a0a7a00bc0030b561874686807310ee3144009c2e905120c2a006c03707c2005c00980970006005c0098201097e00dc00683dc80330214034880c8027013400b801300be008c47080e11956094c403823503d600aa009c003006e00bc0bf817d00be008c04f85ab04be206440680190066016c03b88ed087e10ec009405b8caa05a40d484b510350066178819306ca2f5c00c805a80ef000c21581528067000c2ef813d098e24bc1638256805f008c019802f00ee29ec3d88439097a03842ec8807195501de001861d0ff616ac1f086f5093212f40538095033e0db4337874d07a631ec43e85f50f3900ce001805f004607cc01b89ad04ae0b94163802f0c3a16ac12f83e10ff618f432085df0bca17d422e846b0d4a080c3b380130726)) (q (ReplayFast.packedGroup 6 0x139c2708b1f0b8632dc5178003146a0d4417886f90cde00a4193838d0e621c344028031007e0cc2006c0150016008c0048005002a003c46082d10722005c0cc80370bea00f401a88e50006088c00680330dce00bc3a480d10059005e0cc834f05a2023401b85f311520eac28a816900060584057803313d1003e00a800b002a00240468005003200741568275049200b400780170c5209c43de4017804600e46398c7518b61b9400b87470042034200bc0170035001e25480068087283400340419b4a001a01fce650035000e5a08002807b397c00d403b94ba001a01cce63003500360068906806f00347358002806b2c8400d4033801a383a018c00d1c52006a000c001155e001a017cc45000500b6511801a8057244c00d40298472000a013c053000d009624a801a804716ac001402187a2000a00fc0fd00350076004801500320b64001800d000e006c00485ab1cc6126400284931642108c6398c7518b624d42d98017056e0bb410683d1061a36bc00e80e10c3e12fc02f8337159a052a00cc01b001a0054590801f11520ba447288e118e631d462d86e501fe1c3400c88e8803f006c0038009000a108c25d851502d22b4401082ad04ea092400f800f80ea08f40074021802a002416c801b001a0054174830d01fe23945908c7318ea316c12e86e5041a2bea00fc03b074e12b200ac01b104600242118005094e05d44b8880d055a00a411e827101550026004801f07ba006c00080e680130004004801f101e006c0008a7b04ee00540088a22802b006c2e18e6300420ba4472801504461dbc0f083ad177e1fd45b382970a1d008600d800114f608dc000815e8013000400f880f00120f74005ca7b0035002600080030036003400f880f0b56002400580fd092e12445268b21005a192c12e88cd04720884537400b80360004407801f0012097c13b823b006a07840f682cb075a008c2478a23079611dc424800b0055002600d8a7b0011007e00086f0803b006c437882b08f20bac744401b8002023a009c1f9000d00360988007801a018c00d8313000e28f40018001000e023c006806300360c4c22780130b560b4446187b905f61cfc001800d05a2004c18d80e104de2d1c49785df03ce07d411d80231a35001e0018001001a018c00d8313000e16ac5a0801d11e60c3a00ec0030002006c009808f001a018c18980070b562d04077401b80020034031808f00262b2c4b880e1003d004e0008003001a018401380630626023c04381810b562c8463a8c5b18e61b9415b870d002e004c1e88e63126a25b400cc20d1d19005e0018c750dca1c8c59082b709560402009c31318e631d462d86e50e8e398c0688ab0801b00040068013002e171a006c0010026001c1e080010f76023c736800c802f0004003893f0195004e00080030b561eec003808f001a073c0788b3d119228a45a381370116296c626400d8002023c3dd800d000203dc00b801304ed005e0008acb10a1001e00080030036187400c85ab011e26ec00380f100ae06fc00e8265157e005c0178645119a22b200ec0030c3a16ac02b83e10046062452b80030c3a16ac2c48a0900fe0c7c61d401b800226ec04782b3000d006600080071376023c0788e6d089e0a3c11b89970027125c008c3ad03c1001e000834d000e0036682880e801300041ee8237051d001e000808f14e626ea000c0090152001c00081f90012004400c800d04be35b407188ec801b000c00080b503f225142d5800d10ee20ec23282f1002622a41e8854b0ae213040ea8527035e13ec0108095028e1e7200cc011000e0004004817f08cd004e00184650b561264676854b01d60254293852f028e066c42587410cde03ec3bb88e90a1e153423d84cb0ca100460098007801202a40088001000e05dc3e74007800e002400c817f082e0a4a00cc011000e119451f8da10001001e00687bf000e0acc4364011801200440f48aa101690046008846512e2000400c8a3f1b7d00660498000802325c400d40098012000c0008131025900260088001001201a400c825f0d9a1384352894502a1006e000800d128a20aa004c183003600cc004401980022514034883a8013060c00d800900060a54000800d062a0b7c1708659082e02e2004c003000200440068009003210d200dc00300020034004886f00330c5426280c080230044009c00112e201f2008c6710002004418a831d0cc60bfc089803905610046000803f12b20c7418a81110cc60e9415840078002003418e8959007e2fa2000c0070026004400c801b004a0d3c001800104020072012c003000208040f4800d00120e8440382dd04120bdc10786150b021e84210816b043204e468d814902320ba4006830d004a0f7407e8003112e30a44364025800621dc61488a88037001c0098019104607a40364019800e00440098019004a006c0c280bc8037000c2d5801a804b000c000820103d20b7c1d0834f003b23840708140803307a400c81c10006003440985af003708040a7401983d2055c1be4011800e00441898019192e001c00883130026208c0018085101a0bc40f484e704be0034409801b069e0414523801d103614540b483cb03c209e200dc003036a206c1e8811f056a0b046144019800e004418983dd06ee208a008c01100321d5c01e40198022004c00d89f10032) (q (ReplayFast.packedGroup 3 0x2c00482d11462000c027825f07160d3c0da826100560812003c383063200ec33186590426086430a80070c7a009c2ef83cb0101002e002838300020234001825b12b20104021804e8007002400289450002008c4ad883b196e04cc002838307560bc40018a2f146a0c9c1c6866f058e08d4386824d0062009c1e287bd007e0964105400180020012004c013000b0054005800d00120014046804f04be003c168838b069e06d40e4881b002200b200ac009000a0f74006400f801a0024002808d009e139c1ee828709c2003c00f88f7061a2c2432781e1075a0092007c0090046003400283dd011a013c143880d0266) (ReplayFast.packedGroup 1 0xc00280010016002401182d114620234027825f07160d3c2738391037a001c0708001011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482482 : (runProg 6 (evenMask 217) (s2482482,get4 s2482482 0) p2482482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  intro h3 h27 h28 h30 h33 h44 h56 h58 h59 h60 h64 h82 h84 h92 h94 h106 h110 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482482 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R u1 Z5 1),(R u1 Z5 1)⟩,Z803,Z1865,Z2786⟩,⟨⟨(R Z298 u69 69),Z4117,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1077,(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨Z461,(R u121 Z1279 121),Z2388,Z3390⟩,⟨(R u110 Z682 110),(R Z1600 u91 91),Z2594,Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4029,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z859 u82 82),(R u101 Z1892 101),(R u56 Z2815 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4139 u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z509 27),(R u27 Z1353 27),Z2432,Z3488⟩,⟨(R u7 Z722 7),(R Z1657 u92 92),Z2646,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4067,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z947 84),(R u101 Z1937 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u71 Z370 71),(R u71 Z1172 71),(R (R Z2270 u106 106) u124 124),Z3261⟩,⟨Z577,Z1490,Z2486,Z3613⟩,⟨Z761,(R Z1737 u33 33),(R (R Z2694 u120 120) u124 124),Z3949⟩⟩,⟨⟨⟨Z189,Z4092,Z189,Z189⟩,(R Z1044 u5 5),(R u56 Z2023 56),(R u121 Z2942 121)⟩,⟨Z440,(R u84 Z1220 84),(R u110 Z2358 110),Z3323⟩,⟨(R Z625 u5 5),Z1563,Z2547,Z3689⟩,⟨Z780,Z1818,(R u56 Z2754 56),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4015,(R u65 Z19 65),(R u65 Z19 65)⟩,Z809,Z1869,Z2798⟩,⟨⟨(R u7 Z315 7),Z4121,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1089,(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨Z472,Z1296,Z2401,Z3417⟩,⟨Z689,Z1614,(R (R Z2616 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,Z881,(R u101 Z1899 101),Z2843⟩,⟨⟨(R u7 Z340 7),Z4145,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),Z2203,Z3227⟩,⟨Z523,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3500⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1703 65) 101),Z2650,Z3926⟩⟩,⟨⟨⟨Z159,Z4071,Z159,Z159⟩,(R u84 Z1003 84),(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨(R u1 Z392 1),Z1184,(R u37 Z2287 37),Z3294⟩,⟨(R Z593 u92 92),(R Z1497 u94 94),(R u57 Z2497 57),Z3641⟩,⟨Z768,(R Z1759 u106 106),(R u37 Z2710 37),Z3953⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4103,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1050,(R u56 Z2030 56),(R u121 Z3036 121)⟩,⟨Z446,(R u57 (R u27 Z1239 27) 57),(R u110 Z2370 110),Z3328⟩,⟨Z637,Z1568,(R (R Z2562 u58 58) u178 178),Z3703⟩,⟨Z788,(R (R Z1839 u44 44) u164 164),Z2762,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4021,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z819 1),(R u37 Z1876 37),(R Z2803 u120 120)⟩,⟨⟨(R u71 Z320 71),Z4129,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1102 u30 30) u150 150),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z483,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2409,Z3430⟩,⟨(R Z699 u94 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2626,Z3896⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4056 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z885 u20 20),(R u37 Z1906 37),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z344 7),Z4151,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),Z2219,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z546,(R (R Z1468 u30 30) u157 157),(R u110 Z2463 110),Z3519⟩,⟨(R u71 Z745 71),Z1724,(R u60 (R u56 Z2658 56) 60),Z3938⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4077,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 (R Z1019 u82 82) 84),(R u37 (R u7 Z1973 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z418 65),(R u56 Z1197 56),(R (R Z2299 u46 46) u173 173),(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z597 u92 92),(R u27 Z1554 27),(R u121 Z2516 121),Z3649⟩,⟨Z772,Z1773,(R Z2722 u181 181),Z3959⟩⟩,⟨⟨⟨Z288,Z4107,Z288,Z288⟩,Z1056,(R Z2058 u120 120),(R u57 Z3106 57)⟩,⟨Z453,(R u57 (R u27 Z1248 27) 57),(R u110 (R Z2377 u106 106) 110),Z3359⟩,⟨(R Z651 u69 69),Z1577,Z2573,Z3754⟩,⟨Z795,(R (R Z1844 u44 44) u164 164),(R u56 Z2767 56),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4025 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z833 u145 145),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u56 Z2808 56)⟩,⟨⟨(R u71 Z328 71),(R Z4133 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1124 u82 82) u94 94),Z2170,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z493,(R (R (R Z1338 u82 82) u92 92) u122 122),Z2420,Z3469⟩,⟨(R u7 Z713 7),(R (R Z1653 u92 92) u94 94),Z2642,Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z932 27),(R u101 Z1932 101),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z364 71),Z4157,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1165 71),Z2254,Z3246⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1472 u30 30) u157 157),Z2470,Z3545⟩,⟨(R u71 Z751 71),Z1729,Z2676,Z3944⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4084,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,(R u101 (R u71 Z1999 71) 101),(R u121 Z2938 121)⟩,⟨(R u65 Z427 65),(R u84 Z1209 84),(R u110 (R u101 Z2311 101) 110),Z3318⟩,⟨Z605,(R u27 Z1558 27),(R u121 Z2529 121),Z3665⟩,⟨Z776,Z1799,(R u101 Z2742 101),Z3965⟩⟩,⟨⟨⟨Z292,Z4113,Z292,Z292⟩,Z1067,(R u57 Z2067 57),(R u57 Z3116 57)⟩,⟨Z457,(R u57 Z1254 57),Z2382,Z3384⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z1588,(R Z2590 u82 82),Z3767⟩,⟨Z799,Z1858,Z2772,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,Z1866,Z2788⟩,⟨⟨(R u7 Z305 7),Z4118,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1080,(R Z2086 u33 33),Z3129⟩,⟨Z462,(R u121 Z1280 121),Z2389,Z3412⟩,⟨Z683,(R Z1604 u91 91),Z2607,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,Z869,(R u101 Z1895 101),Z2817⟩,⟨⟨Z334,Z4140,Z334,Z334⟩,(R u7 Z1132 7),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u110 Z3198 110)⟩,⟨(R u27 Z512 27),(R u27 Z1358 27),Z2435,Z3491⟩,⟨(R u7 Z723 7),(R (R Z1658 u92 92) u94 94),Z2647,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4068,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z950 84),(R u101 Z1938 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z386,(R u71 Z1174 71),(R (R Z2272 u106 106) u124 124),Z3262⟩,⟨Z579,(R Z1494 u94 94),Z2488,Z3632⟩,⟨Z762,Z1750,Z2700,Z3950⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,(R Z1046 u5 5),(R u56 Z2025 56),(R u121 Z2943 121)⟩,⟨Z441,Z1222,(R u110 Z2359 110),Z3324⟩,⟨Z628,(R u27 Z1564 27),Z2551,Z3690⟩,⟨Z782,Z1819,(R u56 Z2755 56),(R Z3971 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,Z811,Z1870,Z2799⟩,⟨⟨(R u7 Z316 7),Z4122,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1097 u30 30) u150 150),(R Z2112 u106 106),(R u121 Z3138 121)⟩,⟨Z477,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2404,Z3424⟩,⟨(R u110 Z691 110),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4053,(R u1 Z44 1),(R u1 Z44 1)⟩,Z882,(R u101 Z1901 101),Z2847⟩,⟨⟨(R u7 Z341 7),Z4146,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1141 7),Z2214,Z3231⟩,⟨Z526,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3501⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),(R u60 (R u56 Z2652 56) 60),Z3928⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4072,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z1015 84),Z1958,(R u57 Z2926 57)⟩,⟨(R u1 Z398 1),(R u56 Z1186 56),(R u37 Z2290 37),Z3300⟩,⟨Z594,(R Z1498 u94 94),(R u57 Z2499 57),Z3644⟩,⟨Z769,(R Z1760 u106 106),(R u37 Z2712 37),Z3954⟩⟩,⟨⟨⟨Z284,Z4104,Z284,Z284⟩,Z1051,(R u56 Z2031 56),(R u121 Z3037 121)⟩,⟨Z447,(R u57 Z1242 57),(R u110 Z2371 110),Z3351⟩,⟨Z641,Z1569,(R (R Z2563 u58 58) u178 178),Z3750⟩,⟨Z790,(R (R Z1840 u44 44) u164 164),(R u56 Z2764 56),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z821 1),(R u37 Z1879 37),(R Z2805 u120 120)⟩,⟨⟨(R u71 Z321 71),Z4130,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨(R Z488 u106 106),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2411,Z3443⟩,⟨Z705,Z1641,Z2632,Z3898⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4057,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z887 u20 20),(R u37 Z1908 37),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z361 71),Z4152,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),Z2220,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z547,(R (R Z1469 u30 30) u157 157),(R u110 Z2464 110),Z3521⟩,⟨(R u71 Z746 71),Z1726,(R u56 Z2659 56),Z3939⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4078,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R u37 (R u7 Z1974 7) 37),(R u121 Z2935 121)⟩,⟨(R u65 Z421 65),(R u56 Z1198 56),(R u110 (R u101 Z2304 101) 110),(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z598 u92 92),Z1555,(R u121 Z2519 121),Z3651⟩,⟨Z773,(R (R Z1787 u3 3) u33 33),(R u101 Z2729 101),Z3961⟩⟩,⟨⟨⟨Z289,Z4108,Z289,Z289⟩,Z1058,(R Z2060 u120 120),(R u57 Z3110 57)⟩,⟨Z454,(R u57 (R u27 Z1250 27) 57),(R u110 (R Z2378 u106 106) 110),Z3372⟩,⟨Z652,Z1581,Z2579,Z3755⟩,⟨Z796,Z1848,(R u56 Z2768 56),Z4001⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z849 65),(R u101 Z1889 101),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z330 71),(R Z4134 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1126 u94 94),Z2188,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z496 27),(R (R (R Z1339 u82 82) u94 94) u122 122),Z2424,Z3470⟩,⟨(R u7 Z714 7),(R (R Z1654 u92 92) u94 94),Z2643,Z3910⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4063,(R Z87 u82 82),(R Z87 u82 82)⟩,(R u27 Z935 27),(R u110 (R u101 Z1933 101) 110),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z365 71),Z4160,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),Z2256,Z3258⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1473 u157 157),(R u110 Z2473 110),Z3551⟩,⟨Z754,Z1732,(R u84 Z2677 84),Z3945⟩⟩,⟨⟨⟨Z185,(R Z4086 u106 106),Z185,Z185⟩,Z1025,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121)⟩,⟨(R u65 Z428 65),Z1210,(R u101 Z2313 101),Z3319⟩,⟨Z609,(R u27 Z1559 27),(R u121 Z2532 121),Z3666⟩,⟨Z777,Z1813,(R u101 Z2745 101),Z3967⟩⟩,⟨⟨⟨Z293,(R Z4114 u106 106),Z293,Z293⟩,(R Z1072 u69 69),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨Z458,(R u121 Z1268 121),Z2383,Z3385⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1589,(R (R Z2591 u82 82) u122 122),Z3769⟩,⟨Z800,Z1859,Z2773,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,Z806,Z1867,Z2796⟩,⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1082,(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨Z467,(R Z1282 u91 91),Z2392,Z3413⟩,⟨(R u110 Z685 110),(R Z1605 u91 91),Z2613,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4033,(R u1 Z39 1),(R u1 Z39 1)⟩,Z871,(R u101 Z1896 101),Z2821⟩,⟨⟨(R u7 Z335 7),Z4141,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1135 7),Z2197,(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z515 u3 3),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2444,Z3493⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),(R u56 Z2648 56),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,(R Z969 u91 91),(R u110 (R u101 Z1939 101) 110),(R u57 Z2923 57)⟩,⟨Z387,(R u71 Z1175 71),(R (R Z2275 u106 106) u124 124),Z3263⟩,⟨Z583,(R Z1495 u94 94),(R u57 Z2490 57),Z3633⟩,⟨Z764,Z1751,(R u37 Z2703 37),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z261,Z4100,Z261,Z261⟩,(R Z1047 u5 5),(R u56 Z2028 56),(R u121 Z2944 121)⟩,⟨Z443,(R u84 Z1225 84),(R u110 Z2365 110),Z3325⟩,⟨Z631,(R u27 Z1565 27),Z2557,Z3696⟩,⟨Z785,Z1822,(R u56 Z2757 56),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z814 1),(R u37 Z1873 37),(R Z2801 u120 120)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4123,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1099 u150 150),Z2126,(R u121 Z3142 121)⟩,⟨Z478,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2406,Z3425⟩,⟨(R u110 Z693 110),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4054,(R u1 Z45 1),(R u1 Z45 1)⟩,Z883,(R u101 (R Z1904 u69 69) 101),Z2850⟩,⟨⟨(R u7 Z342 7),Z4147,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z540 u91 91),(R (R (R u27 Z1367 27) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u71 Z740 71),Z1712,(R u56 Z2653 56),Z3930⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4073,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R (R u84 (R Z1017 u82 82) 84) u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2927 57)⟩,⟨(R Z410 u137 137),(R u56 Z1191 56),(R u37 Z2291 37),Z3306⟩,⟨(R Z595 u92 92),Z1499,(R u57 Z2503 57),Z3645⟩,⟨Z770,(R Z1763 u106 106),(R u37 Z2714 37),Z3955⟩⟩,⟨⟨⟨Z285,(R Z4105 u106 106),Z285,Z285⟩,Z1053,Z2033,(R u121 Z3039 121)⟩,⟨Z450,(R u57 Z1244 57),(R u110 Z2375 110),Z3352⟩,⟨Z644,(R u27 Z1571 27),(R (R Z2565 u58 58) u178 178),Z3752⟩,⟨Z791,(R (R Z1842 u44 44) u164 164),(R u56 Z2765 56),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4023,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z823 1),(R u37 Z1880 37),Z2806⟩,⟨⟨(R u71 Z322 71),Z4131,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1112,(R (R (R Z2142 u46 46) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R Z490 u106 106),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z2414,Z3445⟩,⟨(R u7 Z707 7),Z1642,Z2636,Z3902⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4058,(R u65 Z66 65),(R u65 Z66 65)⟩,Z917,(R u37 Z1911 37),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z362 71),Z4153,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1161 71),Z2221,Z3244⟩,⟨Z557,(R (R Z1470 u30 30) u157 157),(R u110 Z2465 110),Z3522⟩,⟨(R u71 Z748 71),Z1727,(R u60 Z2661 60),Z3941⟩⟩,⟨⟨⟨Z182,Z4080,Z182,Z182⟩,(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R u121 Z2936 121)⟩,⟨(R u65 Z422 65),(R u56 Z1202 56),(R u110 (R u101 Z2307 101) 110),(R (R Z3316 u120 120) u124 124)⟩,⟨Z599,Z1556,(R u121 Z2523 121),Z3661⟩,⟨Z774,(R (R Z1788 u3 3) u33 33),(R u101 Z2732 101),Z3962⟩⟩,⟨⟨⟨Z290,Z4109,Z290,Z290⟩,Z1060,(R Z2061 u120 120),(R u57 Z3111 57)⟩,⟨Z455,(R u57 (R u27 Z1251 27) 57),(R u110 (R Z2380 u106 106) 110),Z3375⟩,⟨Z653,Z1582,(R Z2588 u122 122),Z3756⟩,⟨Z797,Z1852,(R u56 Z2769 56),Z4002⟩⟩⟩,⟨⟨⟨⟨Z35,Z4027,Z35,Z35⟩,(R u65 Z851 65),(R u101 Z1890 101),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z331 71),(R Z4135 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1127 u82 82) u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u27 Z499 27),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),Z2427,Z3472⟩,⟨(R u7 Z716 7),(R (R Z1655 u92 92) u94 94),Z2644,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1934 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z367 71),Z4161,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),Z2258,Z3259⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1485,(R u110 Z2474 110),Z3608⟩,⟨Z758,(R Z1734 u33 33),(R u84 Z2683 84),Z3947⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4088,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1028,Z2011,(R u121 Z2940 121)⟩,⟨(R u65 Z431 65),(R u84 Z1213 84),(R u101 Z2317 101),Z3321⟩,⟨(R Z620 u5 5),(R u27 Z1560 27),Z2537,Z3668⟩,⟨Z778,Z1814,Z2748,Z3968⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4115 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1075 u69 69),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨Z459,(R u121 Z1270 121),Z2385,Z3386⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z1594,(R (R Z2592 u82 82) u122 122),Z3810⟩,⟨Z801,Z1861,Z2778,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4012,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z808,Z1868,Z2797⟩,⟨⟨(R u7 Z314 7),Z4120,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1083,(R u121 Z2106 121),(R u121 Z3136 121)⟩,⟨Z469,Z1288,Z2394,Z3415⟩,⟨(R u110 Z687 110),Z1606,(R (R Z2615 u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4050,(R u1 Z40 1),(R u1 Z40 1)⟩,Z873,(R u101 Z1898 101),Z2832⟩,⟨⟨(R u7 Z339 7),Z4142,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),Z2201,Z3211⟩,⟨Z520,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3495⟩,⟨(R Z728 u143 143),(R u101 (R u65 Z1698 65) 101),(R u60 Z2649 60),Z3924⟩⟩,⟨⟨⟨Z156,(R Z4070 u106 106),Z156,Z156⟩,(R u84 Z1002 84),(R u110 (R u101 Z1940 101) 110),(R u57 Z2924 57)⟩,⟨(R u1 Z389 1),Z1182,Z2276,Z3293⟩,⟨Z590,(R Z1496 u94 94),(R u57 Z2493 57),Z3635⟩,⟨Z765,Z1754,(R u37 Z2708 37),Z3952⟩⟩,⟨⟨⟨Z264,Z4102,Z264,Z264⟩,(R Z1049 u5 5),Z2029,(R (R u121 Z2945 121) u122 122)⟩,⟨Z444,Z1235,(R u110 Z2369 110),Z3327⟩,⟨Z635,(R u27 Z1566 27),Z2560,Z3701⟩,⟨Z787,Z1831,Z2760,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4019,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z817 1),(R u37 Z1875 37),(R Z2802 u120 120)⟩,⟨⟨(R u71 Z319 71),Z4128,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1101 u30 30) u150 150),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z480,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2408,Z3427⟩,⟨(R u110 Z696 110),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2621,Z3870⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,Z884,Z1905,(R Z2855 u120 120)⟩,⟨⟨(R u7 Z343 7),Z4148,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),Z2218,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z545 u91 91),Z1447,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3506⟩,⟨(R u71 Z742 71),Z1723,(R u60 Z2655 60),Z3936⟩⟩,⟨⟨⟨Z178,Z4074,Z178,Z178⟩,(R (R u84 (R Z1018 u82 82) 84) u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z2928 57)⟩,⟨(R u65 Z415 65),Z1196,(R u37 Z2294 37),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z596 u92 92),Z1553,(R Z2511 u33 33),Z3647⟩,⟨Z771,Z1765,(R u37 Z2716 37),Z3958⟩⟩,⟨⟨⟨Z287,Z4106,Z287,Z287⟩,Z1054,Z2055,Z3105⟩,⟨Z452,(R u57 Z1245 57),(R u110 (R Z2376 u106 106) 110),Z3353⟩,⟨(R Z647 u69 69),(R u27 Z1572 27),(R (R Z2567 u58 58) u178 178),Z3753⟩,⟨Z794,(R (R Z1843 u44 44) u164 164),(R u56 Z2766 56),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4024,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z827 1),(R u37 Z1885 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z327 71),(R Z4132 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1123 u82 82) u94 94),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3158⟩,⟨(R Z491 u106 106),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2418,Z3446⟩,⟨(R u7 Z710 7),Z1652,Z2641,Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z928 27),(R (R Z1931 u46 46) u166 166),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z363 71),Z4156,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1163 71),Z2222,Z3245⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1471 u30 30) u157 157),Z2469,Z3524⟩,⟨(R u71 Z749 71),Z1728,(R u60 (R u56 Z2664 56) 60),Z3942⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4083,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 (R Z1022 u82 82) 84) u92 92),(R u101 (R u71 Z1997 71) 101),(R u121 Z2937 121)⟩,⟨(R u65 Z424 65),(R Z1203 u20 20),(R u110 (R u101 Z2310 101) 110),Z3317⟩,⟨Z602,Z1557,(R u121 Z2525 121),Z3663⟩,⟨Z775,(R (R Z1791 u3 3) u33 33),(R u101 Z2736 101),Z3964⟩⟩,⟨⟨⟨Z291,Z4112,Z291,Z291⟩,Z1064,Z2064,(R u57 Z3112 57)⟩,⟨Z456,(R u57 Z1253 57),(R u110 (R Z2381 u106 106) 110),Z3382⟩,⟨Z663,Z1583,(R (R Z2589 u82 82) u122 122),Z3757⟩,⟨Z798,Z1856,Z2771,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4028,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z856 65),(R u101 Z1891 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z332 71),(R Z4138 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1128 u82 82) u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3183 u30 30) u46 46) u58 58) u190 190)⟩,⟨(R u27 Z503 27),(R u27 Z1352 27),Z2430,Z3475⟩,⟨(R u7 Z720 7),(R Z1656 u94 94),Z2645,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4066,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z944 84),(R u110 (R u101 Z1936 101) 110),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z368 71),Z4167,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),Z2267,Z3260⟩,⟨Z576,Z1487,(R u110 Z2475 110),Z3610⟩,⟨Z759,(R Z1735 u33 33),(R u84 Z2689 84),Z3948⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4090,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1032,Z2022,(R u121 Z2941 121)⟩,⟨Z436,(R u84 Z1219 84),(R u101 Z2320 101),Z3322⟩,⟨(R Z621 u5 5),Z1562,Z2541,Z3670⟩,⟨Z779,Z1817,Z2753,Z3969⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4116,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1076,(R u57 Z2076 57),(R u57 Z3123 57)⟩,⟨Z460,(R u121 Z1271 121),Z2386,Z3388⟩,⟨Z680,Z1595,(R (R Z2593 u82 82) u122 122),Z3813⟩,⟨Z802,Z1864,Z2784,(R Z4008 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482482 ok2482482)
