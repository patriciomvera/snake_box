import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2369179 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 17114325167) (lf 16980599019) (lf 9518817198302440767492)) (node (lf 99516339626131) (lf 13758931085) (lf 3408225) (lf 99516339626131)) (node (lf 15235063971) (lf 68725987057749) (lf 98966515908636) (lf 15235063971)) (node (lf 106114751783081) (lf 1071984270166769830) (lf 1597519) (lf 106114751783081))) (node (node (lf 13221666949) (lf 55531042054213) (lf 140204578824383) (lf 13221666949)) (node (lf 1302679) (lf 132506252353741) (lf 3375485) (lf 1302679)) (node (lf 99517413531813) (lf 8265136760400524181660) (lf 109962437656616) (lf 99517413531813)) (node (lf 1532083) (lf 1941613) (lf 15301640271) (lf 1532083))) (node (node (lf 110512261177481) (lf 1468216364241534982) (lf 141304224555201) (lf 110512261177481)) (node (lf 1286173) (lf 186922681532436) (lf 1597575) (lf 1286173)) (node (lf 97318121824421) (lf 9445746397716005191840) (lf 15436447788) (lf 97318121824421)) (node (lf 434217) (lf 9298240007367613317292) (lf 17047486560) (lf 434217))) (node (node (lf 10805715081) (lf 876623) (lf 3350935) (lf 10805715081)) (node (lf 88521357631641) (lf 15101272277) (lf 98966247473176) (lf 88521357631641)) (node (lf 11068532859376786243596) (lf 1062977070778040516) (lf 13087752250) (lf 11068532859376786243596)) (node (lf 16980123829) (lf 141303419347177) (lf 16980123829) (lf 16980123829)))) (node (node (node (lf 1597573) (lf 1441187619047604256) (lf 17114816699) (lf 1597573)) (node (lf 99516071190661) (lf 778319) (lf 3424613) (lf 99516071190661)) (node (lf 1351717) (lf 123709890978005) (lf 10469629980) (lf 1351717)) (node (lf 132503030833321) (lf 128108608659625) (lf 15301640259) (lf 132503030833321))) (node (node (lf 1122439) (lf 112713432342661) (lf 1153061709118554302) (lf 1122439)) (node (lf 720660063086346376) (lf 132506252353681) (lf 3473789) (lf 720660063086346376)) (node (lf 125905424130181) (lf 15101321435) (lf 123156577386536) (lf 125905424130181)) (node (lf 169328347742228) (lf 68726792429613) (lf 16107044943) (lf 169328347742228))) (node (node (lf 24740957921293) (lf 1477224663142154308) (lf 3195139) (lf 24740957921293)) (node (lf 14832345243) (lf 990909030104334484) (lf 14228185172) (lf 14832345243)) (node (lf 1044931881915957412) (lf 15504023779) (lf 13087703092) (lf 1044931881915957412)) (node (lf 335897) (lf 140203907735783) (lf 16108011632) (lf 335897))) (node (node (lf 14027071633) (lf 1794253) (lf 3547567) (lf 14027071633)) (node (lf 123708011454623) (lf 15101272217) (lf 109961363914776) (lf 123708011454623)) (node (lf 12819226795) (lf 131407277777123) (lf 13087801408) (lf 12819226795)) (node (lf 12148121757) (lf 8892402629997261095088) (lf 12148121757) (lf 12148121757)))) (node (node (node (lf 1597603) (lf 565315) (lf 25502392428) (lf 1597603)) (node (lf 117110136348821) (lf 1827023) (lf 3441009) (lf 117110136348821)) (node (lf 55528894308389) (lf 121510733455517) (lf 131951865233436) (lf 55528894308389)) (node (lf 132504104607913) (lf 128108474212521) (lf 16913031292) (lf 132504104607913))) (node (node (lf 79790579942186610048679940) (lf 125908377247941) (lf 141304359002353) (lf 79790579942186610048679940)) (node (lf 972865490711117960) (lf 14698586323) (lf 10201653272) (lf 972865490711117960)) (node (lf 8412526040113556504708) (lf 17114587355) (lf 138549740404776) (lf 8412526040113556504708)) (node (lf 12819161239) (lf 132507057823949) (lf 2080847) (lf 12819161239))) (node (node (lf 647199) (lf 128107668906181) (lf 3514795) (lf 647199)) (node (lf 14966595743) (lf 14967005335) (lf 1884295) (lf 14966595743)) (node (lf 1400875) (lf 15504007331) (lf 116560312827956) (lf 1400875)) (node (lf 12819325099) (lf 140203773452463) (lf 17047617648) (lf 12819325099))) (node (node (lf 7748434236364146507923) (lf 1794243) (lf 3424585) (lf 7748434236364146507923)) (node (lf 106113677861009) (lf 119311307448473) (lf 123155503644696) (lf 106113677861009)) (node (lf 1450033) (lf 128108608413863) (lf 116561118134336) (lf 1450033)) (node (lf 1135009372759752860) (lf 2056419) (lf 1135009372759752860) (lf 1135009372759752860)))) (node (node (node (lf 11074084997) (lf 1728707) (lf 1153060609606910172) (lf 11074084997)) (node (lf 10268893331) (lf 62128917192777) (lf 3252619) (lf 10268893331)) (node (lf 99517145063587) (lf 139103322218701) (lf 98967321215016) (lf 99517145063587)) (node (lf 8855301943827497320592) (lf 15906726059) (lf 138551887888456) (lf 8855301943827497320592))) (node (node (lf 92919001325701) (lf 7822338331541218279556) (lf 141304358904001) (lf 92919001325701)) (node (lf 50031738724379) (lf 1744981) (lf 12080021511) (lf 50031738724379)) (node (lf 15503532199) (lf 1585320401457348688) (lf 11543371820) (lf 15503532199)) (node (lf 12752044182) (lf 9298240007368016167084) (lf 131955623329876) (lf 12752044182))) (node (node (lf 1433745) (lf 8560262142083443769480) (lf 3522845) (lf 1433745)) (node (lf 14966841503) (lf 122060287918230) (lf 2080903) (lf 14966841503)) (node (lf 1053944579064430763) (lf 195720318328868) (lf 131953475846196) (lf 1053944579064430763)) (node (lf 12550840477) (lf 1657386792662171696) (lf 12550840477) (lf 12550840477))) (node (node (lf 46732801187861) (lf 14832771277) (lf 3424597) (lf 46732801187861)) (node (lf 8264866511433774596240) (lf 14967070875) (lf 138548666662936) (lf 8264866511433774596240)) (node (lf 62126769446957) (lf 131407143297191) (lf 131954281152576) (lf 62126769446957)) (node (lf 12953575583) (lf 1859763) (lf 12953575583) (lf 12953575583))))) (node (node (node (node (lf 1106053) (lf 17114325151) (lf 16980599003) (lf 1106053)) (node (lf 117110136283283) (lf 15906611405) (lf 3490145) (lf 117110136283283)) (node (lf 11476983971) (lf 53332555767837) (lf 105563585773596) (lf 11476983971)) (node (lf 132503030849705) (lf 1071983720075411622) (lf 1695939) (lf 132503030849705))) (node (node (lf 13221798021) (lf 55530236715013) (lf 140204578693311) (lf 13221798021)) (node (lf 1253401) (lf 132505178579089) (lf 3391869) (lf 1253401)) (node (lf 95119098552453) (lf 9298167940976811278492) (lf 11274936360) (lf 95119098552453)) (node (lf 1466531) (lf 68727060930661) (lf 15302516836) (lf 1466531))) (node (node (lf 110512261243017) (lf 15503794375) (lf 141303419248833) (lf 110512261243017)) (node (lf 10478164982626875818004) (lf 990910679573217476) (lf 13422878792) (lf 10478164982626875818004)) (node (lf 92919941079177) (lf 9445746397716005126304) (lf 17047060524) (lf 92919941079177)) (node (lf 434201) (lf 1957999) (lf 15436906596) (lf 434201))) (node (node (lf 11879456905) (lf 12175328519692063703106) (lf 3408193) (lf 11879456905)) (node (lf 123705863954589) (lf 14564368585) (lf 102264782405656) (lf 123705863954589)) (node (lf 11879686315) (lf 1062977070778040484) (lf 13893058618) (lf 11879686315)) (node (lf 12953428125) (lf 132507057856721) (lf 12953428125) (lf 12953428125)))) (node (node (node (lf 1335431) (lf 12953575601) (lf 16846250171) (lf 1335431)) (node (lf 117108257235077) (lf 909391) (lf 3457381) (lf 117108257235077)) (node (lf 55528357404707) (lf 139103322218715) (lf 13892812828) (lf 55528357404707)) (node (lf 106114751766673) (lf 132506789404873) (lf 1884227) (lf 106114751766673))) (node (node (lf 1237127) (lf 125908377215173) (lf 1153061709118423230) (lf 1237127)) (node (lf 972865490711134356) (lf 8265082710607389065360) (lf 3506557) (lf 972865490711134356)) (node (lf 125906229502117) (lf 17114603743) (lf 125355600674856) (lf 125906229502117)) (node (lf 12148056213) (lf 132507057873125) (lf 16107823216) (lf 12148056213))) (node (node (lf 24740957888517) (lf 1477224663142137864) (lf 3227907) (lf 24740957888517)) (node (lf 14832378013) (lf 14564352199) (lf 15033491552) (lf 14832378013)) (node (lf 1044928033423917192) (lf 15772459235) (lf 109963242962996) (lf 1044928033423917192)) (node (lf 1531963) (lf 132507192058031) (lf 16913318012) (lf 1531963))) (node (node (lf 14027202705) (lf 1925325) (lf 3178821) (lf 14027202705)) (node (lf 88521223381137) (lf 14564270233) (lf 10201194520) (lf 88521223381137)) (node (lf 12819226791) (lf 128108608643271) (lf 109964048269376) (lf 12819226791)) (node (lf 16980025517) (lf 9445818464107209818288) (lf 16980025517) (lf 16980025517)))) (node (node (node (lf 873787397950718084) (lf 581699) (lf 25502392412) (lf 873787397950718084)) (node (lf 117110136283269) (lf 1958095) (lf 3457393) (lf 117110136283269)) (node (lf 55528894341157) (lf 123709890928845) (lf 138548935098396) (lf 55528894341157)) (node (lf 132503030800529) (lf 132506789159081) (lf 2080963) (lf 132503030800529))) (node (node (lf 84122371432581) (lf 117111747289221) (lf 141304359002337) (lf 84122371432581)) (node (lf 1269787) (lf 14295916691) (lf 10469212167) (lf 1269787)) (node (lf 11342766243) (lf 17114587295) (lf 17047027752) (lf 11342766243)) (node (lf 12752142502) (lf 139104396091597) (lf 2080975) (lf 12752142502))) (node (node (lf 647215) (lf 7969930299079227113608) (lf 3547567) (lf 647215)) (node (lf 10671579287) (lf 14161600663) (lf 16107233392) (lf 10671579287)) (node (lf 32438747504683) (lf 15772442787) (lf 123157382692916) (lf 32438747504683)) (node (lf 16845889723) (lf 8855513644349823500462) (lf 17047715964) (lf 16845889723))) (node (node (lf 1220629) (lf 1925339) (lf 3195211) (lf 1220629)) (node (lf 123705863905425) (lf 1008925627771322520) (lf 125354526933016) (lf 123705863905425)) (node (lf 26941189365801) (lf 131407143526599) (lf 123158187999296) (lf 26941189365801)) (node (lf 1564735) (lf 2056403) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13221568645) (lf 1859779) (lf 141304358985951) (lf 13221568645)) (node (lf 10671562903) (lf 123709085556937) (lf 3449251) (lf 10671562903)) (node (lf 125905424130211) (lf 123709890863261) (lf 102265856147496) (lf 125905424130211)) (node (lf 1482931) (lf 16846282987) (lf 17047289928) (lf 1482931))) (node (node (lf 110512261111941) (lf 8412634141899923931268) (lf 141304358772929) (lf 110512261111941)) (node (lf 981871590655615122) (lf 186923151433796) (lf 12080701492) (lf 981871590655615122)) (node (lf 15503515811) (lf 1585320401457348640) (lf 13892943916) (lf 15503515811)) (node (lf 104465551376534) (lf 8855504637150434525356) (lf 138552693194836) (lf 104465551376534))) (node (node (lf 1433759) (lf 8560262142083443753096) (lf 3522861) (lf 1433759)) (node (lf 1318945) (lf 118761350283414) (lf 85772107743256) (lf 1318945)) (node (lf 1417261) (lf 195719848296484) (lf 138550545711156) (lf 1417261)) (node (lf 16980074677) (lf 13577312605488510795824) (lf 16980074677) (lf 16980074677))) (node (node (lf 86321931657363) (lf 15906513101) (lf 3473749) (lf 86321931657363)) (node (lf 1335331) (lf 14698569883) (lf 17046896664) (lf 1335331)) (node (lf 62126769446953) (lf 1071984270166999238) (lf 138551351017536) (lf 62126769446953)) (node (lf 17114341567) (lf 1728691) (lf 17114341567) (lf 17114341567))))) (node (node (node (node (lf 1204357) (lf 9371810785588751483038) (lf 17114816747) (lf 1204357)) (node (lf 86321931657349) (lf 663631) (lf 3514795) (lf 86321931657349)) (node (lf 15235080355) (lf 68725987057693) (lf 10469531676) (lf 15235080355)) (node (lf 132504104607919) (lf 132506789404901) (lf 14228676692) (lf 132504104607919))) (node (node (lf 73735) (lf 97926090784102505085681668) (lf 140203773386943) (lf 73735)) (node (lf 84122774184073) (lf 132506252353737) (lf 3416479) (lf 84122774184073)) (node (lf 99517145063557) (lf 9298154428528259072156) (lf 13892911144) (lf 99517145063557)) (node (lf 1466515) (lf 62129722662957) (lf 1884239) (lf 1466515))) (node (node (lf 7379382255801213173892) (lf 8486430125394151096454) (lf 1157563658807279808) (lf 7379382255801213173892)) (node (lf 10478164982626875768844) (lf 990910679573217428) (lf 1105999) (lf 10478164982626875768844)) (node (lf 128104447385737) (lf 9445746397715736690848) (lf 102266661453876) (lf 128104447385737)) (node (lf 532521) (lf 132507192090855) (lf 138553766936676) (lf 532521))) (node (node (lf 14026940553) (lf 1695949) (lf 3506497) (lf 14026940553)) (node (lf 106113677910169) (lf 14564368537) (lf 105563317338136) (lf 106113677910169)) (node (lf 12819243183) (lf 1044961022799544484) (lf 15436562490) (lf 12819243183)) (node (lf 16980123821) (lf 9445818464107210014928) (lf 16980123821) (lf 16980123821)))) (node (node (node (lf 1335443) (lf 12953575585) (lf 2072701) (lf 1335443)) (node (lf 117110136316053) (lf 1712335) (lf 3506533) (lf 117110136316053)) (node (lf 29140078370853) (lf 123709890977949) (lf 116558702215196) (lf 29140078370853)) (node (lf 132504104607917) (lf 132506789404841) (lf 1884355) (lf 132504104607917))) (node (node (lf 1368199) (lf 117111478853765) (lf 1153061708313116862) (lf 1368199)) (node (lf 972861642219094152) (lf 8855378520966094717072) (lf 3539325) (lf 972861642219094152)) (node (lf 125906229436549) (lf 15101321375) (lf 15436415016) (lf 125906229436549)) (node (lf 99517749035156) (lf 139104396091627) (lf 16912449615) (lf 99517749035156))) (node (node (lf 918828892453707908) (lf 114912455614661) (lf 3416479) (lf 918828892453707908)) (node (lf 8117288054694580748428) (lf 14967054487) (lf 15301640199) (lf 8117288054694580748428)) (node (lf 1044931881915957384) (lf 15369789603) (lf 12080242740) (lf 1044931881915957384)) (node (lf 172627486793770) (lf 140203907735727) (lf 2080998) (lf 172627486793770))) (node (node (lf 7674638256168252833928) (lf 1794255) (lf 3342663) (lf 7674638256168252833928)) (node (lf 106113677893785) (lf 123709622493385) (lf 13892780056) (lf 106113677893785)) (node (lf 16040452263) (lf 128108608643239) (lf 12885549120) (lf 16040452263)) (node (lf 16980025501) (lf 9445818464106941382832) (lf 16980025501) (lf 16980025501)))) (node (node (node (lf 1089541) (lf 1614019) (lf 208915598770268) (lf 1089541)) (node (lf 7822122132367603810436) (lf 1712209) (lf 3482023) (lf 7822122132367603810436)) (node (lf 55528357404677) (lf 139103322218709) (lf 17046929436) (lf 55528357404677)) (node (lf 132504104607889) (lf 1080992018976014504) (lf 13422420040) (lf 132504104607889))) (node (node (lf 92918464454789) (lf 125908377182341) (lf 141304359002305) (lf 92918464454789)) (node (lf 32437673631771) (lf 1794259) (lf 10470088732) (lf 32437673631771)) (node (lf 127004935774371) (lf 9371954918371161129118) (lf 98967589650476) (lf 127004935774371)) (node (lf 12752142486) (lf 139104127590605) (lf 125358553464916) (lf 12752142486))) (node (node (lf 9961593105864873607174) (lf 8560226109437932765320) (lf 3326217) (lf 9961593105864873607174)) (node (lf 12819095703) (lf 14966907031) (lf 16912539772) (lf 12819095703)) (node (lf 58827831877675) (lf 1876069) (lf 125356405981236) (lf 58827831877675)) (node (lf 9224227823600260169882) (lf 1974385) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 15944596496403) (lf 1053962173398220994) (lf 3244363) (lf 15944596496403)) (node (lf 123708011454617) (lf 14967087323) (lf 15436283928) (lf 123708011454617)) (node (lf 26941055115281) (lf 131407143526567) (lf 125357211287616) (lf 26941055115281)) (node (lf 12953575611) (lf 2056371) (lf 12953575611) (lf 12953575611)))) (node (node (node (lf 13221601413) (lf 1613893) (lf 141304358985919) (lf 13221601413)) (node (lf 1253527) (lf 132505178579145) (lf 3187075) (lf 1253527)) (node (lf 125905692565667) (lf 139103053717709) (lf 105564391079976) (lf 125905692565667)) (node (lf 12148170915) (lf 16040943787) (lf 14227767375) (lf 12148170915))) (node (node (lf 92919001391241) (lf 8412670172895966150788) (lf 141304224686305) (lf 92919001391241)) (node (lf 981886983952629915) (lf 1531274456545656852) (lf 12483354682) (lf 981886983952629915)) (node (lf 15503581351) (lf 1585320401323032608) (lf 116559775957036) (lf 15503581351)) (node (lf 4362510377) (lf 9298240007368015970476) (lf 17047388244) (lf 4362510377))) (node (node (lf 927837191354318982) (lf 647245) (lf 3424565) (lf 927837191354318982)) (node (lf 53328528777241) (lf 122060287819926) (lf 92369177608216) (lf 53328528777241)) (node (lf 59926672416805) (lf 1603340847750348836) (lf 17047126068) (lf 59926672416805)) (node (lf 12953493677) (lf 1657386792661942320) (lf 12953493677) (lf 12953493677))) (node (node (lf 99516071190675) (lf 14832738501) (lf 3490133) (lf 99516071190675)) (node (lf 11208532131) (lf 16846119067) (lf 92369446043676) (lf 11208532131)) (node (lf 97318524526761) (lf 1071984270166999206) (lf 17047224384) (lf 97318524526761)) (node (lf 140200686117039) (lf 137454121795762) (lf 140200686117039) (lf 140200686117039))))) (node (node (node (node (lf 1335429) (lf 1581121) (lf 17114816731) (lf 1335429)) (node (lf 99516339658901) (lf 647239) (lf 3391845) (lf 99516339658901)) (node (lf 8338730055520019054755) (lf 68725718556701) (lf 13087506460) (lf 8338730055520019054755)) (node (lf 97318390276241) (lf 128108608659657) (lf 15033983072) (lf 97318390276241))) (node (node (lf 581639) (lf 117111747322053) (lf 1153061709118554334) (lf 581639)) (node (lf 119307280507029) (lf 123709085524113) (lf 3441021) (lf 119307280507029)) (node (lf 125906229469349) (lf 1826911) (lf 116559507521576) (lf 125906229469349)) (node (lf 1482805) (lf 68727060930605) (lf 1884367) (lf 1482805))) (node (node (lf 7379454313395251101828) (lf 1646665) (lf 3162371) (lf 7379454313395251101828)) (node (lf 10805813403) (lf 972894631594852500) (lf 1695879) (lf 10805813403)) (node (lf 792726454291169416) (lf 9445746396616225063072) (lf 105565196386356) (lf 792726454291169416)) (node (lf 532505) (lf 140203907735787) (lf 17047519332) (lf 532505))) (node (node (lf 11879587985) (lf 1679555) (lf 3522881) (lf 11879587985)) (node (lf 123705863954585) (lf 15101272265) (lf 13087473688) (lf 123705863954585)) (node (lf 11745452199) (lf 1062975421309026468) (lf 17047175226) (lf 11745452199)) (node (lf 16980123805) (lf 9445818464107210014896) (lf 16980123805) (lf 16980123805)))) (node (node (node (lf 1597587) (lf 1153027620231053472) (lf 208915598770268) (lf 1597587)) (node (lf 99516339626117) (lf 1695943) (lf 3408241) (lf 99516339626117)) (node (lf 55528357437477) (lf 139103053766869) (lf 15436316700) (lf 55528357437477)) (node (lf 106114751733905) (lf 128108608430249) (lf 16107724912) (lf 106114751733905))) (node (node (lf 1630343) (lf 125907571875973) (lf 1148555359906676926) (lf 1630343)) (node (lf 972865490711134344) (lf 1745107) (lf 3383707) (lf 972865490711134344)) (node (lf 8412490009117514285188) (lf 140202833862815) (lf 131952670539816) (lf 8412490009117514285188)) (node (lf 12819259559) (lf 139104396091621) (lf 16913129596) (lf 12819259559))) (node (node (lf 647185) (lf 110514274869385) (lf 3449251) (lf 647185)) (node (lf 12819112095) (lf 14564253847) (lf 1884167) (lf 12819112095)) (node (lf 1044931881915941000) (lf 15772475619) (lf 13893009460) (lf 1044931881915941000)) (node (lf 172627486793754) (lf 140203773485287) (lf 138554572243056) (lf 172627486793754))) (node (node (lf 10403111059) (lf 1925327) (lf 3408201) (lf 10403111059)) (node (lf 123705863938193) (lf 123709622493337) (lf 116558433779736) (lf 123705863938193)) (node (lf 16040583343) (lf 131407277777063) (lf 13893107776) (lf 16040583343)) (node (lf 1135012671697289372) (lf 9445818463007429755056) (lf 1135012671697289372) (lf 1135012671697289372)))) (node (node (node (lf 10000343173) (lf 1630403) (lf 208915598770268) (lf 10000343173)) (node (lf 10268893331) (lf 62128917192781) (lf 3506545) (lf 10268893331)) (node (lf 95119098552483) (lf 123709890928797) (lf 94569274638376) (lf 95119098552483)) (node (lf 8855234388183685070992) (lf 16040960235) (lf 116561655005256) (lf 8855234388183685070992))) (node (node (lf 110510650499205) (lf 8412670172896167502018) (lf 141304358904033) (lf 110510650499205)) (node (lf 32437539397651) (lf 1728659) (lf 11275395112) (lf 32437539397651)) (node (lf 11745435815) (lf 1843297) (lf 105564659515436) (lf 11745435815)) (node (lf 11946737814) (lf 130307497500845) (lf 15436775508) (lf 11946737814))) (node (node (lf 1302673) (lf 8560262138234951729288) (lf 3211535) (lf 1302673)) (node (lf 14966579351) (lf 122060287918278) (lf 2080775) (lf 14966579351)) (node (lf 1053937981860438178) (lf 195720318328900) (lf 15436513332) (lf 1053937981860438178)) (node (lf 12953542837) (lf 1657386792662171728) (lf 12953542837) (lf 12953542837))) (node (node (lf 46731190542357) (lf 14027432133) (lf 3391829) (lf 46731190542357)) (node (lf 123708011454609) (lf 16846135515) (lf 131951596797976) (lf 123708011454609)) (node (lf 62125695672361) (lf 127008828350631) (lf 15436611648) (lf 62125695672361)) (node (lf 12953575599) (lf 1859795) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 11074183301) (lf 55530505183301) (lf 140204578824415) (lf 11074183301)) (node (lf 1237139) (lf 114912724066449) (lf 3219847) (lf 1237139)) (node (lf 125906229436579) (lf 121510330736797) (lf 13087604776) (lf 125906229436579)) (node (lf 12148170899) (lf 16846250155) (lf 14228774996) (lf 12148170899))) (node (node (lf 110511187435657) (lf 1630279) (lf 141304224686273) (lf 110511187435657)) (node (lf 981886983952621714) (lf 186923151433748) (lf 12886007872) (lf 981886983952621714)) (node (lf 1384489) (lf 9445746397716005191888) (lf 125355869110316) (lf 1384489)) (node (lf 532533) (lf 9298226494919463764140) (lf 15436873824) (lf 532533))) (node (node (lf 1187857) (lf 745551) (lf 3359035) (lf 1187857)) (node (lf 53330676293661) (lf 122059885166742) (lf 94568200896536) (lf 53330676293661)) (node (lf 11068532859376786292772) (lf 125909316706469) (lf 105565599039546) (lf 11068532859376786292772)) (node (lf 12953493661) (lf 1657386792527724592) (lf 12953493661) (lf 12953493661))) (node (node (lf 117108257235091) (lf 15906480325) (lf 3539285) (lf 117108257235091)) (node (lf 12013838499) (lf 1810525) (lf 94568469331996) (lf 12013838499)) (node (lf 106114751783085) (lf 1044962122311188646) (lf 13423370312) (lf 106114751783085)) (node (lf 17114325179) (lf 17114833147) (lf 17114325179) (lf 17114325179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5322eac2210575 0xc922ebc38d0272 0x126423a432584e6 0x112e00082630896) (w 0x118c23ac4a508ed 0x119e22984668933 0x115a2ecc4950915 0x402a8449093e)) (q (w 0x30c02580b7016a 0x1294251404b818a 0x3162098463016b 0xafa224c45108f9) (w 0xc1419d44518932 0x11f6079805c88c7 0xb5a24cc3070825 0xe241be45db855e))) (q (q (w 0x2cc0e745dd8692 0x178605a848e8bbf 0x12022f1c2af05b5 0x128e25185e5894a) (w 0x1214241433b8676 0x11ca232c4650907 0x1541318457093e 0x158425e801280ab)) (q (w 0x115e24d848884c7 0x4a239c2b300e1 0x1614009448580fe 0xbc403f80ac893f) (w 0x15862f28476897b 0x90c1bf4585867a 0xd3424282c68bcb 0x1294243448587ee)))) (q (q (q (w 0xd742f4c48f0bcf 0x60402e45eb87be 0x11dc252848e8bdb 0x114e229845888ef) (w 0x11660c081370299 0x594067c0cf00b9 0x12960fb81b882cb 0x125423d45ef826e)) (q (w 0x7ec21445f18916 0x4cc0d181b68be7 0x17de11583648beb 0x10ba2fcc4950951) (w 0x90c16d45fb86f2 0x17fe1ff84188bfb 0x180613f827d0831 0x172301c34906c1))) (q (q (w 0x4cc0db4605826e 0x18260fa81b48c0f 0x10aa305c1ff0369 0x49c0d6460d8656) (w 0x184612182de8c1f 0x11e2309c22b06c1 0x185e25386158936 0xabc30cc09d0bf9)) (q (w 0x6540c2805c8c37 0x18761e485f2830b 0xdf230fc3f10851 0xb1a310c3c90272) (w 0x60c02e46238116 0x189604d805c8307 0x189e094823506c9 0xd24115838706c9))))) (q (q (q (q (w 0x18ae11882c28c53 0x346068806700b9 0x83a316c1290295 0xdfa317c0f1031e) (w 0x18c61a48243070e 0x66c319c09d036d 0x18de2ae84fb0c6b 0x8e2073c0e708f9)) (q (w 0xd8c1b2827f0036 0x6fc31b447d8296 0x4a423e4637838e 0x129c20a447d8c4e) (w 0xd92227c45d089e 0x34c05f422f845e 0x34e1188366817f 0xb7a22ec1330365))) (q (q (w 0xba41758335048a 0x174078803d015e 0x6dc0da813903f2 0x13ec2be809d0bde) (w 0x7040e181bf0a66 0x164c20183f507e6 0x18e61ff85b309b2 0x157231dc38906c5)) (q (w 0x6d231cc3ff0c72 0x88415e463d813a 0x1bc05f42bd8606 0x2fe110835c80df) (w 0xd6a1aec09d05b5 0x5440e64487890e 0x173409c863682a3 0x18e41ff81e10afa)))) (q (q (q (w 0x113622684868c6f 0x15f2243c1090359 0x27c0db463f83c2 0x7840e2857c8c83) (w 0xcf231cc5330c72 0xe141b146438532 0x191e03982be8c8b 0x6ca324c303057d)) (q (w 0x18dc31c464b8272 0xe8c208463787fe 0x122e2fc848a8c73 0x5fc02e45f986ae) (w 0x17841ef417f8316 0x185c15f464d8822 0xafa328c4150c9f 0xfdc1c146538602))) (q (q (w 0x185e30b84128cab 0x6dc0da816b019d 0x195e17182c4819f 0xb2232cc3050825) (w 0xf241bd465b855e 0x127422380008cbb 0x111e020814c8003 0xec316449d8326)) (q (w 0x197e09c81b88c5b 0x129c24d84790575 0x2a2330c41708f3 0x27c0da46638032) (w 0x126c24483588ccb 0xea4244c417094e 0xc9613583248ccf 0xd12334c09d015d)))))) (q (q (q (q (q (w 0x80c02e466b854e 0xfec0db466d8402 0x4e41e9466f85b2 0xa4c1fa839b0366) (w 0x17b21cdc42d0856 0xfcc21345ed831e 0x44c086852a8ce3 0x7e40fb805c8ce7)) (q (w 0x19d609b81b283ef 0x6d40d9809b0c09 0x26604c82d88c0b 0x14fa11ec2150479) (w 0x187c32e41118222 0x90c16e453f8792 0x19de1e784288c3f 0x19e621c83c907cd))) (q (q (w 0x19ee13c828307d5 0x6e233ec1fb0b81 0x16cc0fb467f83f6 0xb72340c1fb09b2) (w 0x70426e4683813a 0x193c20946858386 0x1a261fa81b28d0f 0x150a345c0a10369)) (q (w 0x17ec0dd468d83f6 0x19e03381648bf7 0x10ba0b2c4af08bd 0xd40a3445f864e) (w 0x1a3e204842e895f 0x83a348c24306f5 0x912349c1fb0872 0x85411d4245842e)))) (q (q (q (w 0x8de10a82368477 0xf4a19ac2910669 0xa3415543d38526 0xab614682ac8557) (w 0x11a022c0290089 0x85411c40478052 0x34614880d08473 0x902347c1ff0d1d)) (q (w 0x940184027804e 0xc61088224804b 0x1212112c3930939 0x2423e42418436) (w 0x121624a849288fb 0x116a238c49b08e1 0x118422a445b88d2 0x86e10d801288ab))) (q (q (w 0x4a10ac2150025 0x864009426784ce 0x85e10b80128433 0x4a138c2710025) (w 0x160c00944618b02 0x124e2bf801288d3 0x4a24ac51f0025 0x141c009449b8b26)) (q (w 0x141e2c68012893b 0x4a28fc5490025 0x139c00945498ad2 0x15a62c8801289cf) (w 0x4a2bfc5870025 0x3c13a40138b1e 0x260048274801f 0x9d2008c01104e9))))) (q (q (q (q (w 0x84c01342758982 0x131c2344027850e 0x91614782448427 0x118210bc02f042d) (w 0x131c13a4461898a 0x11a6261849284eb 0x126a249c4b70929 0x12d424e449589b2)) (q (w 0x127626885068937 0x147a24fc4c9093d 0x12fc2a444b58976 0x12c625884e6896f) (w 0x15fa25fc4d50ad1 0x134c00944c18996 0x130e10a82c88027 0xb1a262c00f093d))) (q (q (w 0x4ec24a44c787e6 0x9fc16444c98b9a 0xd2c1fe44cb8506 0x13561f982c489a7) (w 0x65a273c3cf06f5 0x9fc11c450780ae 0xf7a28fc36506c6 0x44262454982ee)) (q (w 0x44007849a898b 0x4400782628937 0x15a61d280be84c7 0x440078009096d) (w 0x3c00484b48aff 0x1240b045818022 0x195416f404982ea 0x5d6004826282c3)))) (q (q (q (w 0x1242080c10107f9 0xa642f5426388e2 0x1922238c177074a 0x120c24b458380ee) (w 0x161e2f483d8892f 0x16022c6c10f06b1 0x179c23745818a9e 0x4422c8c35b0b1f)) (q (w 0x2424d410d821a 0x126e2b7857e8223 0x124a262c0090989 0x14940048011001e) (w 0x10d421f85d08aff 0x15f421885788b27 0x86c1fe45938b26 0x5940e745e98432))) (q (q (w 0x10d422085c08bd7 0x7840f685028883 0xc0c0f684da8c93 0x20404784b08cab) (w 0x1a5e0e284e48d2b 0x44004800f0025 0xecc2bc40138b56 0xebc20c46998936)) (q (w 0x13162cf84c48d37 0x12fa2cfc1c909dd 0x16bc0088009001e 0x1a760fd81b4897f) (w 0x1a7e0cd81fb0365 0xff2350c1c909f1 0xcc421346a3856a 0x162426680548d4b))))))) (q (q (q (q (q (q (w 0xa2419c44cd8b42 0x77427f4589850a 0x10e42e044ff83be 0x1a1427044438886) (w 0x1a9e11082c08d0b 0x152354c0b50821 0x109a02ac4b30a0a 0x14d2259c3c7080a)) (q (w 0x20424e41e383c6 0x193c24c45058a1e 0x1aae03b864f860e 0x17f604f82b70bf9) (w 0x1416287808f0a09 0x19320f1c1e30a01 0xd5a326c3a702ee 0xea42c646ad8442))) (q (q (w 0x129c30a85d48d5f 0xf5a358c3010826 0x1042359c4110bc2 0x1abc1d485d90952) (w 0x1ad62f083d88d5f 0x176a35bc3f7058d 0x1adc1b246b98656 0x66c0db46b78456)) (q (w 0x6d409e86248d77 0x1352312c1f70366 0x8ea35ec4c704fa 0xb0c16286bf8042) (w 0x18260d086088d83 0x60a2c3c58706ad 0x40c0ab41838326 0xbc4163410382ce)))) (q (q (q (w 0x59e1a4837e82af 0xaea0c9c3ff07f9 0xf72361c3570be2 0x8c11c46c58532) (w 0x1b2611686228d8f 0x22c163801b0159 0x1b361a783fc8d97 0xaea367c2af0585)) (q (w 0x1b1c1b045618ac2 0x68c09d81ba8d8f 0x103c25183388377 0x118e06e84628da3) (w 0x1b4e00b801f0295 0x92219dc33b0825 0x161a36ac3570b1e 0x163c1ab45878746))) (q (q (w 0x98e13183de8b1f 0x1a4236bc1910291 0x180a36cc3c5069e 0xbc430d46db870a) (w 0xf440fe84288c37 0x4235803083fb 0xc60e0851a8003 0x159c09c809d0cfd)) (q (w 0x157c0e184e30aca 0x178a018c031037e 0x6e2235c09d05ca 0x6040fb805d0136) (w 0x19c416f467f831e 0x19c614782910526 0x41a351c4070d45 0xe020b5c16902d6))))) (q (q (q (q (w 0xce236ec38f0486 0x142c08845618ac2 0xf74226848e8223 0x85c1bf43dd8442) (w 0x11361a481290236 0xcea285c1a50c81 0x18c0a54641860a 0x68c10b46df8292)) (q (w 0x6e00d823c8dc3 0x91211ec3010825 0x5c057437186e2 0x4ec0db46e38156) (w 0x1040a746e58346 0xa4c14884268dcf 0xa4016814c8dd3 0x1bb612182568dd7))) (q (q (w 0x1bbe08c81250929 0x103a094c129029d 0x1040fb414f8bc2 0x178637581b3029a) (w 0x1172375c139036d 0x640a6445d8346 0x8040d946f18292 0x1b7c0cc46f3826e)) (q (w 0x128c20b41998292 0x1bd606e8305067a 0x1bde015802d036d 0xb1c162827d0475) (w 0xd5c24584168df3 0xb1410e82ff0917 0x2d420946fb858e 0x10bc0d882de8dfb)))) (q (q (q (w 0x46409282188dff 0x1c041fd81ac8e03 0xa6437a47038566 0x6dc06a81b28e0b) (w 0x87c111844a81ab 0xadc04f82de843f 0x112e2f880be8447 0x161415ec0770579)) (q (w 0x52a2c2c0dd0606 0x1722f8c6df008a 0x1162383c1f70d16 0x522022c059008a) (w 0x4dc0c080450032 0xfe4383404588b2 0x1c260e1851888b3 0x17820b3c38902cd))) (q (q (w 0x17861fc8139071e 0x1792316c3910c59 0x178609c838f0bc2 0xdfc0c7818108b1) (w 0xe3c09c82430bc2 0x48e09184ae8303 0x59a0c7c18f095d 0x3bc19244598272)) (q (w 0x9141538345067e 0x18402340ef87a6 0xc9609281ac808f 0xbc12243d38112) (w 0xdc60168370848b 0x139a0bac56302e9 0x21c34a44af869e 0x78e27f81e289cf)))))) (q (q (q (q (q (w 0x1b6227fc3af0db5 0x72438445638716 0x17961a486448bc3 0x1132091c1870245) (w 0xbac30c444d8712 0x11f6316847c8c33 0x152067c6f7019d 0x84400040558a12)) (q (w 0x846108821e8003 0xf02077c02f01dd 0xe0210fc3b904d6 0x11c21dcc28f0526) (w 0x16407743c1821e 0x3be01e80a880b3 0x81222ac45508d9 0x3540d9810702d2))) (q (q (w 0x26615b809882d3 0xd8a0d4c44f0351 0xf1c2e6444f8756 0x88424543c5878a) (w 0x9ec1f343c78752 0x8841e0446d87da 0x4741db80d28783 0x47615783fc81a7)) (q (w 0xede0e281c10a8d 0xf5a238c4a70821 0x2fc22b84910532 0x122e21a86e8817f) (w 0x16ca284c3f705bd 0xe342d3462d8d1e 0x1a3e09c85a68c8b 0x10b234ac4390b65)))) (q (q (q (w 0xfdc37f46d983f6 0x169c32e83b907e2 0xa3c14882930b66 0x6c41c143b98b56) (w 0x10b4374867107e2 0xa4414985b30b4e 0xee41f0865d851e 0x1a5432e43b98b56)) (q (w 0x1b621f0c56f0b56 0xfc41c146718872 0x16aa34ac28f0526 0x71429246458c8a) (w 0x153a1f0c3e10c8a 0x2742844645837e 0xa4414985a706f6 0x6b2284c3e1051e))) (q (q (w 0x6442b746d98336 0x13b40e481c70a4a 0xa4c1f083e90a12 0xa361dc85ab051a) (w 0xee611083a30cc1 0x1a0a1f0c2b30431 0x16ca1f4c28f0522 0x7142b785af0916)) (q (w 0x122c1ff85b28917 0xa4c0b0448b8b5e 0x10420b0c28f0522 0xa441114509874e) (w 0x47c109428f851e 0xd642d145ab825a 0x115c0d681090b56 0x14ec1d38411094e))))) (q (q (q (q (w 0x15bc147828d03ba 0x153c0cd848b038a 0x1abc29d45ab8382 0x153c0e2856f03ba) (w 0xfa229dc48b0382 0xd8c1b3823904a2 0x47c0ee834d077a 0x10341ea853b0b46)) (q (w 0x84c0e2856f051a 0x16ac046828f0112 0x7042a781c909da 0x946245826504de) (w 0xd62147c1fb085d 0x18d21f4c19b090e 0x22403e82130266 0x13b41f482510a4a))) (q (q (w 0x10442538457038e 0xa36322828d0746 0x6dc0b180a5028d 0x84c099834d020e) (w 0x224043807d03de 0x9442928127035a 0x71c27641638336 0xa342d1820702c6)) (q (w 0x58e20686450396 0xa4c0b1862d02e9 0x9b4137829104ca 0x5d6128852482c7) (w 0x1a3c2d3809d02c1 0x1a54147416182ea 0xa44149868f0b4e 0x16cc0b1856f02ea)))) (q (q (q (w 0x10d40e3856e82c7 0x19740b085b309da 0x16320b0c1630b5e 0x1ac0a64163874a) (w 0x11f42f8414d80ca 0x1aca0bac349089a 0x180435f41cb8746 0xb12109c2c3058a)) (q (w 0x5d2128c2c30042 0xa7c12d41758712 0x1bb212dc0370452 0xee201dc03b0452) (w 0x58402e42658602 0x39e0b080e680bb 0x33a0c2c1610309 0x58430240cf82c2))) (q (q (w 0x9be0b0866c84db 0x7da033c16100cd 0x58400841f782c2 0x5fe0b0817e8023) (w 0x22007c161001d 0x5840c1400982c2 0xa360b086248307 0x19fa147c1610e0d)) (q (w 0x5842f6429182c2 0x5860b081808527 0x145a0c0c39f020d 0x15fa086c673021a) (w 0x164137439f880e 0xbc195860d084e 0xac01681b880b3 0xccc1e6805c8773)))))))) (q (q (q (q (q (q (q (w 0xf36137842b0852 0xfa6015802f05b5 0xeb62bc83ad0d31 0xf92226c01108d1) (w 0x182a234c3c90716 0x10e430e44878342 0x13b61e785f28917 0x3c00880090939)) (q (w 0x3c00882148a4b 0x8d4118853b84ea 0x2400884c08463 0x101427644c1801e) (w 0x153e0d286e089db 0xd922b7c2b707f9 0x153c0b3457f8462 0xc74260458d8272))) (q (q (w 0x189c2c683fc8983 0x222d1c3890692 0xfe41a885e90076 0xdfc2578331083e) (w 0xe3c36e83e905ae 0xabc17185fd0486 0x1014269403b8272 0xdfc378854e87d3)) (q (w 0x4c2269c3f90272 0x84c0a3831d0012 0x3e419882cd00c2 0x794276842b041e) (w 0xec157843503ce 0xa4c0d983f508ba 0x7ec0dc802b0142 0x10cc213403b8272)))) (q (q (q (w 0x1a2421540f987fe 0x5d2098c13903f6 0x84e09c850b02c2 0xe8c11085f90c71) (w 0x16ae00f81468b4f 0xe437180ad00ce 0x11f61c4847c8b5f 0x134c36980670151)) (q (w 0xe409c81b9036e 0x17b635a84108b67 0x17201fc03f00b9 0x6cc0da813d0136) (w 0x9b22fcc6f704de 0x8c2136c6f704de 0x1ac1f34601880e 0x39c335406b87ca))) (q (q (w 0xa94079834481cf 0xabc1f98059079a 0xcac16e824505b2 0x175a02cc09d05d2) (w 0x3ac02e43cd8306 0x175e00784b087cf 0x1822302c4070d49 0x39402e460b813a)) (q (w 0x198c1b240e581e2 0xaec15f821d00e6 0xe0c16a842e857f 0x1896199805c8c3b) (w 0xa42316c4050ced 0xccc21642918272 0x188a322c20f030a 0x6fc2be4235846a))))) (q (q (q (q (w 0x3bc2d584948c47 0x6dc0fb81a3007a 0x4e4148865f0a16 0x136431181c10a66) (w 0x3be0e184fb013a 0x1296072813d0949 0x136404e80ef0c46 0x22077c1c309f6)) (q (w 0xccc10c805d04b6 0xad4016813d0276 0xe1c318861f095e 0x27412186190bfa) (w 0xf44100842e805b 0x1014203801084b7 0x2400885d6856b 0x11ac371854e895f))) (q (q (w 0x9226cc09d05ca 0x924125802708aa 0x44c05f84ee804b 0x13cc01d84e9074a) (w 0x794109816109be 0x17cc27b83c30772 0x139421a81fb0916 0x69c27884dd037e)) (q (w 0x3bc1ff81c10386 0xb6175802c804f 0x197c01dc1bf0a39 0x2fe013809d0382) (w 0x16320d3c1c10075 0x92e1fc813908fa 0xb9423586cb042d 0x163c0124455813a)))) (q (q (q (w 0x15e429b8299074a 0x9bc1e6805f0246 0xc00a80390442 0x15cc25b856b0aea) (w 0x92c22a81bf0ae2 0x6dc1fd81a30c32 0x80c0d381390a16 0x3bc0e1809d017e)) (q (w 0xf7200ac0270382 0xd9414c852b021a 0x8400f85270a42 0x1364249836f05d6) (w 0x2bc05483f9034a 0x2740da81bb0372 0x65c03185290a5e 0x39410781710522))) (q (q (w 0x7f41e183b903ca 0x10d40fd848b0be6 0xffc0e08027002a 0x1894215401581de) (w 0xdbc22f40258c5e 0x185424182bf0672 0x104c29584a70956 0x149c14c830104ca)) (q (w 0x1154249852f0a42 0x694252848b0c32 0xee41fc83f507f6 0x7ec0da81bb0372) (w 0x14a404e81bf0a3a 0x3bc0e184dd0a62 0x1392013c0150382 0x15e202fc1c3037e)))))) (q (q (q (q (q (w 0xc01c8265079a 0x12dc2ba856b0ae2 0x11540df85730af6 0xfec0d1824b0c32) (w 0x197c28581b70406 0x54077805f013a 0x1872057c0270272 0xe8c14c86b30786)) (q (w 0x13cc274848b09ee 0xfe41fa84f109f2 0x6cc04e821302c2 0x2bc0fd81b90772) (w 0x3bc0e180270272 0x7ec01d4015802a 0xb641fd83f30bf6 0x27419582e905ba))) (q (q (w 0x70407781c309ba 0x10ec0984027802a 0x54013832b00be 0xba4337403b81de) (w 0x4e4195803b013a 0x5600a80ef004e 0x22c2a786070939 0x91402184bd015a)) (q (w 0x9e04e82e508d6 0xee00a81bf0aed 0x2be00a81c10a59 0x172c03983010d0d) (w 0xe407284350152 0x16dc05785ef004a 0x6940d1849d08aa 0x6d41dc83f507f6)))) (q (q (q (w 0x2742e6803b03f6 0x9600a81c309ea 0x18340b780e704dd 0xb74017843301f2) (w 0x27417482d907e6 0x10ec01d40af8656 0xbc12280af00b2 0x16fc19582e905ba)) (q (w 0x173427a809d004a 0x157400ac1c3002a 0x20c04985e8804b 0x640118254805f) (w 0x6b409286f88033 0x16603e849e8077 0xebc11c80230bc9 0xcd416f40bf89fe))) (q (q (w 0x6fc0e2851881cf 0x2fe13e80be81df 0x12da07cc0df0c81 0x86a086c07d0112) (w 0xfa0cbc351064a 0x3841f3403f8052 0xf407580a8834f 0x6ee10c84c281d7)) (q (w 0x3ac05480e100b9 0x6b2042c039010a 0x49425b40e18112 0x61c02e41fd8232) (w 0x45e08b814702fa 0x5f61fd854f06b9 0x2b40558061019d 0x95a109c09d030f))))) (q (q (q (q (w 0x8e6021822b0722 0x95e03e80970159 0xd340b481d1020d 0xb1a0e8c13308ba) (w 0xac08c8701042a 0x23405681ad07a6 0x49c1f086f8875f 0xa404681ad0232)) (q (w 0xeba014c0430072 0x10e0cd802904ae 0xee637c8023058d 0xf76096811f0925) (w 0x130200ec01d0475 0x1194104430f861e 0xf9e0bc83e18c86 0xee0d681270075))) (q (q (w 0x23401483af0566 0x67c03e81ac8053 0x22e0458240875f 0x2fe34d80bf09fd) (w 0x117e08c81250961 0x51a232c2990b09 0xb6223ec0d50306 0xf7225ec2b7013e)) (q (w 0x76427e43dd824e 0x185416044c18a36 0xe8c1108411094e 0x60c373805c8583) (w 0x4dc0a444c38726 0x130e1c981830986 0x113600780090899 0x17226cc3a107c9)))) (q (q (q (w 0x51a015c02b0142 0xa0400e44ff807a 0xa0618a830e803b 0x1b22069c34d01a5) (w 0x2c08b430f85e2 0x21600180848017 0x115208bc0030b65 0xc2d74455855e)) (q (w 0x65e1fc81968007 0x11f228dc4390c89 0x68c0b4447d8dee 0x46c0d181d082d3) (w 0xc0c06f83e083a3 0x2400885e887c3 0x5760ae835a8b0b 0xd6e044812d0359))) (q (q (w 0x163604980830961 0x1ada2c7c0230429 0x8ac1c885f70116 0xd2e1a5844e8117) (w 0xab2227c3010675 0xec41b042ad80ca 0xb0c113853a8b57 0xd34017425184a2)) (q (w 0x49c1b286b707e2 0x18f229dc22b0722 0x1b1c1b145af8336 0x40e1ce81028b67) (w 0xf621cec6a9091d 0x3c2c2447788ee 0x66c37b458584ea 0x155e00a85568baf))))))) (q (q (q (q (q (q (w 0x1ae22f2c0150ab5 0x8c42d545ef85c2 0x17ee1d187048b57 0x152a303c1a50cc9) (w 0x4e4285460d8bf6 0x188e0cd81b28c3b 0x3fe07e80ff0365 0x4bc0a0814300d9)) (q (w 0x6dc37b826f01fa 0x33403781e9036a 0x27c239406f8336 0x49408c81bb019b) (w 0x175c0d680c70196 0x1b32063c0910336 0x71426e40cb880a 0x13920a0c1c701fb))) (q (q (w 0x50e0a0851d0392 0x15da080c2b50201 0x13d20dbc49b0196 0x6dc1728625838e) (w 0x66c0ef8311063e 0x1bdc06682148c5f 0xc7c0cd81010046 0x6b404882c70192)) (q (w 0x326048819b0c5e 0x131c0e382e50961 0x2413a8011042a 0x324065800f0b0a) (w 0x77c188831f036e 0xc92064c0910336 0xabc06440cd8336 0x6de08f82188193)))) (q (q (q (w 0xb241f4860107f9 0x8040d381428623 0x1bc063812f01fe 0x7411d826904ee) (w 0x76437b80c903be 0x66c0d6802303d2 0xabc080401d8122 0x89c0cd8091035a)) (q (w 0x4bc381865680df 0x1bdc064801d00de 0x66c0d6802303d2 0xacc188401d8122) (w 0x7408f835f0b1e 0x1bdc04881ad0192 0x4b40db401d8336 0x32400e865a80df))) (q (q (w 0x43c28e401d8122 0x1882063c5750a6e 0x4cc00540c9871a 0x54c0b9815e825f) (w 0x114c22d80490096 0xc141d48415095a 0x115c0b1404981ba 0xeea0a9c4a70097)) (q (w 0x151a0afc26904e6 0x5ce0d58163802a 0x69e0d9822504dd 0x160a0dbc19b0c1d) (w 0x105a11dc3070c2e 0xe9c2f64273874e 0xc9615786fa8623 0x95211dc23b0a05))))) (q (q (q (q (w 0x864161435f80c6 0x44004800f042a 0xe64083427584ea 0x5425d439986a6) (w 0x189c08d821687d3 0x22e04583910472 0x46e0cf80830075 0x8e60bc84510411)) (q (w 0xe460fd80970369 0x16ba139c30504e5 0x134c325441583f6 0xd2431d4451871a) (w 0x151c00e857c88b7 0x7a42a344bb802a 0x4fc0a144c7802a 0x1c40f985de8b07))) (q (q (w 0x161615b860702ca 0x104c25b84a1012e 0x157c0d6811f025a 0x160c04381d90336) (w 0x15d425d85710602 0x15ec26385370752 0x15aa263c0150a8e 0x66c356821305d6)) (q (w 0xc0420784a708ae 0x131c2bd84bb0ae2 0x542a38583010e 0x103c2c284a08bbf) (w 0x4b425b80970602 0x157c0cd81ad023e 0x131c25d85710af6 0x177c2ba8583010e)))) (q (q (q (w 0x151c0ec80150a8e 0x101429241d9802a 0x3ac13644bb880e 0x9b2263c097034a) (w 0x13fe0d1813309fe 0x14961e981190939 0x131c08c81250939 0x7142964119810e)) (q (w 0x5c40628208898f 0x31622e84ff03e6 0x66c06280e10939 0x37c18281c50a5a) (w 0x3161d785770b96 0x4842e186670a81 0x14b40628109024e 0x172c2bb8305038a))) (q (q (w 0x9b404e80ea818b 0x143c26380870336 0x15dc3128577018a 0x9e01384c6818b) (w 0x7cc23e82390b91 0x6b422e813300e6 0xc0c06f8525093a 0xf41e981ed0a1e)) (q (w 0x7ac2a0819b04da 0x2f417c82de81c3 0xadc1758071048a 0x1f404b825703b6) (w 0x9b402b803d01c2 0x7b401385b7098e 0x66c2e680c50c4a 0x4bc24e40278aee)))))) (q (q (q (q (q (w 0x48402b803d075e 0x17340cd826d07a6 0x131c2bb81c709ea 0x16ba062c1ef0aee) (w 0x13d42e680c503fe 0x131a062c577038e 0x31404381ad0232 0x71c27a85cd0336)) (q (w 0x2bc12240c58aee 0x274174832b05ba 0x173401385bf018a 0x9e2bb81c709ea) (w 0x2be01384150b99 0x316172808d0425 0x914126824f00d9 0x178c0fb820b041a))) (q (q (w 0x4042e6406d836a 0x134036809f0b1e 0xb140ee802304fa 0x66c26881ad058e) (w 0x8e157802703be 0x12ec311810507f9 0x9c0cd85cd03f6 0x24c041849d055e)) (q (w 0x374320404d8046 0xc9c2e685ef0b7e 0x13411382450bb6 0x77c28780af09ea) (w 0x13601381e10b96 0x16fc2e1810f0091 0x12ec141831306ce 0x1174082852d07fa)))) (q (q (q (w 0x162c26781fb0c46 0x2bc27a819b0b4a 0x9c0ef850f055e 0x20c24e80fb00e6) (w 0x13436785cd0126 0x6ac2b285cb0a82 0x9c0eb81e103ba 0x7ec2e640238046)) (q (w 0x13604980cc8093 0x7ec296845d093a 0xc9c11185cd0392 0x37417182450676) (w 0x143c18280af09ea 0xb842df802703be 0x7842e540238046 0x252011c0270046))) (q (q (w 0x9c006800703be 0x172a003c0af0046 0x1c28281e10d56 0x13d401185b7004e) (w 0x7242964007815e 0x181c07f849d024a 0x66c0d680af09ea 0x1e0138049000e)) (q (w 0x1522006c44b0579 0x10c42ff4023874e 0x12601c8128804f 0x17ca003c0070aad) (w 0xbac334406d886a 0x2be255840e812b 0x10aa031c0630151 0x3861ff81fb086a))))) (q (q (q (q (w 0x1a075c5d707d1 0xf2400340fb8916 0x4061c2800681ff 0x1a082c349000d) (w 0xdb40034119869e 0x4a61ba8006824b 0x1a097c369000d 0xdac00341d786ee)) (q (w 0x7de1bd800683b7 0x1a113c37f000d 0xe04003423986fa 0x9361c18006848b) (w 0x1a136c38b000d 0xe3c003427d870e 0xb761c48006857b 0x1a1a4c38d000d))) (q (q (w 0xd4400341398272 0xd461b98006869f 0x1a1b4c3cf000d 0xdbc003436b87a2) (w 0xdbe1e5800686db 0x1a121c243000d 0x4d4003413b8276 0xdce1bc8006826b)) (q (w 0x1a09ec13d000d 0x18a400343758c62 0xde633c800686ef 0x1a1bdc5fd000d) (w 0x158c003428d851a 0xdfe301800686fb 0x1a1c0c53f000d 0x59c00343838d22)))) (q (q (q (w 0xe1630c800682cf 0x1a1c3c611000d 0x5d4003416182c2 0xe2630f800682eb) (w 0x1a08bc117000d 0x11a4003438b8b46 0xe3e2768006871b 0x1a098c131000d)) (q (w 0x96c00343af8c5a 0xf26252800684b7 0x1a1e5c65f000d 0x134c00343cd879a) (w 0x92e1258006879f 0x1a1e8c5dd000d 0x17e4003402d805a 0xa46148800687d3))) (q (q (w 0x1a225c6e5000d 0x65c00344698c36 0x2fe05f8006832f 0x1a22cc459000d) (w 0x1bac003447d8c96 0x32e06580068917 0x1a064c0c9000d 0x1144003449d8c3a)) (q (w 0x1e22d800688a3 0x1e618380790351 0xd7404e82e901cd 0x6a60bb83d881cf) (w 0x17a21aec0150969 0xb5a22dc0eb0336 0x66c2ac44a585c6 0x542ac44bb802a))))))))) (q (q (q (q (q (q (q (q (w 0x176075805c898f 0x342120c0eb0481 0x3ac0c240d181d6 0x9be075826e830b) (w 0x99a033c0eb00cd 0x3ac10c426781d6 0x9c607582708433 0x85210dc0eb0435)) (q (w 0x3ac0bf421581d6 0x133e07585e882ff 0xa320c1c0eb0305 0x3ac147428d81d6) (w 0xa4e0758292851f 0xba0b0c0eb02c1 0x3ac28d402f81d6 0xf2607583c889a3))) (q (q (w 0x3921e6c0eb0799 0x3ac14840e581d6 0x65e07581968523 0x1c0a0ddc0eb0375) (w 0x3ac26144d381d6 0x13b6075853a8987 0x69a045c0eb0115 0x3ac03741a781d6)) (q (w 0x3ae0ad821e80df 0x1ae214806b04dd 0xff210fc0ff0692 0x22a27ac34f0346) (w 0xa04128408b85e2 0xa061a4824484a3 0x13fe00a819b0aa5 0x312282c0ff084d)))) (q (q (q (w 0x274225450f8336 0xd6e0cd835a8a37 0xf1a292c10f0ad1 0x3fc21443c7860e) (w 0x14ee35182308a5b 0x644112868108a1 0x1a742e042258272 0x27400a85530336)) (q (w 0x14fc0e285728a7f 0x66c31981390a52 0xb1229fc0150aa6 0x12c23844d389a6) (w 0x19f423e4471874e 0x71c294857309fe 0x13c629f84f10392 0x1a7a27fc1090db1))) (q (q (w 0x27424545298276 0x121a2a0c19b0a7f 0x68423e4549812e 0xbc4120455383ea) (w 0xa741c642418456 0xe36180858885e3 0x942113c243044d 0x9461f984010806)) (q (w 0x44007800908c1 0xbb617684f08803 0x13c2201c43b09e1 0x10f427844338866) (w 0xc5618a84f08877 0x13c2177c2ef09e1 0x10dc2784317862e 0xa6e14d84f0886f))))) (q (q (q (q (w 0x13c218cc31909e1 0xc4c278431b8636 0xa8615084f08627 0x13c2195c32b09e1) (w 0xcb4278432f865e 0xa9615284f0865b 0x13c2153c2a709e1 0xb9c27842a98552)) (q (w 0xba617484f085cf 0x13c2170c2e109e1 0xc2427840f581ea 0xc2e18584f08613) (w 0x13c2186c30d09e1 0x3a427843298652 0x38e07184f081d3 0x13c207bc0f709e1))) (q (q (w 0xd1c27840f381e6 0xcfe19f84f0868f 0x13c21a0c34109e1 0xd1427843438686) (w 0xcd619b8334868b 0x1112155c3370555 0xcdc190443d866e 0xc8e19b83228643)) (q (w 0x942179c33705e5 0x9a42d5425185da 0x2be1d180ae84d3 0x1532176c1c50a45) (w 0x10c2754337802a 0x71c27540438a46 0x71c2b644458ada 0x13c600a854d03c2)))) (q (q (q (w 0xbb400a85410a99 0x542a681e10ada 0x10a176c4f109d6 0xcfa021c1c5038e) (w 0x10a034c34100d2 0x1292021c33705c2 0xc4c15643378486 0x2341a083450162)) (q (w 0x4c429140b181ea 0xb8405884eb0392 0x10c2b680150a9a 0x10040ce80ca8087) (w 0x20c189830908c2 0x2c616382c30126 0x176c12180430b61 0x414309404385c2))) (q (q (w 0xc4c19f413184fa 0xabc360419d8542 0x3fc3028400855b 0xb840ce85b10966) (w 0x12cc20040438086 0x13c619585b0894b 0xe8c1eb40438086 0xbb42d6828b050a)) (q (w 0x32c082853a87af 0x72c2d0453b855e 0xabc0cd80b10a76 0x16a400a854d05c2) (w 0xa2c14285b1086e 0x10e17685ad0086 0x13ac23e81c90a45 0x3e42b6841503f6)))))) (q (q (q (q (q (w 0xbb42d6819b0512 0x15342d8801d00aa 0x14c028804f002a 0x10c130825f04ba) (w 0x15b420a85b08087 0x15340e481c509d6 0xb741b140b1802a 0x13341d08105024e)) (q (w 0xa2414285d50da2 0x9740298051009e 0x542a6826104be 0xe3424084750602) (w 0x10c2ce82ed0b5a 0x1182058c0b10a46 0x264109844b0112 0x71c27582e9013a))) (q (q (w 0x16c4201819b0ada 0x542a680b109e2 0x100c34184448133 0x90c2d882e709e2) (w 0xe3437e84808163 0x10c2ce80b10602 0x2642ca82ed0b5a 0xb601685b08133)) (q (w 0x66c1c8835b08c1 0x7040e2854d0ada 0xb40e484ea8163 0x71c0b0856c8397) (w 0x72c291802d09d6 0x4e41058148805b 0x66c16e812708fa 0x16c429480b08397)))) (q (q (q (w 0x72c29181c909d6 0x147a058c0150a9a 0x148c1e982dd024e 0x15b40e381c509d6) (w 0x414021819b0162 0xb601680150a9a 0x16c2010c021036d 0x922058c3e501fe)) (q (w 0xa1c14282210b22 0x11b2105c0430b3a 0x1004137829d06be 0x90c1be86050702) (w 0x9b404c85b101fe 0x26413f80b08517 0xb9c12182588163 0x10c05882370036))) (q (q (w 0xc042b0401b805a 0x10c2ce8289050a 0xaea058c2ed0b5a 0x11d40f48055060e) (w 0x1534087846f0a72 0x148c00a820b0492 0x6c13683490b2a 0xa1c142821d0162)) (q (w 0x9740298051009e 0x10c2ce826104be 0xb42d082ed0b5a 0xfac033842c8037) (w 0xe8417f80ff0686 0x13c436a82bb0b62 0x924058846f08ea 0xa1413685950442))))) (q (q (q (q (w 0x264021859d050e 0x1b52027c02d0b42 0x165407f822109b2 0xa1c142828b0b62) (w 0x168404c80430b3a 0x6e027801b005a 0xa94058821d0515 0x1814252404f8036)) (q (w 0xa8407f80990656 0x1674110801b0162 0x168402785950086 0xe7200dc5b1005a) (w 0x6c2d483d70746 0xbb42d6802d0b42 0x137c0e385368037 0xbec17e83fc805b))) (q (q (w 0x13e19585048087 0xf42028c05b0a0d 0x6c10840538272 0xcac21b84b28037) (w 0x16e157833680ab 0x30a04cc19b07f9 0x15fa03ac0b700ea 0x7742a140b18696)) (q (w 0x1b8c03e84c88187 0x66c319809d0426 0x84617c83348417 0x75c02181df0179) (w 0x1f403882110446 0x182c31984c9056e 0x2740cd863d03f2 0x2a2021c0150aba)))) (q (q (q (w 0xf2402180890066 0x2740e2857d051a 0x13ec00a855d0336 0xba410540438392) (w 0x33a105c0150aba 0x1574079819b013a 0x13ec02180150416 0xf0c1c140438392)) (q (w 0xeac1d884c48417 0x976195842a846f 0x17212fc1e10b75 0x13ba074c0e901ee) (w 0x7140e385270a7e 0x7742b840f78336 0x714293426181ee 0xa1e0e28570850b))) (q (q (w 0x522144c0f70ae1 0x48409c83490312 0x101c20284c48293 0x3fc13682f100d6) (w 0x12c23e85268313 0x7ec2de428b8336 0x71c2a084ee853b 0x149c14e82bb8ae2)) (q (w 0xbb60cd847c853b 0x129a15dc2bb0a4d 0x7842dd85090516 0x98429e829d0576) (w 0x16ea145c5b90b6a 0xa2c14381e10d5e 0xa2e2da82610a7a 0xd1214ec3190831))))))) (q (q (q (q (q (q (w 0x15c215dc34104f2 0x3de2dd80f703c2 0x65407886930b79 0xbc6145819b051a) (w 0xde4236838f077d 0x10342cf85270692 0x167c29342f981fe 0xa2c13082f90322)) (q (w 0xa242de82f101ee 0xf9413b85b281ef 0x414080818906fe 0x8da0c4c0ff01ee) (w 0x3dc07f81890c0a 0x9dc1f241898b7a 0x844038423786c2 0x127c03e82b70446))) (q (q (w 0x18cc04e80570276 0x167c146835b082a 0x3dc0e285710336 0x84422c85268423) (w 0x193412f421181ee 0x16e429e81c50ae2 0x9240b882628447 0x147c1d0821d0092)) (q (w 0x49c16e800706ca 0xbcc14c82230a4e 0x84411f82430b2e 0x16e407b810504c2) (w 0x8428f40078312 0x41416e8365048e 0x93c0b34021824e 0xb741b281390296)))) (q (q (q (w 0x842cb8127020a 0x784143402181ee 0x15c2024c0210a4e 0x9cc0e2850d03be) (w 0xa641ef848f016a 0xa1a05ac3a702ee 0x49e010852703be 0x12a4242820b07b1)) (q (w 0x9f4093850d04e6 0x16ec1d380b50b2e 0x8429381770092 0x6242dc82610a7a) (w 0x162010c0f7020a 0xd6c31982130276 0x8407b82e90336 0x149c0e585708043))) (q (q (w 0x13bc07b81c9038e 0xc5420c40218042 0x4e406a83cc8093 0x5842cd40598336) (w 0x150427d83a70e0a 0x142c37786d6816b 0x3de2e881390692 0x2d607b80b50185)) (q (w 0x2dc0aa801b0b35 0x7341ab81610172 0x7cc1ac810b039e 0x135c0e5847d0b8e) (w 0x12840b283a70336 0x150c28484a708ae 0xe641df401b83ba 0x4cc10683470626))))) (q (q (q (q (w 0x1bbc049849508ba 0xabc170811b0076 0x66c2e383c70b7a 0x72c2cd8543081a) (w 0xa3a05bc2250886 0x2dc15483e3008a 0x116112819b0a82 0x2de3408675051d)) (q (w 0x2dc154834907dd 0x64422181dd008a 0x2d40cd801b0ba2 0x6e2be85150ace) (w 0x6c0cd81f508f9 0x77c2be863f0ba6 0x71c27d401b8afa 0x15ba00dc01b0a82))) (q (q (w 0x7ec23e4045833e 0x2de0cd8515016b 0x2e6041809304cd 0x30e22180f5041d) (w 0x3de16e81010a5d 0x89a093c1d90a05 0x86209ac34f026a 0x12ec29f414b8566)) (q (w 0x59e04e83ca82ab 0x9c407341898d02 0x2a40fd801f0a9e 0x6940d1809d0796) (w 0x624078805707f6 0x11f40fd802480af 0x9609c863500ae 0xf40a283cf0519)))) (q (q (q (w 0xd72012c291004a 0xa340cd81a50346 0x940a38039007a 0x122a012c1390522) (w 0x15040b140398336 0x33a02bc025007b 0x1b8c00180f3035e 0x33e1748167013a)) (q (w 0xba4067817d0a7d 0x6bc001817c819f 0xe29f8167013a 0x18ca073c3fb0a7d) (w 0x109409c824d07f2 0xb7c0b380390aba 0x39e00a809d01ce 0xf9a079c0150a01))) (q (q (w 0x140429a80df0606 0x9bc1008123010a 0x542ac854b0aa2 0x59c0f980cf05ca) (w 0x85c08b834900ae 0x4e435d85f50a16 0x27400182eb01ce 0x4e435d80150aba)) (q (w 0x11e411e4003813a 0x2160cd818680af 0x39e0cd82e90425 0x47c22d81050089) (w 0xffc0cd81ad06b6 0x1a041498446822f 0x6041fe412383f2 0x3a4107414586a6)))))) (q (q (q (q (q (w 0x37c32141678806 0xb6001802c8303 0xb428b81c50a6d 0x4d615e8134805b) (w 0x59a0c3c0e90685 0xaf409141898526 0x1a3401641238272 0x541768534805b)) (q (w 0x18f426f419f805a 0x67c0e48516835f 0x14d4016819b035e 0x35c216402d802a) (w 0x2520cfc0ff030a 0x644228403f807e 0x8b404982c6812b 0x2ac02380ac835f))) (q (q (w 0x1ae07f806a808f 0x149a056c2e109dd 0x136a0e5c4dd08d6 0x3ca0e6c1c3004a) (w 0x79401640b7816e 0x76613781b2839f 0x13820c6c18d0059 0xcbc0c441e5838e)) (q (w 0x127409c81748313 0x2fe31b80be83eb 0x8a0fcc24b08f9 0x86a011c3a7029e) (w 0x71c279414f869e 0x2400782168417 0xc74013420d8022 0x84600180ee804f)))) (q (q (q (w 0x85e1ff843b009d 0x8460e3821109c1 0x12c210dc1eb0059 0x53428586df0032) (w 0x4e409a82bd03b2 0x1a5a00cc2430336 0x13ec00c84dd0d3e 0x50a0a6c01509c2)) (q (w 0x138427d80190a52 0xffc0224223802a 0x27c34e8142844b 0x640cd82230962) (w 0x88e00a84e109f6 0x194c1ac807309fd 0x103c253861508ae 0x952116c3010746))) (q (q (w 0xac01b823f853e 0x90c1b6841f070e 0x2411483f3027a 0xb9a124c405080e) (w 0x16c16b84ef045a 0x92e00a84e10486 0x94c171822d000d 0x106c02e8037053e)) (q (w 0x13cc125832b0666 0x8a4124838304fa 0x101420384f90012 0x13ec12183f307fe) (w 0x53409e801509c2 0x7840a140078446 0x5427084fb0032 0x4b413e822e8493))))) (q (q (q (q (w 0x13e411684f3025b 0xcac08e84ef0492 0x5427084fb0336 0x962117c0070446) (w 0x10bc01b82a706da 0xb9c1c481b10056 0x50a124c13d0486 0x13cc11684f901c2)) (q (w 0x542708019025a 0x534003824909de 0x8bc02d84fb0446 0xe1c0d8842e800f) (w 0xdc114823e8033 0xccc198805d0012 0x46409481250032 0x4f400383f107ee))) (q (q (w 0x13ec1218223029a 0x13e424180ae800f 0xb2417f831d0672 0x6600a84e10126) (w 0x8b41e0821b09f1 0x13cc00a84e109de 0x137400384e9020a 0x8cc00c40378272)) (q (w 0x41427983f7006e 0x13a41958299064e 0x46419884af000e 0x121c05e401989f6) (w 0xbcc00e808308e6 0x640a7809f05b6 0x54270819b03ae 0xccc19583f7000e)))) (q (q (q (w 0x3f200cc4fb0662 0x66c04f80378916 0x138427d869f09ca 0x66c01b405b802a) (w 0x138427d869f09ca 0xf8427740af802a 0x139c017817109b6 0x117c01a80cd028e)) (q (w 0x7cc2128245072a 0x2bc16a81b303b2 0x1a7c272805b0962 0x66c27d832b0032) (w 0x13a41ea801509c2 0xd3c08283f1000e 0x76c17982d68033 0x117c06686df005e))) (q (q (w 0x12c41fb83f10336 0x16c00380fd069e 0x54270869f09ca 0x6412d80af0056) (w 0x1bfa015c4fb07e2 0xfdc1f881d70252 0x13e403982c0805f 0x109c1ca8433019a)) (q (w 0x13cc27483d5048a 0x16e22f86de806b 0x2b401a812f01fa 0xfdc1f8800705ae) (w 0x1a7c272802b020a 0x542708019005e 0x27c25884fb04de 0x16c0a14035869e)))))))) (q (q (q (q (q (q (q (w 0x1a7c04f803503b6 0x542708019005e 0x66c01b84fb04de 0x64017869f09ca) (w 0xd600a84e109f6 0x13e405682210b0d 0xd44219817b05ae 0x10bc12e84dd0786)) (q (w 0xac272803508fa 0x13cc00c802f0d3e 0x13ec1f883f7020a 0x13a400a84e10336) (w 0x7a40164019800e 0xd620186968057 0x59c01681710621 0x13e40a084e503ba))) (q (q (w 0x137401a842b07fe 0x54270819b08fa 0xd627d836b0786 0xde00a81dd09c1) (w 0x13e401b864d0059 0xa640e284e501c2 0x1c27484fb006a 0x13840cd847d09ba)) (q (w 0x7740164035802a 0xa6421e864d006f 0x137400384e907aa 0x54270819b08fa) (w 0x100c0a140ad89f2 0x10bc21683ff015a 0x66c27d847d006a 0x13ca01ac01509c2)))) (q (q (q (w 0x142c02d82dd0b4e 0x13840e284dd0272 0x9bc00384e9002a 0x16e27d81fb09ca) (w 0x16340b28151020d 0x117c31c86d90942 0x4e4029850b09e6 0x10840ff84e303e6)) (q (w 0x6402d84ef023a 0x13ec00a84e10336 0xd40fd84e501fa 0xf0c23b405389f6) (w 0x5e403983a50d4e 0xb436c84f3049a 0x7ac22f817505a6 0x13a40cd81390916))) (q (q (w 0x47404c84ef01fa 0x14c27c83ff044a 0x13ec01a81fb09ca 0x1c00a84e10336) (w 0x78427240358032 0x264168848b01fa 0x54270819b07fe 0x14e27d80350032)) (q (w 0xd9c02dc12b0059 0x13cc10e83a1074e 0xc0413285610da2 0x2b614c801509c2) (w 0xc1419c84a30cb1 0x2b4277801d09b6 0xcac14c805309f2 0x13a400c8035064e))))) (q (q (q (q (w 0x13ec00a84e1000e 0xcec06d84d0800f 0x108c07c830509ca 0x13dc07f83270656) (w 0x50a00cc4fb000e 0x32407f80190ce2 0x66c08e800709ee 0x54270801d09b6)) (q (w 0x142c0cb401989f6 0xc9c26e802f006b 0x3ec27280f9038a 0xd3c2c684db07e2) (w 0x13dc27d801d0032 0x14e00a84e1000e 0x14c027c437009d 0x13dc27d801907e2))) (q (q (w 0x69c2744019800e 0xbc02b82210286 0x13cc00a84e10336 0x13c18080fb020a) (w 0x13ec00384f707e2 0x50a017c01909de 0x1c27b83f101f6 0x4e401a405389f6)) (q (w 0x3e426d84e700a6 0x1394027802f064e 0x13841f8834f01f6 0x1c27b84fb002a) (w 0x10dc195842c805f 0xbc0648140806b 0xbe00384f709f6 0xd419380db089d)))) (q (q (q (w 0x13940fd867109a2 0x3fc00c84ef005e 0x6627d800709ee 0x7141d0821f09b9) (w 0x175423d85d906ae 0x91c05f84f30442 0x10c402786550572 0x5427084fb07fe)) (q (w 0x1ac1d984ae805f 0x18141ff826d06fa 0x9a01ac0ff0862 0xabc06584af0766) (w 0xd4274802f09de 0x10c4036860509ca 0x3fc00c84f907fe 0x13ec0cd800709ee))) (q (q (w 0x8da003c01509c2 0x1b7a00cc1010762 0x7e2013c139057a 0x842a8402f8246) (w 0xfdc18782408043 0x13e001851c806b 0x134a029c215058d 0x71c27b406b862e)) (q (w 0xe6a036c57902aa 0x100c0fd86f30312 0x12ec05a85d0815b 0x724297406d80da) (w 0x71429740af80da 0x10542e840b580da 0x2bc05a857909ee 0x2d60c5802c815f)))))) (q (q (q (q (q (w 0x7c205ec1210059 0x56c0f740bf82b6 0x32e0ad81588193 0xef2066c15b0775) (w 0x5fc01640db82b6 0x3e60ad819881c3 0xb2069c0d30059 0x56c081400b8016)) (q (w 0x31e0ad80c681f7 0xb2028c15b00a1 0x56c0af402d8292 0x9fc14182c281fb) (w 0x46610585748207 0x3c00481c70961 0x16c05e852a8243 0x4960e3823a8247))) (q (q (w 0x14ba090c0110241 0xea403c412980da 0x6c021853280f3 0x13f200dc0150aba) (w 0x136a021c1c1039a 0x13f2095c1c70006 0x136c097c1c50006 0x542808649038e)) (q (w 0xebc20381108283 0x1452088c1fb0a5a 0xa340ca80f10d26 0x72428184db0336) (w 0x144400a8501038a 0x10e4236811081e3 0xd240c8851501fe 0x44628880f109fa)))) (q (q (q (w 0x13f4088812b0a05 0x540f140f181e2 0x5420a85008223 0x71406784fc8257) (w 0x33e28a812b0a06 0x72428180ad09f9 0x66c06784db038e 0x5428080f107aa)) (q (w 0x105428a40ad8a2a 0x140a067c0150a02 0x13f2067c0cf025e 0x136c09281c9016e) (w 0x50428980ad019e 0x71c3198006815b 0x33e281819b0272 0x140c06781c509f9))) (q (q (w 0x42c00040cf81e6 0x61ac8357022a 0x136a05bc0b7019d 0x2dc27e81c90a1e) (w 0x2b428680430a02 0xb8425e4043819e 0xae0158042815b 0xe2a05bc2990045)) (q (w 0xacc0ab40cf855e 0x22e115808b00fe 0x1e2078c4970671 0x112c24940798226) (w 0x29603e80a501e7 0x84a085c3dd0359 0x50c0cd8033014a 0x6a052c0ef040e))))) (q (q (q (q (w 0x81c0a180a507d2 0x124a052c0ef0336 0x22410941138a36 0x66c05282570226) (w 0x22607782070286 0xa541f6841d0131 0x60419e81710252 0x12ac23384830412)) (q (w 0x64c2988499095a 0x7cc1b981d70036 0x37c181852106e2 0xbac31e82cb0a4e) (w 0x50c17282e90c66 0x224077819b040e 0x1f405380f2814b 0x15240648122814f))) (q (q (w 0x29c0858117035a 0x3bc0cd835506b6 0x81c0a1801b0182 0x57410440a78112) (w 0x14c423385d90436 0x15c361847f08f6 0x29c29582210baa 0x37c181852103e6)) (q (w 0xba4175863d0396 0x81c0a181c7014a 0x29604480ef0336 0x1c425080b30bd5) (w 0xadc293823d03e6 0x130417282e90c7a 0x2240cd810b012e 0x10c0f68531010e)))) (q (q (q (w 0x3bc1038143014a 0x1484110805680e3 0xba417585270602 0x7b4298808905ca) (w 0x81c0a180a50086 0x15e038852b01de 0x6a038c1850185 0x137428e8089882a)) (q (w 0x6541888128814b 0xf0c147816702e2 0x7ec34f842d02da 0x29e19584030336) (w 0x14c402186ab0149 0x15c28e81e103be 0x149c00e8042814b 0x137200ec01b014a))) (q (q (w 0x25c02340b38a1e 0x6c07f8670808f 0xb8c29086430252 0xcec25583270906) (w 0x137418280dd0826 0x14740f0853105ca 0x294293801d00ae 0x30e052852705c2)) (q (w 0x154282819d073d 0x6ac16240558656 0xabc02a80b10646 0x41407b86050032) (w 0x7406080a50a4e 0x10e41ea80c303c2 0x6607f80570a3a 0x67c193846302cd))))))) (q (q (q (q (q (q (w 0x1a7c34e813d0ce2 0x12ac241819b03f6 0x6429583a90822 0x14c401b801d01fe) (w 0x15c28e843903c2 0x14ac1d4832480ab 0x78429880370032 0x23402b851d0186)) (q (w 0x294293805509ba 0x14a400d40198036 0xabc0d7837b0926 0x147406180a50a4e) (w 0x1c1426e405580ae 0x6c1d380a7082a 0x6409480550a42 0x14740f080370a62))) (q (q (w 0x10a00cc01d00ae 0x49c28e401d8122 0x296218801a80ab 0x29e18583190935) (w 0x6a058c0150a31 0x9d426240c3842e 0x8e206fc33f0536 0xc4c31540ef827a)) (q (w 0x3de195801a81e7 0x131a085c4330035 0x77c0214113815e 0xd3408f85f6822b) (w 0x540448554822f 0x49621b801a8247 0xa140e3800309dd 0x4a60f68042824f)))) (q (q (q (w 0x9a2095c1bf0421 0x71c003412f84d6 0x28419682d88283 0x11e03f80468293) (w 0x132a01ac0350115 0xbdc360407f8172 0x13a045c3f30936 0x3140a140b9876e)) (q (w 0x2e20a6c13f076e 0x12da014c0350052 0x46c0db809303a2 0xa402f854709da) (w 0xcac20e80688053 0x22c102805d0626 0x11740a2816b03a6 0x5cc04984b70266))) (q (q (w 0xfd41f8803b0236 0xd617082af0292 0x32c02e80410015 0x514083816b03a6) (w 0x20c25b813308ba 0x2e1fa83f102e6 0x2f424d840b0191 0x1af40d6806b0612)) (q (w 0x9440d7800b09aa 0xad4014405f87ea 0xd404984b701e6 0x52402f803b0236) (w 0xa61fa82af05c2 0x17ec01ac02d0af1 0xffc204857b0192 0x5a201dc4e50086))))) (q (q (q (q (w 0xfc4099845d03a6 0x15ac01d857480bf 0x32c005802901a6 0x3540b581d3056a) (w 0x117402f8145020e 0x20c04984b70266 0xfc40b9808d0122 0x15c2005c3f507e6)) (q (w 0x71402b4029824e 0x15e082812c8077 0x11a02fc00303e9 0x102400d4005800a) (w 0x1ae202801a808f 0x6a045c4070035 0x10e400d4091886a 0x2e60ff801a8127))) (q (q (w 0x6a065c0ff0035 0xdac00d40d383f6 0x3ce199801a81ab 0x6a07fc3310035) (w 0x80400d41078406 0x49e1b4801a8237 0x6a096c4030035 0x10a400d4133885a)) (q (w 0x526215801a828b 0x6a0a8c4270035 0xc7c021401b885e 0x21e043804282ab) (w 0x10a040c0810085 0x79c021407b80f6 0x3b6076804282af 0x10a047c08f0085)))) (q (q (q (w 0xc6c0214159861a 0x10e071804282b7 0x2fa05dc0c10175 0x30419140bf8182) (w 0x576060832081c7 0xfb2060c0c10191 0x10c02e40c98692 0x12da021c34100d2)) (q (w 0x542034c08f0102 0x23e093808181ee 0x40e15781030559 0x15d20afc0b90289) (w 0x2c0d641658b4e 0x27c25b81fd09ea 0x53428e8039009a 0x542a382af0336))) (q (q (w 0xecc15183ea813f 0x5a6069814482cf 0x5ae21f80cb0c6e 0x22c035820d03ed) (w 0x34c0a4416d87e2 0x5ce082809882e3 0x14a090c1210935 0x24008800f0432)) (q (w 0x2618482ef011a 0x16ec007c2210d85 0x82008c5990b8a 0x1132007c015001e) (w 0x482029c08b00d6 0xb5c174813301a6 0x512090c20d01ee 0x1ac09041758236)))))) (q (q (q (q (q (w 0xa0c04083f30116 0x1a820bcc0cb024a 0xd241a2853105d2 0x9e433d83e500ce) (w 0xfcc045806b0242 0x49407b80810266 0x48606580c302f2 0x83a0bdc0890bc9)) (q (w 0x5120bfc0d3025a 0x83a0c0c0cb0126 0x5120c2c1950126 0x3dc0a441898196) (w 0x3ae0bc80ea8317 0x81c08c80030075 0x3ee07d81b28233 0x6d20bcc11b0365))) (q (q (w 0x72429541938172 0x4642ba80d305da 0x66606982ec832b 0x24c099832d00e1) (w 0x65409184f2833b 0x67208cc1190aea 0xca40b841238196 0x46400a8554832b)) (q (w 0x5241fa847c8233 0x6761078293065a 0x1c405f809b0c11 0x1a2407b8170833f) (w 0x34c09680e9026e 0x57e023815e834f 0x151a0d5c12902c5 0x6b600a802b8056)))) (q (q (q (w 0x23e31b808f014d 0x18cc109813b0219 0x752053c2e90336 0x11c0af80b901f6) (w 0x58c053814281f7 0x6be083805c814f 0x29a0d8c1bd0421 0xc4c00440a7838a)) (q (w 0x6ce00c80b08013 0xb40b140a7814e 0x1dc328402d8af2 0x6de1d18077860e) (w 0x6dc027c04f09c9 0x29c01481ad027e 0xf405341ad8232 0x58c0d68034837b))) (q (q (w 0x4dc0bc4035814e 0x2c0a78098826f 0x13436c82af0106 0x29c01a8163017a) (w 0xd610d81628017 0xf92005c00b0af6 0x56c075849b078a 0x37a041c00b02b2)) (q (w 0x46c07c40bd872e 0x7f415e813905da 0x151c07b82e7097a 0xf540b2856b0386) (w 0x6f4272800b014e 0x46c02140df8af6 0x32c17f8281059e 0x151c09c803905da))))) (q (q (q (q (w 0x3dc1d48015001e 0xb9c041833e801f 0x3c2b58393054a 0x2c053811901ee) (w 0xa406f85790af6 0xe6083868a801f 0xe409b802700b9 0x70c2a3819b03fa)) (q (w 0x15ac07b82e7097a 0x3c092806d02ca 0x139401480a70af6 0x3e04f81ab037a) (w 0xb9c26184bd03f9 0x3dc01c83c70ad6 0x151c0cd81b70af2 0x15ea013c4e500f2))) (q (q (w 0x3c0148027011e 0x29c08c800b037a 0x18403381468087 0x9ec285834303fa) (w 0x10641cb80cd0272 0x17400a85470086 0x2040a4816f020e 0x15ec31b80c301ee)) (q (w 0x29c08c8029004e 0x9e00781bd0016 0x12dc06080b908b9 0x3dc0568163009a) (w 0x3c00580a70087 0x2f40814061804e 0x3f407b82e10102 0x18dc06183150092)))) (q (w 0x2c01382b900c2 0x1dc0218028804f 0x9c085857b0752 0x2c0de84e5001e) (w 0x322005c0a70232 0xc003400f8196 0x29c00581c7004f 0x17))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7220805244476956653651526653460486),(1,1384601),(2,7969952816525594534035),(3,1245208),(4,8634071639123855351904),(5,15302393952),(6,267425577441638605167442239513),(7,1153054009718079657),(8,76170739305892330049732700),(9,1080992568060772464),(10,53),(12,12148080680),(13,137454927200446),(14,117110136283164),(16,140751716122676),(17,4612194975768184725545),(18,12953395353),(19,1384472),(20,14228652116),(21,864726316317245468),(22,864784044704399404),(23,125907571843241),(24,12482723893),(26,139101106339884),(27,12953493548),(28,1458335),(29,1376321),(30,105564458917952),(31,905319193351798937),(34,137454121558163),(35,2056379),(37,1896077572308312105),(38,117110136447109),(39,105557411561496),(40,1080961228623568941),(41,138002401132616),(42,9298023796643555967004),(43,125907571744901),(44,132503299235976),(45,125906229436460),(46,11678236816),(47,15369568425),(49,6530868062156267618449),(52,7084364964907463475228),(53,2056427),(54,16107511920),(55,1031440325292630162),(56,8892199942720295477344),(58,85837127659278206108901395),(59,563009332753702937),(61,84122639949852),(63,8744716073121437098146),(66,972877035583226004),(67,99516071190556),(68,12953493657),(69,2056411),(72,17249050817),(73,17248952513),(74,132504104714409),(76,137454121795765),(79,14295760960),(82,17249050865),(87,16107610224),(88,12080971816),(89,959366237706846232),(90,106114751537196),(91,37783101264017566357364777),(93,981871590588432413),(95,1135009372758712349),(96,1135012671696248861),(98,117110136520857),(99,8412580081103282741285),(101,1974511),(103,137454323146921),(104,122607426191521),(105,1581247),(106,1958063),(109,9298240007368015970349),(112,106114751643692),(113,9298154428527721324573),(114,106114550341785),(115,99516071182432),(116,106114550341728),(118,106113677860892),(119,130857454813359),(120,1661881595122647120),(121,1826975),(122,106113677860960),(123,1826912),(124,594281343638853624003216834605),(125,1153024320890683437),(127,1827035),(128,16175145189),(130,1876195),(131,1564831),(134,7084364964907732607040),(136,12952371228),(137,1966192),(138,12953493532),(139,8560320691627378516131),(140,1867876),(141,1564847),(142,137454121820338),(144,132505983221856),(145,1085473625820307552),(147,1958123),(148,16980025372),(149,1474625),(150,17248559200),(151,8892375604550803562701),(152,129757741752521),(153,140753462083774),(154,13490266275),(155,11946811561),(156,1384615),(157,1368227),(158,1433767),(160,1245249),(161,12886278296),(162,140754267521214),(165,117112149655684),(166,117110874718249),(168,140754267521246),(169,1715933587213492265),(170,121510330736668),(171,16980123676),(174,8154442781860312129565),(175,17181819067),(176,13490462889),(177,12886376512),(178,68915855830770248959205440),(179,77380587593335930053066897),(180,140754267521217),(181,16980517057),(182,138004683096268),(184,140754267390145),(185,137454323122357),(186,140754267521199),(189,138551418364028),(190,118759269539972),(191,106114684551264),(192,137455128289470),(193,132503030800542),(194,1085473625820364945),(195,77379443800611274406346848),(196,140754267545790),(197,140754267127904),(198,132504104607788),(199,7121204412059384684677),(201,12550815894),(202,1153058958258741344),(203,1022416632558026898),(204,12953493673),(206,9445602264932320280672),(207,5111763965556837870013128020172829),(211,106114214797408),(212,13577312605488510509097),(213,139101106339868),(215,12819218576),(216,12080128041),(217,1376296),(219,4612194980716322463769),(221,8117526748223207784580),(231,16980123692),(242,98966247579700),(254,7084364968756828586048),(264,12080128052),(265,118759202431124),(269,16980025388),(275,127558517072038),(280,1053968221517553861),(282,8449581680390569140357),(306,4612194980717128228937),(307,112710814679172),(312,120407396073604),(313,14020088508101597437981),(318,15638241481),(326,106114818711696),(329,106114751733918),(334,9445872513899808006240),(336,132505178579040),(341,941364485729419361),(349,9445732883617581105248),(350,15638012073),(351,56496895906931819991109785078725312597),(368,14564368480),(371,14564270176),(372,14563876960),(374,12752167081),(375,119311307055200),(406,14966579296),(417,9445732885816805687392),(418,9445732883617782431840),(420,16175145129),(429,125906229338245),(438,16040927399),(439,16175194287),(442,15369576614),(443,125908377215140),(450,14094508185),(470,9335119974268373172288),(475,12886376489),(476,68916741670855888258506900),(480,34155881083312061513310249),(483,4612140928723895820317),(484,106113677861014),(544,141304224292960),(548,3514709),(549,1335446),(553,3547421),(554,117108861247634),(555,3449189),(558,12752068771),(562,34155881083312061513179161),(564,14295834777),(565,14295810201),(566,9445818464106941358256),(568,563012082606645289),(574,12752142505),(580,563009333827960868),(588,208915598581789),(590,1384595),(602,810737003167514676),(603,864780198695960640),(607,1135035763589218428),(609,1085478022457622686),(615,1125997774250328196),(618,1130524467246309524),(645,1360019),(647,14295670937),(658,107598567364772951415431209),(679,13356130436),(681,12953542825),(704,1053962173263806516),(713,141304223629376),(746,1531279404817883209),(752,12080971801),(754,16912908412),(755,3416421),(760,70125076996477583451422852),(771,1556627),(772,12953542806),(774,4056927616927578103723126178422809),(778,3449173),(785,12752167078),(793,11946737817),(795,2072827),(798,12752142489),(803,186926976696405),(807,68725181227028),(809,1531292599292960788),(834,98967322034200),(835,68725651447828),(836,16845881510),(848,138548666662953),(855,68726255099945),(856,563005485268770889),(866,13577312605487772540976),(876,12148048020),(881,972865490711134341),(890,4612172460518826811417),(893,65289853518002669700874341),(898,37783101313559911037378585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2369179,get4 s2369179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2369179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x4aa021c1290255 0x2426a40498436 0x2604682ef00d6 0x3ec0ca80970175) (w 0x14402381a10c12 0x34c107819f017e 0x5c2028c12d01ea 0x384146832d07ea)) (q (w 0x3d4096817f016a 0x2a030c0070016 0x11c4030406781a6 0x48c2ac40798232) (w 0x2c03c81c1022a 0x1c4057407980ce 0x1440cd81b50136 0x464033807908e2))) (q (q (w 0x1c0d9800b00c2 0x1440bd800680a3 0x2c2028c1c90016 0x146028800b006e) (w 0x4cc06584710225 0x2c09680d301ee 0x1860d9811900a2 0xb9c17082ff0021)) (q (w 0xf6c14a83450686 0x16ec2f385248023 0xb9c170848f0b32 0x4641d281770022) (w 0x14c406a80e90576 0x12fc06981330786 0x1440b8808b00d6 0x2c096806101ee)))) (q (q (q (w 0xdbc15081868023 0x12fc00885cf0242 0x5c4099808b00d6 0x4b403080f701a6) (w 0xc42a240118016 0x34c0d3819c8063 0x46005812d0022 0x62a028c0d50289)) (q (w 0x18dc005812d00ce 0xbac042400b8022 0x15ac3298073013a 0x126425386b10c2a) (w 0x14742bd84e5076e 0xa4005811900aa 0xe408d803e8023 0x274371817d0c7a))) (q (q (w 0x4601d8010807f 0x44272850f02c5 0x31400840618362 0x4600380610336) (w 0x4600880190162 0x44030c0a30285 0x42033c1ab0023 0x3440314071806a)) (q (w 0x5742258167021a 0x41c17a805d013a 0x32c0ba814502a2 0x191c10940638c6e) (w 0xd64246844905d6 0x13941d283c10ad6 0x3fc1d640798606 0x32c03181510832))))) (q (q (q (q (w 0x164c2bc82b90c6e 0x1e4008800b02c6 0x1c406381630336 0x46400584e500ce) (w 0x440a680288023 0x18401d81630336 0x4fc02740118366 0x540db802a809f)) (q (w 0x44014802d0232 0x15ec008804f013e 0x71c01380108057 0xd4015c02b004f) (w 0xb4024802a805b 0xb600180108057 0x89c2858069032d 0x15ac09c82bd026a))) (q (q (w 0x151c04f802902ca 0x504008857b002a 0xe42614035805a 0xd642ea81090ad6) (w 0x115c014819b0602 0xc0420b84a70c2a 0x542a383a90052 0x12740fe40398af6)) (q (w 0x151c01c801d0db2 0xac0058119002a 0x76008803500da 0xbb409b8041035d) (w 0x7201ac19b00b2 0x6ac021801d804e 0x70c2a3401d803a 0x1b4016803509ca)))) (q (q (q (w 0x7f201ac0270022 0x4e409b80f90a16 0xf540e185470336 0xe601e84e5057a) (w 0xd2020c09f0051 0x9c01580110072 0xaac0328058806b 0x3640c1800f08da)) (q (w 0x18dc052818902a2 0x3e03680cb0692 0x4e402681090be1 0x129c014845706b2) (w 0xea41828417078e 0x151c1a4800f0af6 0x44036802d002a 0x15ac08c801d0056))) (q (q (w 0x3e0058027006a 0xf427284650081 0x9c01a856b001e 0x2c08c8011003a) (w 0x2fa008c115001f 0x7604980cb02be 0x3a013c3f50519 0x5b40b4402b82ae)) (q (w 0x32c1a4819108da 0x6a016c00f0126 0x154437d80d5059a 0x63c132801700ba) (w 0x4242a58293028e 0x115c1ac81610142 0x69425a8411094e 0x117434481b907f6)))))) (q (q (q (q (q (w 0x1564069813908fa 0xea40078519005a 0x54015855b0232 0x1abc2ad40178016) (w 0x5408c802b002e 0x6a41e18168802f 0x15641d2804b0922 0xae048863702d6)) (q (w 0xee42a5800d0041 0xb340b08109003e 0x12d406b805d031e 0x1440dc83fb034a) (w 0x4e423e845d02e2 0xe9401284e101a6 0x24431b816b0ab2 0x54007800b0232))) (q (q (w 0x94007400d802e 0x200fc0150a32 0x1d4382829700ee 0x154c04a80310ab2) (w 0x138437a80dd01a6 0x129c2298457003e 0xea41828417095a 0x2c28c800d0ab6)) (q (w 0x5425c8119001e 0xfec31e4001802e 0x8c14c854b070a 0x156c00e83050ab2) (w 0x72427080d30056 0x46400a80170002 0x3a000c00f0016 0x2006c00103c2)))) (q (q (q (w 0x400c800f0332 0x3c0448000802f 0x5c007816b0d42 0x740f085ce803b) (w 0x122200ec001001e 0x40078115060a 0x4641d48017021e 0x200ec00b003a)) (q (w 0x22435040118022 0x5c000800f001a 0x440a982728003 0x46400b801d0002) (w 0x3c08880018016 0x3c00081ce801b 0x400780370bca 0x3941b781688023))) (q (q (w 0x34c31e820f07ea 0x152a00bc093031a 0x11542a88265070a 0x18f430383fb0346) (w 0x138400b855901a6 0x3c0058119002a 0x183200bc0110002 0x1464016855902c2)) (q (w 0x5400b800f0232 0x724008800b001a 0xdc007400b802e 0x149a000c0010016) (w 0x112c22a400b8166 0xb94234809d000a 0x5b408e4005804a 0x41408080cb025e))))) (q (q (q (q (w 0xbc02f400d8002 0x22c0ca400f8002 0x17842704011825a 0x16002800f002f) (w 0x1400ec2110a8d 0x7e1da8000800b 0x2010c11f0001 0x8c40004023857e)) (q (w 0xb611a80008057 0x2017c06f0001 0xddc000403186ea 0xde13e8000806b) (w 0x201cc1050001 0x4c4000403d86b6 0x10e02b80008083 0x2024c05f0001))) (q (q (w 0x33c000404b80b6 0x13e08b8000809b 0x36a000c1730001 0x52c000807f00d6) (w 0x640e4800680a3 0x2202cc19900af 0x9c413381bb01c6 0x23401e8097099e)) (q (w 0x188c0da813b00b2 0x1408a819b01a6 0x16e024801880b3 0x13c02180510095) (w 0xd60208035006e 0x3401a81c900b5 0x1ac01540418336 0x1a015c0010592)))) (q (q (q (w 0xac404c40078082 0x14a020c0390116 0x3040aa8013016e 0x11c035800905fe) (w 0x840a580010056 0xf400586d90096 0x12400380a3011a 0xae400680350082)) (q (w 0x12401d40078336 0x15ec0cd800d006a 0x540028059000e 0x18dc1578000800b) (w 0x1431b804d002e 0xb42a74007802a 0x11ac17282af023a 0x1431b80070072))) (q (q (w 0x1e0f28546800b 0xa72004c07b0969 0x151a005c637003e 0x1a12006c519038a) (w 0x3ba007c00f0bc2 0x1a009c03901aa 0xfa003c00f002a 0x1c076800f85d6)) (q (w 0x1b8c00480aa802f 0x2604e82e90896 0x34c0c08185004d 0xc0405b8110803f) (w 0x156c28c854b0ab2 0x5c01280050aa2 0x5400380ed003e 0x5c00a8008802f))))))) (q (q (q (q (w 0x3a004c00701da 0x3e01b801301ca 0xdb402e80f30035 0x2a409e80230066) (w 0x112c0dc84b507ea 0x18f430a80730792 0x129c343809d0c0e 0xc1c06980390826)) (q (w 0x542ad80050aa2 0x72004c0070012 0x122004c009002a 0x50c009c1390062) (w 0x15200bc009022a 0x5c08a80030076 0x5c04380e70012 0x4c02b40178012))) (q (q (w 0x64c060401b8012 0xa200ec19b012e 0x1cc00fc0050c9e 0x1b62011c04b0db2) (w 0x71403984b70042 0xc00c803d003e 0x760448023003a 0x6400e81c50af5)) (q (w 0x5c00d80030112 0x5e0ab80098012 0xf0c19380f10d89 0xa64048816902e2) (w 0x15642a5830302ee 0x5431b85510a32 0x49c00885808033 0x1104005863702d2)))) (q (q (w 0x5ac00781cf0032 0x5c00a80050006 0x32002c0070012 0x1c0018005002a) (w 0x1b64022802e8007 0xc31b80010072 0x4ec31940018012 0xf4000807d099e)) (q (w 0x78431b819b0286 0x480030026 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h60 h64 h91 h94 h107 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R u60 (R u59 (R u28 Z3061 28) 59) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2369179 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1597 91),(R u121 Z3136 121),(R (R u1 Z18 1) u5 5)⟩,⟨Z472,(R u101 Z1938 101),Z3759,Z472⟩,⟨(R u65 Z847 65),Z2341,Z3962,(R u65 Z847 65)⟩,⟨Z1213,(R Z2645 u123 123),Z4083,Z1213⟩⟩,⟨⟨(R u65 Z70 65),Z1726,Z3252,(R u65 Z70 65)⟩,⟨(R u107 (R u91 Z538 91) 107),Z2051,Z3873,(R u107 (R u91 Z538 91) 107)⟩,⟨Z901,Z2377,Z3987,Z901⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2753,Z4120,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z186,(R (R Z1791 u43 43) u51 51),Z3306,Z186⟩,⟨Z652,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3914,Z652⟩,⟨Z997,Z2484,(R Z4012 u51 51),Z997⟩,⟨(R u60 (R u28 Z1409 28) 60),Z2805,(R Z4152 u63 63),(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 Z1880 37),Z3613,(R u71 Z365 71)⟩,⟨Z785,(R u107 Z2250 107),Z3942,Z785⟩,⟨(R Z1102 u30 30),(R Z2588 u122 122),Z4052,(R Z1102 u30 30)⟩,⟨(R u94 Z1539 94),Z2896,(R u94 Z1539 94),(R u94 Z1539 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1630 u30 30) u64 64),(R u121 Z3144 121),(R u65 Z23 65)⟩,⟨Z480,(R u37 (R u7 Z1973 7) 37),Z3778,Z480⟩,⟨Z864,Z2356,Z3969,Z864⟩,⟨Z1221,Z2677,Z4091,Z1221⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1751,(R Z3259 u123 123),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z593 u92 92),Z2057,Z3877,(R Z593 u92 92)⟩,⟨Z906,(R u107 Z2409 107),Z3992,Z906⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z2771,Z4124,(R (R (R Z1313 u25 25) u30 30) u58 58)⟩⟩,⟨⟨Z261,(R (R Z1839 u44 44) u52 52),Z3319,Z261⟩,⟨(R u94 Z688 94),(R Z2168 u122 122),Z3922,(R u94 Z688 94)⟩,⟨(R Z1018 u92 92),(R u121 Z2516 121),Z4021,(R Z1018 u92 92)⟩,⟨(R u60 (R u28 Z1414 28) 60),Z2837,(R Z4158 u51 51),(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1891 101),Z3620,(R u71 Z369 71)⟩,⟨Z794,(R u107 Z2256 107),Z3948,Z794⟩,⟨(R u71 Z1169 71),Z2621,Z4066,(R u71 Z1169 71)⟩,⟨(R u94 Z1543 94),Z2908,(R u94 Z1543 94),(R u94 Z1543 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R u65 Z33 65)⟩,⟨Z485,(R u101 (R u71 Z1999 71) 101),Z3828,Z485⟩,⟨Z879,Z2362,Z3976,Z879⟩,⟨Z1226,Z2689,Z4100,Z1226⟩⟩,⟨⟨Z162,Z1755,Z3292,Z162⟩,⟨(R Z598 u92 92),(R u121 Z2096 121),Z3896,(R Z598 u92 92)⟩,⟨Z915,(R u107 Z2420 107),Z3997,Z915⟩,⟨(R u91 Z1384 91),Z2791,(R Z4130 u63 63),(R u91 Z1384 91)⟩⟩,⟨⟨(R u7 Z315 7),Z1858,Z3337,(R u7 Z315 7)⟩,⟨(R u71 Z740 71),(R u107 Z2209 107),(R Z3930 u51 51),(R u71 Z740 71)⟩,⟨Z1023,(R u121 Z2529 121),Z4025,Z1023⟩,⟨(R u94 Z1475 94),Z2850,(R Z4164 u63 63),(R u94 Z1475 94)⟩⟩,⟨⟨Z436,(R u101 Z1898 101),Z3654,Z436⟩,⟨Z801,Z2264,Z3953,Z801⟩,⟨Z1182,Z2630,Z4070,Z1182⟩,⟨(R u94 Z1551 94),(R u121 Z2939 121),(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1703 65) 101),(R Z3205 u122 122),(R u65 Z64 65)⟩,⟨(R u107 Z523 107),Z2028,Z3854,(R u107 Z523 107)⟩,⟨Z892,Z2369,Z3981,Z892⟩,⟨Z1232,(R u101 Z2736 101),Z4112,Z1232⟩⟩,⟨⟨Z181,Z1760,Z3299,Z181⟩,⟨Z609,Z2117,Z3903,Z609⟩,⟨(R u91 Z952 91),(R (R Z2456 u44 44) u64 64),Z4006,(R u91 Z952 91)⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z2801,Z4136,(R (R (R u91 Z1392 91) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z1869,Z3458,(R u71 Z321 71)⟩,⟨(R u71 Z751 71),(R (R u107 Z2219 107) u123 123),(R Z3938 u63 63),(R u71 Z751 71)⟩,⟨(R Z1073 u69 69),(R (R (R Z2563 u49 49) u52 52) u58 58),Z4030,(R Z1073 u69 69)⟩,⟨(R u94 Z1532 94),(R (R Z2881 u52 52) u64 64),(R u94 Z1532 94),(R u94 Z1532 94)⟩⟩,⟨⟨Z459,(R u101 Z1933 101),Z3710,Z459⟩,⟨Z806,(R u101 Z2317 101),Z3958,Z806⟩,⟨Z1197,Z2639,Z4075,Z1197⟩,⟨(R u91 Z1585 91),(R u121 Z2943 121),(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1598 91),(R u121 Z3137 121),(R u65 Z19 65)⟩,⟨Z476,(R u101 Z1939 101),Z3762,Z476⟩,⟨(R u65 Z849 65),Z2342,Z3965,(R u65 Z849 65)⟩,⟨Z1215,(R Z2646 u123 123),Z4084,Z1215⟩⟩,⟨⟨(R u65 Z71 65),Z1728,Z3253,(R u65 Z71 65)⟩,⟨Z546,Z2053,Z3874,Z546⟩,⟨Z902,Z2379,Z3988,Z902⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2764,Z4121,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨Z187,(R u107 Z1799 107),Z3310,Z187⟩,⟨(R Z675 u30 30),(R Z2164 u122 122),Z3916,(R Z675 u30 30)⟩,⟨Z999,Z2485,(R Z4016 u63 63),Z999⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2806,(R Z4153 u51 51),(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R Z1888 u5 5) 37),Z3615,(R u71 Z366 71)⟩,⟨Z788,(R u107 Z2251 107),Z3944,Z788⟩,⟨(R u94 Z1104 94),(R Z2589 u122 122),Z4055,(R u94 Z1104 94)⟩,⟨(R u94 Z1540 94),Z2897,(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u94 Z1634 94),(R u121 Z3149 121),(R u65 Z26 65)⟩,⟨Z481,(R u37 (R u7 Z1974 7) 37),Z3780,Z481⟩,⟨Z871,Z2358,Z3970,Z871⟩,⟨Z1222,Z2679,(R Z4093 u51 51),Z1222⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1752,(R Z3260 u123 123),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z595 u92 92),Z2059,Z3878,(R Z595 u92 92)⟩,⟨Z908,(R u107 Z2414 107),Z3993,Z908⟩,⟨(R u94 Z1331 94),Z2780,Z4125,(R u94 Z1331 94)⟩⟩,⟨⟨Z264,(R (R Z1844 u44 44) u52 52),Z3321,Z264⟩,⟨(R u94 Z694 94),(R u107 Z2198 107),Z3926,(R u94 Z694 94)⟩,⟨(R Z1020 u92 92),(R u121 Z2519 121),Z4022,(R Z1020 u92 92)⟩,⟨Z1447,Z2839,(R Z4160 u51 51),Z1447⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1892 101),Z3632,(R u71 Z370 71)⟩,⟨Z795,(R u107 Z2258 107),Z3949,Z795⟩,⟨(R u71 Z1172 71),Z2623,Z4067,(R u71 Z1172 71)⟩,⟨(R u94 Z1544 94),Z2909,(R u94 Z1544 94),(R u94 Z1544 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69)⟩,⟨Z486,(R u101 (R u71 Z2000 71) 101),Z3829,Z486⟩,⟨Z882,Z2366,Z3978,Z882⟩,⟨Z1227,Z2692,(R Z4102 u63 63),Z1227⟩⟩,⟨⟨Z178,Z1756,Z3293,Z178⟩,⟨Z599,(R u121 Z2100 121),Z3897,Z599⟩,⟨(R u91 Z945 91),(R u107 Z2427 107),(R Z3998 u63 63),(R u91 Z945 91)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2793,(R Z4131 u63 63),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z1866,Z3339,(R u7 Z316 7)⟩,⟨(R u71 Z742 71),(R u107 Z2211 107),Z3932,(R u71 Z742 71)⟩,⟨Z1025,(R u121 Z2532 121),Z4027,Z1025⟩,⟨(R u94 Z1477 94),Z2855,(R Z4167 u63 63),(R u94 Z1477 94)⟩⟩,⟨⟨Z440,(R u101 Z1901 101),Z3663,Z440⟩,⟨Z802,(R Z2275 u124 124),Z3954,Z802⟩,⟨Z1183,Z2632,Z4072,Z1183⟩,⟨Z1553,(R u121 Z2940 121),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1704 65) 101),Z3240,(R u65 Z65 65)⟩,⟨(R u91 Z525 91),Z2048,Z3861,(R u91 Z525 91)⟩,⟨Z894,Z2370,Z3983,Z894⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u101 Z2740 101),(R Z4113 u63 63),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z183,Z1761,Z3300,Z183⟩,⟨(R Z647 u69 69),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3904,(R Z647 u69 69)⟩,⟨(R u91 Z958 91),(R (R Z2458 u44 44) u64 64),Z4007,(R u91 Z958 91)⟩,⟨(R (R u91 Z1393 91) u123 123),Z2802,Z4138,(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u71 Z330 71),Z1870,Z3534,(R u71 Z330 71)⟩,⟨Z758,(R (R u107 Z2220 107) u123 123),Z3939,Z758⟩,⟨Z1076,(R (R (R Z2565 u49 49) u52 52) u58 58),Z4032,Z1076⟩,⟨(R u94 Z1533 94),(R Z2882 u52 52),(R u94 Z1533 94),(R u94 Z1533 94)⟩⟩,⟨⟨Z467,(R u101 Z1934 101),Z3712,Z467⟩,⟨Z811,(R u101 Z2320 101),(R Z3959 u63 63),Z811⟩,⟨Z1200,(R Z2641 u123 123),Z4077,Z1200⟩,⟨(R u91 Z1586 91),(R u121 Z2944 121),(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1603,(R u121 Z3142 121),(R u65 Z21 65)⟩,⟨Z477,(R u37 (R u7 Z1962 7) 37),Z3763,Z477⟩,⟨(R u65 Z853 65),Z2345,Z3966,(R u65 Z853 65)⟩,⟨Z1217,Z2674,Z4086,Z1217⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1734,Z3257,(R u7 (R u1 Z89 1) 7)⟩,⟨Z574,Z2054,Z3875,Z574⟩,⟨Z904,Z2380,Z3989,Z904⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2766,(R Z4122 u51 51),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z189,Z1814,(R Z3316 u124 124),Z189⟩,⟨(R Z678 u30 30),(R Z2166 u122 122),Z3919,(R Z678 u30 30)⟩,⟨Z1012,Z2486,Z4018,Z1012⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2833,Z4156,(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 Z1889 101),Z3618,(R u71 Z367 71)⟩,⟨Z790,(R u107 Z2253 107),Z3945,Z790⟩,⟨(R u71 Z1163 71),(R Z2591 u122 122),(R Z4060 u51 51),(R u71 Z1163 71)⟩,⟨(R u94 Z1541 94),Z2906,(R u94 Z1541 94),(R u94 Z1541 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 Z1635 94),Z3158,(R u65 Z31 65)⟩,⟨Z482,(R u101 (R u71 Z1988 71) 101),Z3782,Z482⟩,⟨Z875,Z2359,Z3971,Z875⟩,⟨Z1223,Z2680,(R Z4094 u51 51),Z1223⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1753,(R Z3262 u123 123),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z596 u92 92),Z2060,Z3879,(R Z596 u92 92)⟩,⟨Z910,(R u107 Z2415 107),(R Z3994 u51 51),Z910⟩,⟨(R (R Z1338 u92 92) u122 122),Z2781,Z4128,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R Z298 u69 69),Z1845,Z3331,(R Z298 u69 69)⟩,⟨Z700,(R u107 Z2203 107),Z3927,Z700⟩,⟨(R Z1021 u92 92),(R u121 Z2523 121),Z4023,(R Z1021 u92 92)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2841,(R (R Z4161 u51 51) u63 63),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z386,(R u101 Z1895 101),Z3651,Z386⟩,⟨Z796,Z2260,Z3950,Z796⟩,⟨(R u71 Z1174 71),Z2624,Z4068,(R u71 Z1174 71)⟩,⟨(R u94 Z1545 94),Z2910,(R u94 Z1545 94),(R u94 Z1545 94)⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3183 u30 30) u58 58) u61 61),Z35⟩,⟨Z488,Z2011,Z3830,Z488⟩,⟨Z883,Z2367,(R Z3979 u63 63),Z883⟩,⟨Z1228,(R Z2699 u124 124),Z4103,Z1228⟩⟩,⟨⟨Z179,Z1758,Z3294,Z179⟩,⟨Z602,(R u121 (R u107 Z2102 107) 121),Z3898,Z602⟩,⟨Z947,Z2432,Z3999,Z947⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z2796,Z4134,(R (R (R u91 Z1390 91) u92 92) u123 123)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1867,Z3359,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z748 71),(R u107 Z2214 107),Z3936,(R u71 Z748 71)⟩,⟨Z1032,Z2541,Z4028,Z1032⟩,⟨Z1499,Z2859,Z1499,Z1499⟩⟩,⟨⟨Z441,(R u101 (R Z1904 u69 69) 101),Z3665,Z441⟩,⟨Z803,(R u101 Z2304 101),(R Z3955 u51 51),Z803⟩,⟨Z1194,Z2633,Z4073,Z1194⟩,⟨(R u91 Z1580 91),(R u121 Z2941 121),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1712,Z3241,(R u65 Z68 65)⟩,⟨(R u107 (R u91 Z529 91) 107),Z2049,Z3866,(R u107 (R u91 Z529 91) 107)⟩,⟨Z897,Z2372,Z3984,Z897⟩,⟨(R u121 Z1270 121),(R u101 Z2742 101),Z4114,(R u121 Z1270 121)⟩⟩,⟨⟨Z184,Z1763,Z3304,Z184⟩,⟨(R Z649 u69 69),(R (R Z2139 u41 41) u44 44),Z3908,(R Z649 u69 69)⟩,⟨(R u91 Z961 91),(R (R Z2461 u44 44) u64 64),Z4008,(R u91 Z961 91)⟩,⟨(R u28 Z1405 28),Z2803,(R Z4139 u63 63),(R u28 Z1405 28)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1873 37),Z3566,(R u71 (R Z333 u69 69) 71)⟩,⟨Z771,(R (R u107 Z2221 107) u123 123),Z3940,Z771⟩,⟨Z1089,(R (R Z2567 u52 52) u58 58),(R Z4033 u63 63),Z1089⟩,⟨(R u94 Z1537 94),(R (R Z2884 u52 52) u64 64),(R u94 Z1537 94),(R u94 Z1537 94)⟩⟩,⟨⟨Z469,(R u101 Z1936 101),Z3713,Z469⟩,⟨(R u65 Z840 65),(R u101 Z2322 101),Z3960,(R u65 Z840 65)⟩,⟨Z1209,(R Z2642 u123 123),(R Z4078 u63 63),Z1209⟩,⟨Z1588,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1588,Z1588⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1606,(R u121 Z3143 121),(R u65 Z22 65)⟩,⟨Z478,(R u37 (R u7 Z1971 7) 37),Z3776,Z478⟩,⟨Z859,Z2348,Z3967,Z859⟩,⟨Z1220,Z2676,Z4090,Z1220⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1749,(R Z3258 u123 123),(R u7 (R u1 Z101 1) 7)⟩,⟨Z576,Z2055,Z3876,Z576⟩,⟨Z905,Z2382,Z3990,Z905⟩,⟨Z1288,Z2768,(R Z4123 u51 51),Z1288⟩⟩,⟨⟨Z190,Z1818,Z3317,Z190⟩,⟨(R u94 Z681 94),(R Z2167 u122 122),Z3920,(R u94 Z681 94)⟩,⟨(R Z1017 u92 92),Z2487,Z4019,(R Z1017 u92 92)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2834,(R Z4157 u63 63),(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z1890 101),Z3619,(R u71 Z368 71)⟩,⟨Z791,(R u107 Z2254 107),Z3947,Z791⟩,⟨(R u71 Z1167 71),(R Z2592 u122 122),(R Z4064 u63 63),(R u71 Z1167 71)⟩,⟨(R u94 Z1542 94),Z2907,(R u94 Z1542 94),(R u94 Z1542 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1657 u92 92),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z32 65)⟩,⟨Z483,(R u101 (R u71 Z1997 71) 101),Z3827,Z483⟩,⟨Z877,Z2361,(R Z3975 u51 51),Z877⟩,⟨Z1225,Z2683,Z4096,Z1225⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1754,(R Z3263 u123 123),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z597 u92 92),(R u121 (R u107 Z2093 107) 121),Z3881,(R Z597 u92 92)⟩,⟨Z913,Z2418,Z3995,Z913⟩,⟨(R u91 Z1378 91),Z2790,Z4129,(R u91 Z1378 91)⟩⟩,⟨⟨(R u7 Z306 7),Z1848,Z3333,(R u7 Z306 7)⟩,⟨(R u71 Z739 71),(R u107 Z2205 107),(R Z3929 u51 51),(R u71 Z739 71)⟩,⟨(R Z1022 u92 92),(R u121 Z2525 121),Z4024,(R Z1022 u92 92)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2843,Z4163,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1896 101),Z3653,(R u65 Z424 65)⟩,⟨Z799,Z2262,Z3951,Z799⟩,⟨(R u71 Z1175 71),Z2627,Z4069,(R u71 Z1175 71)⟩,⟨(R u94 Z1550 94),Z2911,(R u94 Z1550 94),(R u94 Z1550 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 (R u65 Z1698 65) 101),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u65 Z63 65)⟩,⟨(R u91 Z522 91),Z2025,Z3831,(R u91 Z522 91)⟩,⟨Z891,Z2368,Z3980,Z891⟩,⟨Z1231,(R u101 Z2729 101),Z4105,Z1231⟩⟩,⟨⟨Z180,Z1759,Z3298,Z180⟩,⟨Z605,(R u121 (R u107 Z2106 107) 121),Z3900,Z605⟩,⟨(R u91 Z948 91),Z2435,Z4002,(R u91 Z948 91)⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),Z2798,(R Z4135 u51 51),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z1868,Z3384,(R u71 Z320 71)⟩,⟨(R u71 Z749 71),(R (R u107 Z2217 107) u123 123),(R Z3937 u63 63),(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z4029 u51 51),(R Z1072 u69 69)⟩,⟨(R u94 Z1527 94),(R (R Z2880 u52 52) u64 64),(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩,⟨⟨Z453,(R u101 Z1932 101),Z3708,Z453⟩,⟨Z804,(R u101 Z2310 101),Z3956,Z804⟩,⟨Z1195,Z2636,(R Z4074 u51 51),Z1195⟩,⟨(R u91 Z1584 91),(R u121 Z2942 121),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1724,Z3251,(R u65 Z69 65)⟩,⟨(R u107 (R u91 Z535 91) 107),Z2050,Z3868,(R u107 (R u91 Z535 91) 107)⟩,⟨Z899,Z2373,Z3986,Z899⟩,⟨(R u121 Z1271 121),(R u101 Z2746 101),Z4115,(R u121 Z1271 121)⟩⟩,⟨⟨Z185,Z1765,Z3305,Z185⟩,⟨(R Z651 u69 69),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3910,(R Z651 u69 69)⟩,⟨Z970,Z2482,Z4011,Z970⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2804,(R Z4148 u51 51),(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨Z334,(R u37 Z1879 37),Z3589,Z334⟩,⟨Z774,(R (R u107 Z2222 107) u123 123),Z3941,Z774⟩,⟨(R Z1098 u30 30),Z2577,Z4050,(R Z1098 u30 30)⟩,⟨(R u94 Z1538 94),(R (R Z2885 u52 52) u64 64),(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩,⟨⟨Z470,(R u101 Z1937 101),Z3715,Z470⟩,⟨(R u65 Z845 65),Z2329,Z3961,(R u65 Z845 65)⟩,⟨Z1210,(R Z2644 u123 123),Z4080,Z1210⟩,⟨(R u91 Z1592 91),(R u121 Z3132 121),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
