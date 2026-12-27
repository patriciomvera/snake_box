import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12885426183) (lf 286725) (lf 286725)) (lf 26940786663461) (lf 102762974726248130400632852) (lf 13577312605488510795824)) (node (node (lf 1433745) (lf 126455112319016) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 53332555767885) (lf 8523833455)) (node (node (lf 10330320810210796666888) (lf 116561655005256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 581699) (lf 15772475619) (lf 3391773)) (node (lf 35736342749209) (lf 1925339) (lf 7449976939) (lf 3211615))) (node (node (node (lf 4630814725) (lf 2031751) (lf 4630814725) (lf 4630814725)) (lf 1342130966160039970) (lf 990909030104334484) (lf 1007667)) (node (node (lf 11879587985) (lf 16107536496) (lf 11879587985) (lf 11879587985)) (lf 417831) (lf 123709890928797) (lf 141304358904033)) (node (node (lf 102815008792731) (lf 16912449615) (lf 102815008792731) (lf 102815008792731)) (lf 117111747322053) (lf 1044961022799544484) (lf 3408183)) (node (lf 123708011454623) (lf 14832738445) (lf 68726792429645) (lf 3359079))) (node (node (node (lf 1122439) (lf 126454038577176) (lf 1122439) (lf 1122439)) (lf 130303739076749) (lf 53332287332425) (lf 16712130791)) (node (node (lf 46731190509587) (lf 138550948364346) (lf 46731190509587) (lf 46731190509587)) (lf 102816351084699) (lf 8523604059) (lf 3187075)) (node (node (lf 85837127537679366701088780) (lf 131956697071716) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1035941177349128326) (lf 9076870068535266164902) (lf 3178821)) (node (lf 11476967587) (lf 53331750363153) (lf 139104127393965) (lf 3506545))) (node (node (node (lf 1207006482650996740) (lf 125354795368476) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1071953480082866342) (lf 6376104027) (lf 8523833451)) (node (node (lf 10537312389) (lf 1597519) (lf 10537312389) (lf 10537312389)) (lf 483359) (lf 123710025113761) (lf 3211535)) (node (lf 990879889489035404) (lf 8560226109437932765320) (lf 128108608659625) (lf 3178833)) (node (lf 125905692598437) (lf 696403) (lf 132507192058031) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 1597575) (lf 1335429) (lf 1335429)) (lf 57727112241161) (lf 119311307530437) (lf 9445818464107210014928)) (node (node (lf 927837191354318982) (lf 139649252048936) (lf 927837191354318982) (lf 927837191354318982)) (lf 483379) (lf 68725987057693) (lf 1153061708850118878)) (node (node (lf 10330573015638421438472) (lf 131954818023496) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1630403) (lf 1876069) (lf 3178789)) (node (lf 53328528777241) (lf 7315529805) (lf 15906726059) (lf 3408225))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 1540282755513466950) (lf 13651140117477859147826)) (node (node (lf 1204243) (lf 105565599039546) (lf 1204243) (lf 1204243)) (lf 1581225) (lf 139103053717709) (lf 141304224751841)) (node (node (lf 120409073885339) (lf 125358553464916) (lf 120409073885339) (lf 120409073885339)) (lf 125907571875973) (lf 13208364209916567371846) (lf 3359035)) (node (lf 123705863938193) (lf 647239) (lf 139104127639781) (lf 3506535))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 1062944631225090188) (lf 123709622493385) (lf 136905775456473)) (node (node (lf 46731190509573) (lf 109964048269376) (lf 46731190509573) (lf 46731190509573)) (lf 102816283967642) (lf 140202833862875) (lf 3293443)) (node (node (lf 85837127663781805736230924) (lf 16644882534) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 99135754527527676485877828) (lf 57731273498697) (lf 3227975)) (node (lf 15235080355) (lf 123709085556937) (lf 9298240007367613317292) (lf 3424627))) (node (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446959) (lf 14832853203) (lf 14020088513050675347548)) (node (node (lf 7822122132367603810436) (lf 15302418532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11732696719620588290078) (lf 8302034753247350751392) (lf 3326223)) (node (lf 253979) (lf 647245) (lf 136904835915945) (lf 3391829)) (node (lf 15369347237) (lf 679955) (lf 8855513644349823500462) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 10920688686960707141640) (lf 117112149942421) (lf 9445818464106941382832)) (node (node (lf 3288604689) (lf 1597612) (lf 3288604689) (lf 3288604689)) (lf 1466531) (lf 123709890978005) (lf 140204243271902)) (node (node (lf 14563877013) (lf 14227767375) (lf 14563877013) (lf 14563877013)) (lf 55530505183301) (lf 107598678076773038304280644) (lf 3424553)) (node (lf 53328528744465) (lf 14027432133) (lf 1071986469458690218) (lf 3514795))) (node (node (node (lf 13221666949) (lf 105563317338136) (lf 13221666949) (lf 13221666949)) (lf 129205167055019) (lf 1540282755110715414) (lf 1859795)) (node (node (lf 10403094675) (lf 12482895930) (lf 10403094675) (lf 10403094675)) (lf 2039977) (lf 9298167940976811344076) (lf 141304224555201)) (node (node (lf 837756402579759250) (lf 138552693194836) (lf 837756402579759250) (lf 837756402579759250)) (lf 7822338331541218279556) (lf 131407277777123) (lf 3350935)) (node (lf 8264866511433774596240) (lf 1695943) (lf 132507057823949) (lf 3211631))) (node (node (node (lf 40134926016521) (lf 105563585773596) (lf 40134926016521) (lf 40134926016521)) (lf 385067) (lf 119311307448473) (lf 17249018089)) (node (node (lf 10537312403) (lf 123158187999296) (lf 10537312403) (lf 10537312403)) (lf 68723570860061) (lf 1144036915530023070) (lf 3482023)) (node (node (lf 121506572230805) (lf 138554572243056) (lf 121506572230805) (lf 121506572230805)) (lf 119310502125765) (lf 57731273269289) (lf 3424585)) (node (lf 55528088969251) (lf 132506252353737) (lf 62129856897071) (lf 3449251))) (node (node (node (lf 918820095555379332) (lf 105564391079976) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446929) (lf 14698569883) (lf 114852565098911132447113276)) (node (node (lf 204823) (lf 2031683) (lf 204823) (lf 204823)) (lf 4362477601) (lf 9445746396616225063072) (lf 3375385)) (node (lf 10805829787) (lf 876623) (lf 128108474212521) (lf 3539285)) (node (lf 2751782947) (lf 981901281160872082) (lf 62129856946257) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 10920940892388331913224) (lf 121510330671253) (lf 958547)) (node (node (lf 14026940557) (lf 14228488276) (lf 14026940557) (lf 14026940557)) (lf 1466533) (lf 121510733455517) (lf 141304359002305)) (node (node (lf 32437539397651) (lf 16107044943) (lf 32437539397651) (lf 32437539397651)) (lf 55531042086981) (lf 107598678076771388835266596) (lf 3195179)) (node (lf 88521357631641) (lf 14832738501) (lf 68726792478821) (lf 3424613))) (node (node (node (lf 73735) (lf 10201194520) (lf 73735) (lf 73735)) (lf 97318390292645) (lf 5973385241) (lf 8389566565)) (node (node (lf 7748434236364146507923) (lf 125356808634426) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711491737) (lf 6510338139) (lf 141303419248833)) (node (node (lf 18143888236565) (lf 131956428636256) (lf 18143888236565) (lf 18143888236565)) (lf 6912811079) (lf 9076870068535266394310) (lf 3473729)) (node (lf 6644080675) (lf 53331750395977) (lf 132507057627309) (lf 3408241))) (node (node (node (lf 110511187370117) (lf 10469629980) (lf 110511187370117) (lf 110511187370117)) (lf 16040468655) (lf 136904298930329) (lf 8523849851)) (node (node (lf 10537345173) (lf 16644571200) (lf 10537345173) (lf 10537345173)) (lf 532527) (lf 106389051217826615441096736) (lf 3178761)) (node (node (lf 720662262378037388) (lf 139654889193596) (lf 720662262378037388) (lf 720662262378037388)) (lf 128107132035269) (lf 62129453998121) (lf 3195211)) (node (lf 11611185315) (lf 8265082710607389065360) (lf 110621361574202983892762670) (lf 3391869))) (node (node (node (lf 647215) (lf 13892911144) (lf 647215) (lf 647215)) (lf 132504104607919) (lf 68725987057755) (lf 17181941996)) (node (node (lf 83573018345606) (lf 17046683715) (lf 83573018345606) (lf 83573018345606)) (lf 17248559265) (lf 6778806307) (lf 3490073)) (node (lf 999887088878043286) (lf 1794253) (lf 9150666052579048063144) (lf 3473751)) (node (lf 127005338427555) (lf 51132995510293) (lf 62129722499121) (lf 1409031))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12886007872) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 102762974708232082422267924) (lf 13577312605488242360368)) (node (node (lf 1302663) (lf 131952670539816) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 68725987057749) (lf 8523735135)) (node (node (lf 10330573015638421454868) (lf 123158724870216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 680003) (lf 15504007331) (lf 3522845)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 109412288176133265261609002) (lf 3277151))) (node (node (node (lf 10000343173) (lf 16912539772) (lf 10000343173) (lf 10000343173)) (lf 1342130966965370923) (lf 990910679573102740) (lf 811091)) (node (node (lf 14027071633) (lf 2031788) (lf 14027071633) (lf 14027071633)) (lf 417815) (lf 139103322218701) (lf 141304358904001)) (node (node (lf 120407194837147) (lf 17046683727) (lf 120407194837147) (lf 120407194837147)) (lf 125907840344261) (lf 1062975421309026468) (lf 3473719)) (node (lf 88521223381137) (lf 15906480269) (lf 132507057873125) (lf 3408231))) (node (node (node (lf 1237127) (lf 131951596797976) (lf 1237127) (lf 1237127)) (lf 792728653582860428) (lf 53332287332377) (lf 17114783975)) (node (node (lf 15944596496389) (lf 139650460008506) (lf 15944596496389) (lf 15944596496389)) (lf 12550815914) (lf 6376087583) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 16644866148) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1646665) (lf 9076870067985174806694) (lf 3195205)) (node (lf 15235063971) (lf 62127843385361) (lf 9298240007368016167116) (lf 3539313))) (node (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 6241869851) (lf 8523833435)) (node (node (lf 117108525670533) (lf 14228676692) (lf 117108525670533) (lf 117108525670533)) (lf 1040443) (lf 141302345490593) (lf 3244303)) (node (lf 1302559) (lf 8560262138234951729288) (lf 136905372803303) (lf 3244369)) (node (lf 11342749829) (lf 6107603027) (lf 140203907735727) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 119311307530389) (lf 9445818464107210014896)) (node (node (lf 1187857) (lf 12483657786) (lf 1187857) (lf 1187857)) (lf 417827) (lf 68725718556749) (lf 140754603131118)) (node (node (lf 88520954912905) (lf 16644636744) (lf 88520954912905) (lf 88520954912905)) (lf 1728707) (lf 55531981545509) (lf 3309861)) (node (lf 35736342732817) (lf 7315497029) (lf 16040943843) (lf 3440993))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 129204227498147) (lf 1540282755513466902) (lf 2023651)) (node (node (lf 1543675923) (lf 12482797626) (lf 1543675923) (lf 1543675923)) (lf 1581209) (lf 121510330736797) (lf 141304224751809)) (node (node (lf 102815008776339) (lf 126458065109076) (lf 102815008776339) (lf 102815008776339)) (lf 125908377247941) (lf 13208364209916567371814) (lf 3391803)) (node (lf 123708011454621) (lf 778319) (lf 130307900350637) (lf 3539303))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693858444) (lf 136904298930389) (lf 16712130793)) (node (node (lf 86321931657363) (lf 12885549120) (lf 86321931657363) (lf 86321931657363)) (lf 102816283967642) (lf 140202833862815) (lf 3326211)) (node (node (lf 88521223397525) (lf 138553901154406) (lf 88521223397525) (lf 88521223397525)) (lf 99135754527523827993837576) (lf 57731273498665) (lf 3342663)) (node (lf 15235113123) (lf 132505178579145) (lf 1957999) (lf 3473779))) (node (node (node (lf 112710479093893) (lf 139648446742556) (lf 112710479093893) (lf 112710479093893)) (lf 35737416572945) (lf 14832853147) (lf 14020088513050675347516)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 1581121) (lf 9445746397716005191840) (lf 3358995)) (node (lf 253975) (lf 630851) (lf 136905372803301) (lf 3424597)) (node (lf 125905692565637) (lf 14698586323) (lf 9372026984762365821102) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (lf 10920940892388331929636) (lf 121510599237829) (lf 9445818463007429755056)) (node (node (lf 5436088337) (lf 13423181896) (lf 5436088337) (lf 5436088337)) (lf 1466515) (lf 139103322218715) (lf 141304359002361)) (node (node (lf 14563942553) (lf 14228774996) (lf 14563942553) (lf 14563942553)) (lf 55531042054213) (lf 107598678076773038304280612) (lf 3457321)) (node (lf 53330676293657) (lf 14832771277) (lf 1941613) (lf 3539297))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 1777753) (lf 1859763)) (node (node (lf 12013707411) (lf 13893058618) (lf 12013707411) (lf 12013707411)) (lf 2039961) (lf 8265136760400524181660) (lf 141303956250849)) (node (node (lf 981871590655615122) (lf 139652204838996) (lf 981871590655615122) (lf 981871590655615122)) (lf 8412634141899923931268) (lf 128108608643271) (lf 3375425)) (node (lf 8265006124671624741008) (lf 1827023) (lf 132507057823917) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 10469531676) (lf 40134926082057) (lf 40134926082057)) (lf 909359) (lf 136903762026649) (lf 17249018073)) (node (node (lf 117108525670547) (lf 125357211287616) (lf 117108525670547) (lf 117108525670547)) (lf 68723839311901) (lf 1843297) (lf 3514795)) (node (node (lf 121506572230797) (lf 139654083887216) (lf 121506572230797) (lf 121506572230797)) (lf 110514274869385) (lf 62129454227529) (lf 3457353)) (node (lf 55528088969221) (lf 123709085524113) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (lf 11216124835161333678096) (lf 999920078253867162) (lf 14020088509751603462204)) (node (node (lf 188435) (lf 2031811) (lf 188435) (lf 188435)) (lf 35738221944865) (lf 1859683) (lf 3408153)) (node (lf 10805829783) (lf 876635) (lf 136905372803273) (lf 3359063)) (node (lf 3154452519) (lf 1744981) (lf 62129856946225) (lf 10469212167)))) (node (node (node (node (lf 872488965) (lf 16107044871) (lf 872488965) (lf 872488965)) (lf 1400875) (lf 990910679573217476) (lf 958515)) (node (node (lf 10805715081) (lf 15033794656) (lf 10805715081) (lf 10805715081)) (lf 1466517) (lf 139103053766813) (lf 141304358969585)) (node (node (lf 50031738724379) (lf 16107823216) (lf 50031738724379) (lf 50031738724379)) (lf 55531042021381) (lf 107598678076773038304034852) (lf 3309867)) (node (lf 106113677910173) (lf 15906480325) (lf 68727060930661) (lf 3457381))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (lf 95119232770189) (lf 6510288969) (lf 8389566549)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 136352328122520) (lf 69825498701915) (lf 9482770506746634698944)) (node (node (lf 18143888187405) (lf 16644833376) (lf 18143888187405) (lf 18143888187405)) (lf 98531217785703672605851654) (lf 9076870068535266394278) (lf 3506497)) (node (lf 6644097059) (lf 62127843418185) (lf 139104127590605) (lf 3441009))) (node (node (node (lf 110512261111941) (lf 13892812828) (lf 110512261111941) (lf 110512261111941)) (lf 11745452199) (lf 136903761928345) (lf 8389615723)) (node (node (lf 10268876933) (lf 138551351017536) (lf 10268876933) (lf 10268876933)) (lf 532511) (lf 12986944728738600517664) (lf 3178765)) (node (lf 990879889489084564) (lf 128107668971721) (lf 132506789404901) (lf 3244363)) (node (lf 125905692565667) (lf 8855378520966094717072) (lf 132507192090855) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 116559507521576) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766673) (lf 53332555816989) (lf 17181941980)) (node (node (lf 1253401) (lf 17047249022) (lf 1253401) (lf 1253401)) (lf 140750441808032) (lf 15504023779) (lf 3522841)) (node (lf 1318945) (lf 1925325) (lf 9150634525732254580904) (lf 3490135)) (node (lf 783718705347707014) (lf 64327672045589) (lf 13577312605488510992464) (lf 1409159))))) (node (node (node (node (node (lf 1106053) (lf 1597447) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 102762974726246480931749908) (lf 13577312604388730732592)) (node (node (lf 1433735) (lf 16644374568) (lf 1433735) (lf 1433735)) (lf 8855301943827497287824) (lf 53332555767837) (lf 1720444884832075870)) (node (node (lf 10330573011789929414664) (lf 125357748158536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 811075) (lf 15772442787) (lf 3178785)) (node (lf 18143888220177) (lf 1679437) (lf 16040960235) (lf 3318163))) (node (node (node (lf 11074084997) (lf 17046683655) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 6376022087) (lf 811059)) (node (node (lf 14027202705) (lf 16912842876) (lf 14027202705) (lf 14027202705)) (lf 319511) (lf 123709890863261) (lf 141304358772929)) (node (node (lf 102814874558611) (lf 17047347326) (lf 102814874558611) (lf 102814874558611)) (lf 125908377215173) (lf 1062977070777794724) (lf 3506487)) (node (lf 123705863938201) (lf 8707854109071898083468) (lf 139104396091627) (lf 3424615))) (node (node (node (lf 1368199) (lf 16644243480) (lf 1368199) (lf 1368199)) (lf 1062946280693907620) (lf 48933972287513) (lf 141303956300009)) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (lf 12550815898) (lf 8523603999) (lf 3227907)) (node (node (lf 85837127663781805736280076) (lf 138553766936676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 44535120453701) (lf 1908841) (lf 3227973)) (node (lf 11476983971) (lf 62128917192721) (lf 9298240007368016167084) (lf 3359091))) (node (node (node (lf 95117487743109) (lf 131951865233436) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622121) (lf 6376087635) (lf 2072701)) (node (node (lf 14295474325) (lf 15033983072) (lf 14295474325) (lf 14295474325)) (lf 1040431) (lf 123709890961617) (lf 3260687)) (node (lf 270367) (lf 8560262142083443769480) (lf 132506789404873) (lf 3342673)) (node (lf 15369314469) (lf 5704933395) (lf 140203773485287) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 1105999) (lf 1204359) (lf 1204359)) (lf 57727649128485) (lf 121510330785989) (lf 8892402629997261095088)) (node (node (lf 5435957261) (lf 12886310976) (lf 5435957261) (lf 5435957261)) (lf 417811) (lf 68725718556701) (lf 140754603131102)) (node (node (lf 10805780629) (lf 138551887888456) (lf 10805780629) (lf 10805780629)) (lf 1859779) (lf 59930430971973) (lf 3375401)) (node (lf 53330676293661) (lf 5167947789) (lf 16040943787) (lf 3473761))) (node (node (node (lf 13221601413) (lf 11543969816) (lf 13221601413) (lf 13221601413)) (lf 129205167038635) (lf 1540279456575832086) (lf 2023635)) (node (node (lf 82814444134824463330082835) (lf 13087752250) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 2040001) (lf 139103053717661) (lf 141304224686305)) (node (node (lf 120409073901723) (lf 131955623329876) (lf 120409073901723) (lf 120409073901723)) (lf 117111747289221) (lf 13208337187768711561254) (lf 3326269)) (node (lf 123705863905425) (lf 909391) (lf 139104127639725) (lf 3457387))) (node (node (node (lf 40134925950981) (lf 11544002588) (lf 40134925950981) (lf 40134925950981)) (lf 1433647) (lf 123709622493337) (lf 16712130777)) (node (node (lf 10268876947) (lf 13893107776) (lf 10268876947) (lf 10268876947)) (lf 35738222026781) (lf 140202699612319) (lf 3350935)) (node (node (lf 88521223397517) (lf 139653412798566) (lf 88521223397517) (lf 88521223397517)) (lf 99135754527527676485877768) (lf 62129454243913) (lf 3375433)) (node (lf 8338730055520019054755) (lf 132506252353741) (lf 69826572574827) (lf 3539315))) (node (node (node (lf 112711552835717) (lf 11544100904) (lf 112711552835717) (lf 112711552835717)) (lf 62126769446953) (lf 14967070931) (lf 14020088513050675216444)) (node (node (lf 1677910035) (lf 16107044931) (lf 1677910035) (lf 1677910035)) (lf 4362575921) (lf 9445746397716005126304) (lf 3391763)) (node (lf 6375596055) (lf 745549) (lf 132506789388489) (lf 3473749)) (node (lf 15369281669) (lf 14295916691) (lf 9372022478413690945710) (lf 3506559)))) (node (node (node (node (lf 1597603) (lf 15301640199) (lf 1597603) (lf 1597603)) (lf 10920940888539839889416) (lf 121510599237781) (lf 1007733)) (node (node (lf 5436219409) (lf 1409103) (lf 5436219409) (lf 5436219409)) (lf 12550824099) (lf 123709890977949) (lf 141304359002353)) (node (node (lf 14563877001) (lf 15033172047) (lf 14563877001) (lf 14563877001)) (lf 46734143692805) (lf 107598382910851810972958756) (lf 3506473)) (node (lf 53330676293649) (lf 15906513101) (lf 62129722712165) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 13087473688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053937981860438178) (lf 6510288981) (lf 1728691)) (node (node (lf 14161191059) (lf 116560715481146) (lf 14161191059) (lf 14161191059)) (lf 16711688361) (lf 9298167940976811278492) (lf 141303956250817)) (node (node (lf 981886983952621714) (lf 125359358771296) (lf 981886983952621714) (lf 981886983952621714)) (lf 8412670172895966150788) (lf 128108608413863) (lf 3408193)) (node (lf 1335331) (lf 1958095) (lf 139104396091597) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 13087506460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702699) (lf 136904298930377) (lf 16712016089)) (node (node (lf 14295408787) (lf 126456722931776) (lf 14295408787) (lf 14295408787)) (lf 1423172670715281436) (lf 53332690051153) (lf 3547567)) (node (node (lf 88521223348365) (lf 16913465468) (lf 88521223348365) (lf 88521223348365)) (lf 119311039013063) (lf 62129454227497) (lf 3539273)) (node (lf 1315106069256880132) (lf 132505178546321) (lf 110620845065368920025317422) (lf 3219847))) (node (node (node (lf 647185) (lf 109962437656616) (lf 647185) (lf 647185)) (lf 106114751783085) (lf 1810525) (lf 141304224653533)) (node (node (lf 253975) (lf 16912449603) (lf 253975) (lf 253975)) (lf 1441187618913386528) (lf 6913040483) (lf 3424537)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 136905372803241) (lf 3408215)) (node (lf 6912548903) (lf 51132995625029) (lf 62129856716849) (lf 10470088732)))) (node (node (node (node (lf 4630618117) (lf 16107233392) (lf 4630618117) (lf 4630618117)) (lf 58827026554915) (lf 990910679573217428) (lf 1007715)) (node (node (lf 11879456905) (lf 15302230116) (lf 11879456905) (lf 11879456905)) (lf 1351829) (lf 123709890928845) (lf 141304358969569)) (node (node (lf 10404369013426501156891) (lf 2031695) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 97926090784102505085681668) (lf 1062977070778040516) (lf 3309873)) (node (lf 123705863954589) (lf 13758931085) (lf 62129722662989) (lf 3506533))) (node (node (node (lf 319495) (lf 123155503644696) (lf 319495) (lf 319495)) (lf 130303739125925) (lf 6510288921) (lf 7852564565)) (node (node (lf 15944596496403) (lf 131953878499386) (lf 15944596496403) (lf 15944596496403)) (lf 1531963) (lf 8523620447) (lf 9482761497348356702400)) (node (node (lf 33537319477269) (lf 138553498501216) (lf 33537319477269) (lf 33537319477269)) (lf 927851487757353094) (lf 8781695141208057757862) (lf 3522881)) (node (lf 87650737709102135901454371) (lf 62128917192781) (lf 139104127590573) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 116558702215196) (lf 110511187435657) (lf 110511187435657)) (lf 16040452267) (lf 1008925627771322520) (lf 8389615707)) (node (node (lf 117108257235077) (lf 139650862661696) (lf 117108257235077) (lf 117108257235077)) (lf 1040449) (lf 12986944728738332016672) (lf 3195149)) (node (lf 990879889489084556) (lf 8560262142083443769540) (lf 136904835916005) (lf 3293515)) (node (lf 15369281699) (lf 8855446076609906966672) (lf 140203907735787) (lf 3441021))) (node (node (node (lf 1187975) (lf 123156577386536) (lf 1187975) (lf 1187975)) (lf 132504104607917) (lf 68725718605909) (lf 16980476124)) (node (node (lf 18143619768341) (lf 13422420040) (lf 18143619768341) (lf 18143619768341)) (lf 1597507) (lf 15772459235) (lf 3195163)) (node (lf 18144022470681) (lf 1794243) (lf 9150666052578913616040) (lf 3539287)) (node (lf 1035923583082487942) (lf 102762974726248130400632900) (lf 13577312605488510992432) (lf 12482723847))))) (node (node (node (node (node (lf 1204357) (lf 1105987) (lf 1204357) (lf 1204357)) (lf 57727649128487) (lf 102762974726248130400518164) (lf 141303419363565)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 1466419) (lf 68725987057741) (lf 141304358887647)) (node (node (lf 10330573015638421454856) (lf 126457259802696) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1614019) (lf 8634112179769926238370) (lf 3391779)) (node (lf 35736342732825) (lf 5436448837) (lf 15906726115) (lf 3375457))) (node (node (node (lf 13221568645) (lf 17046757502) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 6375923735) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 17047060606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 170427658059798) (lf 139103322218653) (lf 141304224751857)) (node (node (lf 120407060603027) (lf 123159530176596) (lf 120407060603027) (lf 120407060603027)) (lf 117111478853765) (lf 1892455) (lf 3522871)) (node (lf 106113677893777) (lf 663631) (lf 132507057873069) (lf 3457383))) (node (node (node (lf 1630343) (lf 138548666662936) (lf 1630343) (lf 1630343)) (lf 1062946280693907596) (lf 53332287234073) (lf 17249018103)) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (lf 12550750362) (lf 105785658228184424664121374) (lf 3252619)) (node (node (lf 85837127663780156267462668) (lf 139653278580836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 48933703852101) (lf 62129454243941) (lf 3211591)) (node (lf 12013854883) (lf 101553901283135817486237712) (lf 9298240007368015970476) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 16644276252) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 14967087323) (lf 68726792364093)) (node (node (lf 14295408773) (lf 15301640259) (lf 14295408773) (lf 14295408773)) (lf 1040415) (lf 9445746397716005191888) (lf 3293455)) (node (lf 6375612447) (lf 8560262142083443753096) (lf 136904835915977) (lf 3375445)) (node (lf 11611185285) (lf 745555) (lf 140203773452463) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 1695879) (lf 1335431) (lf 1335431)) (lf 57727649128457) (lf 121510330785941) (lf 9445818464107209818288)) (node (node (lf 3288473609) (lf 1409091) (lf 3288473609) (lf 3288473609)) (lf 1532083) (lf 68725718491165) (lf 140754603065566)) (node (node (lf 10268876937) (lf 139651399532616) (lf 10268876937) (lf 10268876937)) (lf 1613893) (lf 59930162274341) (lf 3408169)) (node (lf 35736342700049) (lf 7315496973) (lf 15772442795) (lf 3490145))) (node (node (node (lf 11074183301) (lf 102264782405656) (lf 11074183301) (lf 11074183301)) (lf 102816082649251) (lf 1540282755513368598) (lf 2023603)) (node (node (lf 10134659219) (lf 109963645616186) (lf 10134659219) (lf 10134659219)) (lf 1384601) (lf 139103053652125) (lf 141304224686273)) (node (node (lf 120409073868947) (lf 16644735060) (lf 120409073868947) (lf 120409073868947)) (lf 125908377182341) (lf 13208364209916567142438) (lf 3277119)) (node (lf 123708011454609) (lf 1712335) (lf 139104396091621) (lf 3539307))) (node (node (node (lf 22541666230281) (lf 102265050841116) (lf 22541666230281) (lf 22541666230281)) (lf 401455) (lf 136903762026697) (lf 141303956185305)) (node (node (lf 117108257235091) (lf 116561118134336) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311931) (lf 1008928926708908190) (lf 3449251)) (node (node (lf 121506840682651) (lf 16644964464) (lf 121506840682651) (lf 121506840682651)) (lf 99135754527527676485861384) (lf 62129454243881) (lf 3408201)) (node (lf 1351717) (lf 132505178579089) (lf 69826572574823) (lf 3252619))) (node (node (node (lf 112711552966797) (lf 102265856147496) (lf 112711552966797) (lf 112711552966797)) (lf 62125695639569) (lf 14967070875) (lf 14020088513050138345532)) (node (node (lf 2080579607) (lf 16107724912) (lf 2080579607) (lf 2080579607)) (lf 4362575905) (lf 9445746397715736690848) (lf 3424531)) (node (lf 778271) (lf 745551) (lf 136904835899593) (lf 3490133)) (node (lf 1368103) (lf 14698569875) (lf 1974385) (lf 10200743943)))) (node (node (node (node (lf 873787397950718084) (lf 15301927012) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929608) (lf 119311307415701) (lf 958563)) (node (node (lf 10805715085) (lf 1695916) (lf 10805715085) (lf 10805715085)) (lf 12550824083) (lf 139103053766869) (lf 141304359002337)) (node (node (lf 1269787) (lf 15301640271) (lf 1269787) (lf 1269787)) (lf 55530236715013) (lf 107598678058756990325784612) (lf 3522857)) (node (lf 87046201075363972919820304) (lf 14027432077) (lf 68727060930667) (lf 3391845))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 1053944579064422562) (lf 5973385289) (lf 135255098540210)) (node (node (lf 14161240211) (lf 123157785346106) (lf 14161240211) (lf 14161240211)) (lf 16711688345) (lf 1826911) (lf 141303956119745)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 1630279) (lf 131407143526599) (lf 3440961)) (node (lf 2617548835) (lf 1712209) (lf 139104396091565) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 109961632350236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702695) (lf 123709622395033) (lf 1153058410315186392)) (node (node (lf 86321931657349) (lf 131954281152576) (lf 86321931657349) (lf 86321931657349)) (lf 532539) (lf 12986944728738600517712) (lf 3383707)) (node (node (lf 121506572181645) (lf 17047683198) (lf 121506572181645) (lf 121506572181645)) (lf 119311039013061) (lf 57731139051561) (lf 3162443)) (node (lf 11342749859) (lf 132506252353681) (lf 110621361578709332567638062) (lf 3375485))) (node (node (node (lf 647199) (lf 11274936360) (lf 647199) (lf 647199)) (lf 132503030849709) (lf 53332555817045) (lf 140754468831452)) (node (node (lf 87421443301523) (lf 16913031292) (lf 87421443301523) (lf 87421443301523)) (lf 17248559281) (lf 7181475939) (lf 3473689)) (node (lf 14966579355) (lf 1679555) (lf 136904835670185) (lf 3424599)) (node (lf 6912598055) (lf 46734814781461) (lf 62129722695761) (lf 11275395112)))) (node (node (node (node (lf 4630683653) (lf 2031623) (lf 4630683653) (lf 4630683653)) (lf 1342104577880973346) (lf 972894631594852500) (lf 1007699)) (node (node (lf 14026940553) (lf 15436447846) (lf 14026940553) (lf 14026940553)) (lf 11946721428) (lf 139103322218709) (lf 141304358969537)) (node (node (lf 10404369013426501148690) (lf 2031823) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3359031)) (node (lf 123705863954585) (lf 15906611405) (lf 68727060930637) (lf 3539301))) (node (node (node (lf 581639) (lf 125354526933016) (lf 581639) (lf 581639)) (lf 130303739125901) (lf 5973286937) (lf 17114800375)) (node (node (lf 46730922074131) (lf 16644522042) (lf 46730922074131) (lf 46730922074131)) (lf 94905178115550791936065562) (lf 6510338079) (lf 3162371)) (node (node (lf 51129505521685) (lf 139653010145376) (lf 51129505521685) (lf 51129505521685)) (lf 8486430125394151096454) (lf 9076843046387410583718) (lf 3547567)) (node (lf 11208532131) (lf 62128917192777) (lf 130307497500845) (lf 3482023))) (node (node (node (lf 6198790635083801870468) (lf 123155772080156) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040452263) (lf 1117012018828214424) (lf 8389615675)) (node (node (lf 14295441557) (lf 13423370312) (lf 14295441557) (lf 14295441557)) (lf 483375) (lf 12986944727638820388896) (lf 3162383)) (node (lf 990878240020267148) (lf 7969930299079227113608) (lf 128108608659657) (lf 3342667)) (node (lf 11611218085) (lf 1728595) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 1302673) (lf 125355600674856) (lf 1302673) (lf 1302673)) (lf 132503030833297) (lf 68725718605853) (lf 2089087)) (node (node (lf 18143619751945) (lf 13893173320) (lf 18143619751945) (lf 18143619751945)) (lf 565315) (lf 15369789603) (lf 3375389)) (node (lf 35736342749213) (lf 1925315) (lf 1925227) (lf 3162463)) (node (lf 1384489) (lf 102762089264516544363790356) (lf 111225344864161882050265136) (lf 12483354682))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b3e13f827701112b3611482c28eb308ac0e645d586ea17543ac87d50f612b2e233868c95930e7c1d0824694cb29943364a9591662a52563c22d05852b162d985249587071c31b44c5898a2b0626089a8957f0fdc1fe4abd957a01ea1a2c4d7068a10a255ec6df0fa61c1255dc5e50d151ece2e586028e5f196433642e984ce09bc174872f00f51b963d986e49573177c3454ab78b2619a255ac39f09612ace23582c4955322dc25e88c295472a8c5544335860e0cd2558c5650bbe1842557c5dd0b4e183a1fbc62307ee145a556c30f01761012555c3e108012aa63088613073e16141c14aa787320e4c1ae4aa5861e0d72551c30706120d72550c3b5075e184254fc66d0c3e0ff254ec3e108592a6e1c084b095330efc3024a9789f62a1254ac7ff01112a4e2c68234952308a40e64a8f824a056a546c3e7097210a235fc7d30d7e000a3a2c7cf0e892a2e0788104951314e446a47698fb60c3c3b483fc950f03b40824a858c86177c29c4a838c86140c31b4a818a9a0ce41a484290ee61d323bbc4db0d9f1b3c3bb410b8136008c085805e94ff25b43864a7d8cbe1224336475f8ebe0dd253dc2a50201281e30d8a0694f30a3c14f4a77820e288c17a4a7589ea152c50d8a410a251c7e3f3871f054d29ce20f8635053d29c63c584de94df18ec241840094db187c2004a6b81de03b43634a3f862628fa534c053077e0d3a533c63b0ce22996504840094c719ac530c9a70c09297e19c852c94bb09ec13a808894b7062426f49db8cd21e6e4ed879a939b111c52446f9939a1be237dc6390b3619aa37ac7d10de91b5636a86fa8dc31b8403d428385060bea52cc1770269295e2b386568e2701bc12446d18da21c4a52ac2b112ad25a64b482188e231f443884a5383d20a7a528c39d0a4528be0628a2e949f292c4ab4a4d8d5224fa4b4c9690e21292e158888894930efc26f475b8eb60dd2523c7130f7e1bda522c109130f261c3b44a438b82229a520c7970e1d28fe27a8510947b0c4c2a9851a9477110c0c981029473145c3118402946b110451a4a378626270251ac31307fd28be0c48a2e946715bc32b4a31888a28be0298108945b158428f4a2b80de0582514c06f0495289e3c886f8944b0ca42904a2392d21bd2510c6710c3a144a50fc559077e0d3250ec03b007a0a9a50dc54b03ea084a50cc19312e619aa50bc6b50d36214416e886a9423125c50847738fce1dca50ac0b108d604ca397c6e50f661cba509c0a1011128461f58420941f13ec192855f0a410a064b587d684f30a0413c80888eaf028412c80888d831b043ab8374941b0b14237869094170f842154a098fba1dae3e8876a940f18843364a0587a213ba501c3250a3928061f1847d080927fe27f851e93fb1d641ba49fb8d2619ea4fcc8d30b5e235a4fbc2e311b927d616e88c293e715cc32b49ad8906137a3d0c9ad0f4127c631f86930cad27be114824493db13ec28e49eb83b20a7a4f4c1e913cf16f428f47018fb61c024f2c39b073219da4f1c9cb06c60d9419183dc93c325bc29649df8c3e19b24eec6410681275e4eb89c293b71efc3ef49d9864a14824ebc36506c60c841ee49d5802e274e183830906c527461218245074601c24e7c79b0f7e1db24e6c7910fc1272e1d783b106c91c0e36a870293931ee43cbc7db0f2d271e2db8678938b0fac20e49c386ca0d8c1c883348d9f1b3c3c549c187c2100a37ec7d50df926fe06a89b892eb25d43cb49bd8b7a19e238cc7d50e31238e47180169377116c228892e92272044489808893730fb405c47998fa21e62456c8ad0ffe005a4dbc2b3055e22124dac6410aba195a4d9c4ff0a4126c62828636935f05dc09949ad8fce1eda4d4c07b06ea1b843ea875893470e0425a44098c621024290499f894210724c4c44b093e10724b9c97305e91b5e4cf890d0c7224144c486d6933b1cec3c7c7910f1d240626d87d98fb21f6c3c448ff8e6a0bd236bc99f121a18ec4808639120a242c30d880b11be268c3288647055a0acc15888c9106e21d44d4899d121e1a7434d89031212064c13682f50e661b5c38f88ff120e07d44d5c0f1054d23fe40588ff11be13ec28f85210c6e0e6c1f5833d0706161429c499d92160ab44ce49a985a60a7c0728856934f25c43dc49a58fca1eda4d1c6330c6a0a4c1488017065e039c290864f083d1e963e887a48e4f1b5439349a1890a063426d47e58fce1f924cfc90b0d261aac487899d85ba23224cdc6d70ee610aa4ccc4bd09b5265e0c382f4932b1fac4c9c7d10eed26461f58636931f185c4c6c1f50a55262e2d9827f04960264309498983d2224a4c3c7db0de51f16314866d0f8a1f9c3eb4985819e0fb420e4983891a19b24c0c7c50c51015e03d80570dbe1f4c36c497f81ca0a7a4bec52b0c4a0a9a4bdc0f105120a9a374c06704951b3603d86cd0dd125e624484da8edf15ac3b749778b6607a428f476f8b66147a369c6d30edd25d63ed873492e71cd44b8c7db0fb125be3ca896d8fce1e824b5c7e70e3d070e0e1850692d31f4439b46c7800601ec36187d50dc11b1600186c70d89259e3df879a8e7b1b5439e49658fb61da24b1c0bb053d258600183750d8a1f3c3ad495f83520674044437f86fe005a203c0f1087a10b21ffc3ff0c32101a0fbc1f70ba214aa4aec47b0972136a4adc3250835) (q (ReplayFast.packedGroup 6 0x167c334430386060bfc1fe4b5780420c7a5a3c4f9168d2c9627d855f0a3d2af65928abd1351225644a87f9111e26a240ac91711ce20544d44b5589fe0c325a9c4ff0a452d4602581d3043106de10c81b7042d21e62ca88790b3a1dfa5a7caff0b6a235a5a6c04f030a042248dc91b002a002c0098016969709b44464b4985ce0b943704b4783a2144a5a2c04f031e04225a1c1d9145200525a0c0d101c21f3259fc47709b52cf601d8039020d2cee185830d0c6d2ce61d383ab09b90086025802104312cde1de848109ad2af618182ff080505b60c0816d020511861f184610801065e55e8196966b074427c83f7130121e62ca851b06321dfa385c8790e152cce2de867c8e17002c00a80130f21000e001870b03a92cc62e786848b2b165427b8512965f0c8c2af851c965b021c03f8284965726942fe4b298b961a2a593c119057d2bfe4668afe95c7002c5714b25807600e40824b23866e172c29c46c1878e1b043b04b218f2e1d3a58fc193030e217a58ec3e1088628ec2158a318ee61bc23e0c3bf0c061f0c3dd87c10daa28c258dc78f0f812c6622180c5090a100258bc4fb0aba147a587c011001203a2583c5390a7e097c2f549958d0a26542144af18d161e9c2e585fc8e7f2bc45838b0e8e0b03c41f084390e421c944b28a270ef610040828103140211840278167032e131c39f8704962b1b243a4833a96271d443dd4b1189ea14b2587c955055a236a583caf1160e2b6c45f4ae580162b92586c5670a752c1e5788b0711b20b8c4ab86990cf52a8e0058aa29617013c0c881089613014c2ac8218960f2bc457d4b0580960852056c3e501da02b2573c00b15cd2c0e1f2840096031aac34988dc95ff0054009800b0f912bf6355888c95f719ec57cc6ab0d2627da578caf105d60aea57bc0e101a21f2a578caf105ae230257ac4b714012bce27a8a5e95e30b5c33d8aef8d2627d2576c0e102c12bae1de89a895af155c56b422180061c6c1104a318ea21e3c5184ae98c82295a573c013002a1e12518c44300a615641df8a31069e0fe426f4a2f839e258a4ebc189090a110c4eb8a2e95cb005400988ac95c7005400987bc943f014c2238a1e94e307cc5384adb855a22a2551c01500261f2a550c6ab0d522342549c2ad111929c60f88a3c93fb0c541ff49e38e4a1dec21649d7877e274e37a8a7093730ab446b48fb8aba13ec47bc5210a3e23ce1cd833091df0b5c44548eb8c821a9c474c5630cad239632185e50a71238e13485971351238614b8ac70025237e14b88c7824a0b12448c4fd0c6d21ce14b829506f9215602e83d5014d20d64088ac9048e0e742104811873e0e6c210480f8fb60b12404c62f0589201e14b89b8900b21fc2cd888281ef0a5c1f680f7025602e23fac6730cd611fc247865b0eb515062358541052a0b223f3c635084115061be87db052e0b2229ec53d0c5615023edc12f06f91f5618384208fa7278c4e94017903a005a3e8c8130fa51f3e41187d08f9b1fc43e747cb90421f323e4c8030f951f1e40888e28f7f20643e447bd8fea1f1a3d7c8170f7d1eb641387bc8f231fdc3d747858ff61eb2398c80b0f210e0e407838287b720343c24037806e1cc2184c04706110bf640382fc87630ec41ed434187620d0219ec3b1067903e61d880f886770ea4180833a870720241c14015802a0e0a005c00b0705004e0098382802f23bc00b47d391ca005a3e8c8f7002d1f3e41a80168f9b23cc00b47cb918e005a3e4c8eb002d1f1e42a80168f7f23a400b47bd91f6005a3d7c873002d1eb644880168f23237c00b478591c2005a398c805002d0df61be801686130c2400b42fd85fa005a185c30b002d0dde1bb8016860f0c1c00b430d861a005a365c7310d951cb6398872c86eb1e141ba407b8f0a01ea001c78500051d263e787488eff1f544fe46c38faa1b0a3a1c7d50e851b763ea86dc8dbf1f4c36f473f8fa61dfa38bc73f0e2d1bbe3e886ee8dcf1f4437347518fa21d42376c7db0dd906f63ed81bc8dc71f6c371472b8fb61caa3bdc7910ef51bae3df86ea8f4f1efc3de475d8f7e1e9a3a9c7bf0ea502b63f380ac8c531f2c31447078f9a18a2377c7c90c511bb63e386288b071ebc2c146eb8f5a160a1bac75d06e906f638381bc815b1bac05646e78dde02b2371c6ed015901ee373807a8dbf1b7c03d46c98dc601ea001c6c900051b2e3658002868b10ec1a249d393a6275a174c26d05d129ae5508aa2947b00ec5354a398c7a28e22eac3ad0ba928be2208a2e9387274c4e140578072015a500c43915b50fde30c83f693d718f451e49dd8c7628023abc29113d5175e1d685d6878f0e9c1e3431f85fe0c7a2ecc3ad0bb1131e1d584c6863b0bfc18e40558072015219dc03f067517b61da875687b70c244ee4331860e0cc202fc04100bd0ebe1d783da87b30ebc1ec43dd875e0f720fec04503f917a61da85e883f701140fd43f186160fc2199c307066517ae1da85ea83870c340e14507861a141a268c3b309a1133e1d984ce86830c241a0433d86120cf219fc3b50bd903e6184833e8087010c07c4a1584ba2a4a085c041021505460a88a1495c3173c56fc4f50a552b76536866c95b70f8456cc0f108551b96372807a8d871b0c0014ad786260d2a56ac22b04892b4e25b86908e531f9c3944ad189fe07324c0c7e71301) (ReplayFast.packedGroup 6 0x14c457844f08aa2f425efc40b117a278c32b80f115de2fc443783490176186c30c87ff054e07bc0fa868d117612dc281853f08560cf43be844f08aa1b545e8c8b5116e28ec56d4a0588aa195a4f1cbf110de186c30b863f0c82230c45d80f10a9e07d42e782a7177214aa205c9e3140a2304353840b116a18f458e88b88817278c5778bf110de0d24205844b089e22bc0298bf110de0d2414882ad01ca22a458f80f117bd28161a4863b0c7222d445c841709fe077429049e395de278c32b86a70d6a2304454863911722e4447749e397e221bc1a480bb0c36186431f8641117607d407882a713c61c944578a270ef6040c2158bd102f612dc3598a0495df22fc21c88b5087e22bc2198aef118218e445c8bf589fe2fce0ee89d895df0ab44548aef0cae18fc4fa4bf1856222fa5f7c1f714792f4e459849717a52fb631f863687f706240814349917e284445f82b3069222d431d88c1117e18f445c83fb117a2f6e3538b1d8b5e19e21fdc82f117e0ab44548bed11760b741a488b5117e190431d88c1055a22a45ed88b711861a4c34684b7032603c43bb83fb16392fb61a488b5117e0ab4454854f05ba230c31f88bf0c76230446186930d161a342e584b7131e28045f5c77b0f512fa62a7826d03261f042e585cf11862f9e349868a97cb0acc45f4bdb869222d445f863d117218ec46086a917af19ec33c849317b50d2645f8bd7117218e44608349116e2f8e24f854d8d5219ea1a4cbd711720d2431a829f039e22fc159882f01e20ac443782ad115218c43ff84d3032610f42a688af067a155c4f18053174222ec083826d0de222f43b98563150a2f422a6c8bf17ae22e431c88c106920ab445483eb0c5a22cc227854d15ca12a419084228a9b0b742a688c297c3155c0298ba18432291c0834b2b96562e7a58dc4df163618121a4c8bf06922846158886e86930d2445f863f0ad30ab45d04349917e0d2420f8453105e113c457805317ae22e431c88c11166284421084a915ca262445b84ad109e062421980f113c6041c45d86f117c21dcc55d8bd0869322fc5eb88b90c7223044598349089e0c8420e849715ca15a456d48eb856620ba2b4c2dd118618fc2a6c6930d16161433c4349861e22fc5eb88b90c7223044c488b7115e0d242a6841d11d611d445e855317ba0efc32086570ad20ab4159886f115220bc0298193088e0d3c26f878d8ea61e322a6c54d17c322fc5eb88b90c7223045eec6ab0d262e864fa88a8955309b4584454d88262f5c45c86390cf623021a4c8bf17ae22e431c88c1131222ec2a688af17ae22e418788b70c72230445f88b308760d2445e86a713ca2b94540c5a50cf115364578bd711720c3c45f86391182262424b841d08660d2445e86a70cf50d2619c88b70c32185c1df854d15020d2425b8aa90e9a18fc349896d17421a225edc8b30b5216ec5724bd7917e2f5c5ed844b17b9278e30d861903ea0ce44f14bdb97ae22dc5ed8bdd97ba0a7a5efc61b020e1bc44b582a705ba07d44618a8311750a0614082a697bb18d41498291083e0cbc4564bdb917e2b6c45f8453105e03c422787ff067a22bc0c984330c360ac4326865510de014c08386f112d60a9c0f781f511762f6627d853e97af07a4445496992d20bd25eac63508392f4e2548ae497a318645548ad8979f114420f4bcd84be1a2a5e5c3cb07492f2637a8108978f237c3e78bc5852a2b3207cc6b30cae158c2b980f8978709b40fa86f10dee25ac4b686d103ee085c0278a3d054e2ecc16d86e082d3050c0a4816900c21b743704bc183121214221863d177f2aac3b88bbd8daa2eee078810297731d743914bb780620cca5dac04b01860422261c75b09861b225d9c28b051a1b0a5d8c0df14f12ebe1928521175b18c420f4b878cd2196c32e875e8eef110c3bb8a0092e725cc3394b21877e1114029863b0b362e1c189861d0a222c841a749a58d0a26942fd4bab83ea2ea6594852a974f269c2fe4ba58ee628025d1c6f50f152e862e58528973f12f43424b818c72166c5c04b238ee61f942148b230d092cd60e7821087ef1104241863b0cda1f743cc876b0fae0c4c2ab8a3517262de41fe85a10b32189c1f283f70ebe2cd40e986ca973b190429f85391737097c0fd4b9988062e5e4c38104972b07a45624b938626155c288862307f92e4627f8976971f1acc1e8845509e12de631d83e308fa2de433649e393c60a9a479c64109f614fc29c85e703f600240df8b1711e614825bbc86301c22dda4e0c43913812e36068829e96f718ec221848316f619a25c5c7530ed9265e136899697130a4c14887ca955710e455549ad88860f140c889ac970f110c2cd855500a60c4c5c340fd89060f8425e8a6f085603f426d4b878c76120c1df8669069e1d443ee4b85888629ba5c1c2e105be1b225c0c65f059e09b450c4b7f87de2df6149863696f71f743b583fe96f31f743b583fc96ef218c06887be96eb13ec4bb4b738326120c26f83fd070e0f1a5b8c0e101a21f1a5b7c65f05a2260a285c50b13012db627b851096d717743444b6981a203841ed4b678eb613e43624b658fe6214c4d44b63854a085a38ec79712ca0c6c0e98a3884e71c741394b6187c60ff25afc82511f226a25aec81b11da26a20c1c26b031e0bd2077c18301de041a5adc85f01a203843e84b598916))) (q (ReplayFast.packedGroup 6 0x2d5c23283fc8bb3064c22184830e4a1e3c26f872112e225945b983c70c3e0e2433444638886189c1458bb3133e012c5228b848817164c2cd89ff11710f060c9834b8886120c26d43158c7e115418a41b797661b82013c4550d660f441ae8365004e017c04d809d171e13bc2338a6a80430084475843f01e209b445e805305ba0bc446181070c7e1a6c3788ab912d61dcc45d81f506720a9c313842c823b16640e8896080430d0c1dd80210ab215442ab88bd117622e43ff833d152e27d2010c3bb11d6008445e82d905ba230c31f869b0cae047422588b701e22ae4607411d83fe0b74461863f077623ac01088bd0d36195c219805306861ffc3fe88ab116222d40db877d023a22e41a588bb01e20ce454e434b867a23ca08ec2dd118618fc34d8a5f157222ea010c8eb087e23ac029854d1182008445a82d9023a112c45b8193185603c41e085930b362e8460188ba823b0b74461863f11d6014c1dd854d1182195c34e88b703260efc6158b630b26166c3c988b91116137c0f4840b0a3d008647580530a9a23043fe88ab11620b6416e82db036e1d543e180210f621b841e186050c060d342cb83390bb1008645888ab0ffa23ac02981b70ee20eec01082170e1a25ac08e8bb3054e03c447543158d3a195a08ec8eb0692031c18a89c080431bf445888ab0ffa23ac02981b70ee21d5416e88c305b60fcc1a181ff0a9a23041a481f503e20a9415088bb133e041437886f70da22aa408e86c303a6008445c834b066e23ca08ec3e5015a1004231848d023906de16d82d90daa1c5c5b18217036e063c15286e1020a267e05f80c70d850eee475854d11820d243fe88ab1162151461088bb0ace15742b188af117222f4029859b04da0b6416e82db1186309c4278c2b116e267c45a844506262c4c1dd83c30dc22e4c36a8717042e06dc5a882a50d8630b605f810497270c4c3b8879f17262db423e89a896271814589834e985709b4029844703260efc3028c298f862d8e36a871716c6041a4cfc64111661ffc34e844b094203944cf842307d61a2c2f285e715ca257c1c884f0984f09b40c382d312e6265c23f848f0e6a1ce44b887a711c618141e189a8984b02f43624c218a8a308445e85730ad622bc45c8a5f89ea23ac02981f50ffa22ac4588c250f56297a612c2db05b21c9c38b8215042e074c0e8826b147a1b84611cbb3054d30860fa854511d609b461088af00a6085c386896b184618944d54c2391d609b42a281f5184222bc02982170e1a25b452f4c2184da07d42a288eb0a9a23041a487fd115622c42b788b90b3613d453a81cf03a607445e182d905b6308439187df01e20a9c1438621176619ac37082ef009e0a7c05d8100984315bc45c84f50a9a23042cd826d03ea15141a486d112ce1d743d382170a2214b43028049061e0cdc1db865506bd307e31f869b0cad307632e866c94c718145308a630f8611e4243865b0e7a065260dc96507f923a632088e8832b0bd416d82d9032a26a260cc26b032a0bd260bc669182b25c43ba4c13897e12e44d44c118eba1db2607c3c11175303622789f294c329843394c0b8a22302630e866891c7165c604426984d2238c4d48c098cb619aa601c1cf1805174e23a8489109e3024211841d064e0fb445645cd8ba617344d44901920219b2604c0d301c622b2603c18912f12e2e5c5834e980b0c3c570c47508352a363c7879c8ea719a43ec84d689ab151c57043c180a6154419c843b06921ff445588b10326041c37886f30dee1dcc4b689710ea62a34216842f069a187c31184bf09aa0ee41e088bf0a5226a42a685810cd22302205c4ff0c621ffc23a84890906213c45a841d0816034c1864c03962e22e2502c573140926ce2b589b298030c3c2884beb839e0a7a5eecbeb085d0cd61cc83348a9b2f742a64bff81e2041a5e9cbd30a392ff61f0842897f7140431b4bf9892e10725fbc6630d092bae1e28aea8a33188c28c4bf18c26182412c833e97af0cdc2174bd380660cc2577c54909ea2fc22a6c54d15de22d252bc641089e295a2a6c2ad1152153445b8bd3109e0d241f082b3105e03c40628b19130e28ea5e9c67917a6222c459867b0b822f5a5f8c7750ef21e5c3a9875d0a2e0d2c101852c97d3187c5cf4be587c210042148bdf92ca1dd25ebc49b15c92f260df829e939f273c1fe454d8a9a2f2445984a309262b945e9c5ad11152f463cf871716112f26354867889a305d4268486f830e10044c3810286930d2445a863d117218ec460886f0b7a222a437c349116a18ec46088bf17ba0d2445a863b0cf22302205c32f005e14921a4c40b069215a606a80e71159102e45f840b0ad2230431c88b90ad615bc45e88af17e221bc31d88b50692037c417805301ca213c05d82ad11520b4c0c389970e6e1bd421f81088ad3102c328840b17e221bc2b488bd15de22d431e88b90aba15bc45d88af17ae22dc159864b055a20bc5f488a8963712141df8441031a2c6a577c88b0cf219ec2d68bd28ad3102c2b588b90c7a22d433c85a517a619ea205c40b17ca20ba205c8bf15de2fc443783490176102c45e8569118218ec31c88b511720a7407284ff055a213c29088a905a6061c1928997115e1cdc0298bc893c710ac51881028ad3102c45e89e315de2fc44378349017603c42b486930cae2f7c3928a27020a) (q (ReplayFast.packedGroup 6 0xac44448743104e18b43178c4b08a607643f687ad093212ac1568c4711ba0b5c010812518af08b41644c4f813e017a625c63f114d2fce3a1862f12fd2a362d6867887f703c421e83fa88a7113c229890f189221223a1c63f10d6312c5f9893f189e256445384890c7e209c1d88641129a18b4317864b055a0ac432682b311ba2224424818d03ea03c421e8c49121e315c4a384f50c72152c3a18103020e02ec024841f053e0d9418781cf076e145c54684de8e871bc4379896b12e21d0a62bc62b03d22762627c6470c7e19ec33c839f092e311c2d688a6989718fc492862d18961eb406a82ad0c9a191c20f841d11ba0e641698959114e19e424b85ad0025312e31f862f055a23741668021159a229a5f9c63f10d6312c5f9863f055a191c46e82d3189d2fce225863f104e0ec4320894d0c960ab415886470566237444488491892243c01389530a9e2fcc4a384f5189e09b40c3862d0c72166c4cb89730e6a11d43cb8c0108352fce3158bf2989307d46244c538b2619ba628c491093a0052625c63f10d6312c1588c510c7e251c3d6844b0c822534413862d11121fb406a8475093e107c4ac830f18a618fc0e782ad14f2237462ac2d71185314e31c81f50a9613d428b87950f3225ac3ee874301e23132628c63f0896209c31687ed093e0ab44ac82d311b9312e1588c4a989f256424f867a989718fc3d6863f0896312c626c2b31091312e31f88890c8225340fa862d01aa107c192890f189315441dd4c47924a005400987ac988b13d42a48512874b01940038033004a08e411e82c5014e0e940a78132901f0a5c0088007101d310e04980910c0131062de824a987f038c3e54c3d865e148c33e84fd092e12a40054753877e111c32c859b097a1d4a19ec04706792e2e5c583fc9623152458846cf824a057a217c6cf085d2bce2a48af298770c4418b896098730c4c31e8516986f00c41984c358cb21a1219fc613067e1842601c86101c2300a533c3e1091a03145334c3387e218da5eec33901e22f742944c31888e0efc6154a3f8c7a28fa3ecc489031a1f6254fc96512e22a7a403c125100d1e6e20f841d061e11d4288879b0cdd30be20f841d07320cca615c18909121f6626f87d90cdd19ce2c586368cdf19cc30a866e984f1e842fe405b80b60ca41b049a78b36120c2fe89a70cd12cae2a385cf16550f761ca83dc984310d4241863b097a19643ee878b0fd619a460ec4d70be22e7a4e4c9c90a25303e50a869098071ebc068886097ff11d433d4a658c7629925f4c9510d26254a5dcc8a50d26229a5c9cb930d6a1aac4a84b9391ae1a9c46d4b7596ea237434d88d6971f1acc35b88d6970f1f2435a80168fdb107420d80d5060d1fa62f1868a8bf318e42cd84f50a8e144a2fac659097a17e45cf85f50be61d4a2fcc7e90fda25c43c786690bf2135a571c59b0cb22b8a5bac69f0d6a254a5b9c8d10d6a24e25b7c63b16dd2b8e571866896cf0a4c3d64b57838e0a4c3e44b35876a0ecc344433f8b0a0cfa571c5cf0fae25b45714ae5897a173c57187a90f4a1dec3f58be908552b8e27a85470a552b6e264868c957312345554a97851e0b1242dc85b15c5297e48f85a90b762a8a509c171142516d648f85b50b4a2a8a528c053088e0422522c3a314a128461938a72878303b414683c1054d27d6536866893bf196c2cc866a88f711ec25d84da91e713dc5b348eb88fe30723a0c6bf0e820c7245fc55b16e922f612582430b4e08da459c1a7116522e62ed85010a7522de19b8bfc9167066c04448af873a0cc2456c5df0c861a2a455c021117d213e23a86708043008450847ff83260bd23fec97112ca120c4ef8b848e87281c15346c78daa041a2e9c781098d153607886d502ca041a231c1f303e21b1a205cba3020d0f0610181048043008456d43bb81e210fc19c83bb085a189c31182a7177214b21ddc77d0ef21c9c3ae82a70c4a14b21a4c63f157100860ff88eb01f6153446088b30ffa22c41dd8021115e0b6416e82db118618fc18a88b703260f0445a844f0cae1a6c45e826d069211d424485d308c6213c00486e101ca022c0278423083a017c19283df0fa622e419b8555080e1df421e8b6286930b74461863f077623ac01088af078222d422786570d3622f41368315116e064c2a688c1069222cc2058743083a107c1928327064222e42cd897305a6213c24c8ae50ad218dc14f8501039e29d445d456985220a4c456440b86920a740728569109e102c3d8c2d312e51d0e1f6874314e6222c0f381d911591d0e1f68635064e22b414f81d91115118e45988ab116211d42448479090e213c3bf80e50afe107421183eb06422b921e0c7fd11620b6c16c87430d9a1d2c455854d118223ac1dd8021115e0b744618315116e064c37084630782120c221834901e20a9c0fa81f10676267c54e8bdf15551d0e47583bb004222bc16e88c3062a22dc22181930a9a23040278743117a26b43b2c7930daa2ffa3a1c8eb0a9a23041dd8021115e0b744618315116e120c0c9863f0d361ddc2ecc4b70d19119659a829e878323ac1dd8021115e0b744618315116e110c0c982db05b2153446083490ffa22ac4588725144e0f040278bfe8783064c22184830e4a1e3c26f83c10e461b44390897112ca1b8436687430eca176413683bd170e166c2cb85f70efe) (ReplayFast.packedGroup 6 0x31861d98c6098bb0ecc62e4c5187663142509c3b3142530f61d98c3c91670ecc4594b4387662d0a005c3b30015004e1d9801291c30ecc4704a5d8766297200ac3b300292b3e1d98ace84f30ecc13c4089876602224afc3b312bd329627d85b31405328e2d6821095070a545414ca182b205842358134993f01bc1218ac9005e058264ec0e319370cb42114c9987662acc009800b07062cea646cc8d1145325e20d80310839325624b84a90ad12ede20d841d13ca2eda649ca09170921e62808878992300b45228330991f15542894c8d8cf6128c2498a8d0ad12aa604d805e948329045544c8b888a242a644c32508451d2e01983328d971b2c3a5491f889e2eba2cfc59f0cdd0ece1d9891e990f0384034815e990b167c247866e9907118c153492585a6265a466c1f509a90ed60ee81ed07da0c2a1d9c2ad119a0ed416e83b312490ed632382ad119a0b741da4b358c760c4c2cd83fd1413282433441c5838a07ea1dacb3512490ece1d983b50d2132060f48a7893c313d419c89e10ae12cd60ea8b3498ff0a3407682a698fb12bc24d801498f7112c4074c7988aa0cf263bc63b0c7224a263acc49119131ce12b81fc98e3120c5524c6f8aaa18e40e9831b18b131b612181cd04ae0a12586c641161931ae3cc851298d303c42164c67852a317a632c943129e166c4aa4c6386ce0d7c2b3834098bb16ac62e4c618b8216b400a4c5f83b225fa62ec5bf0029316e62d85550ab2241262dc9410aae242262cc59b0a35311e22d833c98771a4c60fc679073e19ea60ec8a30d3a229a609c8dd0d3a2342608c95712761a844a7407382b6057c04b807295370dec54d49a386f6268a5eec44f12b52b1e1478ac68e3b031c38e4b03817e2c0a5e1c663097630725c6c39108452de632a841a96e70cbc3f34b7183ba0a7a5b2c2530d092d7e0c88b5d809e041a5acc23105852d064b2897113e92cbe2d1851e964304a41624aeb8b120b0a517c5e30c15100e31e87710f3e100c5178516934f04a40af4879845a169c2ed859090df18c428e480f83aa195a2e4c0c510dd171631e89a68853154c59040f9876203e2056c0bf01590d16006880e82d7120c31d86590cda1f5c3f28b9f086a1dcc1f084bd08521f743b583fd0fc21e3c1a28253141605ac1d6803b09b6135c04986c90e920cec1c386df0ec2173c1e342718b8a0dec2e4426984e209a23cdc6390f351f062ac87c090df18ec43740fd886a03f20dbc63d10f100e601c81b695cf0bfc61d4ae3887e2f724fac63b13e917361d685cc95ab0e9c57549cb8756304a231c03d08c5130e1d584c2898b0eac26247d393961f4a54fc63b153d2a9631c8ae28fb30b4c3ec474185fe1d023fec63b0ff92a8e48c8b5c94fb21645b24a4b85a229f21a4c69b0691009e2b9802681f3011c07c4a478cba2de251fc63b16b102b614680ac88a716ac22949df8c72277a2b8c549147d016e2b8805a940b1acc5024a3b8ac6307a4b1c2931719253627d8b2e91cb2e3c5b9489781ca2dc2384c0d916811afe28088e48c8b225c5734569923e2a8a07bc0cf01ed14ae14785688763011c1d84341808e0d02229c1db15a90846492800b188d075631f83c103aa18fc60880f108a624cc320894d0d7e07d4624890f0422186c31e82a7128e1c8c2b786d10e12258c4a942118c7e19044a68c110d7e312448781f503aa114c499843901e2248c41288f90c8a031c10887230da21c244a985730a551c262a7826d042514ae35f8c110c7e19044a68827076203c42298933087207540fa8c49121e23e441289230c8a031c1088709009e1c943bd8a010e461d7436887210f2e07fc07d8027127e12fc25c8963128e13d42a58a1b0a2e144c2958265063216045af49638c7e18ac4b147098e4a289c39186d103fe03ec0838215032615142a78bc284230a9c5d982d905b61b840db826b031e041c52382108c8b18fc2298933182203c40ea8641129a1afc0fa84391246209447c862b0c8a0a9c16c82db0e121bdc36881b7042a15142a7854b12a6251c4b1c977114d06de02781b68e1304145a281b7809606da322c63f0c82253460886bf1892243c2298933087203c441383b10e421c944b28a270ef627045558103020a28ec500830f08ea05ec024893f096e1154275864506c51afe31f8a4a83ab18fc525864b0c7e18ac552894703aa25644f488a683ab18fc0ea886b12c630442298933087203c41f0863b10de0f0615688dc83ab258c31f8641129a3044624890f154a251c31581cf0c9614841948323061e147c2298933087203c41f0882511f218bc14f80d10c8e1eb462c81b512b218ec5cc840300961d9c3b881d512d61b5438483c10d7d31662d4867b0936311a4b1c1cf0c5e258a5e1c953004e24fa552c1cf0c5e258c326863f114e074c0e88641129a152c27a8453126618f46088c49121e07fc32581cf087203c41f088270762248c41288f90c8e0ab446e8aa518b221ac0c3886f020625645e186790b6e254a62cc62f01c20a7a552c63d0a1203ec4e1804900be2e6404f8aa490df12344374c4b8d4e271a3d0c227058514be3d0852e982318fc6264bf389ea18f41f08339086e0c4c2968c11080523de31588f6962325b4588445388a618fc320894d0c5a039c158864d0566222420f8849064e1d0e624890e88a72fcc31f8641129a)))) (q (q (ReplayFast.packedGroup 6 0x24de4818c49126d35e66248892912f2f1444b8c809ae335c420e4d7781c605826bac5b90c25231e463884a992f325c3f64d718836325c0698306965f112c6b840dd89fa2cba067c0cf01b935ce019830697f301345fc4d718d6623a2630cc610cf902e668e80b89adf0b3c4178c81105935b616b882e807f00fc01e852c9ad716842884d698b1e072c2834d4b9a96228a6b3c1df14f1359611281cc9a4f15a469388a28fab02dc3ea4d638016005459d4d3f99960d7a2b0c0cb1ac507862b081e0874b0de41d24ced826e34fa4e7c441139d23ce2a488f299bf10d46764a358d5e2c721d2c07f07491d4e31c8752939f18f451a48f38c7a273a28cc63d0a310c1618288f293c315244f045b58d5a16d2664c63d19bd2b7e2a58ade971b12745c64c598c72316258ac03f162921be2b7886e994b156c6524c7989362cca5f3c63f17cd2aee3218aba98bf190c664439d8522317a07ccc7901f100b61ce802c838b096c0e241e189f60782230c6230809007600e80608317062c17a4103830e0314081416d82da118455e4d4b83be352a130c22704c1358616782d31ac1358e0b080690f95358645188ab1a8a32026afc45515d1161e2c385069977060465d4a37886e28da420c2b310813576159882c804f115407c802685e70a3c19e885707c203c4029855706262e6405d8a79039e341c27984030daa1c5c08382f30431356e0708d1583ce29e25bbc6cf00de3452431c28f10c62ddc44f46f9830e031437c89829a7b21941478bc51a7934ee1598842918f0a3c69d88c703ad34ee69d8a7898070a3c430889d178a300c53c81e7118e1eba69fcbc51a7e29e40ad81e7024a0bf26acc2ff060a14426abc2b3105534f669e8a7903ce231c00b4b77978a2ddc53c81e7118e1efa37cc6f90205355600584a502c116d633d84930b6a19e26a9c8a31aa3079c0ec87ca930718ec16989829a9f11f43364bf38a922fca0ebcd4f03be075c0f187849a9f21b40f381d90f2100d61cd80349a9b0ac443e4cbb831e1b824ffc1dd13fd02e60928cbb0d9e02e403783ef1a290ece0ab849b0766318411582489a970a3c6a2829e95ef2bdc4334d45914635144334d398c7a34e26a4ca530c6625da6a3cbc5190225dc07080d1061934c60638d309a8b2f1457b4d438e021bca384cbc50e11350654e8a319462041269ec0d11a7934fe42980d101c20bf269ec0e1002d34ee425886d178a0344070879094db0a3c16146158c2a29b269cc55714690e361c681689a6f0ac44154d358b822bfa699c4af09362bfa698c04b021127264e485fa9a5f1d1418e4d2d8cf6307c55984b29a5712041de84de9a5313f428f4d27895e34962e0867c96ab15bc292851f06522d52681c2b31a06255a690c3251a42283a691c32514e634861da841e993b073c53c4bf980a2118a314c4f50c51185e1f58bf88a331e643b5851907f9146e3cb85168a2b145430b851a98cf319c31a83eb07da0c2c1618c9d045a002a68fc56f1405347625584991a29222e45282cf1115346e19485249a3311045244d17867a23ea68ac297024a315c0094adf83ea2b7a4f7c1d913dd344e14f88a30eae079c3e54d11938600cc1b14cdf83a6337a687c1cf143534360fa8af29a17157c27d89e8805b00b419948fb8c82157447d46cb8d960cea684c5511215341e29f8539037e2e6a682c28f0c6d340e1598d0091f713ec5ce853f001206fc47d4d0185ba236267fc1e7053d337e18d851688d701a40b08159006a11ac66f4cef99de0a7a679ccf3125d33f60f681dd0f9533ee6178033083d33e621a892e946f18f451b40dd81ba1f2a67bc4fd0b2133d61ef899a98fb125c63e4b3f843607323eac47107e110b625d8b3e81570fa4055842c8c531d7431441a386161f520ccc1990345305660a8a9c95df18f457749cf89ea0c4c4e7851699e718f44a14aef86262bba678cacf0495332e0208cca8b5f16bc2b6851e99df07740f687c882ff05fc0c586c899db12f45fe4b1587522c5255fc03b007e2a7251ac3130f2e259455f8a34819b033406d87ca8bab2d942ea868499d704940ac4ce983ae078c3e54ce781aa039c59d4ce58062148266cc00b002a3362671c5ab0a4533861ea8ab099bf0e6425841eb865e07ac2914cc5914616e42d385688b6316c42d1856893cf331443341e183c2279a66ec5bf0b5615a266dc2d71155336600987cc8347068c0444cd78ad6203a66ac69b0d3a24e2669c00b002600543d74cd189320caa667c89b0b5a32da06bc55d17b1032e06b80cb0f95029630480a50c153336448832a933b267417a4ccb80ba02225d3cba70cd530fe0698c3e999317942808542998f16b42b44cc5893612bc2b44cc3893215a2660c41d06a2108265fc6950cf532f62558499002532ee0ad815f02e6025c0d94cb98952125c1084b8d971a13c265bc013001600543e84cb5890e19a2195c32f06560e0c659c013002a0c1a658c4ff0c6d32762558c9c995f19ec60f84970ad132b62ef85650c112d3e19384228b4b235c2d28b4e9927120c6494cab8242133a253c93f094e21aa609cc130d6e1a7c49f4a4d995629344ac4cab8d261a7449e4ca992661a4c4984ca78bbe14ea63ec4a915fd29a6187844714d1241e48388750a922202483c5570a96241a5eec631081a148a437c32510de2f721d9c3b318f9) (q (ReplayFast.packedGroup 6 0x134c267869080470b4c426828f0586089c11682c5178a1ef403681e705de0bb4678820f10ce29e4018802300c604cc2378471141a1a3431b85cb142e194432988650bd21f0429b836310ad018e43384d305d601fc0bb868d0d22285c32985cb10ca0a143e0824b10ae0f746314033851e006c16282c3006608b45e2812111be2c8401a82d305de0b74107806314a629e40f3823b1aa207543d784d305d603ec59d807d070606cc0b0806b099e1a32035c3090d3619443298017154e10a439840638906110c31d80bb177d00ce147801b058a048446f8117058600d426982d305de199416e83f305b20b6c035814b142a1e1411a800501c205b454d8089113a018c0b080a311460a3c16e81d5013600cc14f414b8ff2003c0da81cb0112022c37088a303aa223c3fc899f08860a3c107863707be29bc3b38771015a1b5469886c280d70a3c162812111be2c8416184d305d603ec040822f046209740d987850c8a03840b6806b113a05841c98399013618fc14f81e30575026e34582d3051e083c451869b053e22843288653004a10a41b38892806b006c169828f05ba0b0c01a8827127e229c4358bc5045a089c59088df0f5a08444af824e806b0a3c00d82c505a618ec01a809b016221341478a5310c210e41f982c50faa0b0c116885f05ba33c410781bb03aa1a7414f86370d16070c298831505e5026e00d82d3006a21340c7885e806b03ec147801b058a0b0c16e82eb1642237c09081810296053404d8bc5045a089c1a58034831f0bbc181409b85a6063a01ac8130fa232dc0d98a1303ce026c01a86e883030a3c00d82c50242237c59082c305a619941f982fd178a089c1a5881316b61f44044806903010d2e00d82ef05fa237c1698303851e0b0c1168bc507e60b143ea80f108720f8416e820f0376075434e86370d1a1a2c25b8a0113c61df405d86d514a60a7c083850703ce014c298830d062a202a17ec2d305ba063e1f982fc830305840f38ab508d60274374416d81c207b414f401b85ba006c0c3818f03020a3c16c816d0606209447c88a710d608145e288df18061eb40708a5286070fcc147801b030e0b740c982c50faa0b0c17e8bc5045a06ec0ea86370606217c4098b5b11be33fc186430385ba006c0bd818703260a3c16183f305fa08b40dd81d5058a1f5431b816d05b2083c0c781810d3a2b6c346868b096e05dc500877d0e4e0c0c42987f3026608140588a5318050c0e14782c3044e08b45e288df0606164c1a58d3d0bd2166c27d8c02869703ec6c385df17a6218c62487308607216c31d866b0cde188432d84750916287467689a885fb0a3c426889b114630740ea8182849f12940378aec83770a3c6c0893a83072c8446f868b05860fc450a81cb0c6d05b6078843905b2064c0c7818105ba1f5c3b98a01157e2a7437283010f06131c1b6837301e210e41f082d90326063c31d87d70fc61f744b587730daa1dac5008abf030605b465d865d08fa031c4cf8bb3006e1f120c1c43905ba0b6c50080f1098e2a743c083010efd05a602782f50e6e1c440c18a770176119201bc1bb054d006e01b81690e6a006c12782f482d3031424687010286045c54b401b806e10e400d408f914600ee158886c80371234062801b05ea1cd44b289710c2a260a00dc2fd0076123406281690fc61f7436a87030ed604240a483ff011e006c1c6416985fa00ec24680c5130619bc30a87710daa1c0c0848149011e006c1c7816885fb1be430f85c8841f33c4463403785b20b6c01b420b8ffa1e241a54037887200da102c85b13be26a424585a10cdd00de01b82dd19e2231c1058205103e2cf4412881b03aa1bc434d877315ea1a32102c03719e2231c10287fd0de62eea105c1830c7609b417a87350e6e25944b886f510b6238c2cf8abc840b060c16e8205177a1f8a102c6e50f06216c26383e101e2278a0c1cb451446060a01bc2db0872352c16e8cf1118e00dc3eb87e30fba1dac36a896b0c76081418186d5167a1b840638bb3017e118c4d54205967a1b943c18773090611f42638a00806f352c67888c7018e02fc01b836b0916118c503866f07162a7c39089aa806f216c6a580bb19e2231c147863b040a19b4337865b0b260b141618a7d112a0484092822914a620542cd8aa317a600dc17e89a8840b081459e86f10ee62afa102c3f90906216c06380bf01760b743728783098e03c410282f5174a1cca102c85b0dca1e0c263828f0c7628043be87750daa1c9c3cb81070416081410782a7025a00e44738a53111d352e21c80bb19e2231c0c187370e2209ac027828f14ee1196152846499e30ac46a5485b8c76216a2cfc48b0b3d216e32e8d4e825b0c1428b406d800a01940368089025a216a08ecb61060a145c08e851097a7001403481e719e120be5e9851e8e13211c6b782d3059e20a44168709105d2d8623e8b609b23003400287cc933310f44cc4d8d81aa33f268dc9ff19fa346c3e546dd889e363200ec6dd0039363e3188503192d36362b7809f864a0d8c1ae8041013e348c073805e9b171a9c6064d89856221ea6c3c2b1004d16d62da894e92ff0a3c4bf4d8581ce03543e54a6588fa0f8c5324d8381762e626c0c8a310ce3514590856914f2129403786cf1aa135fe17188aa9afb039c06a87d09af719042ae84fb1a0e2e7420482950c6d) (ReplayFast.packedGroup 6 0x155c2a58555119223545c78a568b1f190c653458983aa190446a80f10a6d161e01780d50f9207644464575954219e229bc96d12d6173c2a781f512f902e606980b8898f035453c44af85ba2bf4451420f8aa60634242820f1a310fe63218d0687e307b40ee830a86e7222c446434b9362026a176ca0f03ba07b41844169899e0e040b441d78d221a74267408f8036023c1b9805707e221ec3498c3b0cf219ec2d684970e15015e02b8cda80db19fc34d8cd680af0fc444388770fee0dcc1fc867f03aa023c078838b098e212c0c382d300da21f4244843d03ae0d0c22782ed1106201433782d905b61f8c02b86d501860fea0ebc3f1110e0b4c43f8875095e21d433f837303aa1a6c1a48881120e0d2a036c0fb011e0dcc33f81d5051e1a740eb8d871abe0b0c345822700d9075e1b983f908960fc4047867f03aa1fdc1c5838f152e0a740eb80b719f50d2e27a834a898f04dc463438b851e0e2c64044af9106201461844a796221d3205cc2970171120624c89a688fb107c668841c88d716ac69444658cbe22aa02bc489185619bc1e287e300ae1b1a1fcc01b10f60fc6158837287bb166c49443db8b82331a1e7ca8d195d0e3e16b88ab051e0e3653c838b978a339a1b9c885011e006c49781df05ae22ac53c80e701aa2f143e543718b3630c20b6c67f02d90dbe1df87b30d150db65408cae86d7030c61243698cfe075434d85750cad0d2e346868b096e172c5714315890211dc1fc812c8607317429142fd894a12541c1416d83aa0a3c0b642f38f261b541fd42ef8d2a271a176c69b13e50b366048512849f1e5c4b882338cd208c630e8c8e841f273c3c4420b8b962b7a0ddc773116d06063f480888293166c4b9406b80d60fea0a0c6f302672594081c0c50c762ae2074c149071e19c2056c5dd0d15016e266868c803b15a42d388a2803702b421c82dd0036016c4ac83f30376075410582cd1186229c54b828f05622f1462587d5058607146828227045a03c42f581030de21dcc54e8337003a16f42e08587193214f4328867a803b02b421c820b05ba016c00d895903760b3446180f102061bd43c586f312ca1c0416d82d9114e312c4a982b111122a5c08b80c505de248c412867d01d211d469583ff0266050400e86e0815b083c16e801b00b625640c0893f015a3152107c1bb05ba006c526818180b60b7462a820b08722a5c08b80f10301082e02d82dd10d6006c4ac820b041e21aa105c2dd00b6006c4ac867d04163152107c2d711560a3c5908aeb14860842074c67d127e03a424984a3059a08444618ac7114d082e147895905862acc2578211045a229a0ddc05b05ba255a074c4a70cf902b6147867b183e19e42498aeb042102364f285bb13d9016e0a5808d05ba02b4177820b0376083c11884d307e6219c16688ab11462a5c6968867090a031421c83e107e60bac07d82bb07f6077c37886f30dea0a7c3b989650f1602c407484071632346426f833719e61b5c1db805a846324ec34b8c8c841f0fcc10784d310ce253c16686951a5a22aa107c5b5127506ee66d82dd011a082c09b82eb01f6237c6a281ba841707540b641e38c0613742e58ad282db1a4c0e4414b851e336a099cb4d078a274a046c01b12aa10e41f0801b015a0bbc16e83f303aa05b449e82d711820a3c16182c50296045c3ea88690c6e0314242858f114a0fec3bb82d905b604cc15882270de21bcc37a84b712a2221c3b987010f161a444eb84070282137c2f4808d0a4e2c520a5c28f0586237c1628b2102960fc40908637099e072c607416d85ba075434e816c82d3141c31b414b851e052a056c16901590726345867b1596307c33c85850135063e2c6825d0bd105a621c82eb01f603c40b486930d2e24ec16b88ab051e2a5c16181170302219c46f8b21031e08cc57b81bb853e33a415d418f9a4e219a0c0c193018a040c6a1807882d305a4317863f05ae22ac1618c1f0cf619e455985890ad105a6346868b19b60a3c54b82c308de307c2c6809b8706026a056c01b12aa0b740ea801b087203c4099895102da29340c9801b05ae230414782db05b223d449082b1110e0b1413681170ffe29dc0b48733009600e44b580ad190505b600d82d711820a3c078843907e61a3425b8a010efa1b5408188690306052e0118bc68267006c16b88c1051e03c416e81d5104610e41f982b10d36221c346868b096e172c2ef8a0112961df43bc8c490daa1d74486810315be15cc43489451a8e060a04dc0131ac501e6242814280ef0f3c13f8d7480eb158c542406d845a17a201bc99f176600dc376406b930e2aaa031ccdd1145006e00d8cda806b00440e48c328037006c1d5891d006a24540c9806310b20b4c062820a80c7247416e81d5101a0dc41b7836900f201dc03a828f11be22545e28023167500d616e81d512460eac1d4863b07e61a7421c803510b203142468be4806b1a2c1478183101a0a3c59088df058a0b0c090825d0b1a02244af8bc500ce2da46aa83da806711bc4d7402381c233fa00dc01b05a60b7401188a710d62f1446f8d5b0f59008e019801b05a6008c31f88668047006c019803505a6213414782c5004602c45298861025e04ac05b82db05b20b0c11687f310a60bb431d820f14f2073c31b84f30386018c2e585df10ca15542cd85c51392196c32e8ad480c7))) (q (q (ReplayFast.packedGroup 6 0x235c6c388310722235c40088cb118a234402f82b111d2195c407887111aa0d0431684bd03ea03c421e836306ca0c3c1db8009119e28043be87750daa1c9c4b28b5f054e2d2430d828b133e2702004c30f087a12f41c888d711d22354438802700121074469847509ea152c03a88db0c720b8c26b88a90f12327428d40758c2e169433c405f8722009c46b82b111d2195c317863f013a017c012829e804f0e4446b8417004e23242b980750566361c15888e90cae203c41888d1068218fc23e805f013b027404083d5067d11f607884bd0176235c1b1847d01ca1064428867b0c4306241fd88db0dea12242d7c78b133111f621e88cf0b5e270a03ac0271192113c46783e108aa234422d88310866235c05d8391100603c43bc88d300ea23542d784bd11ba0ac4438829d03ea2f6c23e88db0c7629bc0a087670ed621444b587dd01a20a9c5aa8621156d16be1f08a0b0eea25945378b1d11b501d63bc88d3004e232422788cf07c21154468843311ae15cc05d864109f60a7429085af06a2236c03a8a6f11ba1d9c25e865916451de601388c908b620c446b839101e2113c467845511a210cc05d88cb118a18f406e87670ee225ac3b9896d0daa280408284bd097e237415888710b6a1dde1a488d48b6b07d456f82a704a600e206ec3e114de2aac5ff88da804f0e442da88d3004e0acc41880dd136a1d3646a8c490989037646980dd11ad009e46b85b511a6009c681811100d9009e46b80270b6a234c2b58343082e0e4414e88f708ba195a33ac78b180d16d601388d1068602ec1598831067a167c46780e510a20fec37887e5098a105c06a87c9056620c401388d10722235c62488d50c82158c47488ad0a06105446e85390cf612f42e58c3511b511f623a8483197e236a013c2b3004e233c23e85b511a5009e46b844b004d11f646b847d119e112c15980278562009a23ec2b107e6235c07c834310e20acc41888fb0f01105e46b802f0062105c469847d1119105e20b88d101ce233c46b82b31b0e23242dac0bb0b3f0acc4188445062618f41f080f11732014c262c2b110e1105e018802f0176105c46d84c50566039c0708831119e2f0442844c591ae234c4fc856b0a49105e20b80e7119d11f62b58ac4882f038442882b3106205060a085c88723200446588c5172623945ba82b310620e4401b88ce87e302c41624391971e235c4468b7507221a9c1478bc507e2039c67f43f185660ed414788030f9203541f686530fda107c4d1839915662bfa1dac28f073a008c05c87c8806f120c31d8659097a0f84078877714020b9c17281910efa1dd4370872712ca2e14063803683fb264419540dd8b0e039c06a841713661f22004c2b110e207f400486470ca2236c5c983b5083a19d463e89ff09fa16d428f4009856221c432380dd16ea002446882b310620ed420e841f08ea0c3c19783251192014c1df8559088e0d3c3a8878b139a0624428847d098a22421dac00911a20acc41888030c620fac1f683f1087a19445d785210a3e2324187832b0b2616ac02983bf0ab22d2c58940dd8cca0024401867f0d7617bc2b582b110e203742cf841f175a0ed4290459f856620c41978325065623243c084fb13220a4c1488b8681bb15ac27e80dd03ba16d21c8c2e311510026159883110060ac443880090722191c328859f0c620fac1f683f1175e148428f88c9067a0cac2c28c491511167e20e841f09220cbc66684c585260a443e44391801207f61588871056620c41d889b50f0500260048be311b5002615982b10012009c4dc83eb0c5a0f7c31a863110e2234c2cf84d303fa0c3c2118475093a2bfc2bf84c511ba304c1c88a5711aa2fac27a85f90f2a1a164b68baa898b234c2cd8639056620c407882b110e2200446588c50cb219a43eb87e30fba1f7c4b587730fca14dc38b87990f4e0b8c46a88a9193a144c31282e5054e0b9c0f7874d11922c342e585fd0bf61a14137838709891d3621f8b09062210ac1378ac083fb00241f686350e9a11d4211877903f9009e43888310d66009c474878391921e0662488d48ef3200c17188a9053e35cc0e082c283fb00241f683eb0c5a18d431882b109a6200c46e8c130722295c190832715fe0c2c446822b03b207345e681fc8e9b002431682b110e2234c2cf84d30ef228144dc87811826295c3a6478191a6166c31c87808ef3234c31c82b310620ac4438859f1192312446a8b2f1372166c3c0839180120ac443882b31062232462488d5087e014c19e80f107da0fac1ef863509a6200c46e8c130ef20c2c1c88bc918bd0e4657f8c51171a108c0bd8391020e139c37884b713351de655d8aff093a326a004c98911b6234c158841d08ea107c1878491093a2bfc3bc8b2f1372166c31c88710b3e134c0048a5718261e0632c86690fba1e641718c59193a22a2004c501056233ec617833d00122e743288abb11ba0b8c53c88a88ef3234c43882b3106223543a688d7004e31d23a6c8d503ea13d431c859f09a6166c552851111ba0754609879512da2ea2385c26f04ce26a2380c1e70f911be632d85990cd11ba645f888c8dcb18ec4b2897115b91b5e161818f0d151b1e0f78b3e8cd722cc11382c68c2b2f4c0348c8702e205822e4c0c507f5171616e8933003621222dac1ed0f920fb45be43b1889e1b741d88a328b3f) (ReplayFast.packedGroup 6 0x1f243a6881d04da202c2ac87ed00a614c403e80850106006c4898821001e0014006844b0fe21f42298c82100fa0214041800f001a00143e287c90fda006c489880b00a61d3440e855905ba1eb41368c4901e210fc40c87f110261a7424e8c7b136a19dc40b88230b360b5c295882105ba07540078005001a1eb4346868b096e172c29885fd0c6e33d43db47f1887e03c441082dd03aa003c002800d0f5a0efc0c981070dee1bd43d3878b03c51fb63c088208e030dec0078005001a041c082817b031202ec3de870114551fa62a28821008e01142a885571032205c3208bd88f5f1f14401474d90421ebc41382dd0e991ebe3d787c5855a20823d7c8210d3618fc0078005001a1f243d7880b181a0f2c1b287c18f8e116c00d8d908f5f003c410878506920e343fb87af0f7f0acc41047b3801e1ebe6248d908f0b0ac441042b5856a20821b2c821008e01042b983648f072084624878185661fc23bccc49056a1fda3bbc44b0f8e11646c8801b0e9b0ab440146098926128c1c145a38b461822383c13f020d0e5e1cb83ae8e03126425583828dd307a427e8ce28d0302c41da42958d161a3414a8a1505860b1c14b8032852b004414a8033058909de13b8a2e8ceb0f14137860484671f843ce82328ce72674524466b8906166c4fa46678cba299230dc26d0ffd1636355867a8a3734740ad4481916619ac113814d048d0e361c6894880e70de42408129005601ca06dc0db053d0e3630d88d5071a199c495438d8cea227c1f686730c36235428d828f103216341c646758ce6186c46a851b103219d4339861b11aa0a3c28d86371ad20b0a33ac38b113d19ce45d861b05ae2352333c01b108118b614989be8c370ab44a446158cba11e43344025804a029a2e4c267042d16be0c28b5c8b4b0c6c36244118ed616ba181c3eb08220c0a2cfc79908f916360f381d90f7d162e0348d768a37252416e81d48a0f15bc48f44e598ba2d4a181c63107da0c0c185447d8c72166c2a9851088bb1e5c4b88a20882f15b46a444038c862fea1f7c4fb14590f6600488d8876b11bc52c439183ea153c296433f95e625bc62242698ce61a2a057c0af0085062e47188eb190a26a4134818a830318fc60640f9864e0c8465940dd815a2232052c383002a002c00983070616106a048c26f042d01d62df85ab15fd009e27a81f508f9002646b82b110e20acc41880a51192014c00488cf01ba10fc62480f111ba235459788d1097a0b8c454888d165e23441598831076a21440c4810718961bd433a88da80130acc41882b110e200241588871056620c405288c90f02235c07c82b110e20acc41880a5119201d446983130c7a11142ab8053004e232c46286410ac60d2446e83e101e2167c06380bf05c622a464e828f053e341c279851708061e5436a87170ee6041c10a82191416059c048846280eb0ac443888d70ad601d437488d482d715445798a7f04290376464887118921dda056c5ad1a69029646b85730302113c46784550013234444683f309a602941a180fb11ae117462480090ac62352052c8d7119215cc03a88d5014a22fc46940a591ae23242b980ad12ca0f8431e8b1910a201d446a8443004e0e4446588c501e202943be80dd0daa1c9c06380bf0eae2d7c0b580230f9206cc46f88a883670a241708c8282d703c446588c5050e0a3c15388a905c2118a056c07511aa0e4446b8775014b280425e88ad11b901d6159883100ea31d203bc0c713f901d60528077072207d41598831030210cc46b844f08aa233c46880f107c203f442880ad11b618ec0b5848311ba07540d987210e4a1c9c4b2877b07fa280418784b70d121eac03a88d3172a22320d9c2a7050e0a24454868d164232ac16240fd87c203c42e486f10de625ac4b282a70c362c62056cd330cf502961c888d7150201dc0c088db056620c4326839111ae3124464844f08aa233c468816b015a237203bc1f5056620c401388d7067e234c27a888d0eae312c46d863900ee06cc1f7829f03ce1f2405280b707be315c45480f10512197c23e40a5804e223446b8c4b00ee06cc1f7829f039e060432685a7067e234c46d863909ea152c1c882b3106210cc20b858b014a182430583b704c629d450d86670e1a1c3c38a877312ca1e5c3c78517061e0f6421088cf0626232422a88d109ae03f425b8b6b11b90fbe46b85a711b6009c3ab818107220a3c14988a90f920a6416888510c2a2f4c034807f0492163430483d989ca0f642278a9a836701dc293833f11a6223446b8c4b11b618e4013875709ea07d415988310302141c57f83ef082e0a1c147829311521f2414c82d10cbe21440d98499119e0f84078847d8e0e1c9c15341b380d2009c3ab82b31062235c4018c8702c2048c56788bd010231240d9845511910fbe3ab863507de1c0414f4077911a235c62588db004e1d5c293833f11a60e440c0837b0b72141c03b88a905a22144037847d0726184c3048bf104c609dc03a82370f56092438b8d0e88fb009c3ab88d70c2a1f240af8293016e105e326863680ef235c2dc839100ee0dec013875705660604401828f14f2079c32687c900be18dc1f68bf1079a0f2c22e433f804e235c6a4888c83030acc004409d8d02260203ac5cb0bbe2b7c46a405f83021a340bb82c480130e4446b883100122324474874c8013)) (q (ReplayFast.packedGroup 6 0x71c19e81fd85da03541d741c78852157431f83f90bca14cc3218521038e07f23c2c2ad11a203ec3c1887d06821b7440e478383fe023a398c93b0e62234416e8a4d127a24fc4fd8c3b0cf2333c24b892700361dde159883c8e630ab449d40db83ce036a344c5010d11016e02d808288b7116c40646d783aa24fc49c8cd51819193e4e6878d143d1206254849712350016002848086070014181405f800a017a07cc00501f1066600281988c1300146b9438b800a0e2a1c7c005071d17b60028d708a83001440a452b800a325a1eec00518cd0ebe002880a874b00145aa438d800a348a0d1c00503450e0e0028ce686ff0014459437d800a2cea1bbc0050fb50d960028872861b001452e4307800a0c1a185c00506190bf6002837c858300144ea42b9800a0dfa15ac005061509e6002854082d300141bb414f800a2b3a086c0050bd90226002827881070014044407d9022170a023c6550c850116214855d0a4101061ee892c802f00141c9839f00d204840a78a5d193e092c11382c1074a0222007c44f083d0036002837706fa0dfc2b4800505ba1eb4186830b17da0b5c29540058f0a0014007800d002e0b7402240179042003c002800d057200340078005002e1cc408688210f5a01f40ea8701008e1efc36e804101060b5c295868d099e11b40b4407d800a003c0068821002e1cc402087ad0d3e1a6c3e486510f81005e006800f000a208400b82dd0571005e006800f000a0ad400b879110421eb403e8348856b0014007800d10420ad415cc2ad0f910ad6175800f000a003402087d110420acc15a87cc821b0034002800f05721efc3e640458f8a1f22020c821001e001400687770f0a20841568005001e00343c88821008e01043e482dd0f5a075434e80450e6228cc17e8017021a156c38089c285fb0f441b2410d800a003c00687c90bde003c006800505ba1eb4410869d03aa035e16b808591560a3c36b4045801e00340028821008a035c03ecc4905661f32022c00f001a00143e4838d002e09b41a1810d00fa0ebc16e87ad10421a740428083008e01143c187ed0706132427384ef08ea124417e860902f6244c3de87cf0c7a0b4c0a4438d801e003400287c905ba1eb441087830c9d035e40b80d70719149e2938d68831f149c0c7482395760e321fcc3f9071905a6293816887df0fbc1c6440388060e3236bc5270dad0bb6176838c8b1f163c1c6408d811a0e3240ec527126d20666bd838c902b363c1c6481391d20e32406cae9071907860f0838c901734841c648059a0e0e32401cd1707191ff6685838c8ff723ec1c647f997f60e323fbcce107191fce4f6838c8fe332b41c647ed98be0e323f4c52718e51f4e541838c8f6732941c647af90f20e323c0c8bf07191de6583838c8e9b22e41c6470194ae0e3235fc8ad07190d261a4838c8c9f28ec1c6464996460e32321cb9d071919064a6838c8bd32c941c645e7962e0e322f2c6bf07191786558838c8bbf283c1c645db936a0e320fcc1f9071914d629a838c8af717841c645798bce0e322bbc5e50719159e2ed838c8a07140c1c6455d8aba0e322b2c6430719158e320838c8abf149c2bd455b8ace0e322a1c55f071914fe2b2838c8a7b150c1c6453b8a7a0e3229cc53b071914ce29f838c8a6314e41c645018bbe0e3227dc5330719070e29381c288b314041c6442989f60e321a0c52706810d7e293857884e3156c1c642358ac60e32086c2351042003c002800d021a11642258d910f8e09c43c087f684e3003c11a882108b23644006800508961f1c00d880307c203c42198271101614c41d1839f00a6203440b83130c7a2e6405d80c50f7a06ac0b042b9801e003400287c700361eba086c2350a620e541cf8821001e001400687c50f920b743d6869d09e2139c25b874d02f609c4405853107360e7c0078423083602ec08683df1b2203c421f89e284e308d4298839507362084023804108aa0d7a11ac531072a0e6c1bd83791042021404180470082003c002800d0fa21fb411a880b06be0d84219864f0aee15cc2b3856f0c92133c3fb881d071a17a440b80f103ea2b9434487ac846b1fb40078005001a1f442988235103a0ad43fe8270856b003c002800d0f921f4c13680530fd21fc2138c00f000a00343e88235103a0efc3f6882100fa02140418429122614c41cf839b01e2111c2c98047008a0ae440b82710aa61de440c8641056a1fdc02987010dee1e9c2fd85cb0a7a150c3188b788ef31de441042b981ae0e3462482b881af208402380450c82035a11ac82100fa021404185310fda03ec007837b008e01143c285b90fee1ecc11a88190c820d242b188270a7e0b8c31982c3152910a629884290ff22072214c7ed001e001400687d10a621fec40288170036200c21487f28ff714c42df87fa901b0d0c410804703fe312447d8818900b208c3fec5c10ff51fe62dc87fa8fa7003c002800d05ba023c3d647c1904201f40238041001e001400687d3089e1f023f9c2b50fed14c629882b98fee20840078005001a0ad43e482dd0f5a0ae40478d908f03006c15488028e9b1f1c410801b0f0114c63a687c50a622084007800d000a1f243c0882105ba07540078005001a1eb41bd8379010a020c03e80470082006c4898321089e0d7c1b183c90ace133c2f486908a63003c00680050f8a) (ReplayFast.packedGroup 6 0x2bfa01ac0d902da08bc1b1813110e2034407087c9178a22a40ec81b5118a0364418880101760e9c02183ab11b618ec32f83ad11ae00d42218483085e2d045bd866907ca1bcc18787dd05c20b7c58584e50f321b844698c6f0d8500d606880e10f9207645e2810d07e6010c1d688d90522055c2368035075204d41158257048904d65e28015168601bc09a4035978a00d400a83a3072a05741da84ed0ca613a201ac22b0a0a00d40e6419d851213d437682e30f4623746098baa826b2cb409a815c82af0fcc0ab84a515fe08ac2828243039a1fa42b18034821b010c1d380d101c21f240ec80d9106204341d68bc5115202ec1ae80ad11b6197c1f0842e821b055406880e10f922f14454829103b206740d48083044a090c0a7810d075e18ac4fb869109c61a2a1d5cbc50766199439f404386f20e9c43880d101c21f245e288a90522076406c8831026e02ec1f0804309fe31e41d588db0b6618ec32f842f092a0ebc236845302ba08fc0e681ef051203c415382e30e0911b645488d905c607521d7c155075d10be31d8c92875f06740d48083044a31b2021c8d901a203843e48bc51152234c21788db0cbe18f41f0838106f221c414881d901b220c400480430bde0a2407885c3004e0ebc2b1850306ba114c0ae806708da05e404181f91ac911b6236863688a711c431b435d82aa092c1ae8248885f034407087c9178a22a40ec83b315f623621d3c3f3074d0eae3e483f307562d4a1d7c0bb0936055c24a846911b609245c281cb11b21d9c31b858900110eb62f783d8874f0e9c1ec43a989fe140c29385050e2600521d3c59301a203843e481d901b217bc1d388db0b36234c5a983a907320eae19883a511b10ea60ec8b5307520de419883a505750ea627f8bc5052207641d58b2d04ae04d41d443ab88a62d0a1d4c015148a1c4c1ae815c84af1d6411582570492019c14243a781a203843e481d9076619f21aecb2d01420d721b1c22f05622362117c0d9045e05b21aec225010508be06c801b01c203443e68bc51ad905b6416801b111904c648e813112220ab41598784826305b4098883882db0acc48e4131826210f448e83ab07520ab4465819301e210bc59c41318262247435b869d045d04c60b68921075a0e9c0988917123a112c1ae83630a8a24642cd85fb0f6e1eec4b6875105660ac441c887715be1c0447e80530eed0d8e40982b110ee15cc15988fd189220e21aec91d0df2203a098c13106ba2462117c8cb05ba248a098c91d08960d8a051c3eb092213ac295841d014611cc008829101ca05c40988083045e0b0a1b1c91d0df2335a1aec35d123907962a181e486bb0d741d683a908960ac42ed852f10ed0d761ae89170aa6151c48e870111f90d761b1854f06b90d8e2a281e511fa15641aec6bd10ed079622481fd064a177c1d7836306ba07940f680df189d1e362a184291405028e27580a309cd14be1d382ad119609b40fa852f0c051af6158891c82db05b435e892282db247415688cb02da0b5c45847859196006c41c46f985ba0ab446546bd85ba232c156891c852b127c33d4089810602242bd8610823b18e408e418383060a52119c59b046501ce24c807288bb18e422e46bb8c721be2269c4d30d7506c626981b0896b134c25a44b389a612ca258c4d3096113be26986bc899f134c26740b989de02e2274c4e9017113b627680b889d713ac05c44e789ce02e2278c4f1017106b60d680b8835f06bc05c419d833a02e20cfc19f017106860d080b8892b125405c4493892602e2248c4910171115e22b80b887af0f5c05c44e189c202e21e9c3d301710f461e880b889c7138c05c44cb899602e2264c4c901710f361e680b8893b127405c44a5894a02e2251c4a301710f261e480b88d431a8405c44a1894202e20d2c1a5017106a60d480b88d731ae405c46b38d6602e2226c44d0171127e24f80b88d5b1ab405c46978d2e02e235bc6b701711a9635280b88897112c05c41ab835602e2354c6a901711a7634e80b88d631ac405c4449889202e22ddc5bb0c811dde1d483a7087e0d3222ac4550171060645188a11132224c34d81808e631c0419e409589be136c04a89ca8e3f03c438f43dd978a0f742f643b98772121c26f42318f2e08c236bc0e71a29190e3b6861d12ce11f228dc1250a3502e605c893a8c530e641c98366871f13fc185427184e210a42c740b981721dda176c3e10c52343205cc0b9124e006c17641c78c76123450481028173353405c838f089e207205cc785071e19fc15688d10f0621f405c86d7103902e60e38935055a23443c1887d0c7e02e2204c2d304da166c31c899712e61cd439b848f0f2e25c438885110fea2d44697438f838e24d42b18409056221f415688d105ba24fc32180b991361cc42cd88d10c7209b416b88ab01f60e3c6be8a7903ce1f441f680b90a56217c58f84750f610e3e0ec838e8c8724e466a8812881310243c682a911a1102644d81c7126a113c481887d0aae1954204833d0e6218e4156865311a20b7449f86bf1272166c16b88ab159a35f43218a7909e6073c52085128813113c19e8633052219541588642838f071c3c88563089e0cf4214855d056220143218409052218da3c8c1c7089e0ac440e887c8f1b0b743c1893e838f071c3c2c93f05ba0bb615688d0838f0ab446887830f0a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8631b8b570a651a7e22388448c8b0f0c30245e18912296a151c96b0ee60a8c1534327864e039c20f44af88de10260bb84ce87a7068427584f109960f4a1c8c4490d790e3621088110e960a7a1b9c4e90d0e13c20e0c5010d21060632d865d02ad05b631183e51ad60472075c6a10bc101ce35086be8077228c3ed80fb0fd212bc452803b0d6a22840c0869f111a05b43e8889910da0e4442680e501d622745c088ab051e25fc039863f058a0b0c09081c1142a075a075c7db01f600ec45181810d3e05b444c8391109a039444687d110da1ad445084090fd2064c257838d1126111c2ac805301d625fc47740eb81ca073c0ee81ed174225a400680eb100e0dca1c6c44f07190e463ed803b1146060434f888d0fa221b407d816d11321ad445087e9032612bc45282d30912249439987350e7625b44b8878f0cde27342c9859b1126227436e844f1a3e0cdc0fe84f307210606451803b0d6a12bc3f482ad09a5021621485310ef220142c285e680771f6c07d803b0fea05b201dc8a300761f6c04288a10fea223416e88a70302312435f40859146021454945f58cb217d459543b18aba1fca042c7e90fb6228c16e87d1114e0754436826d010a014c223855907621564136836e87631f6c3e8886d0fd2064c61440858fb61f4443688a30036226416e81d5114e1fa425788a50bde03ec44983b10e0222745c08084895f199425787f5111a0b743ed80fb02da226445188a713f630ec33c84970c8a16145f347f5855a228a3f6c1ff068631242ed844b10051fa645182ad0fb603ec451888d02da0b743e88899114e21b4225869d101e1fa44508181046b312411a47e98fda22943f4859b111a1f6c3e8886d169618e445182dd114e1a7407d816d1132112c407854503aa0b5c45587f5109a25fc25080e5039e108c53a830f0e0231645e888928feb0b4c4cb8af10e711fb6451888d05ba1f6c07d816d1132229c34e82948fd3228c44682dd114e1a743ed80fb02da226422587d110da22741d88d790bb517ee0fa859b0aaa19644668aa512da1e9423a87b70fd617ea3edcd5d114512be45188a5095e2ee235ac6b511451f4616e8783114d1f3e22a880c8d6b1a6c35a88a705ba223238dc2a911091bf619e853c8dcb16841ba45d386ba174a2a4c1190dc50ae627a85491871029615c82fd02d212d405246a78d72253a067c0cf125d06b624686e4823f1bf408f419f835a067c041462787da0ad21e9c3d301051876421801b125905fe362817e87d311241e884f0813b13e404e40f387d203cc21543f182b600a40ae40b381660fc2273c4e709b5143e0f782a517ae14ea151c627054610aa273c09309ad13463198538884f25642138a4c852f112c4ac849f068614243548297176e19dc1ca88a707d6328a213ca4f0d4e254c2138b0088c30acc2e24427914e061c13683bf0aa60acc4248053088e0d8c30284610eaa1e4c50f834f09ba143c2138be088c3111c029826d16c50d8e223805304da154c61442978896127c5db84f109ce0fac2684251817629e2111c297058a04ac04141bd92e21aec3cb81470b420d8c0ab871b037a094411141d181920c6c2308cc8837b1b1418281d1051607c40de41478d762d1c334861d0a22332418c846c81ff051c0a280c301fe05f41d7821486cb0d9416242118956126410847c796021f165468cb90cf517b60e98b04830f05ec3e282b3109217140c3886b094217b23e2c193189917b6225839d0b1617b41f687ac8f8307a42de8c3d0cfa32e4374841914a61d5c5b347bf8aba10a429c43c185b60f02048c04f01211ef60778219042a099c13781f101b230b41d747b18ae6203a3c8c2db18320b6409a478585a60b3c42e8899112e22d23bfc5dd16d6132c0d745fb8b9e2cc42fd8777896e0edc273449b893619ea3afc6c108aa1fea2dac4c90b691d6e18b83ae8eb3128c33b473f842629fc57940b18162226208dc119023611b2389c1e90bd11c2e3ae820b0c1d1c1621485e91922148a37cc1d50d191b861bc83810b8502c605888b5125e0ab416b88ce8dbf0d7417383a70a5e06140278a7b042d1b36249867a8d9315ac4c541af829e183a0d0c1a1035e020a058c0b10d92233c156892e8d930b7449941c985b20dd2058c92f051e2b3431f82ad119e0ac443d828f0d1a0b0c162822d0d9202c401188df0f8d02c60e4893118ee24a4346885d006602c405b829f0c6e073c15984f3038620ec35f892d0082323c4ba89248d93225c64080b100651b0622a833c8087124c251804281131ae40d781a101111af61f5849112b51a2608c80bd0285168e2b385a28b6b1594344431d863a1d140ab458981be1d5a204c2dd04da023c45341318262102201bc131006d14be098870a8a4f04c42da41b3826206ca271c1310d81062e098818a862b04c418a411d82620472236c13112c108160988204825b04c4096446382622fe2217c13119750c16098830482ff04c40bf4039826200e21fbc13115cd0ece0988a62875f04c42314195826206521d6c13117dd0eae09883f6875304c45c141978262065a1d3c13116910dd609889a8836f04c40db436382620dd21aec1310efd0ba6098875e84af04c4366422f82621b8203dc13100f508ae09886de835304c4538415782621d6a09ac1310d91043609882e881b304c451e404385ba) (q (ReplayFast.packedGroup 6 0xaac42241658c760f8430087b70f721dcc4b2897116820ff433480ab003e1b140c040f5890603d425f8a9d0ee61e1c0b284da826b02e42658cca80b707bc06781f504e2253c2ac890b11b223c42a28565085214e42bc85770a660cdc10481f103e600f40ff80f1080e1a940d083d3125e10e46a08a9d018e02fc3be86c50a9a04d4045805b0506337438943d38d4a1e34224839107a60e7c2b4440783de033c0fa8271129e1564078890b0a8a159421485390aee14cc19b8209087a10c42038a9d0c320f7c30f892f0f1a27642c9845b0de625c426a8d8d1981135623a8c950cd2255222dc107020a062405d886719822044661443183de033c0fa8271129e156421e80f1121623c42a28429041207c40f9803d0efa1b542a6810516be08bc4cf892f13b20f060f4803a85e316fc01d40cf83ea15940ff82f10aaa0f044a78501019e1a2c4a786a30575033e1e081f505e2155c48581ef0a8a15544a785010a76163c28186310aca1d34218892f019e26ec6608bad01f2119c0e04431878207d41788555129e14042b2868b078207d40f7854505e215544a7858f0a06033431986a30d2a23644aa8431059f0b3c169829f1156219c01d88df1aa110c61788555078219fc608894f0d2a255435188d903ea07bc2a285010a7610d419b88f103e600f416d8431054a2a72218c77d0eea1cf44b88c19040910be21c8d40878307d417885550aae0f041a4867f0412081c2188009085e1a745f486930566210c00d819301e210f44968a77089e1352218c55505d626e2217c33f08b618721e0c34912110bc60fa894305e22514349833f07820d2462d43c19252116c41f801b07810bc64a182f107830ab4469433f8e021afc62d42f18cca250c103854503ea07bc17883491282316c1e0833f089e10bc41f819308621cd439d89710f1e141c293886101ca14b42a8c075007514b62b285410846271429c857701f1149e244866f0bee10f426f45079286199426ac2cf007622ac5e280750dae1316313852a8863250c33287ff124a0b3c01d8861115601d41ee442f8566250a1e0c1f50e020cfe494832780360c9a180c01b107d0bc60fa83490d3a07d43e78c5a8583174c21841f792ee00ea0f3c5030615075e0f3803a81b307d42aa85ed012218e42cd8b4701b2099c2e885fc82ef006c058403f8c72166c2aa84f503ea25b4296830103ee135401f896b02ee0f040788527054e0a24455810d14ea085c0e781d3055a1c5453c8bb311ba289c05d842f020105de4b68adf0b9607d426a81d512d603c41538287051222ac54b86910d1628340bb81d684eb09d401d424f8b3617d2010cd3705ba21240ea884708ea008441f805105ae073c45582c1007505ae5ca803a80430b740ea803b03d20082028c8330fde18fc31c824f1086303435f88370aa207d40b5843b067e1cfc57980510b42166413287a913961e3c17884da849f18e4136859b0aaa29d438088370a16093c3dc43a5888e064c405437194f21b5c2638415014a08a413c84b5073e0e84124435392e2314a193c2b3107d0bf6159882880eb205c03a82dd03aa008616082d70041023e047882a80eb205c15680090bde134c31f82c1004201d426242c1851e29e4566838280eb0ab400482b31062236c40b84750582234c1a9807509322144168818906e2164c61888c9089e0c9c283856f01aa276427f82fc86e30acc41880090bce0e9446483390c9d01d615680750bce0dc41d2c50701aa0e921b8c2b318ea20c21a9c3eb00ea2f72160c817058218d4207829e85830ab446d80090b36197c23a86390cd21f743a887e30daa15542f784d30c7e0acc4188817104a21441688371119220842278327103a1e6c00784f309ea26442ad86a105220a4c1a982c0903b20744184825856620c400480e5073a258c3e48653064e107c53488c890430acc41888db0012166c32f84750c7219a43f186d510a212d4168837107322324007881d81760fea40bc2ad08ea073c0ef81e703b207a414e82990c8e194c0b48627083e0c3c1838d1d00420b5c00488db10e2234c2aa8c590b36197c31c89da82d305a41f6841f073212d431b84f31566008416b88510012236c43888d305a215542cd879a902b0acc418480b84da19ca0b4c16905fa12d2403c16905fa12c2401c4bf02ca13723fac19f0171129e2538ad68abb2b1401d40858ac6157404247e9890618ec33447db85ce0e9c1d78c228b3f0c4c32c859b166a19a4311859f0fb91c762ab8445062625943cb871d0fb505b60298557088a0c4c5c5834f0e9e25943cb871d02d91f6e0b683fc8c87062420585e089170c4c1f089650f2e28dc1fe8b6108fa031c05f848b0609154e1db84ec8a17166c54c442584fa00ea1b7c36306dd0dae21f80f1020a02ec20f842307be11d460b842a869b0a9404885ed01b10a862a98b4700a610fc0788105020e10fc029855305ca0b9c1b583c3012209bc621834d134a0d3c1508b090f6e1094285436b832e0dac09a4437886e0f8418983fd0c862cd2372c7a312e21eac39e848918320b6c33789df11d60b64372477f8b4e1dfa3d8c69b0f611f4624487d08f431e8401d47d1831a25ca3bcc5550d16172c2bc8c2715bd1d2e3d18b2915bd051e24189650f2e25c45818615028d1af60fa8c710bf512ee25d8bf68d6b0ff41f283e308d9) (ReplayFast.packedGroup 6 0xb5c16988ab10d600ec10883dc810b0794067842903ed00f601780fb03ea007c2b18015041207bc0ff85ef0aaa156406787bf010a0cdc0f982dd119203c401e88cf0872350405d80c510a20b8c454828f190233bc0088125142a0b1a0f9c8dd121e00f42e2402f803e00540178c4d05ba20520f2c95305ba0022067c94705ba234a017c01f005e07940fa81ff056e210c2aa8559107e20dc36e803d889e07f2017c1e5003e098416e802f10860adc004402f84c207940fa801f002a07cc0f7803d03fe155413880cf005e0adc41f402f8ac61efc2e582b7010a0cdc419883b07c200bc66f84bd086a211c3b989950f0e19843318b3705d20b9c2c6825708ea139a067c6b7056e20fc06785da84e3098416e8815003d098600f80151899079600f80150bde060c00482dd1899060e156801e819f07fc360845508961fec41b8557107d00be1f08659097a10d44ca401f802a255c0fa85450412007c4a18555129e155c485802f1afe00ec4ab82dd11b223c40f7803d05560a3c42281831aa2033c08586d7125e00dc4e3895482171f2c0f38a90819f1ebc13e83d10112184c2db85b912aa15a40678867021624bc24883e88217250c31c810a830700ec4ab82dd11b20aac422828f0f5e09f44a1818307a2184c2db85b912aa15a431c812f019e0b24433823d098e24bc085c48d018a042a0c1c03b12ae0b7446c82ab108a09f417d817b097a10f407881070de21dcc3f2842b0c3e060a017c01512ae007c4a18555129e0b7446c86b903de07d42a28557121600ec0f2802f10ce09c4104895705ba23641558845031210f4078840b133100be16e88d90f5e09f45e282610646005c2b4812911be1f2c034824b005e056200bc06f002e0344675401784fa28a40378bc50f9618240178bcb002e0562191c7af0b72181c2b4812916422024268426184fa0982138c6af12aa1ae413e84750912120c433892f04e20986002837f0c0e0982138cbc5187e162c28d87ca83cb00546bf895683b702ec072842f125d060e25e843d173e172c287410b81e210e45cb8aaa81e7124c2518568803f005410481f5003e060c4a785591216255c16e88d9007610a42a281e90a42177c155830f065224bc4228b890c760f8407884391b06294a067c1ab092a04a41f88364803f00544ab82dd11b2255451a801f002a255c16e88d90412253c2ac890b019e24bc085832903b612f467c82ab171203cc422829f01e2280405d8a3083b7255416e88d9033f1ac4366410b83ea2554214854506a21472079c95719fa0d146bf40cf92aa0e0464a808d966600ea00fc54503ea07bc00f808d085216c450180ce811b007c0fa894f0ab2242c031878c803f023400a895711e207d40f8803d125e042c31d84830306253c2ac84bd18420f8467c876b132610041fe8cdf01e6007c365418383ea04d6214854503ed042e00a895705ba23644aa810b146a253a085c95514be15140fa808d002a255c2ac890b0b76346c33e84b305c603d646f88aa811b00544ab81f5011a03d42ac890b00c60c2207ac2dd11b215144a786b90b6203d42b483cd084a184a07ac42906f6168c1e8882e811b15140fa81ef011a253c0f285b1019f1fcc1958567067a14ea046c55903ca242a00ac54503ea07bc0ff8565019e10a413885390aee03d44a785591216023400a892f08920e443c683250ad20e541cf83671912042c1b9401581ea005406781f50a8a15940f784290a7215dc2bc8271129e1564485808d003621140cf8457026a1a1c0c1856906460f24274839f0fe5060e0fa8565019e10a400a82d711560a3c22982c4826b006c4228135030615a209ac457033e0c8c1e4813506cd060e264868c811b07bc06780f503ea09c44a785591216060c4aa808d06a217a20c1c1f50a8a033c2b281ef085214e42bb801501ea060c2188271129e156410382090a66242c1e9892f066e076a046c1ef03ea033c07a85650a8a10a429c8577030602342b4845106a219da228c4690c6e07b45c444319ac22554203c9bd00750f4e1e98d61195e25521e9c3a3108a11440fe43a3832603c421e8a7686a316f401d418383ea07bc06780f504e2253c2ac890b002a0bac27781658ffa00ea07ac01503ea15940f78545019e10a4299833704e203d40b286930ca60acc0c1801b1086211c3848559106e076e0ed859306131c4c01d41db886a120c33782a51829060e0fa85650a8a0acc0f784290a6603d433f8209040e0cf40fe883b032607f465480f1087a1e1453b416583ea033c2b281ef0a8a10a4299801504e2176c39880b1188e006c4218559106e0d4402281e905320b5c0c188aa81eb1a7436085da80b7076c01d4015819e016c156801503ea15142b281ef085214e42bb85cb0a660cdc1388209040e07c40f9803d03fe0024462855911920c2457f8385064619042c9839f072a0e8c40a80f107a610cc22786c1119e120c07a8d4102ca267c1e2822e87a701140f68815056620340fe83670d3a0a744678aa902c20ec60a0885086130de43328337102a03c4184830f064a0d44467880d087218ec1f0869d153a120c60d8774861301141d881e90b8d00560fa85450aca07bc21485390aee14cc19b8209055a236c34989f1011a1cc42198aff0162205424d885101e2004e0628d408017005400580130611016e46c805b0507))) (q (ReplayFast.packedGroup 6 0x192c32682e30bf6312445580cf11920f042288521065202cc21a87c882af0ab405a88dd0086236c1588871100220540048157119e18ec15082b50866115446480f10fda014c2ac80cf09160c4c3ba86f30e9e2804083834f096e05ec2a942b5855a02d446e804311b60ac44388009056a28cc3e785fb019d0ad605a82ad11ba010c46d81570cae151415088cf0c760ac44388801102a0024464844500a61fb4067848b06261dd43a78a010eee0d3a150c2ad02ae233c05a88dd0086236c1588871102a11d419586570542151415a80ce865718ec0048455119210dc3f680ce854318ec00486bd101a2324222859e808719ec02183c90ae9055e15680b502ae0a5446d4157855a055c19588aa82af0ab446e8009056221c40d18851016a112c1a380cf02ae1f743cc87510fc61c5c36a85fb0e02232432b8545102a0a3c27482a1061e0ccc0168c590736073c64e824904520e0a150c0530c7200242cd86590896200446282a10d060daa1a3c6570a8a0ab41588871102a0ad62ed8a3303ea0eec46441578cb2112c05a859b0c7217ec37d866905a211d44558541051e13a431b810989ce189a05ac6a90d661adc0f283ed11560a3c08488dd11b6196405a88cf0896191c21d838b0c6e033c279859b0c72055c3348475086a14aa0abc2b110e2155414787dd0f32144c2738383193902d635486b70212236c46e865907da22ac15888711002231440a828f0d66079431d86510c8e02d42298a79193a0f4c06781d70b3615543e480a9056a19a43eb87dd12da1e644668c6f0a26165462c8b470d8a13cc311831902ae10e42608648856b11d424688511642149a05ac63b07e6237432c82b110e22004462881505660a3c05d8035053a2144587848d068e033c05a863709e610a42a785cf131a1eac3d186d50e2e25944b88a3f0cd2164c2cb86df0a4a0c3c4ee40b58c6202d467282b4868f19642cd81c6821304241f9846082131acc35b81e507da22ac15882dd111209b40ea86a912b223e40c3828f1266112c0d182b310d62124169899708760e2c39a87370e7218dc06787970dea1e9c279859b0c721554098879b0a22181402980bb068e042221dc6350876162e1e986270a3f075c14f443b8c6a0e0c27388ab07db1adc195439d8876147a0d1c44b03461284072839d0c6a0fb42118609053d16262e288ce83471284072844b083900ee0d1803a815b02b401d403d807a00ea085c10b0075005e00b803a86e30dc401d456b988200ea2b3cd67007515863e3803a835f06bc01d4187830e00ea2a6cd25007514b63bf803a83d707ac01d45298f8a00ea293cb77007514762c4803a8a37271c01d450f8d9200ea283c7c10075036e06d803a89d31b5c01d44e7959a00ea181c303007509de13b803a800b001401d44e58f5e00ea26dc781007513563d9803a89a3318401d43cf879e00ea1edc3db007512ee68e803a85df0bbc01d446b88d600ea1c5c38b0075128e62b803a8047008c01d449b8ac200ea0f0c1e10075124e6a4803a88d31dbc01d445b989600ea229cc8100751146529803a8877317401d439d873a00ea21acbc5007510c645e803a885f2e4401d441793d200ea205c8e100750c36186803a88132b2401d43f1906a00ea0a7c14f00750f76557803a87a71d5c01d43cd93a200ea033c06700750196032803a847f08fc01d423b847600ea112c225007508e611c803a84ff09fc01d422d845a00ea120c24100750f262d6803a874716ac01d423d847a00ea034c069007508a6114803a8493092401d4247848e00ea037c06f00750e562e0803a848b091401d424b849600ea1bfc5a7007507660ec803a83bf077c01d427b84f600ea1b9c94f125a0ab446b801b1a7506f642d81bc86d32d7c3ed4365817e2a1a1a2c9ef0075089e113803a8487090c01d41a38b1603941ce896303450cae16b89f6815b19e433d849301590c8e1e8856d0c250ade272803a84e712ec297407b80f609ca13ec417007509c61488b7084c30b14161818f141a102434842118d261aac42482dd1061081e354867b0d52081c104ca8d007502261e8853f0111081e24984a319b107de2c983c10a4507b60f68543144907a6374803a80eb16cc01d406d9a6e20c403688430ad60b74424869b03aa0b5c455828f007607a44c5805e80db1224418818d05a609b403a883b00da10cc22781f680eb0b4c0c682f50e6a25c401d84890cde164c39d878f12ca18ec5b789831a3222ac30f883703d232042b78aad0a4901b641882d3031a09b417a873512e200ec244866f0b2619940368207087620dc03a886e840f0b74407856f087620da0f1c2d30b3618e4103897280db20c40f1806d1085078e418818d05a6078c3f1873d05ea081e1368d3683c720c424482d30cde166c41f818d1a6e164c16e884903aa07fc136867305ea20dc39987390e761e342b78d1f013e25b43d3878f0a9e13cc19b81e30be214a2036c489031a0b7442481d50d3601b41b4880f102620fc415854509ea081c25b84db0d0a1e1a103c2dd10921a6c37c41f78ce620da0f9c3d500ba0d9a0c1c3d10fe9021635186be807b09f417d402f930e03c421c8104803f1d7c2ed4015830600bc07d81f5003e158c00a8209040e15140f7803d0012079416e85c50e9a02142ab890f181a362c22786b312b203ec2e282dd0746) (q (ReplayFast.packedGroup 6 0x754010863680671a4c33c89fb1876125c1e4809a804300cc16e81d5008618c40108451053e09a40e1403380860b740ea83830396039406a868d00660b2466d404385ba0754010801f0d36098466d4021803e010c33280510aa200841e080450826176a010c0430cca007c028855101b2008443084990956208c66940218086199400f80510aa20b740ea82b30042015c086826d01b20cfc0c98701170222ac14784e9086a0df425d836f10ad043606c801f00a2010c33285510d7e219424c84ab1046246a06cc0430cca007c028855105ba0754159802100ae0cfc0c986bf0e0211d409b82d3021a18e4056881b11da242416b844700a622ac06c828f09d210d41b886270c6e073c279896901fe144c13283110b321d9404a40ad8c7209b40a4405180860b740ea801f015a0b4c24482d711560a3c15884e9071610d4159862706fa0e0c31b80a30a56131c21084f3011e10cc32981cf061e1afc62d805101b203fc086c905074a250207fc6390a2d03660c6879d0f1e17644bc4051907e014441540ad815a035e21a8cda815b0b740ea80ad19b60a3c274837d056602fe46f8828815b0b740ea80a3003e010c332819300ae1e0c0568349017e003406a842105ae22ac1c58c5b005a1b3c42b886110ca0d8c136850a817f0b740ea80a30a560cf407381d7053e18cc02340ad85ba075431a80ab8c4e0e0c28f40a3889e14ac31a862707062d3a021c2d705ba0754455828f09d2139c31387f9008627ec61d84970135010e45584e9051e139c16e81d50706189c00f80430ca6154420e4043803e0b740ea82b3108e064c455838b128a0ac404787010d7e010c19f890d04da0dba021c9510cf619e41e48480807f25c43cb863909ea166c600810c803f0ab4021869d0566007c14a820702ee02b200fc0430d3a007c058844b014618fc01f88ab051e13a427386270a560df424e840a81471324051403f85ae010c34e801f01620ab446d82ad102a0ac443880430d3a00fc38088c900a6112c2ed81a310a2231433f880f0a8a03c421f80ab0de21bfc38687d7020e16bc082813f027a04e409d80bb017a02fc07f40ab80861a7401f8701067a0ab44648815087e03c4004844b0bb6234c2cd82b110e2014c0d188511002231433f880f0a8a18fc4b587290ee602ac3cf87c301ae02ec14e829b01ce035408281e70f921bcc37b86d101b2074c27388ab0512197c16882a703de08040e6853d0436172c15f85ff02320f0c0d9410d8512197c16886ed0ce20f7c57040d98b3618e45a38c59191e165410c831706221894311826704de10ac261816f0d8a152408640d78fc61e7c469800907a602fc62c830f14e6107c0eb8626817f0024469859b0c72073c64e829f11562f5432f82d1109d02ae1588871118a205436a87030e2e041c2d78105027e04f409c813b0176030c05e80ff193a06cc455403f855a0ac443888150896010c34e863f007e234c51987ed119100fe15682b110e22054004803f09ea0ab4004859b0c720ac443880430cfe1a74225880f0a8a18fc2fc8511039e0c3c539829b01ce03543e480ab0836124424e834a815718e41ef84e71156197c0ce401f85660ac415680430d3a18fc055801b0012236c438863b003e0f840788c491192115451980b5017e035c0818851006a0a7c0e785f9007f00fc3ca40d7807e1d9a05fc287051e119401340b981b20a9a00fc2ad003600242f782b110e2200446283f30566010c34e87cf003e232462d80b50626014c222863b00360f84078848b17321dd4379870f0e9e031405f80c71402041c1a781670786065c1d785c881570fcc15982b1055a010c41887ef106620ac423863b02ae02e421984550caa20dc06b80b501560d241b9843705ae12344558829006a29e2055c557062607d4686833913c22fcc3d184a715de168405589650f2e013408e40d785660ac4156883100861a7431f801f08d6035c1b980750aba10bc234850f092609dc01888af0c66017c09840d78bde035a05cc2b3055a20c4021869d0c7e19fc05c883f19ae035c2ed40b9808619fc34e81570566211c31d82b110560fcc05c83730f62204c41b81f502a222ac144865f05d9054653c80bb17e502e6021867f0d3a203c2a2863b05660ac441582ad1062166c13682d711560a3c53c80351052123416981e314c205ec1db84f10172132c0a882c482af0acc423863b056220ac41982ad10620fcc021869d0cfe073c1e081d703b202d43e680a902ae203c2a281a906e6166c1368a75101a20dc4f5879f0e2e084c10c82db08c506a634e867f0f62204c0f2883682af0acc423843308aa1b0432a883707c2055c24681a910510796686896f057106a616b80f482af0c4c0e7863b07e60ac41fe88f30eda0d241fc896706e613cc23e4131846e092205ac30111a5010e05a82b105660ab402182dd030e171444488490896068c407886b0a8a04c448781a903ca085c2ed80cf02ae0a5a10bc2dd10921d0c44441a9846a21220abc2d300a60b7447c826d0b36249416b89690e6e1ce445581cf03a61bd438887a704a2085c3028101078606a2098c04305ba02d415985c50896203c2a281a310d60fcc42482b11112075447c8187055a0d0c51987cf181a033c0f284f502620a544ac4043855a0ac405a88dd00122054438804311b6055c315862f0ac6) (ReplayFast.packedGroup 6 0xd4428848501ad01062088aaa8013062407d88cf0b120b743c1869b011e32a41b9848905a602b2000c2ad05660024007804107820002020c0b51251000653c88ab05ae0002011c84700da20a2004c001001e00246c482dd001e24cc058869b0a1232a40208c7706e6007c159883b170222ac53c83d3039e075c006802305a6237c42e402384da186c50c82310e690026000800900360ac46ab40098566007c02284830c7a002400d82dd03aa003c3f7883300ae0dcc34d82d711560a3c53c802300be073c414808b04fe063416986e500d620dc22083131a720eac523809d8f12196c16d83b9039101ae34d857307aa1fdc105861080470f4c147802311be003202bc01f008a120c1e9801b05ae22ac53c81d7001a02fc024c18d03c50116004801b05ba07541598847042200864fd8c3b0cf20f245658cd88013003c2304001801e007c00482b3102a231440088cf07a60ac44388021039e0f040eb80b50f9218f42aa804511b600043b387710eda25ac3f286d50e2e259c2ca804911ba0b9c03580570a2a2d442ce85f304e5012600788cf003e012440a4001801e233c15983c1016a007c40a800100931a4c01d4001815200242aa88cf0886231446e80490f2a1e7c4b582e50daa1c5c02b80010096031c1a6810480af02a42218801118a015a035c0a908862004462831b00af03c41b4404980121554467863d039e110c40088c50b2a015c024878b0f761fac035831901462d1c04e80a5036e11dc5e140a590020e9a04ec28b03e2155431e844304de0f140c880910c06137c38683f50139028e22186c308da10b40c883a680d718f42ca85151472145c2ce831509f21ad202bc31b018e28e2024c0090f4a23344c987110dea15540e788cf088623143de804900a623242ad803b0ca6344419b8cde808b007c0048815001e233c1e9802103ae1f2415983c1016a073c15888710c7a120c119877b0da6166c0548555088620041f08aab14020ff406384b9008a0c643ee830518d5011631e84430b36120c3358669018a197c07a88508043007c0048815001e233c158887107a6110c40088c5056629e4455829f05261f2400c8021016a18f42aa804511b6120c32f859b028e19a43c487dd135a1dac3cc8b0300a32d1c023c6c50751011657c803b8c7a19ec33c8475079234cc42880c500d500ce0fa80fc8043007c40a800f119e0f4c14f82930f9218cc15888710042236c2038651082d008601088c900a600242ac83bf0886120c31d8033061e0f845c540339192312402240218ade2892007c0570c7e19fc010801f007611d400780bb01ca10541568009102a161c051885106e2154446d82b1031222ac40788710a8a02ac46487011466234c01f874a801f0ab401982b107a600ec23a8021003e002440a88710146236c028804708a20a7c2c588d3039e075c20f800f0c7208cc3e4843311921e3c1df85e1197a2142023c021056221c440a803307a618cc31a841f001e232419e8c49008d014602b801f01461544010881506f60e0425a80a50c6a0142052c871001e232462488228147015c01080a480670ac41e9803b08ea015c010801f061e104c1568009102a21c42f78033053e0a4c3e480d9065e23244698c5b088e0efc029834f0e9e1e5c4b880a311b602963498679079231f2051c6390b36302a019c02100ae104c1568009081a0c3c31f801f039e0f043048cfb11a60a4c2aa80330aa2236c3808c590f2e1d2a01dc2ad014a033c18780570c7e0f4c05182b113f6008400f8009102a236c43888c9087a03c41df855900a6190c428834f0eaa1b54083817b007605841e0802c819f1f9c2c58420814b015c4fd8021003e02ec07380d501ca0a6c06782ad014a002440a88db0b0e21441588189091221c405588c90212234c31c83fb0de625c452584e711550426181895a815702ac4e640cf81ca02ec010801f0866113c1568009102a236c42888c9077e0ac40c485e110e202ae5d18a5080af015c067867b0ca602ac14d8bd48157015c067867b0c8e194c08480ab0a5504260108057019e19ec323856109a226440e580dd85c60b0c45540cf855a015c010849718fa037433c8647019e0f4c1488505081e18da067c0cf055a015c0108497095215843e482e30211033e01080570ac213a46bf4057855a015c04d81d903ae0f04010801f11ba002440a88db0b0e033c3e485ef09a6043423a8489083a1084428844f005a1b3c6bf410d887a18e4004824f0e021d4c46440578042007c02b897f14f20ab442880bb11ba188440a40d783120bcc4cc4057855a22ac4fb802185ba0084086895914aa222447c818703aa0bac159884900ae10cc227833d121e0b5c0788053189222ac08384e910321bcc37b80cf0f2e1b442ab82db01ae003405484c70caa073c4028be1042a13cc135875b01fd015e0a5802105ba0b5c45584e900ae131c27387ac80af13a402b802105ba295400f810d03aa0bac1e081d9001a14ac06a84bb02d1015e31a8056821b008416e82eb0a0e033c3328529084e243c22780d9021a035406b87ac823b10d4455410d85ba00841758507019e19942948427121e113c06c81d50c2e0f4c00680a309520b5c084c40b1155036607381d7142100860a580208137075c0ec86268043008402bc04319b50146072858a808713a4084402185ba)))) (q (q (ReplayFast.packedGroup 6 0xf2c042856911b2013c345403d800a004c280854503fe004400a801f007a07cc2b2805900f301e4348408785ae236203cc3f30a0217bc33f84b70d7e30443518cf9099e236404389a103f61e1c0dd853a80b3001404288d90d7e013e00283f30a0217bc2b2867f0a8a304467c8691031a123431d84b7095e13344d0890101061e1c32f877311562ff414782cb066e096c29d403d8a0217bc2b2867f061e021446c86bf182200e624683f319f22a7c3c48ad31341007e0098005003e021446c401f8a8a00140098015019a26ec4978501026e19942b2801f002e00e41908609130a12d4233869080732f3c21183eb0c4e12d402c8628803f24bc4dd80cd07a204c409c8cc50fe1005600280130a8a140c2c781bf002a24bc15588d9002f0b5c5d888aa802b061c00980050022136c4a185450a06163c0fc80150b26143400b8263029e00e40988457003d00e624683f319f2063454f88fe802f0d1466d4015800a123431d83f3036a207c478866f0fc61f7439e876b002a098c10680bf19f21e4428c800f0b49005617587d10275004e00880050aca207c4788545129e15544a18429055623641368013036a07745fa89ff0a4224bc2c9830f0c7612344b980b500d61dac1ef840505b20304064817e80270aac46c894f0aaa250c06682d708a622aa008c2d3030d00160a8800111b20a0c0088001128615544a7854b02a223640ab8013051e00542728b21084a33142b48005002d00560008151013e00440ab89430a9615544a78015125e236404780fd0d72022401e40139afe026a008c0010022342426d81688023027c2a280790002005409a818b03fe211408f842903da2e24497809b002233f43e5829f161e004c19b853b038a0372009c0f10872207c4788a9d03b61df4027804b0e4e31fc3ed4011908a03c421c809b11e207fc008803903f614ec19b8a9d0efa1c9c17182a711560b9c17280128073211412680f10872026c47881ff0292071429d8337153a1df439382e3054e22ac173801391be00e4009808e829310a40f68b8901ba026a08fc42903da0524040825f04ba096408f83c112c60f3208fcb8919fa047a0a4c5eb0b0a0c2209ac07909b5047e56887ca80f300042a7894f00ea026c2a7894f02a20f642a2809f026a346c4ff82ab108a28d44aa892f103e01e40a482d104fa02cc455407981520b8c455807911be023a03cc659090618ec33687e10f1e1f8c17387030daa110c0c480c508f62d3403c811f074d052657b827c826b01d435c84250645027e000809f0a96250c2a28135064a153c0b5894e813f00040c58135029211240a888d90a8a07fc0c1894f0aaa250c0fe809e829305240c5c1510002061e15588d88293061c0cb8001108a064c0c5895502a2236409a809b0a8a05243c387890fca25c42128659173e172c30683cb0ad215fc25e84d5128618e42f788f103220f9c2ea85a11969052621e84bd180e023c0a4856909ca35fa0a4c321029106462128191087a12f456c4191887a12f432c881f11e21dcc4c987870fd62d945cf85cb0c1a0edc1e584dd09ae200c2b4819108f2121c2bf8374832f00040c98cc5030f026c6bf809b051e061a0c9c001026a253c2aa81771285062e00081350316253c2aa894306a21e320c5c15100022364357836c81af122425e843d01e2035c60380c3017a1e1c3c9896b0daa0da20c3c2e3115610d416284e906ed060e22486b901120f441f48491084a29aa0bbc3c10bbd04d609a800102d105be1d181ea82d3242c2ac894e826b055c0008d090269059e0e2859082af000448585571285054616e809a829312ac0378bca828f1264047413f834a012209dc0011a0201ce039809a827312444e24131800217bc35c8d011821043600086130c1e157c2bd4109800215a207ac00111b103ae356851a81cb000468040cb81ca023a01ac325072200d2063c001110902fe1e880ea816b1cdc3ee82d905b6062a052c4a1011d028e0d5808e813b0a3c1e98a7906ee08f4164409b8002255a047c00110cd01b635c81a1007901ae1488cb0801b0354073800c80bf0b5439682e880af18cc2914049886a032c547849a808b026c14e841e807702f4543403580b60ada018c0e703d618cc228402385260354228402197be280200fc4cb0305003e1f280c1080100261e083510a450006156800f001202c4000801f006a008440a88510046050446d40238042002400f8815001e02c4203803b11a5008600780090162006c01082b31086116c00780090162006c000803500420acc16e81d510860ac4415801f1052063441987ef0b8a02ec423863b05a60a6c011883f05ae1b94455805f011609fc035883708820eac0d6866701390086159803105ba075400780090162006c2e28021108d00c600780090162000401a8031001e0024058801b05f900c6332801f001e0024058801b000200d401883270566008a018c48300360acc02440098002003c00f82b3055a0114349869b06e6002441d8815108e00d424188290046012441f4009808a1a4c007869b06e60ab4328864700020a6c14e82b1003e015c49888cf10f6002416b88ab086a02cc1be4009919e00c4070885d00121224169892512521cd41a9852480af011434982ad0002007c00d80350762236a022c00f05660ab400080bb003e171446e8589102a) (q (ReplayFast.packedGroup 6 0x2c40b4815e815b0004056410986fe0e7c248810882db036c0b5c1a105f5057e2c9800112aa22ac168815e803b0e7c0008139003905a61cf828f00022acc2b441618c5e0714161415f92aa015432c809c815b23c440f894312162214056805482bb0334088415b819a03040acc0b7022105562818ac282a710fc5454151822a128a0a7c6370faa0b120a6c45901d21bf209bc137036101c609b8070811f0564047414982ba023a0a2c15f011d04fe0ad808e827712940474139892a023a09ac19b011d019e033808e80d301a404740e381c6023a070c0e1011d04c60aa808e825f069c047412d895a023a069c0d3011d0346068808e80df01bc047412b8956023a094c129011d049e0a9808e8247048c04741218242023a092c14d011d047e093808e822b0494047409b8d22026a089c68d01350446345809a821f1a3c04d40fd8996026a07bc6a5013503a62bb809a81bf133404d40dd8af2026a06dc5e301350336280809a81931a1c04d40c18d46026a05fc699013502de2b2809a807f151c01f40b580020aea056c63d02d9029e31c871c814318e4605409f8c7208ca04ec43914cd026617f831c80b7016c1ce4093885207b203bc44500ed02260008d44810f13f40b7408580023312021c28f008501fe0008d52800b0004002407981320e5a030c5a919ed016624780e880af132404d405580022112027c00111e10136254854c80731a5c04d4017802e253c0b4854f02ed005e2a284db02d60c94684400f800224ba002c017000a24bc06f851d00720f04228800f00c6015a01cc005125e037c01c844d007a013424f8954809b005c002892f0072037c226803d093a15a4250808f128601241558d01013623644db866505a601344a78c650aaa0b5c3cd88ab09ea0a3c201404d8556340404d8017000a24bc01c80df089a00f424e856911b23314098814b0bba113406f804901b60a7c61783d10a5a0f7431582390b21012631a858a807b10745ea858a80730aac46c8cdb002e00144978bb11aa600e44aa83db0cfa12a4205403985562364680809b000a24bc5d88d5311be023c0c680f7051e010c4a1801701be26dc40f88f10cca18e41678489015a1b944a7814f007210744dd84cf121634342b281c08073237c147804301be12d41cc839307420fc420f8227022604540538222802f001449782ab11b200e400b82d705322acc455403985562364002892f01be0de41f58421083a26ec28e800f0666075c00b400f80460cbc3e540058556236466d803d128626dc00782ab1a02026c177894f0aaa2364136800507b6164c1f982af051e036c04e80cd021e04446a28229059209e4238867b0fa61a5c1af83411636270c485400f800a013c455828f001e253c6628a97086a036c1bb400f807a250c4db800f0a96255402780391155003e02788ab12aa001401e8943055634044db800f0022155401cc0550071004604d894f182216d4662400f8556340404d8565009e22ac1478955000a164c1f9803d19e6250c46c89b7009a0b4c0478011129e1b84277826d0ef206640078048809b23644aa80790b26340404d881f11e219bc3f1873d009a197432d80590022253a02cc26d0aaa0ecc1de8194809b25542c988d91a02026c2b28011129e13bc136855516522e9a008c5650a02283466240058556236466d80390532001411d82c2800b00e46a988df011e00f44a189b7010a2554008854b000a055a008c039010a255402a894f055634046a98059048e089c111808b00f2236414e8299059e237c04782bd0152073c1f9803d19e6250c15789b7103e23c40268265002221540bd82db040a08ac54b87e30fba1b6c08b812f0e061dac3cc8145081607441c280608023250c40f88f112160c4c03f818d0882273c1d587350f12196c16d83b9002101fe4a7807f0112026a026c94f00fe0fcc67989430136207c478808710aa242c026818d011330441eb81af0c26157c280404d862625cc17a89690b421cd4026879712e2216c096408782f60bd439a89650f2e25c40e881bc80ab01e415588d9053a0a641678d5311be023c0e783f3007a33cc4a189b7103e23c407d826d0b36298416d82d9016a02b4049822b0e221e6436c821918de27ac02a408580b2091c11382ab1a02026c01c8d5311be023c14c81d7039e0fcc01e894311b20abc33c867d0d2e0bbc19a894f041e242c54b8ab3016e04ac205808319960e4c05381131a7e0d9c1af84fb0aca341202cc039053208e416140398072016203cc48308ea123409f808e80b30aac02c405d84962cb412a8285046e02841bd8381194212ca02cc0871155013e1558086807b0aac46c8cdb078200e653c84350199007e14482bf05be088200ac161011d004e14486ee8023291c60c819504ca0dd2007c39f0961001600285650022004c280801f007a115c007808511b200e4187805900ba1afc0028013010a236400f80150a0200442b2854503fe013a007c03d08ae10cc00f8015000a004c2808011068615942a281ff06aa1afc35188d9001e013e0278078801f001435188d9031a0f84246863b0a0217bc40f88f10a8a022c13f860d0b2619bc3ec87dd0fbe1f843b5878f07fa100400789a112ba0e1c06484bf09c60f1c32d87630ec21d14362822b063e13e410e82530dd5016600285010aca15142f2836107aa) (ReplayFast.packedGroup 6 0x12c041408b800224bc06582890cbe15542cd88f10c7202043348475019e0c3c0ac408183ea1f5c3f187dd0fbe25ac38b87990f4e02e203dc65f0aaa166c31c848308861fa402f87dd0f121dac3cc89ad00a32c0c637805080b30034000894f018202840068001129e03042128167002202bc02a81170242036c092892f05f6062440f80fb05d613d40fa805907a6043c09b808b0102025c03d88ab152e05bc2748a790b961f2c1bb81cf15be02a420587ab0f460e1421e80f118921b543938797176a0a9c07f828b0e8101ee31c82bd08620b8416f81cf00f6095c50d8a750f6a1c342cc896d0bae2b7a087c17302e20444316862f00fe0a7a02cc0011b0a0a7408e80011b0a06d405d81f50312122440f88f101f618e4168865f00b22b7c2e5810f096e05d409b80970496164c33887d7087a03c415140598cbe0b4431c87ab0f461c0c38b8971028601642f686710b32046a092c0db00aa02bc0a08010822305d408940db801a00044a780c1084a045c0ff8125125e032c02482fb026a04bc04180db0222183c305815d0abe0d6c1ac841e824b00044a7800d0182109417d8135025e020c06d8131024a0446087808508ce11bc08881450c5e090414f4125801a00044a780c1002202bc02a8125084a0bec09a812f0106036c08784b702f6120c30783b709b22e943c3413180020a7457b8131044a090a0aec15b0019056614484f503ea144438f8794824b015421e801080bf18e43cb8d5900bd038e09282c6819b038c3e540c98192037407480830ad2051c066415392e21e5c31c82cc824300340b3854b02b502f613d830d04ea048411180bd011d02be00080af12a9009613d812f004902be08b800d017e307c33d820900020044057856900aa040405884670066046605b8112822f0034063c2a9018d043605b845901d214e2080c20913ce19ea076c0b70a0618da066c12308e502f603487ca815f00041e740a1816e057204ec6390c2a137c35d81690141026627984f5016e18da025c0dd02b10046008800d01ee067c00083db0cf1011634080148023004401fc2a90019009e05182fa803f02dc0748110802301540008955110a02740c7800d01ee059c0af88ab051203c400f85930b363194008842503ea00f415383d10e161c8a00fc0f1001a057c455865f05a20a2444281670c72007c00884f503ea152c01e8027054e11241ef87210f2e25c42888c050ce10046006894f084a03dc06680110306043a00fc0f1001a057c4558289110a059c00f81f5007a0a9c224803f0e4100f6624890a803f22140b38555001a057c455865f05a20a2431c881f11e20fcc07b80f1003e0d0c22480d9171203b45a380450ce211d423f848f0a8200f426280bb053a012c0e98099015e1bc408087210e560afc10d81cd03f202f2080c0f101ee0a9c101810102f60632057c28912d61ca415386c7057d026608c811b0e822db2025c0f10aaa18e462c8c8f0b2a188c1ae80990e8e012c19d80af0de21c340808b5102fa14ba057c0f10ee60b8416040458c7203b45c480fb01e2057c455865f05a20a2447887d70fc625ac39486d5054e07bc02281cf03a6080c14f80bb01aa361408081e7039a061410d8b270365011607b855502be22ac32f863918b2323c18784f3008a0a7c6c280af039a086c11282bf0342045c17d830d01fa05e2076cb8901ee03c40af88ab0cbe0b4414487950f3225ac3ee82a70ce207bc23a8541007a131414e81cd044a02f60d0818c803f003407880b70bde057c455865f05a20a2444281670c7223c4485857d00a6043400f81cf03a60cf405e8671015a1bc44b582a703de14cc31985031b0a0a7a05ec7e30daa1f5c4b5805301e2054c21f85af017a06ca00fc6390aaa2d1c0298289103e23c462c8c8f0b2a0c3c18883170c46046c00f847508fe033c1fb80bb01da1b8c0b5c6f302a5007e08d86230cbe0b4414486390ce211743eb87dd0e1e1ca410a801f054a02f4373410d8f3e1e6436a87dd0ce202b60788153087e1c1a04ec18f00022554497805501f6123400680f702be22ac04e859318ca109405683d102da183a056c00d084a03dc05683b7021a05aa04ec65f05a20274497415f81ee0a3c0af81a100da0bec0c5817e831f0034051810900aa003407b8001016225540bb88ab0512197c4428cf3001a059c1f080f1004e02dc05180f705f60c3407e8112831b0bec18680fd09d500360c780f5031a0b5c00688aa80e30a3c038418f81ea003c00dc01b00ab001402a405f92e2017c337418d800a02d20a6c0b7029901c60af80710105017e4b887970c72028433486bb0632197432f805e804b019c00a808f025204542588409004a08a4403418b81fa0c320c3c23f058d060e17d84e10c1d05fe08782c30226063c05b415f851e1e82084c0cb02be02940678449021105de14787a100e20c34041812f05f505be257810e80df04ac037801480e30484162402b848e0914015807082cf00044a14065816e03a40b3853c804b01941cf8393004a092a0b4c38701310036006856682bf032c052803c801b10d40064109805a0052075c419186d007615586b9003a0424058401d80ea057c075859308ea000402a8943121615c4189879d0da60ffc062801c81d70dfc1cf80010ad203ac09c415f8002322c02a40eb81d60aac0ad86b90212))) (q (q (ReplayFast.packedGroup 6 0x54034808b010e0024046800f00de0e64075833104920f4c027800700b901d60458679002a021c03782f700e901ae0ef806a80cb01a41e48064812b053402f810c812701a42998b9b0a610056000801501262552048c0bf01050206045808101220022049c08700d2022c04080370123022c011867d060e10641e9401591e219940008014801b0e3c006406180c2003200bc017001900c6018800c8047008c0064035806a0032004c0090019023e228800c811b0594006408b86a20032043c3c1001902160f0800c8107101c006406380c60032040c1eb0019016e02d800c80ff07a4006407d83ee0032007c08d0019000e007800280f7024c00640758ad60032038c391001901be382800c80db0c24006406b87de0032034c4290019019e26d800c80bf150c006405999120032028c46b0019013e229800c809b1484006404b8ada0032024c32900190106178800c806f148c006402b89fe0032012c07500190066192800c802b01544aa801511b2052c00680e5016e0f0414f8d8501ce0c0c03540158e360044012815b129e005400683c1003236140738303052203b200ac00d091206241e085df121602ac05d8014804b004401280191b0a10d46bf4019801a09c401184510f9600c45b9849100c5005600680fb0d3e09c421484db0046114c4a787cb11560efc19782d103ee30aa008c00d019609c401184510f96021c5b980110081003e284800d809e00ac0078001001a00544aa82e3115613a41478a970586013421a8377045a15a200ac00d00aa0004072871b00320054012c81f01ad005600680e5001a005401b82e3025a22ac000867d086a0f6c0128129030e0512020c1470ad100560068037000201244a780151afe04bc09a808301960f4c00084e90082089c3e58085023e0b1a024c00d0bde00546bf8135025e020c0658049051e01045ac807c802b00346bf80cb00de0f4c00084e9051e00543e5814702a215a2020c135025e0c34041822701c6091a01bc00f00570004015805502ce00640068189018a121431e80408057003416e80f5006e2554015804b05f20402025c28f0112344c00a815113cd00de0008019001a007640f88f1000a00dc4224019803a003c0028001001a0b7407a8019014600ac1478089002a04ec09c8569045a10d40a884a3017a01fc0938242802b005409f8069022a00ee21a87ca805735fc0064019800200ec00c884500560034021c659038d00ae062800d091a199416e80f502ce164c2cd8c6500e21094021890b005604cc3d1404382ce207c4788053014e05aa01dc00d05ba03d400089550d620824079867a805b075c070829e80570f4430786130b962b7c29f401d801a03940068d7f00020074224828f0056124424e8569045a0b0a015c435008d00760068d7f000201b4028803b129e1094038801903fe00b4248849d003a15a411684e500ce00aa016c4e9051e010c000806d00a200ec4a7890b00aa00640ff802d01aa361414e8c49021605840aa403b801a35fc02a8001057a010c274803b009630ba01dc019001a242c029881f11e2055c0b38639086603c402f8105020e02b401d85af018604f40be872f075e1f5c4b5805880bf00340b3859b0cb218e437986f70daa0b943cb89710f4e0b9c5a3866900be08bc247847f0e320d742e6821f09ee160a038c6b70d4d01b600089550d620a52016c0cf005a0124212828f071a091c113806c80cf0f5c2af861280bf09bc3224059854e0a343ed405181460422023c0d90989009606980cc8033003416e80c701e90046065812b065a033a006c01100aa00340c480af091201640b3859b000223c408b8639028224bc01280b700a201241e9801911560a3c54b84e90ff229e41bb81cf00be15a404f8799070a1dec3c787dd139a19a4485861f030203e43a4841f067610cc6344019800224bc0248189091215542cd881f11e218e41688a4b0fc61f743ef87030f321e9c3448b470cea017c14f8b890032011a02fc1cf053202646474051831212242aa859b017602ac21e83fb0de61bd43cb897102a61e2c0e9809c804b00040b38011015e015408b8059001a050449781890912166c40f88f10c720094455805114da0a3c54b84e9053e0f4c11681cf06ee17e453a809f0ad21e64133878f070a1f7421e86bb01290146000804b886a3612012c63905120204525400d80b2045c02a800d000202bc008816700960094497404b819601ec00080cb001a012c17c806f05ee01241e98167002202bc02a811700b201c405b85ef0cca014404d80dd019203a411b80670b86091a028c0cb00de012400080510ad2116431b829317120ed4034808e80a3051c237813e804b19941f9805111560224012405185d615542cd848300be1e244d680010886207c47886390cbe1fa43ee876b0f320142038c00100e224bc04580cb115601ee53c8a97022a01fa038c1f509ea15542cd800111e2199417583f30906017c39087a30e1e17b4048807b012e22ac012c02500e1025e2cd865f051202043f4407b83ea31fc00088f115ee02240da88ab075a06ca025c0590002207c478811700aa003405782eb0022059c0bb88ab00f624bc06580490116007c02582fb00de0c342b48123028e037c239404b82ce0044057800d00aa045c02c800102ee22ac17588f1103e01ec0458135025e) (ReplayFast.packedGroup 5 0xc0058009001e005407b80b1108a001c2f780171156040c3b382a912d622140fa897a802f03dc147802102fd00560078845125e001c00180090552221408180f10a6e1d9a008c08714f20bdc1258345005202cc3e54007801e002c0038372801f002c03880190022127400740118016112401a8046801f01fc2b4400b800200144aa8009001621140a0892e80170aa40048845110a000c47880f103ea10f40c4801709120d0c00788ab05a20a2400582a70e421c8c39289710eba289c3c7866f131e2d7c2f0895d071216042f884e2801f008c274803a8017292c144828080130004155800b12aa2114001871b03ea0054497863b010e002400888ab05120b8c0078475027203c41f0843900c60a9c01b87690e41005622480a501960162007c0f70146003c00e84ed06b60d5c02640078096001a005c2ab0016255438d8003108a07d40048027002222ac32f8289002a0f4c3e5804900fa1fa438f87d6802b000c00488ab051207d405d80150e3e1d9a00ac4830c762aaa008c0270c6600ac016830a8017004449740038002000c017800b0072014400a83db0ad201ac02b40158072007a005c00b11b2005400d892e801700144aa8845001600544978043004312dc0108102803f02dc012400b800600bc07b80b700a6002c020813b003e15a2020c003005e010405180f700e60054021845f09e201e402281488017000c01782a90015014e07b8024808700bc00180f7023100be0018d01009e00146bf884500b622144aa8015125e01a402e890b00121234017830f00fa010a017c0c5088a014c01783fe80bb211400489550cb2005449781c70b2601b202dc2a91a01015e03280950a6a03a408681c500c101461ca8758809f1ac40414041816e0054034828f029d009e14980d1011d002e02f80f7016e01a4005805b004b015c089400b80da010402f8069010e0134028807b016e024c1838b7f0015007605180f709d6003e07b80fd061a009a003c6b907a2109401286128007000c007801d0122001a00ec0850005004e05f8100801f000c03a8d0080070054497800300362362001c9550552003c4428015125e18ec24188f1103e01540338443129e0074485805313ae156400488ab0cbe013c3f187dd0fc21b5438b876b0f1e03bc1b28077135a0ebc10a800303720f84009404f8cbe0efc2ac80530886021c31d8483002a01a43f48a3f0b26165c03e806f061e092c1a78b8b061a1d441f181630f160d7416f89ad045d00760438055016e0054497806900be01ec036804d1712164c031830f053e2dfc05d87cb16f610d4232400f92aa005400e892e80130224027400780ce)) (q (ReplayFast.packedGroup 1 0xf400082ab000e013c0018007108a0024497800b00260aa401988848017001c0458083002235fa004c0070116020401180310019001e1568955000a) (ReplayFast.packedGroup 0 0xa000401f80b48003031c00080550006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h31 h43 h60 h64 h90 h92 h94 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u43 (R u27 Z3015 27) 43) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3909,(R u1 Z6 1),(R u1 Z6 1)⟩,Z971,Z2140,(R Z2883 u64 64)⟩,⟨⟨(R u71 Z321 71),Z3994,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,Z2340,(R u31 Z3226 31)⟩,⟨⟨(R Z567 u28 28),Z4105,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3452⟩,⟨Z764,(R u101 Z1901 101),(R u37 Z2703 37),Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3934 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1046 u5 5) u22 22),(R Z2168 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z368 71),(R Z4013 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u31 (R u27 Z1352 27) 31),Z2368,Z3298⟩,⟨⟨Z628,Z4128,Z628,Z628⟩,Z1749,(R Z2591 u122 122),Z3574⟩,⟨Z794,(R u101 Z1940 101),Z2770,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1121,Z2234,(R u121 Z3027 121)⟩,⟨⟨Z447,Z4063,Z447,Z447⟩,Z1490,(R u43 Z2394 43),Z3318⟩,⟨⟨Z674,Z4154,Z674,Z674⟩,(R Z1817 u107 107),Z2645,Z3632⟩,⟨(R u65 Z843 65),Z2029,Z2799,Z3831⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3974,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1177 u95 95),(R u37 Z2278 37),(R u57 Z3116 57)⟩,⟨⟨(R u90 Z483 90),Z4083,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u31 (R u27 Z1565 27) 31),Z2470,Z3384⟩,⟨(R Z704 u94 94),Z1867,Z2677,Z3689⟩,⟨Z903,(R u57 (R u43 Z2067 43) 57),Z2839,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z2145,Z2906⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3998,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2345,(R Z3258 u125 125)⟩,⟨⟨(R Z572 u28 28),Z4110,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u101 (R u65 Z1698 65) 101),Z2541,Z3488⟩,⟨Z771,(R u37 Z1908 37),(R u101 Z2736 101),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3939,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,(R (R u43 Z2191 43) u59 59),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z387,Z4050,Z387,Z387⟩,(R u92 (R u90 Z1431 90) 92),Z2372,Z3302⟩,⟨⟨Z635,Z4134,Z635,Z635⟩,Z1754,(R Z2615 u59 59),Z3589⟩,⟨Z799,(R u37 (R u7 Z1971 7) 37),Z2784,Z3791⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,(R Z1127 u94 94),Z2260,Z3086⟩,⟨⟨Z458,Z4067,Z458,Z458⟩,(R (R Z1498 u94 94) u125 125),Z2411,Z3325⟩,⟨⟨Z678,(R Z4159 u60 60),Z678,Z678⟩,Z1839,Z2650,Z3645⟩,⟨(R u65 Z853 65),Z2048,Z2805,Z3837⟩⟩,⟨⟨⟨Z290,Z3978,Z290,Z290⟩,Z1191,(R u101 Z2307 101),(R Z3179 u64 64)⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,(R u31 Z1577 31),Z2483,Z3390⟩,⟨(R u31 (R u7 Z719 7) 31),(R u37 Z1873 37),Z2682,Z3708⟩,⟨(R u90 Z908 90),(R u57 (R u43 Z2080 43) 57),Z2855,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z991 u28 28),Z2152,Z2910⟩,⟨⟨(R u7 Z342 7),(R Z4004 u22 22),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 (R u90 Z1270 90) 121),Z2356,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R u92 Z588 92),Z4114,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1724,Z2562,Z3510⟩,⟨Z776,(R u101 Z1932 101),(R Z2748 u125 125),Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3945,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1064,(R (R u43 Z2196 43) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z418 65),Z4054,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u90 Z1435 90) 92),Z2376,Z3306⟩,⟨⟨(R Z646 u69 69),Z4138,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1760,Z2621,Z3613⟩,⟨Z806,(R u101 (R u71 Z1997 71) 101),Z2791,Z3820⟩⟩,⟨⟨⟨Z160,Z3965,Z160,Z160⟩,(R u31 (R u7 Z1143 7) 31),Z2264,(R u92 Z3096 92)⟩,⟨⟨(R u90 Z472 90),Z4072,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1510,(R Z2434 u107 107),Z3335⟩,⟨⟨Z685,Z4163,Z685,Z685⟩,Z1846,Z2657,Z3654⟩,⟨Z868,Z2054,Z2813,Z3861⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3984,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1202,(R u101 Z2320 101),Z3183⟩,⟨⟨(R u43 (R u27 Z503 27) 43),(R Z4097 u60 60),(R u43 (R u27 Z503 27) 43),(R u43 (R u27 Z503 27) 43)⟩,(R u31 Z1614 31),Z2487,Z3432⟩,⟨(R u71 Z733 71),(R u37 Z1880 37),Z2689,Z3715⟩,⟨(R u27 Z919 27),(R Z2112 u107 107),Z2862,Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3930,Z35,Z35⟩,(R Z996 u28 28),Z2161,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z364 71),(R Z4008 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u92 (R u90 Z1316 90) 92),Z2362,Z3294⟩,⟨⟨Z605,Z4124,Z605,Z605⟩,Z1729,Z2566,Z3519⟩,⟨Z785,(R u101 Z1936 101),Z2758,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1103,(R u43 Z2227 43),(R u57 Z2951 57)⟩,⟨⟨Z436,Z4059,Z436,Z436⟩,(R u92 Z1440 92),(R u43 Z2383 43),Z3310⟩,⟨⟨Z653,Z4149,Z653,Z653⟩,(R u43 Z1773 43),Z2641,Z3617⟩,⟨(R u1 Z821 1),Z2022,Z2795,Z3827⟩⟩,⟨⟨⟨Z182,Z3969,Z182,Z182⟩,(R u71 Z1165 71),Z2268,(R u57 Z3106 57)⟩,⟨⟨(R u90 Z478 90),(R Z4076 u60 60),(R u90 Z478 90),(R u90 Z478 90)⟩,(R u31 (R u27 Z1558 27) 31),Z2457,Z3351⟩,⟨⟨(R Z699 u94 94),Z4167,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1856,Z2666,Z3663⟩,⟨(R u90 Z895 90),Z2059,Z2832,Z3874⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3989,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1217,Z2332,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4101,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,(R u92 Z1651 92),(R u57 Z2497 57),Z3437⟩,⟨(R Z754 u95 95),(R u101 Z1891 101),Z2695,Z3721⟩,⟨Z956,Z2135,Z2875,(R Z3901 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z973,Z2141,(R Z2884 u64 64)⟩,⟨⟨(R u71 Z327 71),Z3995,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1231,Z2341,(R u31 Z3231 31)⟩,⟨⟨(R Z569 u28 28),Z4107,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3458⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),Z2722,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3936,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1047 u5 5) u22 22),(R Z2169 u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4014 u22 22) u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u31 (R u27 Z1353 27) 31),Z2369,Z3299⟩,⟨⟨Z629,Z4130,Z629,Z629⟩,Z1750,(R Z2592 u122 122),Z3577⟩,⟨Z795,(R u101 Z1941 101),Z2780,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u94 94),Z2236,(R u121 Z3036 121)⟩,⟨⟨Z451,Z4064,Z451,Z451⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u43 Z2395 43),Z3319⟩,⟨⟨Z675,(R Z4155 u60 60),Z675,Z675⟩,Z1818,Z2646,Z3633⟩,⟨(R u65 Z847 65),Z2030,Z2800,Z3832⟩⟩,⟨⟨⟨Z284,Z3975,Z284,Z284⟩,Z1182,(R u37 Z2285 37),(R u57 Z3117 57)⟩,⟨⟨Z484,Z4086,Z484,Z484⟩,(R u31 (R u27 Z1566 27) 31),Z2471,Z3385⟩,⟨Z705,Z1868,Z2678,Z3691⟩,⟨(R u90 Z904 90),(R u57 Z2070 57),Z2841,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3916,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,Z2147,Z2907⟩,⟨⟨Z334,(R Z4001 u22 22),Z334,Z334⟩,(R u57 (R u27 Z1250 27) 57),Z2346,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨Z583,(R Z4111 u60 60),Z583,Z583⟩,(R u101 (R u65 Z1703 65) 101),Z2551,Z3495⟩,⟨Z772,(R u37 Z1911 37),(R u101 Z2738 101),Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3940,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1056,(R (R u43 Z2193 43) u59 59),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z389 1),Z4051,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 (R u90 Z1432 90) 92),Z2373,Z3303⟩,⟨⟨Z637,Z4135,Z637,Z637⟩,Z1755,(R Z2616 u59 59),Z3591⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),Z2786,Z3792⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,(R Z1128 u94 94),Z2261,(R u92 Z3087 92)⟩,⟨⟨Z467,Z4068,Z467,Z467⟩,(R (R Z1499 u95 95) u125 125),Z2418,Z3327⟩,⟨⟨Z679,Z4160,Z679,Z679⟩,Z1842,Z2651,Z3651⟩,⟨(R u65 Z856 65),Z2049,Z2806,Z3839⟩⟩,⟨⟨⟨Z291,Z3979,Z291,Z291⟩,Z1199,(R u101 Z2311 101),(R Z3180 u64 64)⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,Z1606,Z2484,Z3401⟩,⟨(R u31 (R u7 Z722 7) 31),(R u37 Z1874 37),Z2684,Z3710⟩,⟨Z909,(R u121 Z2096 121),Z2856,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3926,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z992 u28 28),Z2154,Z2911⟩,⟨⟨(R u7 Z343 7),(R Z4005 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 (R u90 Z1271 90) 121),Z2358,Z3291⟩,⟨⟨(R u92 Z591 92),Z4115,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1726,Z2563,Z3512⟩,⟨Z777,(R u101 Z1933 101),Z2753,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3946,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,Z2223,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z421 65),Z4055,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u90 Z1436 90) 92),Z2377,Z3307⟩,⟨⟨(R Z647 u69 69),Z4139,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1761,Z2623,Z3614⟩,⟨Z809,(R u101 (R u71 Z1999 71) 101),Z2792,Z3823⟩⟩,⟨⟨⟨Z161,Z3966,Z161,Z161⟩,(R u31 (R u7 Z1149 7) 31),Z2265,(R u92 Z3097 92)⟩,⟨⟨Z473,Z4073,Z473,Z473⟩,Z1516,Z2435,Z3337⟩,⟨⟨Z687,Z4164,Z687,Z687⟩,Z1848,Z2659,Z3656⟩,⟨Z880,Z2055,Z2815,Z3866⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3986,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1206 u22 22),(R Z2325 u125 125),(R Z3184 u64 64)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),(R Z4098 u60 60),(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,Z1620,Z2488,Z3433⟩,⟨(R u71 Z736 71),(R u37 Z1885 37),Z2690,Z3716⟩,⟨(R u27 Z922 27),Z2117,Z2863,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3931,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1023,(R Z2164 u122 122),(R u57 Z2918 57)⟩,⟨⟨(R u71 Z365 71),(R Z4010 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 (R u90 Z1317 90) 92),Z2365,Z3295⟩,⟨⟨Z609,Z4125,Z609,Z609⟩,Z1732,Z2567,Z3524⟩,⟨Z787,(R u101 Z1937 101),Z2764,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1108,(R u43 Z2228 43),(R u57 Z2952 57)⟩,⟨⟨Z440,Z4060,Z440,Z440⟩,(R u92 (R Z1445 u91 91) 92),Z2385,Z3314⟩,⟨⟨Z663,(R Z4150 u60 60),Z663,Z663⟩,Z1788,Z2642,Z3618⟩,⟨(R u1 Z827 1),Z2023,Z2796,Z3828⟩⟩,⟨⟨⟨Z183,Z3970,Z183,Z183⟩,(R u71 Z1167 71),Z2269,(R u57 Z3110 57)⟩,⟨⟨(R u90 Z480 90),Z4077,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u31 (R u27 Z1559 27) 31),(R Z2458 u64 64),Z3372⟩,⟨(R Z701 u94 94),Z1861,Z2674,Z3665⟩,⟨Z897,Z2060,Z2833,Z3875⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3990,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1222,Z2333,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z546,Z4102,Z546,Z546⟩,(R (R Z1656 u94 94) u95 95),(R u121 Z2516 121),Z3439⟩,⟨Z758,(R u101 Z1892 101),Z2697,Z3722⟩,⟨(R Z964 u91 91),Z2136,(R Z2880 u64 64),(R Z3902 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3912,(R u65 Z19 65),(R u65 Z19 65)⟩,Z976,Z2142,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z328 71),(R Z3996 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1233,Z2342,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z570 u28 28),Z4108,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121),Z3469⟩,⟨Z769,Z1905,(R u101 Z2729 101),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,(R u43 Z2181 43),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z370 71),(R Z4015 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u31 (R u27 Z1358 27) 31),Z2370,Z3300⟩,⟨⟨Z631,Z4131,Z631,Z631⟩,Z1752,(R Z2593 u122 122),Z3578⟩,⟨Z797,Z1957,Z2781,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3957 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u94 94),Z2238,Z3083⟩,⟨⟨Z453,Z4065,Z453,Z453⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u43 Z2401 43),Z3321⟩,⟨⟨Z676,Z4156,Z676,Z676⟩,Z1819,Z2647,Z3635⟩,⟨(R u65 Z849 65),Z2031,Z2801,Z3833⟩⟩,⟨⟨⟨Z285,Z3976,Z285,Z285⟩,Z1187,(R u37 Z2287 37),Z3158⟩,⟨⟨(R u90 Z485 90),Z4090,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u31 (R u27 Z1571 27) 31),Z2472,Z3386⟩,⟨(R u31 (R u7 Z713 7) 31),Z1869,Z2679,Z3696⟩,⟨(R u90 Z905 90),(R u57 Z2074 57),Z2843,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,Z983,Z2148,Z2908⟩,⟨⟨(R u7 Z338 7),(R Z4002 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 (R u27 Z1251 27) 57),Z2348,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨(R u92 Z584 92),Z4112,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u101 (R u65 Z1704 65) 101),Z2553,Z3508⟩,⟨Z774,(R u37 Z1912 37),(R u101 Z2742 101),Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3941 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1058,(R (R u43 Z2194 43) u59 59),(R u121 Z2937 121)⟩,⟨⟨Z410,Z4052,Z410,Z410⟩,(R u92 (R u90 Z1433 90) 92),Z2374,Z3304⟩,⟨⟨Z641,Z4136,Z641,Z641⟩,Z1756,(R Z2618 u59 59),Z3604⟩,⟨Z802,(R u37 (R u7 Z1974 7) 37),Z2788,Z3806⟩⟩,⟨⟨⟨Z157,(R Z3961 u22 22),Z157,Z157⟩,Z1129,Z2262,(R u92 Z3088 92)⟩,⟨⟨(R u90 Z469 90),Z4069,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1503,Z2424,Z3328⟩,⟨⟨Z680,Z4161,Z680,Z680⟩,Z1843,Z2653,Z3652⟩,⟨Z859,Z2051,Z2808,Z3841⟩⟩,⟨⟨⟨Z292,(R Z3980 u22 22),Z292,Z292⟩,Z1200,(R u101 Z2313 101),(R Z3181 u64 64)⟩,⟨⟨(R u27 Z496 27),Z4095,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u31 Z1608 31),Z2485,Z3403⟩,⟨(R u7 Z723 7),(R u37 Z1875 37),Z2685,Z3712⟩,⟨(R u90 Z910 90),(R u121 Z2100 121),Z2858,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3927,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z994 u28 28),Z2156,(R u57 Z2915 57)⟩,⟨⟨(R u7 Z344 7),(R Z4006 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1279 121),Z2359,Z3292⟩,⟨⟨(R u92 Z592 92),Z4118,(R u92 Z592 92),(R u92 Z592 92)⟩,Z1727,Z2564,Z3514⟩,⟨Z778,(R u101 Z1934 101),Z2754,Z3775⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,(R Z1072 u69 69),(R u43 Z2224 43),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z422 65),Z4056,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u92 Z1438 92),Z2379,Z3308⟩,⟨⟨(R Z651 u69 69),Z4147,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1763,Z2630,Z3615⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),Z2793,Z3825⟩⟩,⟨⟨⟨Z163,Z3967,Z163,Z163⟩,(R u71 Z1158 71),Z2266,(R u92 Z3098 92)⟩,⟨⟨(R u90 Z476 90),Z4074,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R Z1521 u22 22) u26 26),Z2437,Z3339⟩,⟨⟨Z689,(R Z4165 u60 60),Z689,Z689⟩,Z1849,Z2660,Z3660⟩,⟨(R (R Z889 u22 22) u26 26),Z2056,Z2829,Z3868⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3987,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1210,Z2329,Z3198⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z4099,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R (R Z1632 u28 28) u64 64),(R u57 Z2490 57),Z3434⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),Z2691,Z3718⟩,⟨(R u27 Z926 27),Z2122,Z2869,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3932,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1036,(R Z2166 u122 122),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z366 71),(R Z4011 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 (R u90 Z1328 90) 92),Z2366,Z3296⟩,⟨⟨(R Z623 u5 5),(R Z4126 u60 60),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1734,(R Z2588 u122 122),Z3550⟩,⟨Z788,(R u101 Z1938 101),Z2765,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3953,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1109,(R u43 Z2230 43),(R u57 Z2954 57)⟩,⟨⟨Z441,Z4061,Z441,Z441⟩,Z1447,(R u43 Z2388 43),Z3316⟩,⟨⟨Z664,Z4151,Z664,Z664⟩,(R Z1813 u107 107),Z2643,Z3619⟩,⟨Z833,Z2025,Z2797,Z3829⟩⟩,⟨⟨⟨Z185,Z3971,Z185,Z185⟩,(R u71 Z1171 71),(R Z2271 u107 107),(R u57 Z3111 57)⟩,⟨⟨Z481,Z4078,Z481,Z481⟩,(R u31 (R u27 Z1560 27) 31),(R Z2460 u64 64),Z3373⟩,⟨(R Z702 u94 94),Z1865,Z2675,Z3668⟩,⟨(R u90 Z899 90),Z2061,Z2834,Z3876⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3992,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1223,Z2335,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z547,Z4103,Z547,Z547⟩,Z1659,(R u121 Z2519 121),Z3443⟩,⟨Z759,(R u101 Z1898 101),Z2699,Z3724⟩,⟨(R Z968 u91 91),Z2138,(R Z2881 u64 64),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,Z977,Z2143,Z2887⟩,⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1235,Z2343,Z3245⟩,⟨⟨(R Z571 u28 28),Z4109,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u101 (R u65 Z1692 65) 101),Z2537,Z3479⟩,⟨Z770,(R u37 Z1906 37),(R u101 Z2732 101),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,(R u43 Z2188 43),(R u57 Z2928 57)⟩,⟨⟨Z386,(R Z4016 u22 22),Z386,Z386⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2371,Z3301⟩,⟨⟨Z632,Z4133,Z632,Z632⟩,Z1753,Z2594,Z3579⟩,⟨Z798,(R u37 (R u7 Z1962 7) 37),Z2783,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3958,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1126 u94 94),Z2241,(R u92 Z3085 92)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2406,Z3322⟩,⟨⟨Z677,Z4157,Z677,Z677⟩,Z1829,Z2648,Z3644⟩,⟨(R u65 Z851 65),Z2034,Z2803,Z3835⟩⟩,⟨⟨⟨Z287,(R Z3977 u60 60),Z287,Z287⟩,Z1189,(R u101 Z2304 101),Z3178⟩,⟨⟨(R u90 Z486 90),Z4091,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u31 (R u27 Z1572 27) 31),Z2482,Z3388⟩,⟨(R u7 Z714 7),Z1870,Z2681,Z3707⟩,⟨(R u90 Z907 90),(R u57 (R u43 Z2076 43) 57),Z2850,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,Z2150,Z2909⟩,⟨⟨(R u7 Z340 7),(R Z4003 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2349,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨(R u92 Z586 92),Z4113,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1712,Z2560,Z3509⟩,⟨Z775,(R u37 Z1915 37),(R u101 Z2745 101),Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3944,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1060,(R (R u43 Z2195 43) u59 59),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z415 65),Z4053,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R u90 Z1434 90) 92),Z2375,Z3305⟩,⟨⟨Z644,(R Z4137 u60 60),Z644,Z644⟩,Z1758,(R Z2619 u59 59),Z3610⟩,⟨Z804,(R u101 (R u71 Z1988 71) 101),Z2790,Z3809⟩⟩,⟨⟨⟨Z158,Z3964,Z158,Z158⟩,(R u31 (R u7 Z1137 7) 31),Z2263,Z3095⟩,⟨⟨Z470,Z4070,Z470,Z470⟩,Z1504,(R Z2430 u107 107),Z3333⟩,⟨⟨Z682,(R Z4162 u60 60),Z682,Z682⟩,Z1844,Z2654,Z3653⟩,⟨Z864,Z2053,Z2811,Z3854⟩⟩,⟨⟨⟨Z293,Z3983,Z293,Z293⟩,Z1201,(R u101 Z2317 101),(R Z3182 u64 64)⟩,⟨⟨(R u27 Z499 27),Z4096,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u31 Z1609 31),Z2486,Z3405⟩,⟨(R u31 (R u7 Z725 7) 31),(R u37 Z1879 37),Z2687,Z3713⟩,⟨Z917,(R u121 Z2109 121),Z2859,Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3928,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z995 u28 28),Z2158,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z362 71),(R Z4007 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1280 121),Z2361,Z3293⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,Z1728,Z2565,Z3515⟩,⟨Z782,(R u101 Z1935 101),Z2755,Z3776⟩⟩,⟨⟨⟨Z88,Z3948,Z88,Z88⟩,(R Z1075 u69 69),(R u43 Z2225 43),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z431 65),Z4058,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 Z1439 92),Z2382,Z3309⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,Z1765,Z2632,Z3616⟩,⟨(R u1 Z814 1),Z2011,Z2794,Z3826⟩⟩,⟨⟨⟨Z164,Z3968,Z164,Z164⟩,(R u71 Z1161 71),Z2267,(R Z3099 u122 122)⟩,⟨⟨Z477,Z4075,Z477,Z477⟩,(R u31 (R u27 Z1554 27) 31),(R Z2456 u64 64),Z3341⟩,⟨⟨Z696,(R Z4166 u60 60),Z696,Z696⟩,Z1855,Z2663,Z3661⟩,⟨(R u90 Z892 90),Z2057,Z2830,Z3873⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3988,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1212,Z2330,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z520,Z4100,Z520,Z520⟩,(R u92 Z1650 92),(R u57 Z2493 57),Z3436⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),Z2693,Z3719⟩,⟨(R u27 Z935 27),Z2126,Z2871,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3933 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1044 u5 5) u22 22),(R Z2167 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z367 71),(R Z4012 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),Z2367,Z3297⟩,⟨⟨(R Z625 u5 5),(R Z4127 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1735,(R Z2589 u122 122),Z3572⟩,⟨Z791,(R u101 Z1939 101),Z2767,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3954,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1112,(R u43 Z2232 43),(R u121 Z3026 121)⟩,⟨⟨Z444,(R Z4062 u60 60),Z444,Z444⟩,Z1472,(R u43 Z2389 43),Z3317⟩,⟨⟨Z665,Z4152,Z665,Z665⟩,Z1814,Z2644,Z3620⟩,⟨(R u65 Z840 65),Z2028,Z2798,Z3830⟩⟩,⟨⟨⟨Z188,Z3973,Z188,Z188⟩,(R u71 Z1174 71),(R Z2273 u107 107),(R u57 Z3112 57)⟩,⟨⟨(R u90 Z482 90),Z4080,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u31 (R u27 Z1564 27) 31),(R Z2461 u64 64),Z3382⟩,⟨(R Z703 u94 94),Z1866,Z2676,Z3670⟩,⟨(R u90 Z901 90),Z2064,Z2837,Z3877⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3993,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1224,Z2339,Z3211⟩,⟨⟨Z557,Z4104,Z557,Z557⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3451⟩,⟨Z761,(R u101 Z1899 101),Z2700,Z3750⟩,⟨Z970,Z2139,Z2882,Z3908⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
