import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3490073) (lf 286725) (lf 286725)) (lf 2886000675) (lf 12819292319) (lf 106390194929471083827036192)) (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (lf 15637749925) (lf 181426532859980) (lf 128108541313192)) (node (node (lf 7822230220957885309060) (lf 3359083) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040583343) (lf 12544200349672429731908) (lf 62129856946225)) (node (node (lf 51129505521677) (lf 100067638165556) (lf 51129505521677) (lf 51129505521677)) (lf 104465886920854) (lf 68725987057741) (lf 2089087))) (node (node (node (lf 78582687194285503361908741) (lf 3457315) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3020234789) (lf 1450145) (lf 876643)) (node (node (lf 10805715085) (lf 3293515) (lf 10805715085) (lf 10805715085)) (lf 102815948431523) (lf 14832771277) (lf 8389533805)) (node (node (lf 118209782210711) (lf 3539313) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849705) (lf 118761685827734) (lf 132507057660081)) (node (node (lf 8117414157133615890572) (lf 117661971955796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 104466222637226) (lf 139103322218701) (lf 70927023841393))) (node (node (node (lf 22541666230281) (lf 3457325) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 1630279) (lf 1603340847951675428)) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (lf 90673421238059478307602444) (lf 62128917192721) (lf 139104127393965)) (node (node (lf 88520954912905) (lf 3539325) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 119311441764553) (lf 13651140118577370775602)) (node (node (lf 14966579355) (lf 2064508) (lf 14966579355) (lf 14966579355)) (lf 11658900734477227884572) (lf 69825364451415) (lf 3350935))) (node (node (node (lf 24740957888517) (lf 3506487) (lf 24740957888517) (lf 24740957888517)) (lf 1035927981128999074) (lf 57729259970569) (lf 1908841)) (node (node (lf 29139004465157) (lf 3408225) (lf 29139004465157) (lf 29139004465157)) (lf 7449485359) (lf 1080978823225868432) (lf 13503584176538450182190)) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (lf 12148056213) (lf 6376087579) (lf 8523833403)) (node (lf 10805829785) (lf 9298010295745849426076) (lf 1144037465621479582) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3277083) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 105015911309487) (lf 123710025212065)) (node (node (lf 1433759) (lf 3260743) (lf 1433759) (lf 1433759)) (lf 32438747504683) (lf 15705260236) (lf 7449960491)) (node (node (lf 47830433718291) (lf 3162479) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688749) (lf 12544200349672429617172) (lf 70926083956785)) (node (node (lf 85837127663781805736230924) (lf 1474612) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1482921) (lf 51132995575837) (lf 69826438225983))) (node (node (node (lf 10000375941) (lf 3326247) (lf 10000375941) (lf 10000375941)) (lf 3557138469) (lf 5704851525) (lf 7047241797)) (node (node (lf 11879456905) (lf 3244369) (lf 11879456905) (lf 11879456905)) (lf 129205167022243) (lf 15906480325) (lf 68727060930605)) (node (node (lf 963870386419851410) (lf 3506547) (lf 963870386419851410) (lf 963870386419851410)) (lf 132503030833321) (lf 53332287348821) (lf 1085498367650955440)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 139103053652125) (lf 14167680482238421401696))) (node (node (node (lf 9740205143287027277828) (lf 3309873) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56628540137507) (lf 179227241136199) (lf 108203214782563847118798886)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (lf 103915460059301) (lf 123709085556937) (lf 1135037413930401964)) (node (node (lf 7969714099905612644488) (lf 3441023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 119311441666201) (lf 8523800679)) (node (lf 1318945) (lf 16980091067) (lf 12913288357382577635358) (lf 3514795))) (node (node (node (lf 9887797112474236461060) (lf 3440955) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26940786663433) (lf 99135754527527676485861384) (lf 62129454243913)) (node (node (lf 83418980732527781374738436) (lf 3539297) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 5704933395) (lf 140203907735783)) (node (node (lf 120407060603027) (lf 1277980) (lf 120407060603027) (lf 120407060603027)) (lf 30239992635415) (lf 14967070875) (lf 70926889492573)) (node (lf 10805813401) (lf 69823216705591) (lf 53332690051161) (lf 3293455)))) (node (node (node (node (lf 872488965) (lf 3490077) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 140200551833775) (lf 123709890896033)) (node (node (lf 3288473613) (lf 3424585) (lf 3288473613) (lf 3288473613)) (lf 58827831877675) (lf 6241755205) (lf 15906726059)) (node (node (lf 47832446984211) (lf 3309935) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672337) (lf 103367511432038939215151174) (lf 111225898279995991998988336)) (node (node (lf 121506572230797) (lf 131953610063926) (lf 121506572230797) (lf 121506572230797)) (lf 1531963) (lf 105181121531399715726917660) (lf 115457138711704186097745982))) (node (node (node (lf 13221666949) (lf 3506473) (lf 13221666949) (lf 13221666949)) (lf 95119098552453) (lf 5704818693) (lf 7315726405)) (node (node (lf 7674638256168252833928) (lf 3277139) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 15906480269) (lf 7315497005)) (node (node (lf 48929945329673) (lf 3187075) (lf 48929945329673) (lf 48929945329673)) (lf 11879653521) (lf 53332287348761) (lf 974931)) (node (node (lf 6375596055) (lf 1835104) (lf 6375596055) (lf 6375596055)) (lf 33539064438813) (lf 9298154428528259072156) (lf 3187075))) (node (node (node (lf 110511187370117) (lf 3424565) (lf 110511187370117) (lf 110511187370117)) (lf 127004935774371) (lf 15436792007) (lf 131407277777095)) (node (node (lf 29139004465171) (lf 3391835) (lf 29139004465171) (lf 29139004465171)) (lf 6936768500368374268044) (lf 123709085556881) (lf 69826572574827)) (node (node (lf 32437539397651) (lf 3211649) (lf 32437539397651) (lf 32437539397651)) (lf 33538661720085) (lf 123709622395033) (lf 7986798647)) (node (lf 18143888220177) (lf 139100906021021) (lf 140202833862871) (lf 3211529))) (node (node (node (lf 95118293082253) (lf 3326269) (lf 95118293082253) (lf 95118293082253)) (lf 57727649128457) (lf 128107668906121) (lf 7584161833)) (node (node (lf 86321931657349) (lf 3457381) (lf 86321931657349) (lf 86321931657349)) (lf 11879702695) (lf 1744981) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 11437512784544503578662) (lf 68725987057755) (lf 14020102025499227553852)) (node (lf 10805780625) (lf 69823216672799) (lf 53332555800657) (lf 3178773)))) (node (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (lf 3020202019) (lf 1564849) (lf 1013431976714698912)) (node (node (lf 5435957257) (lf 3162443) (lf 5435957257) (lf 5435957257)) (lf 10994736881380318609451) (lf 6241755149) (lf 7584194667)) (node (node (lf 118207768879251) (lf 3441009) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 122610110881991) (lf 132507192107217)) (node (node (lf 6936696433977169445004) (lf 116561655005256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94905178115550791936065562) (lf 121510733455517) (lf 17114710238))) (node (node (node (lf 22541129293829) (lf 3244331) (lf 22541129293829) (lf 22541129293829)) (lf 810742502202318980) (lf 117111478853765) (lf 1603340847951921220)) (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (lf 59927477755949) (lf 53331750395921) (lf 139104127639725)) (node (node (lf 10330573015638421454856) (lf 3416479) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 8855234388183685070992) (lf 48933972287513) (lf 1007667)) (node (node (lf 12819112095) (lf 1884262) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 69825498701915) (lf 3260675))) (node (node (node (lf 900812294652502148) (lf 3359031) (lf 900812294652502148) (lf 900812294652502148)) (lf 127005875298467) (lf 44535120453641) (lf 1071984270166769830)) (node (node (lf 46731190542357) (lf 3211615) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488437388) (lf 132505178546321) (lf 69826438324327)) (node (node (lf 50031738740763) (lf 92369177608216) (lf 50031738740763) (lf 50031738740763)) (lf 1387137825643986964) (lf 1794139) (lf 8389615707)) (node (lf 10625473221738958618640) (lf 12684992669) (lf 122610245099679) (lf 3178765))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331913224) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 99516339626117) (lf 3408231) (lf 99516339626117) (lf 99516339626117)) (lf 12819226795) (lf 46734814781461) (lf 1144046262788341934)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 93696104730988573316399126) (lf 68725718605853) (lf 16980484317)) (node (lf 8264866511433774596240) (lf 12819325103) (lf 106390194929471084095537232) (lf 3375385))))) (node (node (node (node (node (lf 286739) (lf 3522841) (lf 286739) (lf 286739)) (lf 6644097059) (lf 17114325175) (lf 106390194929469984315408416)) (node (node (lf 148437157003280) (lf 3162439) (lf 148437157003280) (lf 148437157003280)) (lf 15637749897) (lf 1794253) (lf 131957033337000)) (node (node (lf 1237015) (lf 3441003) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 12544200349672429731860) (lf 62129856913489)) (node (node (lf 85835946946058649289785356) (lf 116560312827956) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1499317) (lf 53332555702301) (lf 70927023825007))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 104466222547104) (lf 811043)) (node (node (lf 11879456909) (lf 3342667) (lf 11879456909) (lf 11879456909)) (lf 129204227498147) (lf 15906513101) (lf 7584194637)) (node (node (lf 819742003801809042) (lf 3359091) (lf 819742003801809042) (lf 819742003801809042)) (lf 16174686383) (lf 999917878962077846) (lf 1085498367919587536)) (node (node (lf 1302559) (lf 126458065109076) (lf 1302559) (lf 1302559)) (lf 104466222637210) (lf 123709890863261) (lf 70927023841377))) (node (node (node (lf 40133852274697) (lf 3522861) (lf 40133852274697) (lf 40133852274697)) (lf 56628003282983) (lf 56630687899719) (lf 1892455)) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (lf 97318390292645) (lf 12396644407632368042000) (lf 1135039063399416012)) (node (node (lf 10268876937) (lf 3359103) (lf 10268876937) (lf 10268876937)) (lf 3959873587) (lf 119311441764505) (lf 2072789)) (node (node (lf 12819095703) (lf 2080894) (lf 12819095703) (lf 12819095703)) (lf 12685107381) (lf 69825364418591) (lf 3449251))) (node (node (node (lf 42333143932933) (lf 3522871) (lf 42333143932933) (lf 42333143932933)) (lf 1384489) (lf 99135754527527676485877828) (lf 7584161895)) (node (node (lf 46731190509573) (lf 3440993) (lf 46731190509573) (lf 46731190509573)) (lf 3154468903) (lf 1080987069898653840) (lf 132507192090855)) (node (node (lf 102815008792731) (lf 1245208) (lf 102815008792731) (lf 102815008792731)) (lf 1482917) (lf 104576584825608357357961242) (lf 8255266875)) (node (lf 123705863954585) (lf 1564735) (lf 1144037465621446814) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 105015911309471) (lf 123710025113761)) (node (node (lf 11678236816) (lf 3342663) (lf 11678236816) (lf 11678236816)) (lf 58827026571307) (lf 1679437) (lf 7181459499)) (node (node (lf 30238650343447) (lf 3211631) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 14564368533) (lf 111225898279995991999184976)) (node (node (lf 88521223397517) (lf 139650057355316) (lf 88521223397517) (lf 88521223397517)) (lf 1482905) (lf 68725718556701) (lf 115457138711704186634747998))) (node (node (node (lf 11074117765) (lf 3375401) (lf 11074117765) (lf 11074117765)) (lf 3557072901) (lf 4899512325) (lf 7315677253)) (node (node (lf 14026940553) (lf 3293521) (lf 14026940553) (lf 14026940553)) (lf 837765199746654370) (lf 13758931085) (lf 62129722466349)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (lf 11879686289) (lf 48934106603593) (lf 1085497268139327664)) (node (node (lf 2080595991) (lf 1753174) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 9298167940976811344076) (lf 1729453183866896480))) (node (node (node (lf 9740205152083120300036) (lf 3277107) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 56628540203047) (lf 127008023060679) (lf 108203214755541699262988326)) (node (node (lf 15944596496403) (lf 3539287) (lf 15944596496403) (lf 15944596496403)) (lf 130303739125925) (lf 132505178579145) (lf 1135039063399170220)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (lf 3959840787) (lf 123709622493385) (lf 8523800663)) (node (lf 18144022470681) (lf 103916399665325) (lf 123710025195735) (lf 3547567))) (node (node (node (lf 9887797121270329483268) (lf 3195197) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727649128487) (lf 128107132035271) (lf 62129454243881)) (node (node (lf 86321931657363) (lf 3375461) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 6107619411) (lf 132507192058031)) (node (node (lf 120409073885339) (lf 100066832859176) (lf 120409073885339) (lf 120409073885339)) (lf 34638307581975) (lf 122060556427418) (lf 70926889492541)) (node (lf 10805813393) (lf 69823216705583) (lf 53332690051153) (lf 3326223)))) (node (node (node (node (lf 1409359877) (lf 3522845) (lf 1409359877) (lf 1409359877)) (lf 24741763391523) (lf 140200551833759) (lf 1013431976714764496)) (node (node (lf 5435957261) (lf 3457353) (lf 5435957261) (lf 5435957261)) (lf 32438747488291) (lf 7315497029) (lf 16040943787)) (node (node (lf 47832447049751) (lf 3342703) (lf 47832447049751) (lf 47832447049751)) (lf 62125695639569) (lf 103367511432038939215151126) (lf 111225898279995991730552880)) (node (node (lf 121506840682645) (lf 1490998) (lf 121506840682645) (lf 121506840682645)) (lf 34638710399019) (lf 123709890978005) (lf 115457138711701987074490430))) (node (node (node (lf 13221798021) (lf 3522857) (lf 13221798021) (lf 13221798021)) (lf 99517413499013) (lf 11953868503918762827780) (lf 7315726373)) (node (node (lf 1204243) (lf 3342675) (lf 1204243) (lf 1204243)) (lf 59926672416811) (lf 8707854109071898083468) (lf 110016824881924623630434348)) (node (node (lf 10330320810210796666888) (lf 3219847) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16174686377) (lf 48934106505241) (lf 974899)) (node (node (lf 6375858207) (lf 138553498501216) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 9298167940976408625308) (lf 3195139))) (node (node (node (lf 110511187435657) (lf 3473717) (lf 110511187435657) (lf 110511187435657)) (lf 127005338443943) (lf 1646665) (lf 131407143297191)) (node (node (lf 46731190509587) (lf 3490139) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488486564) (lf 132505178579089) (lf 69826572574823)) (node (node (lf 50031738724379) (lf 3244417) (lf 50031738724379) (lf 50031738724379)) (lf 11363464594523139899412) (lf 1008925627905638552) (lf 7986667575)) (node (lf 53328528777241) (lf 12685058221) (lf 123710025162911) (lf 3227913))) (node (node (node (lf 112710479126669) (lf 3277119) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929636) (lf 8560262142083443769540) (lf 7047028777)) (node (node (lf 99516339658901) (lf 3506533) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 48933972369477) (lf 1144046262788374758)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437512784544503578646) (lf 53332555816989) (lf 14020102025499227422780)) (node (lf 123705863905425) (lf 11732412989545260630046) (lf 70925010313305) (lf 3211543)))) (node (node (node (node (lf 2483200005) (lf 3178785) (lf 2483200005) (lf 2483200005)) (lf 3557072931) (lf 1564833) (lf 1013431976446263456)) (node (node (lf 3288604689) (lf 3195211) (lf 3288604689) (lf 3288604689)) (lf 10994736881380318601250) (lf 7315496973) (lf 62129722712109)) (node (node (lf 118208171548823) (lf 3457393) (lf 118208171548823) (lf 118208171548823)) (lf 11879702701) (lf 122609976533143) (lf 132507192107185)) (node (node (lf 8117414157133615939732) (lf 117661166649416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124557991190806554) (lf 139103053766813) (lf 17114710206))) (node (node (node (lf 22541666164741) (lf 3309867) (lf 22541666164741) (lf 22541666164741)) (lf 1368103) (lf 117111747289221) (lf 1603340847951921188)) (node (node (lf 5570224147) (lf 3473749) (lf 5570224147) (lf 5570224147)) (lf 90673421238059478307651620) (lf 62128917192777) (lf 139104396091597)) (node (node (lf 10330573015638421438472) (lf 3441021) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3691421747) (lf 53332287234073) (lf 811091)) (node (node (lf 14966595743) (lf 139653412798566) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 69825498701911) (lf 3285391))) (node (node (node (lf 1155085) (lf 3408183) (lf 1155085) (lf 1155085)) (lf 127005875364007) (lf 57729259986953) (lf 127558852591782)) (node (node (lf 29138736029701) (lf 3277151) (lf 29138736029701) (lf 29138736029701)) (lf 1433647) (lf 132506252353681) (lf 69826438291503)) (node (node (lf 10404368998033204142098) (lf 94568200896536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363464594523139899412) (lf 6376104027) (lf 8389615675)) (node (lf 10625756950164884652048) (lf 16980091053) (lf 140202699612319) (lf 3195149))) (node (node (node (lf 918820095555379332) (lf 3195205) (lf 918820095555379332) (lf 918820095555379332)) (lf 11342766245) (lf 8560262142083443769480) (lf 128108608430249)) (node (node (lf 117108525670533) (lf 3424615) (lf 117108525670533) (lf 117108525670533)) (lf 16040452267) (lf 51133264076869) (lf 1144045712696983726)) (node (node (lf 15944730714125) (lf 100067101294636) (lf 15944730714125) (lf 15944730714125)) (lf 12819292327) (lf 53332555767885) (lf 16980484285)) (node (lf 1335331) (lf 12819325087) (lf 106389051217826615441096736) (lf 3408153))))) (node (node (node (node (node (lf 141839281831940) (lf 3195163) (lf 141839281831940) (lf 141839281831940)) (lf 6644129827) (lf 17114325167) (lf 123710025212121)) (node (node (lf 1302673) (lf 3211591) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 1925325) (lf 1925227)) (node (node (lf 17044108140563) (lf 3195245) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 12544182333624451366932) (lf 62129856913457)) (node (node (lf 85837127537679366701088780) (lf 126455917625396) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1499305) (lf 68725987057693) (lf 70927023595583))) (node (node (node (lf 11074084997) (lf 3227943) (lf 11074084997) (lf 11074084997)) (lf 3557105701) (lf 1613893) (lf 7181492323)) (node (node (lf 14026940557) (lf 3440973) (lf 14026940557) (lf 14026940557)) (lf 129205167038635) (lf 14027432077) (lf 7584194605)) (node (node (lf 963857191877664914) (lf 3391859) (lf 963857191877664914) (lf 963857191877664914)) (lf 11879686313) (lf 122060220711062) (lf 1085498367919587504)) (node (node (lf 2214846487) (lf 1736788) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 139103322218653) (lf 70927023743073))) (node (node (node (lf 40134926016521) (lf 3178801) (lf 40134926016521) (lf 40134926016521)) (lf 56628540153895) (lf 179226167279687) (lf 65427854647335)) (node (node (lf 10403111059) (lf 3424599) (lf 10403111059) (lf 10403111059)) (lf 97318390292621) (lf 12396716465226405969936) (lf 1135039063399415980)) (node (node (lf 14563877013) (lf 3383707) (lf 14563877013) (lf 14563877013)) (lf 3691405347) (lf 123709622509769) (lf 2072757)) (node (lf 14966579351) (lf 12685107373) (lf 12913153249393756520478) (lf 3457285))) (node (node (node (lf 42334217805837) (lf 3359035) (lf 42334217805837) (lf 42334217805837)) (lf 22542605918217) (lf 99135754527523827993837576) (lf 7047274569)) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (lf 4228243499) (lf 5839167571) (lf 140203907735787)) (node (node (lf 120407194837147) (lf 139648178307096) (lf 120407194837147) (lf 120407194837147)) (lf 1482901) (lf 14967087323) (lf 8255135803)) (node (lf 15100813471) (lf 34638576148527) (lf 1144036915530088606) (lf 3244303)))) (node (node (node (node (lf 10872832132) (lf 3375389) (lf 10872832132) (lf 10872832132)) (lf 11476983971) (lf 140200551866543) (lf 123709890961617)) (node (node (lf 1187857) (lf 3375433) (lf 1187857) (lf 1187857)) (lf 32438613270563) (lf 5436448837) (lf 109412288176133265261609002)) (node (node (lf 47832447000599) (lf 3244399) (lf 47832447000599) (lf 47832447000599)) (lf 26941055115281) (lf 990910679573102740) (lf 111225898279995991999184944)) (node (node (lf 121506840682651) (lf 102266795671606) (lf 121506840682651) (lf 121506840682651)) (lf 1384601) (lf 68725718491165) (lf 115457138711704186634747966))) (node (node (node (lf 13221601413) (lf 3408169) (lf 13221601413) (lf 13221601413)) (lf 95119098552483) (lf 5704884293) (lf 7315677221)) (node (node (lf 14027071633) (lf 3342673) (lf 14027071633) (lf 14027071633)) (lf 1053937981860438178) (lf 15906611405) (lf 8389501005)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (lf 16174686381) (lf 48934106603545) (lf 1007735)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 8265136760400524181660) (lf 1729453183732678752))) (node (node (node (lf 92918464454789) (lf 3375413) (lf 92918464454789) (lf 92918464454789)) (lf 10847144907794660253730) (lf 14362935495) (lf 108203214782563847118569510)) (node (node (lf 29138736029715) (lf 3211609) (lf 29138736029715) (lf 29138736029715)) (lf 130303739125901) (lf 114912724066449) (lf 1957999)) (node (node (lf 17044376608787) (lf 3506559) (lf 17044376608787) (lf 17044376608787)) (lf 92484965266054652776169490) (lf 123709622493337) (lf 8523800631)) (node (lf 53328528793629) (lf 103916399599773) (lf 140202833862875) (lf 3383707))) (node (node (node (lf 86321394720901) (lf 3244349) (lf 86321394720901) (lf 86321394720901)) (lf 57727112241161) (lf 128107668906183) (lf 57731273269289)) (node (node (lf 99516339626131) (lf 3391845) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 5839151123) (lf 140203907735727)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 65424633159703) (lf 1810525) (lf 68726792364093)) (node (lf 123705863938193) (lf 69823216705567) (lf 53332690051105) (lf 3358995)))) (node (node (node (node (lf 2483101701) (lf 3359007) (lf 2483101701) (lf 2483101701)) (lf 2751766563) (lf 9371806279240076607646) (lf 8302034753247350751392)) (node (node (lf 2214731785) (lf 3490121) (lf 2214731785) (lf 2214731785)) (lf 10994520702001000833058) (lf 5167947789) (lf 130857723322538)) (node (node (lf 10256777031044749778962) (lf 3375473) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11215841098488869093392) (lf 103367511405016791359471638) (lf 111225898279994892218925104)) (node (node (lf 121506840682637) (lf 139650191573046) (lf 121506840682637) (lf 121506840682637)) (lf 94905178124558541550665770) (lf 139103322218715) (lf 115457101795695841518534718))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 810742502202319010) (lf 117111747322053) (lf 7046996005)) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (lf 59926403964965) (lf 1712209) (lf 139104396091627)) (node (node (lf 10330573015638421454868) (lf 3375485) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 132503030800529) (lf 53332287332425) (lf 1007715)) (node (node (lf 86441664369572614550798358) (lf 139653010145376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 1826911) (lf 3227907))) (node (node (node (lf 110512261177481) (lf 3506485) (lf 110512261177481) (lf 110512261177481)) (lf 127005875314855) (lf 44535120453701) (lf 130857454854342)) (node (node (lf 46732801122323) (lf 3277149) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488486540) (lf 132506252353737) (lf 62129856897071)) (node (node (lf 32437673615379) (lf 3277185) (lf 32437673615379) (lf 32437673615379)) (lf 1387141674136125476) (lf 977398781112287384) (lf 8523849851)) (node (lf 53328528777233) (lf 12685058205) (lf 140202833862815) (lf 3293449))) (node (node (node (lf 112711552868493) (lf 3350935) (lf 112711552868493) (lf 112711552868493)) (lf 10920940888539839889416) (lf 7969930299079227113608) (lf 62129453998121)) (node (node (lf 117108525703317) (lf 3539301) (lf 117108525703317) (lf 117108525703317)) (lf 16040468655) (lf 51132995625029) (lf 1080995317913796782)) (node (node (lf 981886983952629915) (lf 1376296) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437512780695877238806) (lf 68725718605909) (lf 14020088513050138345532)) (node (lf 15100813465) (lf 11732696719070832476190) (lf 53332555735073) (lf 3277079)))) (node (node (node (node (lf 4630683653) (lf 3359011) (lf 4630683653) (lf 4630683653)) (lf 29140078370853) (lf 1548465) (lf 1013430876934635680)) (node (node (lf 5436088337) (lf 3244363) (lf 5436088337) (lf 5436088337)) (lf 102816082665643) (lf 100344827939109294114897932) (lf 8389501035)) (node (node (lf 118209782161559) (lf 3482023) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849709) (lf 122060287959238) (lf 132507192074449)) (node (node (lf 8117414157133615939724) (lf 126457259802696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 105015911211163) (lf 123709890928845) (lf 17114579134))) (node (node (node (lf 40133852209157) (lf 3326251) (lf 40133852209157) (lf 40133852209157)) (lf 30239321546787) (lf 112163609419908) (lf 1603338648525766692)) (node (node (lf 5570256915) (lf 3490133) (lf 5570256915) (lf 5570256915)) (lf 90673421184014633310388236) (lf 53331750363153) (lf 139104396091565)) (node (node (lf 10268893333) (lf 3473789) (lf 10268893333) (lf 10268893333)) (lf 3959857203) (lf 12691792317210304249880) (lf 811059)) (node (node (lf 10671579287) (lf 1966192) (lf 10671579287) (lf 10671579287)) (lf 68723570745373) (lf 53332690001951) (lf 3293443))) (node (node (node (lf 15944059559941) (lf 3424567) (lf 15944059559941) (lf 15944059559941)) (lf 819750800968704162) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 46730922074117) (lf 3318163) (lf 46730922074117) (lf 46730922074117)) (lf 3288719399) (lf 1080987069898653896) (lf 13503521126143666995246)) (node (node (lf 10404369013426501156891) (lf 102264782405656) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1387141674136010772) (lf 6241869907) (lf 8523833451)) (node (lf 10805829789) (lf 16980091037) (lf 140202699579551) (lf 3244301))) (node (node (node (lf 918828891648401540) (lf 3227973) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879653543) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 7822230220957885309074) (lf 3457383) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226791) (lf 48933972254741) (lf 1974385)) (node (node (lf 51129237069845) (lf 131952938975276) (lf 51129237069845) (lf 51129237069845)) (lf 12819292311) (lf 68725987057749) (lf 16980353213)) (node (lf 2617548835) (lf 17114325179) (lf 106390194929471084095537184) (lf 3424537))))) (node (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 17114325151) (lf 123710025212113)) (node (node (lf 1433745) (lf 3227975) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 1925339) (lf 7315742763)) (node (node (lf 30238247673875) (lf 3309933) (lf 30238247673875) (lf 30238247673875)) (lf 26941189365801) (lf 12544200348022960848916) (lf 62129454063665)) (node (node (lf 85837127663781805736280084) (lf 131953475846196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1499289) (lf 68725718556749) (lf 69827243663455))) (node (node (node (lf 13221568645) (lf 3309863) (lf 13221568645) (lf 13221568645)) (lf 2751766533) (lf 5167980613) (lf 6913024035)) (node (node (lf 10805715081) (lf 3178833) (lf 10805715081) (lf 10805715081)) (lf 129205167055019) (lf 14832738501) (lf 68727060930637)) (node (node (lf 963870386419859607) (lf 3424627) (lf 963870386419859607) (lf 963870386419859607)) (lf 97318390276241) (lf 1777753) (lf 1085498367919390896)) (node (node (lf 4228128799) (lf 138552693194836) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 121510330736797) (lf 70926889525345))) (node (node (node (lf 40134926082057) (lf 3211569) (lf 40134926082057) (lf 40134926082057)) (lf 30239724199971) (lf 179227241021511) (lf 108203214782563847118798918)) (node (node (lf 84672462880915) (lf 3473751) (lf 84672462880915) (lf 84672462880915)) (lf 130304007577771) (lf 12396716473473078755344) (lf 1080994218401956012)) (node (node (lf 14563877001) (lf 3408255) (lf 14563877001) (lf 14563877001)) (lf 3691405331) (lf 123709622509721) (lf 1745077)) (node (lf 14966841503) (lf 12685107357) (lf 12913288357932669026334) (lf 3482023))) (node (node (node (lf 9887652997286160605188) (lf 3391803) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 57727112241189) (lf 99135754527527676485877768) (lf 7047274537)) (node (node (lf 46732801122309) (lf 3514795) (lf 46732801122309) (lf 46732801122309)) (lf 7449468971) (lf 6107603027) (lf 132507192090799)) (node (node (lf 102814874558611) (lf 100066027552796) (lf 102814874558611) (lf 102814874558611)) (lf 1499191) (lf 14832853147) (lf 2072701)) (node (lf 88521223381137) (lf 34638576148511) (lf 1843297) (lf 3260687)))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (lf 93469629776035) (lf 140200551866527) (lf 123709890961569)) (node (node (lf 1140957193) (lf 3408201) (lf 1140957193) (lf 1140957193)) (lf 58826892337187) (lf 6241787981) (lf 16040960235)) (node (node (lf 30238650327059) (lf 3285391) (lf 30238650327059) (lf 30238650327059)) (lf 62125695672361) (lf 1761367) (lf 111225344864161882050265136)) (node (node (lf 86322065875085) (lf 126456051843126) (lf 86322065875085) (lf 86322065875085)) (lf 100067639099544) (lf 105180088500219139439820828) (lf 115457138711704186634616894))) (node (node (node (lf 11074183301) (lf 3457321) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 5167947781) (lf 6644342821)) (node (node (lf 14027202705) (lf 3227987) (lf 14027202705) (lf 14027202705)) (lf 1053944579064422562) (lf 14832738445) (lf 8389500973)) (node (node (lf 13745439023113) (lf 3449251) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833297) (lf 53332287348809) (lf 974947)) (node (node (lf 4228112407) (lf 131956428636256) (lf 4228112407) (lf 4228112407)) (lf 68723570860085) (lf 9298167940976811344028) (lf 3162371))) (node (node (node (lf 110510650499205) (lf 3391797) (lf 110510650499205) (lf 110510650499205)) (lf 10847144912193109418018) (lf 15436677319) (lf 108203214782563297027211302)) (node (node (lf 46730922074131) (lf 3359067) (lf 46730922074131) (lf 46730922074131)) (lf 130303739076749) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 32437673631771) (lf 3539327) (lf 32437673631771) (lf 32437673631771)) (lf 1482805) (lf 119311307448473) (lf 7986798679)) (node (lf 53328528793625) (lf 139100906021037) (lf 123710025195679) (lf 3178761))) (node (node (node (lf 95117487743109) (lf 3277117) (lf 95117487743109) (lf 95117487743109)) (lf 57727112224777) (lf 114912455598217) (lf 7584161865)) (node (node (lf 117108525670547) (lf 3424613) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 12470404365078758055954) (lf 140203773485287)) (node (node (lf 120409073901723) (lf 117659019165736) (lf 120409073901723) (lf 120409073901723)) (lf 11437260579116744491030) (lf 53332555817045) (lf 14020102025499227553884)) (node (lf 15100813469) (lf 69823216672815) (lf 53332689952801) (lf 3490067)))) (node (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (lf 29140078338083) (lf 1564861) (lf 1013431976714764448)) (node (node (lf 3288473609) (lf 3539273) (lf 3288473609) (lf 3288473609)) (lf 10994736874783114616866) (lf 7315628109) (lf 1941613)) (node (node (lf 10256777044239291965458) (lf 3408241) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11216124826914795126800) (lf 103367511432038939215052822) (lf 132507192107241)) (node (node (lf 121506572181645) (lf 1523770) (lf 121506572181645) (lf 121506572181645)) (lf 94905178124558541550665754) (lf 123709890977949) (lf 140203773386943))) (node (node (node (lf 1122313) (lf 3195179) (lf 1122313) (lf 1122313)) (lf 810740302977712260) (lf 112713432342661) (lf 7315431461)) (node (node (lf 1812111379) (lf 3391829) (lf 1812111379) (lf 1812111379)) (lf 59926403964941) (lf 62128917192781) (lf 132507057873069)) (node (node (lf 10330573011789929414664) (lf 3391869) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16174686353) (lf 53332287332377) (lf 1007699)) (node (node (lf 10805829783) (lf 131956831289446) (lf 10805829783) (lf 10805829783)) (lf 33538661785629) (lf 53332690034775) (lf 3252619))) (node (node (node (lf 756688309946753156) (lf 3522869) (lf 756688309946753156) (lf 756688309946753156)) (lf 127005338427555) (lf 40136939708425) (lf 130857454854310)) (node (node (lf 29139004497941) (lf 3162463) (lf 29139004497941) (lf 29139004497941)) (lf 8707709974640019669132) (lf 123709085524113) (lf 69826572574767)) (node (node (lf 50029859659795) (lf 85772107743256) (lf 50029859659795) (lf 50029859659795)) (lf 1387141674136125460) (lf 1008925627771322520) (lf 8389615723)) (node (lf 53328528744465) (lf 16980091061) (lf 140202699612375) (lf 3326217))) (node (node (node (lf 95118293049477) (lf 3547567) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331929608) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 117108257235077) (lf 3359079) (lf 117108257235077) (lf 117108257235077)) (lf 11745452199) (lf 51132995624981) (lf 1144046262788374702)) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503480342) (lf 51133398294557) (lf 14020102025498287898684)) (node (lf 15100813457) (lf 12819325111) (lf 70925010313249) (lf 3326231)))) (node (node (node (node (lf 4630814725) (lf 3391779) (lf 4630814725) (lf 4630814725)) (lf 24741763391493) (lf 1548449) (lf 843875)) (node (node (lf 5436219409) (lf 3260747) (lf 5436219409) (lf 5436219409)) (lf 129204361732267) (lf 14027432133) (lf 7315742765)) (node (node (lf 118208171532435) (lf 3506545) (lf 118208171532435) (lf 118208171532435)) (lf 11879702697) (lf 122060287959190) (lf 132507057856721)) (node (node (lf 8117414155484147122316) (lf 1638472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 855787295844155546) (lf 123709890928797) (lf 140203706269886))) (node (node (node (lf 40134925950981) (lf 3440941) (lf 40134925950981) (lf 40134925950981)) (lf 56627600613411) (lf 116561924366468) (lf 1603340847549022244)) (node (node (lf 82814444134824463330082835) (lf 3539285) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 90673421238057828838834188) (lf 62127843385361) (lf 132507057627309)) (node (node (lf 10268893321) (lf 3506557) (lf 10268893321) (lf 10268893321)) (lf 3557187619) (lf 123709622509781) (lf 679987)) (node (node (lf 12819095707) (lf 139654083887216) (lf 12819095707) (lf 12819095707)) (lf 11658617006051033448476) (lf 69825498701855) (lf 3326211))) (node (node (node (lf 24740957921293) (lf 3473719) (lf 24740957921293) (lf 24740957921293)) (lf 1035923583082487970) (lf 57730333745221) (lf 130857387475110)) (node (node (lf 46732801155093) (lf 3375457) (lf 46732801155093) (lf 46732801155093)) (lf 4228259887) (lf 1008921229187940496) (lf 13503584177088541573166)) (node (node (lf 10404369013426501148690) (lf 116558433779736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1548469) (lf 6241869851) (lf 8523833435)) (node (lf 123705863954589) (lf 139100905906333) (lf 1008928926708973726) (lf 3326221))) (node (node (node (lf 253969) (lf 3260741) (lf 253969) (lf 253969)) (lf 11342766217) (lf 876621) (lf 131957033582760)) (node (node (lf 7822230218758660702340) (lf 3539303) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452263) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 51129237069837) (lf 1409068) (lf 51129237069837) (lf 51129237069837)) (lf 12282290327) (lf 53332555767837) (lf 139104060407996)) (node (lf 2885984291) (lf 12819292335) (lf 106390194929471084095471648) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d4045831b08452d6e1ac882f04e52d660e180c696af0f8c1d04b558e7613e431e4b5389ca140a428c75510a12d46394872b095a1a3c2444b4f8aca14725a6c4a7094211ca200c40107fe022a5a5c3e315752d2658987c306a92d1e19d8a048827174428e431f86620c7a208c4110826022a5a2c0c906ad295e1e383a2917b22f452b877696871cdc2804b4189ca145259fc4bb0e2916ce12986f10cad16be2d984830b5d2cf6399873116452a661ab885190a22a643b94b3b8d260ab259cc22d05420b42128c22d04a20a841074b3782ce066a59ac2530dd6195a599c33d075e0d6a598c7550f461e3a597c07103ce06823d7c9310f5e001243ec92d10f92cb616e870c9657043409b4b29820e04da3e9c92d0fa52c9e3748654949b17f4462ca4d11892c9619d80d71635050605380230282015a591c357164328542814b1f8eb62c762c287729147228c2404b1b86ae286c0994b178a6e037c58b4a19844a19c413c484f8a6e037c2be813b1432213a58cc61f0cce2adc571863a962f04ec50d8356962b0cec1ba4a65875e2992589c7390e7a1dd4588c8f10c752c3e272852b0852141452c8638961b189431389d6961715f42814b098e6e140a583c33b15612c16085810713c92c0e1128ae186760d624f8c3af13e122de2148ae0909f213c45b8b0186b2295639f8502905f29544174aff8eea2bf6545850295f71dc457cca2f0e292bde086875306e50e7e0b1839e95eb0cac18d808a908b0c54422808295e723c431c4af183a6180a530c76f11e3298447848038d421dc23fec92f0ff91f2e3e588028fc71f8c0414353867a08941a98aef943604ea576c61f0c8d2bae4ef835a95d3030c0bb49cf838205da3e6c7cd0ea604344e747c78f8e20ba567c0d9159d227644e848095cf286445b4ae58c822b8e476882c95c3187c31c4adf8bda04d256ec4290cde190256dc0e515b315fc5694ad78c7a1cec2824ad38a6a2b4a56ac42914912b4e2148508959f074c5674ad18a722b3e023813a959b037c2824acb87ba07a43bf84b103412b26199872a958f19f43954ac5843e09e244fc8d50f7712043dd889e958709041f283709003239c40047c390a2214c3e187c7127623c4560c7750e6a18ea55fc3ab067a2812508c1e314212af633a84bb08cd2aee3a8824506e12ae631d87350ee12ade333824504e52ad6122866d04e9226625b84c1090201a444c89310fb12ace06f835c91832514460423987ee0e8a11ac235001208e2558c3b906a91fc63f3890f10e503a600280e90f5e24c43f849fb8c2618740dd89fa955f1ad43914aad8dc61952555c5cb0a39285e50b88649287250c4a2884c9553279c49a43218642022a12ac2550cb52a9e19b832301152a9626c808a8f631ec444c84809547187c31d4aa192661eca54fc4c10e292a76228867b08992a6e3aa8770953324bc49d4a9789ca144a3c9c0df0a720d5c39f85048f231e4c3968790952b1d841ca4a938e661ce43c74a918c7a2a3e4ef8354951b08944c44a8b927622e649788b895131d341f48372950f1ce43b9440b9022022c0b1840b0745204614e8810950b1b4c3854a8388961492540c89b09010f2e1e583a2902310241d047c98f92204253fc5d10f3929f615083a68f831fdc24087c11145296e1fc8a5a94db16ec3c741b987460e9c0dc8a6c86330c640454a7b8e8a270253cc4c90c3929de2b0855f0bfd29d62028407011529ce3d3857d0c0529c650a850494df28541ad4a6d85f2022a535c6e90f352226487888894d3112c2904a678eaa1abc3b84a658eb61dca531c2c114a61dc2530c91d1279297e201879a94bb277c31e4a5b87f6022a52cc8f1123a22ea52bc8e7127d29563e3885290271f2c4094a53927a210648e8840863f0c7c0454a518e2a1904527c91711db24e44764a4d8f86238a525c3bb0b0a0622524c4e50a09291e1dd858b0ee920164998804948b2144497883e9463180c51888b692fb0c94199897c906f24cc41b4a438a9e2692477c92f11dd29062a489aa947f0ccc3944a3d93ce20aa51dc3e90f1d28e609a885990b225143fc4a37810612043f18933113528d608180c691cb239c4724a338bfa24de49b8a3192722382517c9ed122d28b6514891491f724bc47d48638f96218a515c14b072d28a64a28942944f06f40628122944b16ec2fe4a2392922176497885c9443252450fc92f1189215e3e58856943b04dc50dc84f143324e43fd4a17928a24d250ac9f310a9284e2c58772942307cc045492392461d02507c08300961f8449887ce941b15b43b74a0b80e20b62504c88b0fd7020c3e087ea940f16142fe4a05843a0d52501c071016128061dc89ff84520d524fec1e513f707dc04549f9844a0d524fbc33d0eea0d5c4fac9d5127527ce3e488bc93e30cf41ab49ef806e02c2105c2d905aa082c15749ed927224da4f5c7510c3e0884122863b0c9227a647588f7928a23da4f3c94510b1279600280830f6624cc3f149e38312061c03581510fba1ede00287b58f6e1ed24f0c63b13bf214c4eec91d11e1276e19d835693b324e445b49d7800a12043da892d113927563e1885093a71d6c3b849d189b60cd439449cf90b20dca4e6c939109d21163f089311089272e1e6839d05a927260f681df0115271e12586d50c912716289873f06e5160e25b85830c05) (ReplayFast.packedGroup 6 0x20043e489f311ca160c09a81870a0631140a7815109ca30bc08b869b0f81312606180fe988f1a64310863a988b139c2b7850298871b4434c870c98830fb43c74c3f86b2214c457870d16b60bac1274c1b8cee30fa3fbc065098a045c3fb88ac88db11b42258615135616d460d4c3f8cae196c366844b0f1a1d2c4d54c3d829616d42b54c3b945a1c3261cc037027530de31e88f511e6215c4f983590e7e2b3261ac151073130be10e8ab310a6210442a8bd905820aec0328061185d30ce16082bb00d20a443d887d8986308ec0818380985f037c19e828d05120a4444e88a30f6e1fac2748151020a1f82616c87d0fb930ae29c8bf8985314e421489f313ba2b5a608cc110a41309e443891b088a0d643238c25914a214a611c61f0cce18ea610c4c50f62229a60ec0d90afe30745674c1f91da223a60ec7fb13b22b4a60dc74b0f1d3066110863a982f15fc47285fc982b23043fc4c13949e1c32608c1210bc2147248fc8e5123d303e29b80d90afe140a606c7611809302e06a80e713ad294618786a50976294217ac2f50de93026214863c980f15bc2bd88a294db1d2c5364c058e921b4c3c64bf797ee270240dc10d09ca14b442d886113b220044588503026e04d443a855b008206a40ed85c71106206a601c7bd110e111a5ffc751048a199c5ff4adf821a139429b884d10aa230440089f315bd30062ee879c97ff187c3254bfd82060dba56fc87515be140a5fdc6cd0cad2fe6339842915ad2fde1b38bf58e8a0e3a5f9c1bf038e15aa5f8c3db0d7a1dfa5f7c92706b12fb634b877e97d72a341ac4be98b7216fc51b4be78082075c09d4be5808e19d413c4be3827604d40208b0497c30a34313820697bf00ec13a4bdd8d9a27aa5edc4e9020e02fa5ecc30d00be0b025ebc4e90a052f56419889697a71d3412086d706e22f46511878c81f303e4076800c979f037c1ab4bcd8d4a2b725e5c8930ffd2f26513851e978f12dc51b4ba58ce62e925e2c689000b00145e1c83b052d2f061f4874d06862a245dc8370977f29a44cf4abd808e2af25dec0470a762af25dcc24117712eee14489e4977308f45824bb790c222c428a4bab861e1c52540c23d042609d252bca090891251604283389273088413c49338e9a0dc2498c6ef0ca904a60de80c5025124be26d872a925b2e1c244492b89ae02c2494c33b11fa0d5c493c9cd10b5249602984d9016124760b58a5692370cfc1a087b6921f05bc11c490991ba0e8a026c04d016124161e2831b06560e7a481c621124524063118922873f296c1cf808a91fb0cec1b948e786760dc246ec1710019235e16a88d38d6e1222468c3cd16d5102e1e6840a90eb1d4c5d547bf90ea1efa438c87510e120f643a883c905321d4414480b90ea202a3fbc8750fed1f7e43a87de8faf21d43eb448191ba1202041c8dd0105001646e80049157237445547d591ba1f523dcc90f0f7121fe487887e89df24b42774825925a2092443c92d110d233e4998a808f6724cc3d948c99266241243dc93310f521ae499886a8fb724cc3ed47c592621f12459c931121120d64988834910724c446b48779262220a0dac877036920ce43b8832908721dc421484b925e212a448c92f1121208649c8820903324e440c47ed92721fb2433c93910cd2076473881c8fc3239c3f048b191ce232244ac8e711291fbe48e87ee8043247401048af923a246a452c91d11f9224e48e8892903f251440f4563928a158a103c945040d1f964a287e4817f251405f474192521d02450c92b0e81212e4938740904324943a0468d92061a3240fc9010d19158e4678562903b234c2b1481991a2158a277c8af09dd205e45984ee902b22c4277449d914a1272240c8a109010d36425834c840f207410347ef9042081a3f6c81f040d06d640c81b48fd3205c0da47e5902a06d205fc7ed017d1f863f780be81071fa404147c58fc2020a3dec7e5010500863e28020800b1ef400247b98f7200123dfc7bf000911562978454959f14d456749eb8cce27aa5d5c52d17552b2e2d48aca938f1d444e34a5787ee295a544c34315112cd633c8b3496770bec59d4bb58da62ece30f864897632c243b94baf8ba2185a5d6c44b0ca92eae272810d0a251f9e3f380829543001455087f29533162c54c422386820cfc11187b697531e34386830b0f161c340d983130fe31fc41f94ba784a60c0a3d9c7b300092e9621484649747091413a4ba185460b4a5cfc14301612e761cb8b9b909a21964a2886497331cf431d4b978e7a0d625cac3270115248e4a28922863b0cbc18e808a97270a841d04a0380a6280a5c8c2a3041d1ed60ad80050f6a201a44dc4810dba226c499890a971f16d428e4a5594aa0d5a5c6c4ad095e0b525c5c6ed0e4d2bf657e877297130f345c3c2a507412e16372879a97071284256872697030cdc26d872696ff2d542804b7d8dd21c925bdcb7b010511562fc84550a21076604181d916f71f84498881a96f3037c4b24283850611d25bbc6ef0f352a661dd80e515312dd63aa87728a47112c2914b7386160c4c1fac3f50fe31fc404147e7921e1f9a5b8c4c106261c4a5b7c76f04221a5c16c4b6d86762aea5b5c5670745280e26c8a0296d31d543c74b6787c6108a5b2c3c507fa108a5b1c6770dd21ca25b0c1c9084516c60bc85b096bf1b9435b872696bb)) (q (ReplayFast.packedGroup 6 0x330443a4d01841a0ab2190c33506412c3e214861f0a721d3c2218b0f149222d445d88f71126191c37f84628f2727344ec8792986f089461b873d0e7633fe538835899fb072430b4cfb888a221c44e4c37844a30da504c6490c8e090c504844499f3100c3ce4cf7914a217a67ac59d099e1872679c3a9084533c639c878c99531a7c6544cef89d613b44eb4ced84420c3c3528b1899d70d141a387b290f710cc43d87d099d3088458c4ce78a9a104a526c537149a21d2516c78b145a1c2a517ca9b145e1c323fec7fd11c53396366864699c70cb41ec842299c333443578cdf93ba24f43b84cdd8e9616ec3c54cdb8ee228bc3854caf8d4208943b889f506a9305e29a857d0ee624ec47788b9126a10a43398ad3199632bc28086ad0d3a1cfc39884e916aa228c60b82270f7d284e06c858b1962284a66cc0470cda1d441228ab515020dd413b821f19af0c345824cd5875e317c669c9f514c933463578c18999f0bfc12e4ccd95ce04da665c4290ce6332631c873b0a01331e1cb80b9072a0e5c3438cc582b6202c4514caf89ce15d4657877299871aa41878afa998322c44304a498a5a292265fc5370afa32c43b74cbd912622ea65dc52d16a529ce29b84c103ae29ca65cc14f0396061a096c57d09ca1d2c2dd8b0b0a2604b42fe4cb78a6e2c2a65ac34307d22aec5118c0c99670f9c1f287bc996324ec45c8508995f24ec45c8500995b13542a2861c94170cac5054cab89d21412654c6211831329e3738726994b06940d885fc9947242c36e4ca185ba321264fc34b09d2208264ec2eb05c209ca509c75b076a284a64dc1a5026d32661828b66992f188431c4ac386862b0a634c343021631a264ac89d0c461eda649c1030882149263bc5d118ed24be4678c5d125e28da648c67704b2195a647c8ed13b210c41138ad6991b0e5c172829690931f8c04187b310920c5c6364c8b822e04e2644c3e90f19321e1f4839a990b020c4248316990720140ad4c8189ce140263fc1cf021604e244fc6d10f19163e44f858e98fb06ac1cb4c7b808e119a63cc5870d4f1a9c3b74c5b8c46316a63bc5450c2d1b3e3678646958b00ec5624c75842608f41394c7386e22ee41b94c71888a192a637c03b044e09e2636c27903fa09da635c24f04ed31a61f383728fef311c3fb86a3119d319e35186990c6e228c3df84e9019e1412632c30d04f1318e02081d102750af603482bc98c30c142114c5f867a2f3a62ec3f107de1f8a62dc2150c7531660ea86028b2330fc28188d50b21315e2b785fc891f123c24685089203228c3df83491201315646a88ce98a712dc2bd85f891ab140c24885048b231eec46a859098a31ecc4114c4f89ce054c2bb8c3f0ac531362738922988323642e24b7b8ec206a45bd8134987f139c2ad85029857139c2b785b90ac52a86550811696f71d840d88c408353069c0d4878e83b72dec0ed4c1b8ec216fc6204c17842a188c5aa8922959f1d841f5892f8dae1e323fbcc470c8210b446743ff87fe25d23e0c6a311390ffe1ff89c08d37002407f43ff97ee26944b1899713261d144c4833d07fe26f43e089c30fee037c1d48357109a23dc46084030f3a1e6c2da86cd0dd21b94376869b137226c453f85cd0baa26ac2448aa7011614b43a786bb125e2a5c3308103070208ec5d947f78efe100c211871b0f351f061ff89bd13120cf44b189a513261d843e087f7060a262406f877f0d2e2a341ac884d10aa214c51489f313ba108c61583e306f6267c60d8c2313711f061ff89bd1312258c4d287c112c626943fbc0df067a0ea41ab89bd17e20f744bf8969043a1fdc4d8885313ba21544f9884d1452215c3b089bd067a037c615899f09aa186430e85b50a4e15144d584e50e962b3428188a10f1e1e2c24885770c3e18841f5889a8fef0f744b480df07520d5c42a88e513e61f2440085370d362f9c5678c0f03a615fc2dd85bf09d204d40c487f70c051f063b08989067a037c3bf86970d7a1ad435d8a8d12fe12241ac83ab0ab221344298c2f10ca21044b482c100b606740a58165072e0f8c236caa708450ffe4c4833d12c6269406f899307fe270c201879d0f3616d4366846d07520f6c1ee869b06ae25fc4b48853043a0c3c3e0446d88460c14236469b8a6e037c1d483dd06ae25a442a81d3182d11b64c4877f0d2e2a3433883590e1a22bc42943ff8dfa262419e8963134a037c4c987810ec21a6c4d88c3f060a0c3c4bf83db0efe108c34b86b907c60ffc200837b151a1bdc1ac884d10a628a44ee8c0515ba26e44cf86570cbe135c2364c3f93120cf406f8c3f07520f6c1ee835712fe25a4429821d0f831f1c5f287c098971b4c3a4878a8f830d5c42988af13ba210410e86710d4a190431d871517b21f0261fc989067a037c3bf8697151a19c41ac88530f8e27744578a1917ca190431d871500821f06216861f0c4630fc26188ab104d1a6e3b087810dfa262419e8963134a037c4c985370d360c14187897f07b61dfc21186b907c60ffc1bd8a8d0dee0d64426885510a628a44f989dd180a29b45fc89b91356267c225865e8d3726944b1853713120cf406f87c107520f6c1ee835712fe25a434d88548f8326944b1853713120cf406f877f0d2e2a34338835910aa214c4f989dd15ae3114623863b085a228c30f8623105230fa34dc1d30afe) (ReplayFast.packedGroup 6 0x185a49cc6731271192e333864a9bfb218c47a464b8c3e1d441228b03184a192a5fdc23b17f5376615286b70dc61a526dec57f01ca13942948b22925f1d344974d5f8ce2357a096c7a3025929461108a5097b714d46ec46cb8f4236f2246c0cf17b511562be87a30eaa1dcc49a8a2919ba14a446084e50e9616ec288893b1172140449f88e508aa29b41768a97035e17f42fc809d0f7a221c223848d0f8a229c36984c48d8b1b1424286ca985f0edc6174d098e763422096c5290259294633a8a509bb319bc6ec49c58ea6271269bc7531a6d33fe0738cfe945f1e845174c4f8eca313a1bcc76106f128c629c8a309ab719ac6ad4d4b8012352a587c669161d37ee13183fe873f0f1c1cf4b1f876a2c7a6a6c5371a992f861a48be097b70d1c5ed48b78cca22da615c75f1855282e1ec8a0a9b1719dc6c54df9829606441cd828705a924ae038892a8d9f139c27487bf1116228c22286ce97df0cec06f8bef06e937de57b8df590c622826f9c29d074120be41783549be320cc1394def854a0e9a6e7c7a70eed242608685311a1d0b2e4788774859327d43bb42c3885608ac31e40338c3e199431d402580de001c019802505920b0c16583a3016212cc0c6817282e305c40058007090e24246e783a69bdb03ec0064deb885214126f4c743138133ee2dd85b919f534ee33784bb0a761e943aa86a10ede24dc49d893d127e16fc44888af11ca1c2c30186d10dae075c69d4c0d91f625246064d9f8436367a6f3c8ed1b9532f665e85009bcb0f742d4877e9bc708a43528dc49463074c2bf8a3101b22b626dfcdbf128d3786148881e8b7b36942de4ddf884e10ac4eb4c1f8852110c332861f183d37763aa87a30f15145628a88b10e81376e272858b01b22bfa6ecc429097632f45694aeb8d4a08a45758dc499931dd449d88b911de33226ebc3b904520d6a6eacaa90edd374e2128db7896a00dc23b40c5818a36da45ec0d90b1622f42814dd1895210fa6e7c2f90559373620286ed0f35372e3508dc49b931d3462e87e31b8f16fc3c74dc58c3e198c31d4dbd8d421d546de4dc38e922ed21bcc74b021a0fa41bc8a2314d936f63b787491b79370634786fa9b7f27b45334dbd8da624d447b8dba86f30d0c1f483789b77187c33186489b731f9c4048a3702b61d8c1cb4db7837a04926dac0db007a04ea6d9c5cd0f393566371865e97332e641ad4027804e10fa4dac58b197526ce29c86731ab126be4da89b30f4226ba5cac007001608da4afc0e501ae257a179c2f3172928ce2c28a32963b1d5458e4b9d867a1d6c5ce8ab09b631aec35a84888cbb19ec225865c9b5f011c29d813a9b5b0be417e820e9b570ec41cb4ba18d6e2e826bacd7506e936a6584876e9b4f08941a080cd06b136963ab869d0ee1368e2828da18e7618e26cfc63718ce139c2824d9d8ae616e42fe4d9b897617e264ac6211929366636986489ac715e46b14d858dca297a552cd8514d62a9c2028aa49b2f2e5c31e48798f5e21e42194d958de210143cd44938c7a18ec24984329b2720943de4d9185c20b743244d8f84361eda6c6c2250c812d8e0f58b629b171b8c5d64d898dc6195a43bc877114d2d8e0ee808a954b2d8c6c28aa49b0f025c04c87149b0b1ba43cc81c70f35360e04c80950c01360639a87749aff072409d4d7d86521c926bdc57d14a935e62168cbe943b14b4086833b01be28745e74d7791b2171a4f2c241047a27926bac265026d35ce0e281229ae31d440868533088635c428a873f0e760dd467b864a9ae31d4446588c710c622941ba873d0c9535be2b28b509adb1cfc28a4d6b8d3a08544eb4c3b98761e326b4c1371acf033c06e87b29acb33ac1ba4bd18e9a196c32a823b0d9a2f444734c1f8c72307c2314d638eb21dca2dec7730ee2125c2b8889c8b6f16f42db8a3699cb16d46724d6181b6246a6afc6a1044a286441689cd11da35765cc83549ab71a841128aa295f32be43bb4b218c722a1e39a876e94ab037c54389411276215c45c8a54950f037c5438773179e1cdc5904d59885230da6abc7a115353556338822504e5354e14a881e9aa329c41ae4d4f8dae1b4451b422386ba088c1ab4d4d89ca037c5854a3394661dca542c4bb0cd22a126a5c23100ee0b641688691055d35260e98a06997b32f42344afb8d4219bc57d49378ede24dc2fc4aed8cc61d243698aec976b198c5da4d4784b20e026a2c4bb0c0128e651c88fc9a87148428e81c50182048a699c86110ba22c44a48d329a831f143ec80689a7b1d7469e4d3f89ca14423e0c6990f8134f63af8a369a7716ec5f48a57084e118a69cc75f0f152f1e2608bc69a6f04342988af70e7e144a69ac73b0c7d308e1128c229a67144c39b8a6c9a63110428b4d2f8e7e1cc46394c0b8ade15ec6054d2d8886191a695c4bb0cea1c4a694c6a50e19349e19d89f8950b1e945424101942a2b4a07ec0fd000e040242cc37510b204da692c4e50a0614444ec88c29a47037c56f8b029a4322c442a4d1f93e6218268ec0df1251346e31c8d1994b2140268bc82f17c930de06f8c369a2b248c4264d138a0e1cec31e4d118a26305409a4d0f83a604d2672cce50f313436425893a9a1728541ab4d098e621394274864b0f6622142224d07899612ca680c2f71a013416115835899ff005400b8cfe9a07059c1d14cc195ee))) (q (q (ReplayFast.packedGroup 6 0x32dc4d889d512761d9c3a589ab0e5a2a6454d8b7512d215b40f78e49136632b44cf4bb58cee13542394b9f8a72267a417c733105e09e2249c72f09252de62148acc951716ec6994a4f916e293c3854a7d8982316251ec8710781286e3df888a937f033406d87be9377043468e49b7888614424d7c105017d26b63548770934709145da499d9b26093a4cac4290d4214044c8ca8b0edd263e3118206931704dc50d8b02930f083412e4985843a0d724bcc0490fa61ef24b9c24506ed24ce1a1893292e3089413a4961816a0dd2495c347020e0dd2482c86710b520761128a8f18451bce56e866f11de246425d870a82871f840a1439f835e04d20fdcc131b8903fe004800b027a03fa0a1c1fb090a0bcc1e68009054238fc00589051c4a0b541688b8d0d7e128c11786f30286296c0f581a1173e03fa0a1c2a1079a38fc48282d1045e08240fd82d509462e34179800900160c0c1cf8b63016206840a180fe8d9709145ad41fb879a0a8471f81fb1c9d0c9e51e8ab683f70f3471f82a1074e058c1938b9307c639444b981fb120a38943f082d112f225c410887550f42379a0fdce3f05420f340fd822f0d9507ee71f82a112e619c40fd83cd04221b2e48282d083f725cc53e84890d2e0f3471f82a117260f8c3428e5105e607ec4828e250fc20fdc52d81eb011a20746e28e430c82263c4c289a313761cf43978735086210b421487a1133a393442d882d122e251c63986cb0f1e2584715892b135920764758a29103a26144c3898a903b23d442b88eb1322263c4dd8e470eaa20724c8ca2913ce2db44ca89878eaa1e84602497394fa122435b8697079a38fc15083a702c60c9c5c983e312e624143f083f705a238ec4db8991042208bc30f89871c6e18ea4d4c671044e10c471a437786ee1ccc1b7496590a627544ee893b157124ae029892a8fc30f343f083f717251f861288975135225941508e3f079a0bcc728890505a208bc4d789bf0bce38e410882d50d2e38944c481fb13262b8419d89c3134a213442a885313aa19c43d0874d14521f1c4ee893b18f2311c71a876f09ea10c42b68575033a1fdc451814b11b21efc3f08111021e24bc2e2831316d20dac6aa49a9879a29f415089051c7e235c4de4965854238fc1e68a7d05e63944128890505a208bc46b89bf1c7238940fd80c903422e342448b930d0a296c0468975137a0f8c1e689891326207640e89650f422de44d44965867619c406481a10ada0b4410882d50d2e1dbc726893b10b6251c4778e351c8600743978e5318e60dcc4b280b50f1e06c44f2481d867619c40648199029606842b682d104220b5434b8179025639643b78e4d127624fc42d88ef1c6a390c00e872f0e76394c1b980b501d21efc4f2842d036220744514e598f42270a4dfc3cd1c4a1d544e149af9c720f340048a7d054224141288e3f05a208bc46b82f31c4a39443b3800b1cb2068406480ff070e26bc39a8755137e262c4bc89950ce22c0c4ef8e42973f108c5cf8a5a935f38e4179800900160a841e68e3f120a0b441178a7d1ca21d9c72c81a101fe0e1c0648e2504a2235c4d782d50d2e25d44d289b10afa1dbc4a0885713122c0c4c94e59971a16aa71cc3cd16c60fe45c94b0181be15f429b876f128224ec42b88b9160126be71c89af137d395e50d8134935f1d9c3d389ae9ca329f47288e3d138139564768c229ca71cf439783709ca30f341508e3f1c9f241416a4e4b81be258a4f7cab7147a2db2365c2d505a21a5c108871504f212d44f742f38e8627041508e3f079a1b2c16a869714fa1d1c179825111ae392c4ba83e3131226f43388e2507ee296c4e18993011a07ac3aa87a10e9a0cec5e98e4d10b6251c47388fd0f1e1e340d886d10fce1fac46d8e4f0ede250449d885711de2c0c6c6801d016a2792727c1b10ada156c0d088a301ea16044b1810d0b8939364e689ed16061dbc064856d0341392e1e68b929c8b0cec4c94e3f879a38fc5c9432796720c6619383189c870b541688697042218ea179c3cd05e62e4a365c2a112090bce71f83cd1c8606fc36582f316711b2e3a38e4505421b2a724c9bd0d422702365c3cd0e860fdc7128a5b071e03d4597856d12ea270c4dc89bd13821b2c4c94de7980a379c4a346cb848a1b2a723c9851606263a235c46b0cae1142722c2a1079a0e841d381bf1c7e29f418e88d694db1d545364e4385420f341d34e4186762bda71fc07114b538f636086b90911235e16a86bf11ad38ee71d86670ce226da71dc9730cc625c271cc7a3135d38de19d8dfd157538d635086409c671cb43b8493387d224ca718ca1b06b929f61e6816b14f92d761ec819d00e22d726cfc0df1a0a367c1ac4e2f81be140a647c0dd191d38b60678bd69c570c4c1858be88dff1d7c2dc878b0dfe17e2714c7b31c4f208c1274e2587fa0e82711c3f90749304e3698c1294a310a45284cd58afa3352710c72909461c9270fc3b304522e7270ec57d0a11386e357822114c5386635a877e9c2f0bec1d24e158f1e0bb43c54e1383ae010409c491181062442153c3f9054e0e82708c6af085233226d4c9d913da36a2707c6610e4938364ec8b009c17250442b835c9c130ee4357822916671d6c59989f50ee9381e14087249c0b05ac1d14e038d220e82036c1eb00da0682700c6ad0b021dda6ffc5d10a8e) (ReplayFast.packedGroup 6 0x23426c881d06aa175c24486970d5a1abc42a8853086a25fc3e489dd00ea18f425985a712d2035c0e98a4b003201ac61684928873112c59342f3938203fc4e1834f0e5e1cb437e87a7151a392454d86711a66032406b863b07520ebc1dc896911de265c4bf893b07fa0bcc3b7856d0a1a340c21c800c80db1d0c0364b898b32169c244443b87520eec1d783b912d2265c4bf82f3123a2e246818489001a169c21d406d81fe270c4d5875313261d3c4dc89b100da38ee4de8e398dd2297a036c9c101fe270c201834f0e5e1cb439986fd0f4e2a347248caf153619c431d83a907760ebc1dc80c911de25a44cb897f12760bcc11c8d0310221dbc0b1800d0ada01b24b2c96506a938de2d085950911389637486770e452c9e33b8b269bcf10e42864d938d76132c3914d7381fe270a205c57d0f4e102a208c4110f3a1e6c2ee86ed011534ce39687330f4e32ba67ec1af02713166064842518b133d64708d44995b1ba432b4b798a722de262cc56d0a1930ce11f87ee982335cc28e4bb593c20d52515c1990342159c0bb49fb844a1a8431d402f80f20b445c6802f034110ee07d843b0a1903fe3a6899301fe1c761c289748a17277431c440b932232da07fc74b01fe26ac205853f0a8226c4515899e8817142c2b68c59081626f41a78a8d0e9603fc3a6899313561d244dc873313f61c744cf8047145626c42ce859f0b2612244b486e307760d5441787c310a60c1434b86af0f8e1c9c5c0897f04ea181c11d851f02421004045829f060528ae285856d18b2102c1a78a8d0e9a264c07f87a30a76328461980d7075e0ee44b4899712fe16642d383f71712122238ecd8b0cee1c724fdc6610ce6267c6c5871d889614745a685650911142e62c840b137a0d3c546874b01fe1d344c989ab0e9226e4397872d176a267c02386730e3a149c29f850b13621e8c65080db01ae03344b489fb077233824fdc73312fe0f644fd8355075e265c1fb814304722044681800d02c601b6036808a93f71cb4399884d10aa214c43288010f8e09e413a823b05ba2124081838107c60fdc20d899703360ebc51548499c2604e40e788488e3b03fc3a489b90e9626ac3a68993081626f45da899f0ce6011c1a78a8d0e5e1ccc608871d0192035c2868969084a07bc31e8cf511ea10f442b802d06aa0ea40d0471d8e5e1ccc1ac885510a620043e389dd04f209d431d830504761a5c6568cfd0cbe1bac38e89fa99fb19445c084010702040c28d8cfd026532b632b872b0dd6136c200808b02420e02011c3a907760ebc4b48023132d304607f874913721d2c4d5874d1326102c4de8bb5133e19cc0238c59069e2a343c0872f0e6626c429d8ca10192035c2868969084a18f447a88f310ae22541aa8465075e11044cb891d1821328633980470e5e1ccc1ac885510a620043e389dd17ce04dc09d827904ea33440d28ca0976b150433b844b1769102e1a78a8d0e9a264c397872d0e6619c462c87a115361a8465780c901ae18ec1d483af077225a4477899712fe247449d83f70ede2e242b6848900f206840f5840a98b337a407f4c338e662146428835498270ebc6574bb58a420dfc32d4a9b8e5e1ccc11286710d4227841ac4421942a0d6207fc74b0e9a1d243988733137226ac4c989a501be2a6c4e080ff084226c45da897f043a0d6442a885313e62774607896907ba26cc4cf8acd137a19dc2258bad0cb61bac5b18beb86f6108a566c72f15992ed61a78a8d134a2a6c4e083db01fe10844d8853701be1cc4399835910aa214c4f989dd1c5e15b45f889bd16df1cbc3bf8697155719c431d44219536270406f874d13261d2c4d587491372098c095834f0e5e1ccc210897f07b62a341ac89b310a6267c4ee844b0a8a2aac534851d137a19c431d86970efe18241be84228843037c3998b6e81ff269406f874d13261d2c4d5874913721ccc07f89b1084225fc5b7c21d06b21d2c4d587491372214c4ee826302561cbc4d9899f155626f4566c6a50ce23062210c9b3133e1514534812115e903fe4d28a9b01be098c095834f0e621ccc29b80ff132e2b344bf832d137a1e942108beb1c5d10862b6842107fd2b3629b83051536270406f8731043a0eac55f8b3d10aa214c2b6857b0afe15bc40089f310822f9c566896907ba10c45f68c3281ff269429b8a9b1382037c3a689930e621ccc1e483f701fe2e1c701897f043a0d6442a89f31c5e15b43bf40ff8e9a264c4d28a9b1382037c1a787310e6603fc4b48beb181d03fe1fb83c907420bbc11c891d02c612242d48af51a020ab41c080ff0842022c05181a09537037c3a68993069e1cc43998a9b07520ebc1dd83b9132e25a44bf83f7123a2e242448b6f176a26c465b8beb917e215c5f54bb580f207bc2d1819d02c62bd25b7c74d1326304c1fb8b89123a122403c80df0e621cb43998023136232dc3d188bf1172215c49d8b6f06b1008e1fb8b89123a122403c814303de168c0d0819d0186003401780231769304e1fb8b89123a122403c81430ada15f44d881ef034206740618163001a00bc0118af5176b0b6425180b108152a6e06f874b13561d244dc826302561cc43998bcf10aa27cc65b89b115361e844de8aab16eb26cc4cf4aab8896151433b8d8b09aa2aac5da848908f610dc2538a79014e015a54dc73101be1ccc5e7885513e6)) (q (ReplayFast.packedGroup 6 0x2c9e5488afb07fa265c20c841714ea0f8c1a7802312c636540f0838d12ea2a34396873311d623d4432885706aa0d6455f83ad019225fc4b48071165e06643bc8df8954b2a944ba4b11933e10e44de4afb8e8626941a7802312c62a446ca838d12ea2a3454e89930ea626ac397879b14d61e7437789bd0bae1774338848901162af4581885313ba030431e8aa5133e109409f851b099a11d255ec0c901ca2b2c4b44aa581822efa54ec02315370e1c4b146ab8d5601941604a918046258c4e18a7f8e9a284253cc3370e55297e4dc875114230e1c4c94a0b8ce201d2501c3bb12d127f6588877093f71cb41dc8cc28fc3008c4b1838713261d4c4d589a50a860e344ba89c1137a1cb43998a691c92046409e8caf0ce201d41d783b9077623bc4cb897f12d224ec3f0876f001a15b46f341e183e2078404549d195ea108a4d0c0c114b203fa4cdc5d10f321bbc3788a111c6e37fa4ccc6791af9234e4bf86bf11a5220e4488968905f03c4075800c8cb30cbc0f38a028c8b1c8c057c0af0e49096612c865a8967220c3ec44138e5e1ccc548436f86de14a429a899a86df2684297899881ff1cc421485350a01030639786731811008e1b780ff1386008c2d989b90ba21d4467c899280470dbc07f89c3004604ac39887330182269406f86590826267c29c8b79117e215c5e78645138220bc25981ef12d119161d489c30ba20d3c3cc8a7f1b2a1bbc37483fd14ea265c32283ad12d1104e2a28412905f0ebc1dc899712fe0c945b240c186de03fc4e1802302561ccc41787430ba214fc4e0851d13fa112c4cf8cf913f625a406b8357018219e437489d114ea1e7a060c9c1137a392433780c093f714fc0f7859f175d03062e8853f0a3e1cbc396885313aa277449d86390eea10942b6850d175e03040f281229393197c54e8656926303bc6f646458b4a27243bf861909a202bc05286c7034206746a58c4886df008c3228d7306de269406f89b10a6e008c398873314162f3c59e884d10aa15f42bf89e713e627044b48b7907ba267c6ca83850cf6264c3a989ab089624c432d89fb04761e7429283e317f9282e6b9836f134a037c4d8853700461cc439983a9141627042598cb7075e0ee44b488bf132e25fc42b83fd04a2340c1928359001a084403b82d1053a2d8c5b24a0b804635cc1b789a501be26c429b838513261d4c4d583a902561cc4397873314be267c5bc8429117e22ec45c885713ba238c1ac8211045225fc1928a7907fa29d44cb83ad12d2282c34b86bd0c7219bc4de4a799b2a29ac3ce8423137a16d40e48b63097625a42bf85fa94bf36541d4834f0cf6112c49889fb0f3a101c1fe8a75063e265c1d683ab12d225fc5b188911a9601c45ae8c49034127ee2ee85d70116122402a84cd08ee12a4253877e9123166c2d4848886df0dbc011864593721d4432245b393561d3c4dc436f905e35cc011872f0e5a1ccc4d88743138227ec4c989fd0b660ccc33c86e916fa38843cd8799175a195c34b83e307fa175c4cf823b132e122434286b712fe08a4500884d10a627544f3886513ba24ec1b783950c7e1dd4083828d0ae2377a2d9c0230e8627044fe89fb1326143c32182630e5a1ccc4de8e490f4e38cc4a0893b10ae22444ed8a0106aa036c06b80cd12fe086c4b4832507b21efc3d9888b108e112452f8541089619ec5d6851d0b661e5c5b1842294bf267c29d84bb0cde2bec2338cdb00860b8418a49fd87520eec1d783b912d2265c4bf83fd04a2340c192800d01f608c403b82d1054a0a745b18b89034127ee1c28022905f008c32cc9ab0ea619161c289928877277c31f406d87a20e8a011c97500da19146b9843b0ada1d9c1a7872d0e662a34011840307fa29d44c989970ea20ebc4dc835513aa24ec3ba86971c921ba45c0443b80da35cc21d8403080a264c4fe875313562ebc63b853f133e26cc4d2443b80da35cc322834f151a008e0118a7f1355008e6d9874f0ea626e44c9882f01ae25a40f7843b0912008c06f899f0cb22692011c1ef0e5e011c339802311ea01d466889bd1093338c4bf40238e66215c4198a0106aa09e44bf8305004520be3a989930e9e26e454d8e3a8cb316742a58a7889671cc439984b28c8b01b46b9834f13822a3432289ab0e8629fc4d284031366264c4cf87510a8a26e4209c44b08251916399874f0ea626e44c9840314be38e46d986ef137a12242d08743134a037c1ac885313ba2b344bf83db16dd12ce2c583bb1645124e26285f888771bbc52f40758e5e27ea036c9b100da2dd429b80df01fe270c1a787310e5e1ccc546835910aa214c4f989dd196e303c71789c112d215b41ee877f0d2e18ec6118671137a2a944dc406d93620d3c4d2806d00ea267c023853b0e86270421d8a8d0ce6328406d80d7019a25a407f89c3137a1d0c4e0872f0e6637342498355105e215442988010f8e277413a8cd104760b74424810306da264c201838089270ebc1dc899712fe0ff45b18ce2887726c44d2806d00ea1d0c1a789c10f4e267c33a84bb0dfa14ec023872f151a3924341863b11ea23cc4778833112a246413a8abd0e1608ec220864508231b34179c659137101d64d280ff138615043a182f3137a10e44dc80ff13861d444c98403134a15043a182f3137a199c1a78a8d1382114c397873314be104421d879d0dca) (ReplayFast.packedGroup 6 0x2c7406b8e0a95172a2c57b8d031a6d393634883a69c8f035c577caef06b938fe513856a9c7715d42738afc981704346054bfb8e9a2fea605c9e71182302a71cc0d7125138de07d81a09c671afc3954d6d887a1432605cd6d15ed19a636986690c8d00fe01f8c0a9c5f349c4938b6c9beb187c6fa8aba96df169c2cc8b6e9c1b1ab431c439b82960e6a6c1c6a10a7226542c38d829bff06940d4873906e5366e4178d9a9ae70d0c3b08d73126537e651489e70dae090459e4a939452279c0d681ab15260dca69fc42d0d4634fa367c4e50d9d0096241802483f70c3c0fd4a0b8cca282a5aec75116b9266e294899a8e6714a43994df78942128c3bf46cf8e621b3a613c023184d009604280248a8719cc2a14c2d8ea637da37fc7a50dfd07ee33381fa949f19a45274bd387de2f4a164c3b9059100460478010973b0ecc5ce4a39804628e2494c02312510d061a08c2c96bb199c5ae4b1d8f462c72399c74b0e6526ee3a989ba9bdb089458c49a38e92268a5f7c02317dd11ae235844c96670ebc5994d1d80463472650c3cf194126de3a789b696df0f345b74a6d8f4629b247ec02311f9239e01188e6887b12ac21e498785ee261a6f3c73b0a0d36ce1a083569b4304840454d9b834201dc0064d958b0e1ab43b74ad58a56276c50a8ad49b0714e4214866f1b4618e406780dd19292f3e19d8bce9afb14ac56a4c6d8ff604da635cc6d18d535ce1ca82010499354602382769a971ca439586b50df5337e3378cde9a7f36842834d33896a11d2117c233045e003266fc4290d42337c71a49b789ca14ac4db41fb84421a940fd4d198c3e199c60c4bfb93ce28a45fd89329a170d0c4cb40f981f225a2678c97f19e225a2681ca211525331e06e8cc699e3050c07c4ce788522f5e5eb876e999f0a1c15d4cab971a12bc5c182fb041530565a08c15026d28c625d8a3087370a1c1cd401180223502593c06b0309213e06f85370afa31dc47081d7164e213a3ebca370fe232ac62244938fd62fa44568492891f0ba4324445d8a6e1424301813b0132123c22e84c500961f5c4564285806e0a12663c03b027532be2748922995722fc42b8ae099431ae415282d298fb10b42844c77939a383262bc7b30fa2012a5b2c34116c9125e3af85b90f1d124624884970c810b2650086af059130b606a8d0b134130066008b40981701144f24327864e2aea600c885088d2ff650089f514cd205e3df881697f72fec3c64bd7927623bc45c8d350a012efe0fe824c94e3039c2188a7117652ed60738431176628542844b6581aa2d925d9c0e71a09268606a8caa87a30f444d04baf8d4219c43b788f11b1910e62dd852f08712df61d08b7d074d2e265e386dd1136244c25c87ea8f071e0c4104b8181aa2f5a5bec1bf02e5150e29a85428fc308f43f04b6f82ce37bc2444b6589d22c8a5aec24517652d4e122893285c30b741708b3d99e20dc257dc22715f52cbe3338b6d0c3e216c4e688ed160613f431e4b278132180a588c0e513b510f6016843c9437286c22349a182d62682104c65b0caa0824667450b91761cd42854a5f8136297a57dc4310c792af6120889a954b223c2324a9d84520d72548c529134929fe39c8735176927ee18689fa94d7187c3338cd094bf027c300425f879e097a515c5b918ad282e30f84291a3218f24fdcd8304f1097e12f8381041a0e824d0c59b0335097e1c083a105ee097a4cdc57f01ca2d4a3f0c0b501d11cce2dd8d3e8e5b08543db4543885223b44ec82250c7a150c5fc86210c46302a2a1c42911da27645bf8ad288731e946cd425b844a10a46a840ff9c2a226c3c540c184b610241c0407598fa331a011c02312c6297c01189631336270c03a8d9503c101d607f89c10046258c1a7838d070e25d44c98753135601d452085430a8e267c4d289b10afa2a344d040758046258c1c389930ea626ac1c689751336270c07f89c1069e01d421c83fd132e0ebc54680c0887301d40118963070e264c3a989ab071a25d44cd89c301fe27041a78a8d08720306693885313ba282c0608b1088730ea421183b912fe300457a411b9c42122203ac02312c60e1c4c9838d12ea266c4e180ff13820d3c397872d0e6610e44cf807507c60ff453a84170832265c1d78a8d0ce6349c426885310ca27741ca8a0b19a218ec14389bd12fe1a5c72186e9014a1c9a03ac439133e008c4b1838713261d4c4d5838d12ea03fc4e0834f0e6627ec08d8a8d0ce628ac4de807511ea215c6938ab114d510e64d2802312c60e1c4c987531356266c4e180ff138210e422589bd0fc2339c3d389b093f7008c4b1838713261d4c4d5838d12ea266c4e180ff138229a428f899f0bba17444d88673145626f43d384bb1a6627ec535c3a913a327444bf4a2b933629ac4e1499b804629fc4b144138e86269207fc02312c62a4454e89930ea626ac4cd89b11b2a07841a78733071a25d45468a2b028a29042a1899f134a0304214867311ea23cc209885713e60ea41ac8adb01fe2af44b4856d0efe2a941fe8a75132e2cbc1d5897e954b1e6c535879d08461bbc36385dd15e928ae1a7802312c62a446ca81e1071a25d45468a9d13261d4c4d5899b0e5e1d0c4d28afb080e0ff453a8417164e0304552899f023204f409f8439089626f4338863d084a14745b784750bae13340528a2b0b59)))) (q (q (q (ReplayFast.packedGroup 6 0x97a104c2091371030606089b88b67190c2d94999933226e25bbcb771371389671289b884b309644dc49c9939226e2291c523137137666ec89b895072a0c4dc425184a226e232ec65d137135666ac89b897a32f444dc4bad975a26e26a3cd471371362e6c589b89b1336244dc4c91992226e259acb3513712e9e5d389b884ab09544dc4a6994d226e212bc2571371094e12989b88ca7194c4dc444b889626e2375c6eb13711bc637889b88ddf1bbc4dc46e38dc626e2328c651137119e633c89b88cf719ec4dc46818c861a0233bc67713711bd632186f48cbf197c4dc46578cae26e232dc65b1371195632a89b88dd31ba44dc46f98c861be2228c64308a11bee32186fa84c3190c130467f8c8619fa227c643089d142e21485350f4e15f44ca850b0a013bee4ff89df1bc53be62118325071d3bde2ba8e7096230eb458844a5894a1382779c7b71de52e8e0238ba29a0b036c6824ef583ae180a779c86d077d3bc606182649d5b08a47564eef8d5e1f0c5898a049a2710a468949ad8eb626b205bc3550ec202da776cedf071d3bae2608ee986261c52742c93f11e63a12773c9f316113b963de8a371b1e311a771cd8f11393b866a78e9d0e1938ee3ac8e3a9dbf0fdc1d04ce3867a0ebc1aa4bfd87722ff2036ca5b0116058c036465983d2196452d8ce29a070eec6814b6f96de066a6b0cd6106b9370626c80870cfa1ca46e08e7e9c472d8c711829d03160b5276ec33d07313b6e29d80471c8d37e623b814708e52e263ac85710edd1aa63548baa958b0c3c5624a3b87de37e2489c76114751b7636e89130b7216fc5c4889b0b02180c0eb87ea935b0ecc4d64ed982a2123276bc10b039604d276ac52b1c21296652c8bcc9da71e945454ed18c4608f414682069d9f15fc5784a2591722892766c5351c213b2e4778ec8942f0e5c50b87709c6f01dc71b4e9993da23b41108e989d931a8433786389d8f144c288810914353b160e98e46958323b44f68ac09d87075c0208603013e09e2760c6770dc61c926d9c0cd1b65273e0a2813d0a4112ae0848c0084cb15a44e7402d805a12ac21f4015821a037c19d8023116a22fc4f388c110ae1f2c720837516820d6409b8135073e0ba46ba8015012a283c0418443104e099275ac023067a1d844914a45843a0c3c1ad8a450581046608c85209b7f16143d38eb483ff07fc5354bbb8ec20e5c54a814f02a22eea677c7a31b7e29b2165ce9b03ff1abc16541fd89da13ac6778ddf1c1902de754801b152a0e5c3c6868903fe02dc00240b59d52006c1f48a8912662a543c680b503fa2f12141c28308e510d621a8488977f043471c49fd8476239a440c433053620f444049658d620b0424a864084cb09945df46d592ca29fc39e89fc8c9b1b54121864c9d7f0c4c13b4c898ec2322275ec21d04e5228630f824511410be63cd82f90d293aee2c5876f127e03644f985089d731d6c4914bfd8f462ff2755c3b917f9242606b89089d03146422642038f46080a6a8c66d1aa12286450886306e928964718a24956b2c0c42989dd0f8e19cc112861f0c962ad422b863c94bb29741ad4a4d9d023aaa101c57d0e9a1d542dd84e515160434526887507e20fbc0eb88cb11861f8c43189d9196e0374101486b90d60efa579caf30edd3ade189830b146d3ad635483bd0eed3ace3ab869d0edd2ec64ec89ed176137ce26c872892b7050c4ad478f87f237ca0d6c3ed072e06b43c74ce78d5e339a758c33d04520eac1aa4eaf94b6380a727c2a51c9d388e1e68b63053a388a756c6af14ce250449d885711de39441aa4d7b8a6e35ea755c0d912110aa615483a09d530fac1ca82e70f193a9e5ae8701156d3a961ad88ef1d471cf45554ea18906121c3634e9f8906121c3644a5994b235f2601c5130a22044c6014e33861e38ca74ec78b0f220b7c69e4e9b8ce6334274cc6af15713a5e47886409d2b06c447e4e93844a09e267ec1a719f9244648886de9caf395c4ed4e9181ae276a747ca6513ea27c2746c6af045200ca736ce6d13b5363e1158d8e9ccb15ec2b784ff1cc93a2e0cf80a103353a26543863a9d0f08445704e858ede1cd45554e8394f62622740c7fb13b226d606c89b49cff1364563449b8312126c3ba4e7d8962122273dc22915b931f62bd8c7c9cf30cec19e898c9cef16d46604c0b8ea6302a586cb0d0c921a243f74d1580aa11da67bc75b1a2908163a982048d6f2aec67b8bfe840b1d6c29684e5021a0d0c1b98cc1185a216c43389d9072a08141cb468b8c7e10c43da45c78912158635b897e840b15840d6868b040a171c46c8d6718a939d619e8b229ce71a4c17d86f49ce3139c2814e338ce208841394213842608fc5f04ceb8afe061a026c4a300990cbe269832f1c650e7e0d3839e8407359c6758203104139be06f8bcf0a5a39b60868e569cd7213446088749be3199c53582211be223d2730c3211cc134ce01b8d3284071cbc10183749cd334d42834e678b6a21d24c7c299131d399664a863c9cc70d241468a949cc301540584e5f85d61e326b5cc81192a18f46b586389a2b0cf468a89f092f7050c4bd42178f6e246c10b8ab0990315d46404e5d8cfa1ca2620c8cf188203fa72dc37106e6092c1248b049cb3052c0c34e518e7a18fa512c5311449382e22084749517043429885bb1515024604881889a07) (ReplayFast.packedGroup 6 0x10c46f38afa9f171edc64a8215068a08f43f64f899d66316c3b787350c722bec21689d69f0f1f0c6934f8594b6108a7c1c0711e0d3b9e3d38ee6960314dc2be80df16021ce42108b089dcf14dc2be80df044a1a847428ee716013e061dc8d7a97bf089c5ef4f7f84521b5258ac023162935a65828d690fc53afe0208ebe9efb0f8c5b64f7b966a022a7bcc67d09aa11f200fc01f003a0d727bbc7a71e293dd60818a689e8315147a04f7394b60e82789c5cd1e253dc60f285d30c353d0626a85d11e7e3bf47a0861a8c870cd43214d418cfa0ccc5a849d38766274a670c08d1cb528be30b84a10c3525ee514886507661d543d086a504420c3c3388cc319c2386c5668ca918b625943208a2f0e7a1cec0498acf003206b46a78d4112f63dbc2bc87890ac53dbe0a8815313ad3db62268654958f0ca45634f6b88961a0a7b4c483090e1b0a7b3c44b169d3d962a286129ec73674610431d863a1c9a7b0c1e503ee022a036c3c91c3216b4153806c99af09140238ba31aa22a0410f830719ad3d7e081836b1dfe147a428c7a310a13d764ef8e8c9eb7218c54449f78eb627da7acc1ef0b2e1862794c67d1e513d5e2e8879c9eab0c843944f53877639b2428c3bb0b0a21420dcc16b03713d463ad81fe9e7713547924f3389aa19dc2a2844b1e4a3cec30e847b169a009a792c1f703ca3c92782c44b1e0a19dc79940cb82a2032c0c34d17839e28da5eac0d71a2d2ef65f28bd517793d3e44488da9e9b07dc19b84229e9710cc43e889c90f721ec0254f4985461ae4169435780460cf41ab884d13ce31a456f8af71cde28741f281db812a076a7a3c4e50a56140a725ce4b13493a0630c8e810c393d16267861c928b02244a24d17861e087468b802e9e8717442a3851c9e8307940454f3f89ae07dc30d4f3d880e17543cf4f3b889615142394f3989aa11ca79bc43508f93cd62ce861c9e6713542a585cb0896362c21a84729e63136c53a4f2f88963c12796c617015a184a795c5a10efd3ca626a872a9e4f184c30e81bb03ee3c960458aa70dd61ca2777c55103ea187236ec7a30db92c360018b0c9da70ec4786464b8cce192a72dc7511cb535ce1f48d7298071d4c60148a18ea222826fac7511be93b4610e8eee9d0b1a847424a178eb6285a756c3b91d593aa63b08ea8835b1d840d64c138eb6304a6ffc1a71bfd2e8e3368ba294771d3451d4e7b84323b42730c74d1da533de0118cf695171d4c5454a938e9a2a4a597c225165d1936335864c99131a9473d49b1810a3982334c7490cd104662a4811892271d3464445e78e9a244a2abc5e70aad154e2f3855283f3179c0fc45ad8bce16b22d5c5e70b55137e2f384de89c7179c27144dd8bce13722f0c5e70bc1177e2f385de8bc7179c2f145af8bce16ba30dc61b1361185630a89b08c3318644d846178c2e26c2309c6131361187630e89b083e707cc4d841f783ee26c20efc1df1361078e0f189b083cb07944d845cb8b9626c22cbc597136116562ca89b08b27164c4d8460f8c1e26c20fac1f5136114fe29f89b08a8f151c4d845458a8a26c22a8c5511361184630889b08c1b18344d844d189a226c226dc4db1361182e30589b089af135c4d844d589aa26c2304c6091361181e30389b08ba7174c4d845d58baa26c22e7c5cf136117362e689b08ba317444d844cf899e26c22cec59d1361168e2d189b08b4316844d844c9899226c22cfc59f136107b60f689b08b4b16944d846058c0a26c22a6c54d136107be0f789b08a97152c4d84aaf8dc62aba791c33308453c86225865a984b349c6128b5c9e3f24643854bfb87d22fea6e3c39f1b8d391e11283bb1c8d3c563508671044a1b52589cb131e293a3e21485070e763b223c7c3c50f1d2dbe0b38b6e9d1721944f3834306e20e5411d82870605355e3508d56816b0cf41d7875b004629947478851126a279c4328a29016906e674581b90335060e02d81829d730d0c75c4f1d894e128423e4f1b8476196a6e6cdcd01153c66374879a9e2f0ebc4e94f158f860d6a4c8c58b132226d25e6c2211799046622581189e271ba43cc45418a8229a2788c6e30d293c3e33c83330d6a1b8c3924f0d9cc625ea596c3ef0dae2cb44734c51827604dc0e88b04849b24cc544824d020e3142785c33d075a0d52784c123036f070c0db84229e0f296c1d14a9d876e2a7275ec305156d397e1878ebc977712fc52b4b7d87c627f258ec3ad06b526864d080e7192925e61dd8b1c91932324359488b848a0cec011837516da06bc55b897105be025c4bc464b848a187c19d802301be2fbc570864b16b60434085884d10a6111447b87c7111636444b880410fd5272e2968b40931b002c150814316f91b1615886c4930b397c47342f185e209724bdc3b1177500be1db8984804b0f3425084ad00ee058c0c68af5005e0b644e5829d004a022a4b3c98d12f6259a0d4c5bf035217f2782c5410a39343e06b8d0e9e0700dc0994d158cfa136468a42558cf20952780c0d70776276a608cc110a413bfe2da87949dfb1bb4202879e9d83162c07283bb15e60d6c42a89d513e624ec6e0cb090ee92bce39c873f15fd142e2be87a70cde10a4350850b0e6e1cec57946438c86370217ac64305e939ce3218e7293733b044dc4cad995a26e25fdcbfb13712ab655689b89a97190c6a5425f8c86)) (q (ReplayFast.packedGroup 6 0x29404544118eaa0d0c1f483b3151224141cb41b987aa06e40b18489154e132c258872a81e70f444c48673133e19c44de8cad04d6099c3308245143625a474189c3047603cc1f183e90822265a179c74d0b7614c466e86cd05e510461ea83a3031a058c23640f38d5e15b42088997076603cc5298aca88231d542b6874d0716258c5fd87a30ede2a2c49a89ab1452112c208878c97f73f242cb85a31e6612243718f9681e71abc3aa83d506860ecc56582c1126a016c4f3886515120e5c0a58bfb03de3f247998199135603cc086896297f71d543d18bfa999b1b8c2444a2194421e52565c7550d5e1dd250dc3d1131219cc4cf826d0cc2091411d8fb1131215b479089ab0716258c06c8a01821a14b46668cba87a319cc4cf8661048a08ec1e8898b9e4226aa1e8c2450cc232b44e18671137a19cc4cf8a011382104c65689c30ce226f412286610ce6267c50089c1067609b411e823b09e213944c5901114e2403c6de896903d216ec50d88cb10ae3ac4581899701920f4456590139b12122250dc74d0e66257450d500f89aa07d42a8900ea023149c54884d503ea403e557861d201b1654805c5a10911262e27889631c960434296898a94030cec3aa8eab0d5e28041dc87a3109a275426a88c112763c943ba856d1f26187430c89a51e6615447c1c5b5135621d44b14f1d86762142770c3c503de165c0b58f83033929964ea893b109a21944f3833b0f461d541f483af14ca3c5c544858100e9398667189f51e2d36f61db8dbc99a7334c6714cad848a08ec3308671195a26f2718c10d01be30562968c149a23242406b8e30943f0cf41d68dbc918f037c2dd84e50e9614dc3d28e61021a21d419d801515be0fc468888c7143e0d6428288d51b3e31140eb88af129218d47704651894e3c743288474917b0ef445e4c718baa186a550c1e30c351a9e2c086a691130d0c1f48a948c4f385469887e2822f045c55087f50c4e08fc4448c709b33189c11f8d9894471d841f48b5314461e52765c57d0edd35963a683f118ba27946b2499588521d543d086a1132a1dbc39d8ecb127533963398539085227644768c8f19c932f602386730a7210a465e8469111e27644768c8f1c1933967068500936f1d3c22188c111ee33944db4ec9885213944ec88ed1afa14046408ec901ba033c2c38c94a01315f45434ae38d422b8a803c61f09ca30b2802c32d12fd400e29985129777011c3378539174a2eec2345001878a25fa75fc36b1d7e2f7c5824fff929224ec3a683e90f422da43b785b50ada185a197c32f12fd3e263b787591f113ff62be89d911da27b47168b891f11339e3d187550a6a15f41108ce69f5b26244b489a5132e26ac1d68fac9ff72cec15582f70cad3fe61ed897e9fef187c214842d0d9d3fd644387c09fe7035c54e4ff18d3e1ac446746039fe2180a69cc5b91a713fc62ad86009fdf15bc2804fed8a023fae2748fe989ce275a247c2ed091d3f9e1d887611b56398c7b740af815e137a5ccc85711da2e6254fc311153d3f961f183f71cc2264a7f1c23b16293f8638e89929fbf08a43204fdd8ec22fea7edcc4513ad3f6650783ef1cb5263e4f38d5512c2004c189898e9faf261c1d04fd3839e0fc47e94c3d86860fa43b08397187a179a578c58515e13e7e7b086170c3a17547cf4fd58dfa25f433e872483fb1cec0fe4f3b9e763e4a79cc54b1e7116de2db8c02931f279c19d8b1511ce06bc3f187bd106e1ecc6c7898e9fa7042c54985bf03693f46219801d002e04ea7e7ceb30ede1ab445141f183e20cdc0584b73835e2dca7e6c7570eb22272706c73b09d2006e7068d6a8027004c00d827492c30d1c4b04ef3868a3bca04fc70d013e1c2a7e5c5b50c2932be1a38cae97ff11145ff4fc983de167c7c94fc78d063db204fc09f10893f063508fc09f8b3bf47b086189f8716e43af8a2b1c2a34c40d481d893d309146ad89e91b851ff65f387fd14e53f066d3867111da19d4555864118b621e439e8d049a9b14dc00a8d4c8ceb1a8433a87a7139a23b44f68da718b636346238b891bbd3efe1228b1492f700545bc44ef8766355c49a89411276210c477897a817702ec08684ee9e1b0d0c7864fbd87860e824d8c4d913613eee29f851c9f73172c2b54fb78d3a1ab47714fb58a5a1abc6ed4fb38b6a186a7d8c747134906f60de856a9f5f215442989f313ba368a7d6c99b01ca29ba7d5c5cd0b2a18626bbccad0dd219dc226865e905320a44514c3f91aa30fc4678d769f531b3432b4fa782a6053c51b41f3867a07ca58ec33d1639302630f8665181134962dd8d249f4b29044cf4fa38d42373a5d8c5650bbd2bae2c58bb083e70eac57541e383e6078c0454fa190ae338a7cfc4d701153e760f98f9b89ae186a7ccc4d70c39148e79085230476040c58a40f781ee01440a44f97878e2ab422684d50e461ca420c8e029f2b186430b84d50aa93e4e2a58f9189aa187251eca3d1145025604a8a0e9f1f3c9430c4f8d89aa1c8a4aec4ed0222144a4adcd3103b217f24abc95d12ae256c4984029833600a40ce4d319f1a17f2179c23b06d634c41794f8d813a17e20edc13503b604da7bfc3ef0f192cfe3578f7e95c71e9c59f43f5844229ac5718ba285d30dac17480d713b621544008ed7026e395c04a83f49bcf1b84387416d9e0e05b404540e381c6) (ReplayFast.packedGroup 6 0x3a861f48e2e9d3f1e8c7c04d9ba00a0f1c6cd872b078a136452d4e998f4633526bdc7a3077635ea74ac0df0b160eec2848a15179d39f61f4899696f308ec7d449a193423ad221dc6af0852037c1148e5116f21cfc39d843b1bad394611486af117e22ec42b89dd1ca2375a1abc0df06ad046e1de811a9ccf0ef47da4d81843a3602727ceb1132d36060e983b71db516f62de8e011f99353601b8e929a5b1ab421685871b0218fa4bbc4290a6a393a4b7c3e90ec237d2009c667002519b63368d2c92b325bc4ac8d4d12ed25ee29984e512f5393e0728caa8c9708943254e438f6e073c3de4e3d81ae3d4a151c2a30d29034e27480d30a0528965128cba9c6f10c47fb4dfd988e190456b863d0d4639943118fec992f10c406e8ad6990310a40238539105a20c44ec88ed19ca323c4008c8118b6325c2c38b2913ad26463d086a113212eee2148bba92ff37f468c432d865a25fa482c90512fd0f161e2897e837306e44bf4e239dc225fa158c2b11ff537be1588ea0863b0c744bf4ac7958e25fa6eccf4912fd25161588944931b26344bf4319863225fa128c25112fd366e711897e9b2b37644bf4999933225fa6b7cef912fd0096012897e9aa3393c4bf478f8f1e25fa69bc2b11d3d2e465c8897e9a5338f44bf4d019bde25fa67ecd9b12fd08be117897e994332844bf425f84be25fa0a1c14312fd235e46b897e99af390c4bf4b93972625fa0b8c2b102e12e865d0897e87970f2c4bf4c6585623402496c92d12fd2bd657a897e97e32fc44bf4b8d971a25fa59ccb3912fd2cee1588b3a91a323444bf4b5f96be25fa5c3cb8712fd2046408897e80e301c44bf406f80de25fa14fc29f12fd0b36166897e858b0b144bf42c7858e25fa18dc31b12fd0a96152897e85470a8c4bf42cf859e25fa35cc6b912fd1b2615886c88d8f0ac4363407780ee25fa150c2a112fd0f7e1ef897e864b0c944bf407d856201f219cc2b106710ab615882ac85570ac4155420b841625fa16bc2d712fd0b5616a897e80f301e44bf46c18d8225fa11ac2b104690b4e169897e85b30b644bf43e185620f8235fc6bf12fd1af635e897e879f0f3c4bf4231846225fa116c22d12fd08ce119897e86530ca44bf432b865625fa1ecc3d912fd0f361e6897e87a70f4c4bf4b7f8afa27644768b7f1c392e8e0208c64843f09140238ba319ae3544540821f12e60c3418387b719fa1ef267fcd6506ed2ca60678b2899f70f8c6708a5a99f3151c30b4cb199621dd237ac3010de933be27280d906860eb47368bbf143a07440e583e519fe283a655c75b0b16142445f88b910ae24ec6558b1c99bb174c28f4cab995618b45234cad8d5e3b02655c8b9127622d410d822b00461d6c19e8a4712461a743568fea994b074c76d4c0d91ea22fc0728bf8980330346e1429d853a25fa5fdc2eb05da239a44fc1b31d290b46168897e81371304389809b0bfd0ad63ae889e85670ecc3ad8343048a2aec42d885f10ce27b43e383950eea0ad41598272802709145ae822511fe215c431883300262c0a5dbc3c90745004e009888a97570364631850311aa15dc51b4961802625840744b3d8896196c5d6823b0d9a2cf21edcff508910cb636083db065a32ac5f84b6f861e34a25b1c6a517552d0e225865e95cf0d0c4914aa18b96185a545c4d70aa9294e2e88cf894671cec27984e909ce3b8c52e49df9912277c7584a1b87563bea500c4d50cee3c924e5c9ed13b210b45a18d9493170f9412388e692630ef474c464d89aa2a82312c66b0da612ec26084b70b7616fc504862517d233ec32649058f1e2d8a0daca2913ce16fc1f88ca5152637fc0da48918d6a1a3c32f8f6b0cad1cde0868d67180119666b38884878b0cb41e2842284db2b9c13643d1841e159430d426d821a14b409b42679e3a03e2079ccad04ce19841228263138619c433989bd133e03cc4bf832d04da262419d83d112c61cdc4e0865909aa07d42a8820f1ade186a32cc33b12fe21443d1896901f219644cb4737865a2fc41ed86bd201e1d0c4dc87250e56224437584cb09b20784244808b084615941fd81c315063eb21e8c36705e704ac1c7426d995a0914330826d0ce226f4339899f01e60bcc11d89c3132e0fa41a1874d07a11046272810d15ee14b45db43d18716258c4c5810d15ee218445887470cb6269422089ca85e725fc1c589631bb20cb417984d50e561af435f89c109123b844b48747134a3ccc2c580d9140226aa179c97f13860e2c4b183d3065a1d3411d83d108463c840e489ab0b7614c408681390ff2279c4608a290a2621d469b8737134a0bcc3a187a313810f464bf838b12c60cb452d84d90e561af44e08747134a080c4c541b9828624c471b8b6f001903e667180b50ae22992079c23b048a19846568673133e0f4433889bd01e6270c07c896913123a0c1de81b912c63c844d5820f08aa3ec2107c4d51ddd06e64c583bd0eaa3ed44d28f3b02371d543d181d30b7614c451940f99312270c741838b1e4226ac3b382b112c6043407c811b132e0fa41d98a8919de21840f78fc91f2a22c473389a482370f5478383a7066e13640f5872b033a3a7c3488e7c81f30f540a58411132e058c553816b01f22d8c37582a7023503e60b18aa707aa05e421181b9073a03e41b0820e8373058c55383d5034206e437182a70e52))) (q (q (ReplayFast.packedGroup 6 0x19844ba86670ce6267c26a8b8b0e56122420e8f2a807316840bf803912d113ce35a8f11130e35621f5cf610c22329a0bfc5a507ba386201cc5a10d6a1d0c4d28503007225d43d4899f0a7205461c6896280731ad43a289890e86269407280230d0a088c4e18225120e265c3b0833d075a2c74426885510a621944f989dd09e61cec30f86231e220a1c1ca839907d60fb40a9815112aa141c2c4817f1ede28dc01c802092ab10b4218890089e73ad4279863c920f098c293874513121d0c4d283c9054e3d844aa8963071e26cc29683f7133e26ac21184d5120d255635a877f0ada1d144c482250e862694072812b070e264c581884d10aa214c4f389f30f8e2774071895515af344c4cf4955844a114c62745038b421ad43a289890e8626940728503132e0f243bf856d12aa2a3463b885b105a2b5c095838713260cec5818bb510ae30344cf8c4f91162e2e26a8677155d2b5e35a83c90efe15b43a289890e8626940728955151a31dc41687fb04c60a9c7b0868512c63bb41c789b3186e318c34982a507ee267c2168a9d0846135442a8305154e1c8c4f98273034619dc7388243146d25561e486b5054e3d843bf856d0e8a26243a189a50e3a25d44c98f0f071a1ea4791833b12c6267c5da842919f6347c28445038b421ad43a289890e862694342822313860eb4281896312aa084411282290e3a3fe4802899305a6317c1438a33909a219444449558446270c4b183ad067a039401187670dfa0d6c52e884d10aa214c4cf8865145220044f989dd189e2b5c21687bb119e25543d681ad1d521f8c3d48c6312e91ea61998f288a0716843a189a5131203940fa86850a062fc47fc9005070e15b42118993071a0f8c4ed8e7512ea215c2728a8d181a38bc4d58d8b133d140e4c4833d134a0394114835b14ba213442a8853133e27cc4ee84d5041e313c56b856d1a8210b421880d30a0625d444e87b7192a13941468207135608fc79945a19b6212242d08f2b1bca2fc41d483c907ae25a44cb898904520cf43d481f5041e3d144cf85270a9a26940728a5c8f53168479583d713120f244cb833d17e208a46f289690752122c11189c312c6035c1ad884d10aa214c432880113e627742d98743134a1ea464b8c4f1fce233c1f483eb07da264c3f18c630e391ea62d08bf104520cf41ad885313ba16cc426848b0446270c293853914663d144cf8eb50c3e28022d9c6210d3e18ea1ffc0d9189d0be61ca8dab05123e9a111c22305f217346d842f985f23f14798879c85f3088c2ca8db0844716cc11181f505f23eac80582231f8a083c2ea8aa70e4e1cac374838d0d01088e3a182230b662e2c7b087a91f8a0ffc2ea8aa71e5225d23d4c5b317163d847d582f92015088e11185b389b629d43ce85d51b99088e111874305f22e2c7b08fab20160ffe7e2861d0ba21552111c743134a13545c58f611f5638947a085b312c6098c3a182f90f021d9c37e8c710a4e3e44302877f07520f241ee83ff12d21ea406c895312aa12242458e831356265c11184e5067a213473a89030aee1eea7c8c2f920163f12638c4d517163e446384b8b86462e2a638c08b1ec231c27c8c4d505f2021c0fb8f9f1f56402a17cc6e50f321b9435a82f90e4e175455342f98baa1ad426d82f901152c8e06f852d09ca2bcc591498180461d344c04f89863208c416842e5844a321c58180d50afa19c435087a700462e247598f8913ae23ac47a883305c9321e35087a710a627544ee893b20122aaa405c75506860fa4643849702b6202c7e74f8194b60e926f5cf131385141639d86290a0932b61148cac94bb10a41ad8a5d10aa1cec4f98dea9a2b34540454d4581ca2a72695c85716391fae240883a88730b0c4eb42698a86223c3388535085212ec234804508c6251c470885b04d21b5c3688d2b0fd6295c60384389a571e94011889f1bfe3512134c543111e19c429a8429097611a44a3891710b608943d280230de634ac69c86990d4609a475b83f111cd1a1e34380049ed707a44b4491f8352256a2fcc91f0bf13d4e09483a6836706cc04f40f581ea25a23e6c7cd12693d261ec89689b0f10a47d74c519dae0b7c6288d87141d3cee0eb8d8702752dc648687bd0dc22dc2550c5951541383600b89708287050c4b4459f8b3e25a25bfc3bb0b16039458946ab861e0874355422791da27642be8b7f0a02089c7064f0b8a9628047c84efb83de25a25fdc997044a3c2a596c30b049d0b7e5fd870d05ba0b7c4734845965a211438a4dd99ec20f125d3c67d1be52e4614b8edc84fb376413e8b908b7b363c2de4a878dd60a745d3498f93da23b466886af150d0b96112833b13ce188c11e88e7040e0b944c74ef993ca3552481c76312053b8e1df8ee190e2228a483cf71154d1ace3598481120d087e0238b29043d29463d28a509aa31e840fd4c59939a23b44f683591b1a31643b74cfd86763aaa468c2a505a920be1dc83af075200964b1899703d2050c59b882f11a2003403b819902d6009424485611aa123460b38d01033201c403c8a5b11a2122259bc143105e2cdc67e48f18d42200c4788aaa9db708947e047f1892e16e470a87f090d721ac62e47ef91da27646478b291ad5091e12387ee9cd739ac5e744c78c3a18642e58554813b02742634ec18a7e164c2e586171ec2147459ac44f1669) (ReplayFast.packedGroup 6 0x264a280c57d1d0513de4f689d910ce0fa41a1874d0a6e1d8406c80dd019e140441084f71d061e8c5988c1b12263acc40582e70db918a63d18fce8a031cec31186210c521efc60385008cb3111c3118658942b1a7c6f04a03844a1e8c66a8e9f1af62c044cb89690d2e366a4f0c04712c526de11d8380934324cc1bb8b57132d249e49989271621260e80083a092ab0e0c4c443d992d20f640cd426f867603cc06f810d0a5a2fbc1378858923b15142e5861a920f1dd45548b52920b136453c482f825620bc501490192c614dc68748d59fe62622424c94110ae349c50845998f4626245468d0312d2166407c891d1cc2265a403cd27124e24ca3f5c747131103e64b487a31326262454680f9037224144cb47c38786380a0dccf1d12d21e8c07c83d90372265a3d6c9870d291c7e1d989968d7f19cc4cf4643967a3c841f18fd68b37166c4b445a18b3225a2283c3b9168d122e5e4856a84470a747b08d6e83df002c0928d4683d30f340f48b3680c70e541cb829702a61faa012c34f07520ee41dd83af12d20bcc0124021844a00a44e086e303de270c0318a5b132e008402e406389b60cdc393405d875e28cc6714021850e1a52002c9930676401426a899f09b600a44e081ef13861d54011860b08460f1442483a9132e25a41f4822312c60e344ba82251a4e213442989e710ca23f44738ac3152a0e5c0d580b9047a00fc002815301c210ac010805d00c628da111c99300462efc06b89ab13e2174c4268e8b011507be79e81ef099e136c0458a751dfa17345c2848883df3cf455387810052270437e87270e521a5c33081ef07c6100c1fe8993132e0ebc283822309161afc1148b3f160e2e743d588530f86157c4a889dd0b66233a111c2230b8d141e01489c1075e17347ac8fc512d215b42c989f704b703944d24223805227041d786970dfa08a43648b3f160e2e7434287ab10a61f0c2af895113ba124446741ef9e7a2a9c39486610e4e1a5c01489c10f3e17340f784891b0a2ddc5af89930c3e08a44f08b0683df3cf455387270e5207bc4b186610d2e1e0401489c10dfa1afc1dc8229167e1eac4a9821710a6277431d861f1e31085e1dc8db306ba036c10b41ef8d2e07d41c68387084625d44c983a90676207478c415b84523d74583403d9386349c42689e7170a0f8c4738e2f047635da01cc4f10072213401e80c91c9603944b481e90b2e07bc30c84db02b6265c0b583c71e0d056e1a780291382056c67141ef8b2e15a40cd83d9078e393a08ec5cb19f100f645a884d133e10a401489c113e235f44cb89ab007a258c21d85390a12388c2c58968807b172c01489c113e2265c2a3851f023a264c19d89db1bae388c5014039933e10a401489c113ce00e44b1803d0ada165c2b28969140603940f7825b1386088c4cb8cab0a4e14ac4d5851f02060474544899284b7267c01c89631e26113c332861f1e8626dc4d5422383ea0f141c3838d14b6264c4ba84db06760894339861b0a4e29720f7c0e50d5e08a46a28e5110a6141c4ee8d34807b00e44b1803d132e07d40f7896902d60f1c783819b09b6051430e41ef805227041dd80e503de172c4d584e50a562b5412d8fe083df186430b84db0a4e296c65683c4807b0cf401489c1075e00e44b1834f007a056c1aa403d8072258c0fa834f007a056e5468109871a25d203ec5870d5a1dd201ec9d51276214c4ee885513e600a44e083af085215646968c091e26270c01e86170b9626ac2728d7d0a56268201ec4290a4e151c4d584e5134235f201cc86513ce10a42ac80230052270421d80df136614e438e899306763a544b481ef1c4621242cb83d9132e0f8c1d7875b13e231a41cb88e7072a0d04429814b02b608040ce88070f6e016c6c7803d004100a637e87670446270c01c85590b2a2fc43a2874300fa258c4c489a50b42265c1d58c5f109a21945148109133e00a44d98ff11fc225443d68c3c8213088c4e1807d12c61d0c4d280390b2a1d144c48bf10b42265c1d58c5f10aa27cc42687611c96156426a81091402187c75a84e502ca26aa084c8c1067a008c30e86190a4e15142da89ab09ca2a5c08488d514e2240c48045a1807216543a2807d13121d0c7258bf1045226942d08d4515c225a448e89928b4300e42ca83c90efe1a5c01484d517e21d144c482290446213442988c113ba168455183c90cc2199c4ba83330c8628fc6a582fb1ee5168601c859507921dfc34b802909aa1d0c4d2807d12c628047998619135616d42b488750472264a014c0390b2a1d1403e896313121d0c7258bf104522694014899f12d210a429c8a9d0b133ebc42a885313e62774282863e8a071bac392417f87923e120b4c72b0e4e1a0437541658b963d92091c0d901ae260a014c0390b2a0f740f7877f00fa1d0c3a28bf10906088c26384db0e4200a4211856902d605940b484011f2a1054091838f166a149203ec0390b2a07d4107817f0a4e151c226807d07ba104c3bf8697028a066c2b48f59096a1c7c38c86551356307c4cf407d82fe151c01c8595041e1d143a1807d17e105fe01c8595041e07d43a2874317e2120c550861d0c2e136c2b4802900fb25a44c489ab133e05fc4d2402987ba0674014807c82ff03946a28a151af900e601c86611b6205fc19987a90e56267c26784890cca3c3a0bfcdb10072)) (q (ReplayFast.packedGroup 6 0x29bc05288bf1ff20b6442b8e86981b00a44d28535085216241c68e4a8b131af411486970b122b82537c22901ca2b641db8a6e84b7267c19686bf04b62b263a2898884b700a45648d9704b6269429a89b3181a36144b1425b9592096c6cbc3dd0b361dfa564c6970d7a2b246bec0c9134a392c21480e51ed636341ee859b11ea066c42b816b157e265a564c69700522694214853513663ebc6be8962890b05ac11c432d933e0cb435a8029090a1b8c05786610e8a3c3c4c489a512ea26cc6a98a8d0a86258c416888f15922b4c45f8d8590ae35f65818a10959300a429a84290d6a1b8c78780d5070e264c2798441174a118c25a8727060a2a9c13981a3007d0cb63a2832c879f19e4564432d933e26244d28489085200a435d8d7715b6039445f88bb10ae27746be832d079e2fc48028df7095e1cac16c86610422365a6bec0290d7635dc56d88bf10ae35126bbc3dd0b521dfa6a9c56d0afe352e1ee877e9a8f19dc6f94b398a7e174428f48dd874e15a430c80a516723e2446e4d358b2a1d14131871d07920e343bf8def1307088c4c14d1f80e20672689c5b502062a0a547c0710341211e33b8f8c8d4f067416283a48beb08945478d8c837f0a942438d01074206fc0b945f1844a3e1a23cc0f50b3e143218ac47908e6015427140178d421dc43b786a717123c5c3318b3f0c3e1c2c26085f10bea0c543fc88eb1b9618e41a8801702750c56331870d0c3e008c4f388f705be36ec18a8249108e20dc6a988ce83671b4c49a893d11ee28a445789c7189606cc6024b2b8a662caa686c52119f307142f04cef8d9a1e6a64dc539008e326c5684cdd82ce340266ac6ef0f32197c2e8844c895714b44d980df044a19c4011884d10aa214c46089f313ba3bdc6118aab0fee12ac64a4cab80e202c2653c9351282215c05b4c7187de0fc43e581da98a301e416c46f58f321bd43ce49c387de076a4b4c6171e5a077c0454321864239723c0c6ed0f3507e606b8c5082f305e40fc45ad82f216b21f0c17907c116be0bc85ae80f705e403d417382f205ca0bac17902e903f60bc80fc833306644b4419d833a25a20cfc19f12d1066e0cd896887bf0f7c4b441df83be25a20f6c1ed12d116962d289688b47168c4b445978b2e25a20eec1dd12d101c60388968832b06544b44197832e25a203bc07712d103c6078896881f703ec4b44193832625a20f5c1eb12d1079e0f38968878f0f1c4b443dd87ba25a21eac3d512d103ae075896881df03bc4b440ed81da25a2039c07312d101e603c89688b4f169c4b445a98b5225a20b5c16b12d106360c68968831f063c4b44191832225a20b1c16312d105860b089688317062c4b4416782ce25a220ac781082917863c085e08bc71e042f146f98f021be237dc7810df51bde3c086f68bcb1e042f247998f32270a3cec79d13851e6e3cd89c28f3f1e7c4e145d58baa270a377c6ef1385176e2ed89c2881b10344e1440f881e270a203c4071385101620289c28baf175c4e145dd8bba270a378c6f113850ff61fe89c28807100c4e146ed8dda270a372c6e513851ba637489c28f2f1e5c4e1421f8a72087a62cc22518b10be61d882f88c4f06a431347378ea61cda627c52d19dd30f63ad8ffe9117089444546cf8e761b3a61acee71db506d63a681b492df0ec4786436d86da3d7a036c06d005118963a486248a5714ac76442e1868625ba13ec3ef05c108b6116827c94471d245114c0d844a30324e5c587139510463a9841093231d544c84c1f804638c24fbc3af13ed304e1dc8ed0979314b46ed40158a5a00525e2c33d18252cf63a68dfe94370cf450d4a158afe2cf23b1cf051e651d3e3b18a1484df1d4c137466d8e9e19b2355c3b70d55192e4d9864a95c719bc5714b638ce22d8a5b7c67116dd19362a8864c974f1d246cc465189421942353c7a70d4d2e761dd8e3890f7139c7f74017802e21ea59fc3b9167d0d261a48e7a952714dc767495d87e22a4a19ac335174d0cb6242832c8a9f1d4c4ae40f78a9e03da5c5c5511f392e1619a8e7e8d971ad478844a5814a1292335c66b132626944c480e50d952dde1738bc48937163424d45cd8b9a270a090c12119b927be4c989ef12e92d7e1d789a51c9615f44fb48c9830e06240308f6e862f0c5c464884695cb187c019863b0c7e267c33084251e71296611483b9160e27d45654a53933e1afc2148ae504e50876072871d043a270c5af8a53005226ac52c89bc96bf100c072871d043a265c58e885513e627042c58f471eae26aa365c33b043a0c3c36540b79452219419e83af004602dc4f84b3d81b2074c0c443d1870e0e2c1c689931312141c4ba43198aa213540fa83d080df021418c806f04620b621e6c3cd12d12cde1528694966b34343b845d18ba2270a017c0d7005d2bc624284870b55276e4c489db13252b564cd8adb1f492aa678b838b131109ae1108623051a0d2462d820704d60aea1a5c7bd146e1edc148834b18692a8e2be875b0766267c35f8ecc8fb71f6c03440af815e1c8a54ece0512d12a5638c87171bf129e64e189bd1e26234a53ac9bd010a270c26d831d0e561a043744a3393ca09ca0f4c56d0b1607a44b441a1834225a2403c3ab100d202e3188e1d117e22e43e588e318c63d8c57847bf83a614dc06c8ebb1b5210943fd88e1027636dc57846dd8706) (ReplayFast.packedGroup 6 0x1f320c9c9c1132e0acc4ba4085810e021420a8f4c82e30e2c2aa860d0c1e12b401483c3024e121c3478e031d5e39342d8841903221ca423880b0824f12b41e1838b070600a424485650ace164c2cb8b6b074e3c1c4d283f90832106c1fd84db0c36049c2aa81710326002402782ad03870b34058417182e2031c16680c9016200dc4e089ab1326258c13689b48327003436482a082df27044d589630eaa2f22056c729015605bc2b280ad09aa184426d860d03260d7c211419394b60bf420a81c30a3e3db2056c74702de159c394806d0b5e0f540c984df014a02b41b28198832701b44c985650e4a02ac4c38d47038a34dc0c941c5847601b452d82fd082a070c1c58a831382265c4d589630f460de20c9cd4700da16bc1ea85670e4a1a5c2b6823b084607740c9819501160b4412b8233001a031c08189c113421d543d18dd482df1ca425a856d00da05bc26a8747134a0e2c0dec9c1036f267c4ba8cbd12c502ae03686e9015604cc5c187290f321594303816f8e8e16aa099c6e9026502ae37480ab170604ce55384070f3502ae33b86610dd2261c036879b0f320ff42b284890d2a15843a380ab015f1c7c4e040ab8aca16ac2e889a50ada27044cf899713561d6c76a406d8e8a04cc00386e90f36101c55384050116351c20183fd0f3200a43b3874300da15942eb8bf10efe11341b786970caa198433c819f133e269474189750ca208a46be8a5c80db001c374879b080e2a9c202808b00da122401480070dd21e6c20387990bbe0ff42018aa7080a022c03681330e86351c3b38f0f0d6a386427980af0e4e16b428c851b0cc202ac056838f0292032407880eb001a0a8c0b7819f932e0eac4c4416f933e26944c48651045214d452e4133800e1ba420b879a80db1aec2698726800f1d0c099825b0cee1954003825b08960f5c1ee83c900da00a2099c00707ae0f741e4825b005204cc225874300d904ce09986eb04b6136404584cb0dc6001c1eb83dd079200a4244874302de1764036416f80a21bac12d813309b2022c26586e3091205bc3a1800707ae0f741e481b7005105be0e281bc8267001c3bd800704b619dc20e872a814f0c8c28140518efa001a018cc3908ed001e02880310d7a096c003844b08821d0c053802880a30144099808502de3c1a099c02904b6001c22585e3024a00c435e80510e861de43b3856b0e9605aa092c0310d7a096c003844b08820144243874300520e1c0538edf121e05c4632812507ee0e02053c7671d0626944d589970e663484758403184b6001c22580510e8619dc01489051b2e1dfc3a285671e0e01b2003c05109061d0c12d86770ece196c32a823b0dd6029c003838d130e082412e8009087e2a544828d971ee601ec21b82d6800f029c12d86770cb61d141c7827f0e8600a412d867700a2120c32a81330e32009c2a9865b090e1af463287790e8a029c1c7833304c608ec3b384771ba200b401880071e1214942b483a7033e3a0c4d28fe1124e265a099c25b0cee1d0c02887450caa029c1c786eb005224146cb877f0ace15940998f07036f149403640a784b619dc32a86eb0cb61d140288559090e120c3a180290ece0e1c12a8963036e2fc43bf8c650d2e1c6c38c8edf004e149c2a9837f17d614940e481bb0116029c0f584770246109474189a512ea265c1db822915de30dc1388c2e804f11cc013847a836f1d1412d86770caa1bac02887430052166c2b387790aca08e4482806d1b422a0a099c333026608340db808a841b02141c6812682670ccc2418b4f0a923c24003811f087e3452036c9a51356265c50f898880af108c0f0838e80a3096c33b813300a2001c0368aad0912132c35d8d93120a1dfc1e786eb094e11dc02b838704ba196a036c1330e86096c33b820d0ca6364c24486b50d9624144dc806d05624012106c13300a2096c33b8d890912096c26586770d761c8c3958323200a1dfc25389051aee1d0c014876702da0aac39c847c82671d0c12d867700521d9c12c844b041a362424484cb0d7635dc482877f0e561d14253900502661d2e23e86519c8a3a0a23ec44b1d0626946de89aa841b19dc10686530d96364c244425984b619dc32a825b0cee09643b386e30912132c35d8905079e1cac802865b047608347b984379d0625d44cb880713250bde4ba89971326201c4c442ab8d9a1d0c12d80290882112c32982f680a31d0c12d8677001a2b641558d8900a2122217bc2f7070604ca17bc9a51356265c4c9874b0b761ccc1f48a2080a3096c26586770d761cac802877f095e15b439183cf120a10dc6bb874300521d1411a865b088204cc4c082f700a2194401a8527019226946928a4085ef26244d2897512c626ac69189928267096c3a1867700520e1c20089630702154c0e98123020611f401b81330ff6273446a42ab8cee2abc26c84cb09121b8c35a86cb00da1c9417b82ab20092abe33b8029155e122435d8437079e1cac39182f10ca60e1c2a9847295b3096c3a186770052362c225848909961aec6bb84370e4611dc23983cf0e561bac01b80510a4e4014790825d0e8a1c744b1812313122a340e983b715dd15062a08cf91e5d096e3a1825a865b0fa44328a291d522224731891305221ecc651425b865a267c12d8ac9090600a44d289751fc20ccc19d8c0d079e365c26f80e515b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a200dc8ed13b21cec2748afb00351bae4f688ed16421dbc759842d0eb21d6c771440f8602103c045440d881a1e021bfcd4706fd1b6e2ea81c48d9702ac30946c589aa19dc42380ab1e4d1aee79f85188c9b175432646b5866619e421b46a787fa0f1c1d04655873229dc3da461183d607743c7808a8c1f07ac0ee82f10115178e29b87fc8bb303240cd45c782c61a9a159c59f0a9a03d415945af87fa16ae3ce84230baa2bd22cdc765146d15ae3478bac8a071b0462842cd82d6347c0ce8a5b059a0e92157c16b0a0607ac78341c387fa2a720bfc5450bc901562ca8325070a1e3c7b08d6f02fe2fcc46e84d700aa070a004c009055e3e222b2c24917c114961fe879a89e7037c279411d8b2a07d408e451f8bb615a457a8d1f0a37096c211451984b61e72281c78f02d6347c21e44f3802a32ea26fd00517420b4c16c829f032a065c0c8807100ee022c2118b59001913662d28d4a89a712bc16c44cd8b9a0712253c61901561c9a097c48304ee27940978cfe84ef279413e827689072f9c5858bc110d634ba13ec27d190911b60b18efb08d911f61ea82f1083e11ce57a8471811607ac21144658b4e01e40d0443f8cee190a21ecf0702c6022a21bc6e90e52136c1bf442f83d6022a20fc40f083d0bc620682f0883f0f340b183a280f701c4045402b85aa0b4c015807a883b0c7c2ea879c87af136439343cf88061e6a1bfc25b06190dee2ea831e86f302ac362436f8ba21e721afc53f13550c8e4de866f133d0c8637787ad0cbd013e02784cd01610c36374879a85e30a741d042d782ce0e8a165c59f0a7e3bec6b681a0856711e421e81a085632d3401342ad87d225bc21782f8855719e46c442a993aa23bc6ae42a38f3e1754553427f9ec210140c942578e5e1cc44d284291a3508ce2e88798837b08a45a441718ba23eea055c257131206f411984ad0912234c01489c10ada05c4055899f0c3e0a8c4cb80af0eb60b2c13f42a387fa1f0a13fc257015a262212bc1bd0052270411984ad09121a3c46986970ada0ee411481711692267c332867304ae25d20dec029138208cc46986970ada05c44cf81bd13120ee41148a59169219cc7f0423382e206f4119898882e300a44e081711312135434b856d04fe159c2c985971a6e0c644d28e4b0776258c4fb8b23132e26ac8008545123a08e47b88f6108360e3c70b832084ff00a44e081711312135425686970ada234c244822907721a3c5a482590cc225d43948667154e1d8c50089ab04fe258c59189a50b3e152c46a861b13aa175449d8aca84ff135425684890d1e15b434b8029138205c44c488d3077208a45a486610e522a9c191864d0baa2964508417180522704256827f01561d1c0b8825912ea0e0c4c982450546234c2d88df11df60f5463042a38d2e15b42b285670b2e34dc3cf83cb0eaa0a8a119c593007226920c9c60904663d820b8c27f04b202ac0b8866712e905c61f1841b02e20ff401489c102e209fc26a838b07061d1c4d28259015612b401481930ac212242cb891d12c6264c4d58997076a08120c9c56d032505c61c583830e8e09fc12c84d501561a5c014874902e225d448e89c11326258c469824513d633a453586db061a23ac47a89e710660dc41bb8bdf068a2c120c9c193132506f61c58fb1041a02ac34b856d005227044b1899f116e10a447989f30a120e0c06c89930b2e234c1fa80ad871225d2055c6970ada00a43a389a5037a02b43308679015615841c1838b132608344e0896312ea267c1108c8119ca011c13a888f04762e942208d58815712b42448747134a06f40568029071608342b686790cc215942cb80ab1382049c220896312ea267c29280d919ca011c0818c6c841b2e7c4b141279382258c4ba899f19ca10a40238aa4815700a41c580ab0e8e2694093820c815712b40558deb091102ae0de80ad0cf209fc66a879b06f602aa0dec74704fe135433b87290ec605c409940ad87160e243a389a504fe15b401480ad0e5212d40de40ad84fe10643cd80290e8e26941c490050706107425689c10d9210643908aa704fe15b40b88f710cae149c05682a90eaa25d44cf80af0d7e3842056c2f1015909fe256868f04ba1a3c2568489134a09c41c583890e321c5c2b685650b2e258c4ba80d904fe1ba479281710c362474293899f008e1afc67284290ff6223c2328c93026d09fe1c489750706264c2cb85670aca09c438c86970ada09fc293861b083e106c7b086ed05f61d541d282a3932e0ed4483427f8b2e26941c5896301b20e244ba83831326159c2b282710e321c6c34786970ada09fc0b886fb05b60c0417d82a3083e0e944cb83b516a609b442d42a3923a108c4cf83a907a609b4579885b105a336213fc2450ea2258c06c86ed1ec2186c13f891d135604344da88b513ce25cc1ba83e319e62bca13fc2450ea2267c2278555008e1e7429283fd0206265c1a1885884e300a44e0426d93b227b46e0425d8b26122212dc407080a022a12cc67d09aa28fa12bc6790f321e6c30381c71ea909562cb848884671bb43cf41c588061e720b8c9a5038a0f0c0938487054e380c7578f6107f6136c2f281710c3507161c5838300520714106c6971382265c1da816e838b12b42cb81c50b8d08264d5852d12c507162b68029132627044cb89ab015e258c56583e90686) (ReplayFast.packedGroup 6 0xd742bc858d10a61f1c4ee8d8d18b6311c467882306923d2c5ef8b2d18dd0d260238be5165a09d2151c08905461faa18ec103021a2ce44d542a3800a0d9c095834f071d00164b18a11001e27043a589890776008c04489630a9a25d454684f106ce349c426885313ce23dc3e382a30d2e1a8434e8e49000a187c1228e2f0cce3efc55b848f12e206bc178c0971909001680286e90d8a1c9c53a825b000a1e7a151c9750e9626241dd8d2710a627745468c2304fe26f40c98a79200a1ba4707427f92ea0eec693885313ba308c42688c113ce008c4b181f50dfa19c471a8aab188e17c462d873b0ada15e42c68617119e16d42e88885119a26ac1368453088e14f4288426d9356267c341844d1bbe196c0888fe2840b061c0a583a483bf2f545628f4a832708941dd86d50be218ec3d585790b1a188446789508113003c4ba89c1134a02243a581df0dba0ef43578221134a0364095858b0326265c1e183fd040a3d3420789ab0412399c4da810d0ea609b457987351176216c4ee837501e618ea102c9bd0f3a19c42da85d1158226ac461887483bf003c4ba89c1134a02243a5812b0b160f4c1c1899303be265c1a181930d2e1a847249005040a135439587270cee1b343768b5d1ec223fc21188631695081680281b714ea12d412d81691ec2108a0c9c75b076a269406c812b0b162f243ba89ab1276174445c88ef040a26f4137854509aa3cfc30d861304b6064a137c9a5133e083466542059356174474786bb133d077e1e983fd05e23d842d540898b1625d44c48a8d077600f407289bd03be02244d9835d133e215426a89f3136a26ac2e885450c2609fc30d41df8d5e32b45bf85270d7e199c1b0408992c626f45088d2710aa214c4f989dd0e32114c10784d5011202ac18e86cd00261ba2039c9bd007b089433886a116fd003e039874700e6167c278800f1df62624114897513821abc01e8993070e258c09489bd1f26267c35f8047167e1eac4a98825042e214c3e389dd04ea24e45358c5b05ba093a094c6af077208a4338830f037a0aa46af883f0082011c01d82c1093201a43ee887d123610cc2fa403d8d5e26241dc89751df60d9c283885313ba0bcc2cf89630a9a11e430e8617084a127c2e885cd1b1a1224338803d137901ce03986dd00e6003c4c4822912ea27044d2899307721abc1c389631c9626cc559899f10aa214c4ea805913e6277449d89ab197629ac6968a490ada10c425589bd0cee077c553843680e7003c77d812907aa26944ba89c10716258c137845300b226ac08684e500e626f41a48997015e0d0c3ad820511420f8c37482a308450d261ea83fd08da0e8a039c9a5135614b4272810d13821abc110867119da01cc4cb80af0eb608141f283e7069216cc3208c5b085a0fd457f81db0aea1ffc51b87c717450fd629684ff0e6e2b044614349868614b4272875311d623cc4608349120627cc39b8c3f10e901ce1ea8efb07fa1e743538525084617542e682ef0dde122404585a300e60d940d0426f93821abc110899f0d7e011c21483f50a723204320827911e60c141878895084626f423483e307fa1ba425a8997015e129c10282578ba226aa094c00f131208a419d89751382269428383b90d5e213442a885313ce27cc4ee80ed00b226ac272825704de14b473580df0251095e229833b07721abc40e89630aa2095c4de83618dd21b1212bc50710a622bc4ee833b07721abc40e82290ce20c3c4d485f10b66357c2ba87f7010103b64cf86bf01d904a62d9889f187d03b621485f4801f3bec7a4800f01da3d243a3838f0b3e3bec2a680f5056611e430e819b08de04a2007c00f1e923bec4c980ed8806108c36d8af481632dd44ba400f8b5e3d2477d8765134a270423e899706861d6c28d85d100b2003c4de90050846096c26d8a750156186202cc5d10d75003e3b28975138216bc4d2847d132e0d0c3ad851b0ba23bec4cf871f0f3a1bf423e89a51e923bec1f1840704b62bd4038800f0342347c076836102ee3da416c400f811a14e433886a1025615b4306825719ca02c442d8059001e31ca38fc61b0c2e12d42b68cbc8a3725d47a48efb1356043427288a10e3e14ac4de8a79200a29d428d471f9e923bec229871f07c616aa38fc4e5021a22842968af7185a218440d862311621cda23ec3fd08f914ae33889ab0a5a04ac4cf8555008e10a429588c3111e21d423485b50e3d1d961b382f30b5d1aee2a286ba8b5f1d2c2d78a1112c51d2e1c589628b5f258c4c483671e923bec4ba89c1134a2a342d786fd200a009421183e307fa096c2028e2f00e229e4010820a8b5f270419d8023137a392433885af132e0ebc6718b49103a17d442688530ada15d427d842909ea23044ee899f0fee15444428617088e16d42e885111355078e3ce879b0baa078a365c4d50d963ca220fc3cd083d077e0ef85d51f2907b60f68f9a8e73232c5cc88c2881f1744119840f0f391cc637489988e530ddc39e80f319a11b7e34486de8e4710942fa4721844209cc415882d13ce23b47298cd083c7154437886ef03c6022c8068f988e3f12d430d47198d7e2b5a326c7d5009102063e8890b0092020404c8de681130224326471798b63b1a375c9ed0dd61dda190c44b064113a633889bc883f0bc420f808a80f7107c178807b034104a630b81490ba2)) (q (ReplayFast.packedGroup 6 0xff41f18ff90e860e344b18385071216942ca899701fa05d43bc806f0b4a40344c48993134a08b41d68d1d146a003201acff9071a258c1c28389006a05cc3bf879d0b9a34a20b9c74303dd00d63a1838d12c60e1412d841b02e600d41c6874307120e144b181ef8ada078e4d58989132613cc4d2417387c61d0c3b380a98b6a26ac4c989a50ca2330201acf2d15161862007c0050052003c201838707060dbc4b181e3006a0f741e489970e8625d44de89ab1312269446a830f0d4a14b44268855185e27cc1ff4035800a258c0f181c50baa100c1b783cf099a00a43a182f502e6048c4cb8035131207cc4de4035800a258c3a18403099a0f3c1b781c50baa078c17a802902e608743bf868f0d8e12c425484a30d2e265c1d88175024603f411a85b50de207bc7b0808b084618740548527006a0034063810312ea26ac4c489a5151a13a40118739152d08760028403043a064c806421d800a0714303860503c6100c1b780290cfe11441588989134a08744cf42f58052169477d84d908461a3c17a86c703de12c459d81a1033a0e8457441e3800a100c26681c51ff2078c694877e801f00140078bf483c7175430489d0801f003c1c581e282e70e8c1d0817300162cea0f1c1f5000a0d840148975137a264c4c48a8d061e1a946f681e303261e743cd8683201a17542e885cd0de21134244808b09a218742a689a51e36294a1b0c0051ff216aa178c0290b4a136430c827f9bee1b1a088ce771355003e0028bf5000a003c1fe8997082e1d0c12d808d07c600a41c58975137a264c4d2898909d22fec1a180e500460eb4426885510a609944948e2f13ce27cc4ee837102221e645c586ef01da40345f641118e8626942e885cd135634a408981110efe27942b680e2801f0ff44cb874304b600a42d2874513120e3c4de89a5001e277c044899e800b00144e041df864a09fa0bec0711a3e3bc40d0405981b2162c29c842919610016002817d0f390016002817d07c60ff412d82f100b226ac1318fe1021a0ff44cb83430eb6096c0fb83e30712105c0ef898910b60ebc5df89bb1252219c4d280c9072e167c03ec14b033501664cb82631fc20d0c3ad83891312008c1d7805901ae2e74780831d109a27544d289e710ca24ec2c58371072a291c03e8e0904020b8c34e806280b3023402c899f04ae14fc2cf8f2c84af0ebc011812b06861d6c4d28e4b0a7210a462f8d1d0f260d04426885513aa042c42d886513e624ec1b883951dee01f41718db882fb00141c2817d05e217542e88005063e16d41318fe11356043412b86af07b21d6c1d983e51cce26941fa87470a960e442ea831f0b9a26241f082291d62108c42981c91ec2182c4ee8b25078600dc4de8dc506c10fd600282f102fa16d42e885d5063e095c1ec875b13560f9473389a50722098c7f0899f0a661d1c4c483e116c238f21f2c0050b6a17442ea831f05e20f641d982631fc21abc4d58efb08460f544c4835704523ac44d2884d10a6167c46089dd07ca3e4c4de8dc504b90f9611486af04c63f843a9810d133e14cc0ad85130d6a1cec191863a87b31abc4d582631fc21d4c0868997071226241dc8e6b067608a44d289ff109a214c4f389dd15ee0dd41a482e90a66267c12e84511bc62b944de43499df60f1c21142578ba20014178817d1356098c7f08753021a04ac2ea831f0b9a16d41c4827f13120eec06b8e6b177e0cec78089a5109a215442989d513ce230440089dd12760dd412b89970eb60cd44cf854b0692022c12e861f04923ae427683c3137a39243318dc513ee18e4115858d10f10f0e376825886c3064c33d8f36869307dc26b861d0ada35047248774866b1d4c08685331656153c28985170086116c22b873b1966363c31e4257a002260a0bec3fd132e05f4178800504c6095c7f081df10b6273475882f9871226220bec25b03ee0ff44cb83e305e217442da800504c60be44d58fe103be04343a9834310b6218466088b1134a153c28984eb0fd627340be8fb719c50be61fe89970eb6096c0fb879705e2174400282630a4e26ac29685331fc2267c4d281df09ae0cd442d861d1c9227b42b6859f076a1dd2178c151000905f61d7875b139a219c4f689f1072e1dd4064814b02fa15b41ec42a38eb21d5c7a5427f9df63d2421142658d4a08841548a7f10d220fc1ca86ab05220be20c9c6ef0f3505c62ce8f44828b239c139827507ce0bc2044c4d71ddd003e7a48efb07fa096c20280710342347c075814504ca25a2002c0890e8e003c04489c1000a05c40c9899308061abc4ba84f11312235442989dd0691064e278831d0e8e064a12ec54b0f361e7437886ef0baa17347b0808b0912135c79a41df87c60ff46858af6832725d41de86af13122354011833b109a214c4f387c713ba0dd40798fdf0be2064c65485790b1a077a0b8c0051382022400789631422258c2a684f10fd60ef4357897504420cec558827f103a214c4de86e913ba1b1435f8192800b27044ba808909e2003c00282a31326100c1c18989151a0eec06b835d109a23dc1b086971c92401418681710a96135439386ed0dca3d8430e859d04b905c630f8975133e1a04227872502e21b3433689aa86c325d44c98383151a26241dd80d706ba214c4ee84030693308c1a4830d13790d264ba867113122a341dd80d71692) (ReplayFast.packedGroup 6 0x9740d040a38ce20c3c352822907560cf475882a9148a2154429891913e627743878c4519522262040c989070e264c19d8f6b0256062403689bd07ba057c1318229000a02044cb83fd03261e7400780571106251419c81c30146177c0d080c9139e2c0c225885510a6267c4f989dd0a6a2fe2040c671061e1a9411483ab1d62277c15485f510a6246441f842d08621f1c4ee82c11d2632a404787db0101057e4ba82a302be2624114800506e227047f0884d0b0a0cec4f382ab05910a8e15189748563333c1d242a382be26241148005071a0dc44b189c11fc2213442a885313aa1abc1dc89e713e621044ee893b066a13c41558b3f0ee23c5c7008da517121cd44cb88a30c7e0a8c41e89bd0cde3d2c000801905820afc184829a855727040c480050f4e26f433c86e90666388439286c905562df418642338a4a265a0afc2330212262400289631fc2104c7f9885511ca27cc3e48801109a279c1db82291a220cec06b81d30afe14dc5378a1519d62c5c5b28bb51dae311402f8099141e20143d9898b02bd08ce4ba84131fc204244b183dd031201b44de86a5131208a400284f101be0cc4426885315be279c4ee89ab15ba08cc4cf867b1e4208ec1298bef11ce040c1f18a83084617742174235880e2ec43cc4189831208d405689bd07060ac211ac2ed031208d4002896313821abc1b78a6b11d623d44198337063a265c1fe838313262f743cd433793ce199c110838313261d441228b19174624ac5ef830506c2265c10987b7066d0dbe0568188866f0d0c6598e5a85db1d140c442a386660d820d7c57f01b2034c7ed4189800a26240c48667035e0a8c4e0858518250a8e33389c10d5e0ee459f881d0f4e0cf44de8997078e0d842068337087906be0c48989046a001415183b70cce08a4011861f12c600bc0e980d7109a215442989e711ee1f243e389dd174632a460c8de30d2e1ac40d7899308060f3c3668649047e0bb44cb8bb70e86052c67589a485db258c01788550f92035c0e983b70e8623246a989a4835f38bc6128fbf05da06bc48842a38312262411a896304961bf46768a1b1326265c1e78e730d4d092e1ee89bd0e86269413f864b1326100c1e781c50dca220c3bf8db10e36176c238418992ea08d4002824b06de01964c483b70452187c7f089c112c60dc4357815b0b0a074c06b885510a627543e489f313ba24ec0c483350c7e1dd4030806509e20a8a1b7c36f06f726247f0899f02b627021b7c98908a60dbc4de8a1b132e1a9c739852486e326247f08b0713810dbe4c482290c3e0ccc4b18fe113821abc1dc8b07109a215442989d5100227cc4ee893b0c7e0cd4278836f019a036c1bd875b0eea16042b2887886df0dbc1b8837b86c2265a1b8c0231e2e3ae4599855d0b0217dc72b8e6d1fa2041c43f881486df0d844cb8f170eb617cc3ba436187fa0f1c20684230f3a06ec21743359c96269429b857d1b81092e0028235049626241148385066a04064c48743133e264c60683311c9626946a981008497092c19ac9bd1312378c47a885704521d0c198c9891fc2392c570424b93123f843a1833b12c608a4011861f1c9626945708537109a215456f89e713e626ac63e8c4504fe07cc3cc879d0d9a0f8c1fe825b06e20dcc4cb808d0496042c3a78a3684ff10143c0425d80161a6a11ac38b04ba08d44c4899f138209fc7464235821209740028989133e08d42098175845215fc537873f02e908d61ee8f6b131208a43a18387134a264c2a18235105a3af4211431f933e2b8c4e0425d8716097218ec3b10b0a3d4217ac40704b62a9c1eb42e98dda0f3a158cced132509761c6845304ba25d213fc8f510ae0f4212ec98902560e1c4c980130d9a1e6c11ac98907c60ff40cf8e2e84670cc418f825b046505ee15f817b073102663e888d90096172404c85fa846717743ce421d941e35a20f9c5d70bba36c45c2808a81e3175c54140a587be050c052888300f603ae07880eb0019029635c80a481cf10a429a88bf11ea21ec3e08d8f14ba039c6fe41ef80ee00320f3c3cd01ea01ea0d3c33b05be07640d381a506e505d629a8a0a814b1bbc59b407b814a01ea091c8af16c503f60b58488814b079c20f40358d9a1ba45b789bc801f1bc43cd40099c6e1422002c0050052003c4de8389071a0e144b18009006a0ea41ee83c9082e265c052836f135626244c9831d01ae3ac450d8929109a2154429825d118220044ee879d133e16d419a40a5800a00d420b836f0792003c13183dd132e0e344b183850712048a01ac005001e0e344b183850712098c3a1803506de029407e8997024726ac4c48993134a25ec62740fd9df6107421140a5800a00d41b7800f07121d0c004838d12c60e141c880a5024626ac4c48993134a04342968229076e24a41748bee814b1e741bd8348806b003c1c480050e8600241c68963070a00a41f183fd083600d43bf80a50ba208cc30c868f04fd02964d58989132626940cf89ba806b0ff40078389000a1d0c004838d12c60e1401489bd0ada16944cb812303c608cc806898903e61bba004c005001e0e344b18385071200a47fc8743006a17441b783fd080e096c202841b01fa1dfc79686190d2e1ae42938545014a0c8c0048173132e048c4c48993134a267c6c38b1082e7347c62481a081fb00d41b7825b080e))) (q (q (ReplayFast.packedGroup 6 0x175c694848909a61dfa078c33b0afe14dc5da81d307c60ff412d8a39132e023408383ad16221ebc58b88550f9e27cc56d804a81330cec2bf8537176a13cc0e98ae118ee21543fd88e113e604ec09a8ed715b6142463e8c45006e0264081899f084a233c33d844b01e21a1423b8df70911026e4ba89a5070a25d44c9857f02be1bf4192898912be3fe40c482110456026c211879b0f3a39cc0dd82d1014205e204dc33b07fa265c588884d13ce026c4b141898cc60cec30f8ae1109a215442989e713e6277456d863d0862258c051809b19dd057e1928ff9137a258c35e8bf103c6057c0808557089e08445a782d9095e16b20afc27f170a07cc28c4155802200540028989021205544d28387132601b44de86710afe03941128ff91606213442a885313ce21943e489f313ba266c0718d3f188e057c007879d03c2108c57a85dd1355057e19d857f01ca0f8c1fe825b11ce265c046823d04820eb44f18063039a166a0aac1090256001450889a5027b15fc054c0e50cce2c0c55a884d10aa214c4f389f30f8e2774071888a81370f8c670825a806b1ba4802837e805b38b404d8e430bf9005600a89c11312004401680351e9202944c98403038a064c00788830efe34a428f85db085d02961318367071d00d6016806d044a098c0088f49000a3dac50889a5137a19c401a899f0d0612ec2a185350852216c416888f08c6110432d823b11ce32641394035870e098c01a877911060c840c986ef046900d6229806d137a19c4052899714223dac11280231e921dfc694851f0f3a096c04680710342032409e8b0301e2213442a88531356279c46089f313ba14a42728ac318fa311c2db402d844a008c0088f49000a199c01689a512c6392c32589b30a6e092c4c98c370dfa0f3c218842d0d9a39cc76f8997067a0d64426885510a623dc40089f313ba36ec5f38c45188e090c11f8a3713ae1b3c0aa89ae805b098c002812b1422269401689bd006a2d74009854311f100d619d82250d9a1e6c1f18b6d064e216c3808e54805b3dac0088f490d7a40145f884231106096c372864505ea1a0200ac98900223d2400280350dfa2704084802d1fc21c744d2897512c6392c1928015133e155c4bd89ab015215b42d4888317b613740c9803704b6106c65540a98efe34a42eb848a802b1c744b189750cf600543cd8799175a0f8c054401592ea19ec38e89891c96258c4d28fe10dde220c3bf86c11a52057c4d58553002a292456f842506620c5410884410ca60a1460f415f8bae38fc078402d802200d408489750e3a269400289630a6e004419289891c961bf47a489930ca2057c739802d089e267c2ab8b0f135614742eb87971a52108c3bf819505a9057e7a4879b0a4a1e641f1825b08360234038817d0ada1de45da82d91cb6084463b885a805b114c0088f49064a392c4b189a50dfa00143668e7301460844169850305a21ae46948071005a1bd427185d708a2154c14140a38a6e198c30f8ae110aa214c56f89f313ba31f46228c47192e0206613889c806b3d244de897512fa270435e8bf11106137c3728e0680230204051830f0ce21a941108189000a057c3d38011077a16146df893115f23a144a0893b105a245c25d84c1096e27cc42188ef16de0aec1608aab188e190417380610e761b84486887d0fa610cc607804904f100460088747014600140af87a701020c3c33886a5044206244d2857d131e245c3548a9f16de00d425b8525132e0ecc3ad89ad11e2386c4a0893b0c42210c47782bb13520a2403486e1046722cc3ec41c387c62d82051c9bd02be062400280110102028c7d8407d87c6106c03e839681471ba4292899701462a8a0afca7b002104ce1f1830c810302b4008c01102be262404089c1000a161435783b7031206f435f8671137a1ba4051c13306fd02064c48011076e057c1148189000a01b44de86a5061e19c4040896303a6360406b88d505522154429880f107e27cc3e389dd05761aac5628c5b15563f7c65482870e76028c60789971e9615cc46440818256057c0c4806d137a19c418786a5131200441db8229000a0aa448c883f17b20b0415d8061050e028c4cb8bfb067a0a3414482650102214c1f187c70f3638cc50c86cd049e1c3c41384bb0c99028e1fe83c9074102063528229076e2d1c42989dd15561cec3e38e33048219c4654830f18ea213419d82a9107e0b0403086ab17b221a453f82651ede0f8c1f3879d069616d42b985628023057c4c48189000a0204051801082530ee478a40119382258c008899707fa0c344de8ee7025100461dc86af12c608a45af875b1d6213c4426885313aa04a442089dd127626f413589d30eea1ba42b885810bee17cc0e1899f06fe0c1455382c10576068c14482910022228c4df835283871abc75889d51276274c1dc875b0eea17cc2fb85810ae2214c4ee8855100236bc74d8db5019a3252051c08102be26244e083b903120014051899707fa0c347bb89bc814700140c482290d5e0ee41e880a3134a03d44ea893b1ed61d6c55487750f4e15b44de86e90f360f8c20b807d1c3d028e4ea893b190e15f44de87750dd21d6c119408187ba104c278815f031201b44de867104c6262400280811c960e3c4b18403079e14dc0c9800f0d9a30dc44184310efe1b1c25880a3132e3bb421e8b3b03d6) (ReplayFast.packedGroup 6 0x238448b88b911de26a462d879b0f3a1b342da870d061600b201ac383132611f44cb83d3069e0f8c12d8419083602340388fb106861d6c33887a70d4215f476586eb126a24ec42d886511de26a46978c7308161cbc0648cd707360662000c00f1f62019c059804b001e00444de8383132600fc802812b07a600540028c1d149a267c4d580350002108c06588d301d205e4050836305b103a60dd879c8197175c3ce4001848a1d445268c1d0a6e0f8c1fe8997076a1d6c1a18abb1bea1adc078885b10be139c2228001042a23b44f688a5110a34b458688ce80cf003c7d88011001e26f480283d3002a001406580670845032e278847d200a0f4c3b3825b083601c41b280cb01d206642b388d281e3091455d8df510b6217c00e8c8f114a3422074c25b08362a3a065c25b080a106c038820b15e20682059c0ad001d027e2be85371b5223846a483b50eb62c7c5098e3b179225042188813197228542e484b300d5012e3a5800e803b10a4113400f801e262200cc13b026a010c08681070fce2052007c015001e0eec00e8011000a012c7bb801d001e035c00a83bb000a16140e98011009608941ae88550f92061c0a58a4b10a627744268ca5133e023c4de803f006a2c4c30f869d0d5a18f400c809f132e400411c409f91ee008c19e81531ede233c11f82070526242c36f8648811f098c179404b81ae0eec2c2871d00961a846e7894110ae276a025c0d70776074c2c289bd12ea264c4ed884d10aa275440087c9127624240c3814b0096265c1fe90010745012e06b81d314960eec2c281870676008c3ad80cb13ee054c24d86970d3a1cc446787bb0c3e1f4475c881512ee14dc58b8bb5011e012a03dc18b0749013607d800c801f003c00a8011000a01343d38bc5132e07840e2404d801e098c0088f49003a04ac1c789bd0806401421181dd03d60ba4045400f802200740958015000a01ec35087a70166003c4cb81e10022050c38e8f49002a1d9c002804d12d6108c3ce8af50bba070416b8959074a00344b682c501f60662026c01102863d2419283a3083e0e840b3816b00e20a940068489009a01ba007c015067a0ebc00287a70d423c5c4a0885706aa086c6d98d05127e239449e88af126a21944f3875b002202cc01180e9039207740f5808b05b61ecc7f08c690fc61304007809f16ee1952007c663001d03a64ba8015000a1e9c350801101663d24192842281673d241f183fd0806096c20d89971cf201c41d78f17142e25040a58857168a066203dc0111e9200740958015137a25d47f0871d00f640141b08997075e1d6c19d8f4907c6096c20d808d00e226c44cf8257016616842d3848911a61b9470382d8816701c468f81a1029603241cb8b9b13b501ee6b7806783ba07ac3c0808a80af27b44768e88803b258c4c48195002a00141c38993003a16141dd8d2713aa24ec7d189931312098c00889bd200a019c4cb83fd20022e4c186805704c20a74376830280cf26f401f8011002a0eec69389d51276214c3e3884d10ca279c002858506760894011875b15861dd434e86ad028a091411e813300c500fe00886bf0cce00d200ec015002200147a48f6b007e1e9c5e28997028603ac00e856d00f5007600a899300223d247b5803f0d4200143d38bc501e2265c1fe86710dfa089401182630ece3a14472801d133e1a0c28584bb00ce316c31d87350ede24d44a0893d13ce215c41988af16061c2c5bc896080cf267c25d8671004623ac47789e712320c7c38583130d9a069c0f9401d844a1e9c74288e513261a845e280f1132e050c07586710046019c3b78baf126a250449d893d13ce215c41988ef115e2c0c6238c5b003a08cc4d2896101d211940f3823b01661684006848901ee0a943778b431ea508ce00e82df0046035427e87b716e201fc44f81a70bf9019e4c987a7178a265c0a180eb00ce269423281e70b4224b2033c6710d42089439a8aab11de24643d388eb13ce0b7c49d88f510ae1d5c5e280f106762ecc17284b7085a1c2c38a849d0dc20c4c119806681e308941228ded01e2239c5b98b1482db3d241958af50636058c0b681ef033100fe4c9833b0046098c00a8011137a401401284231a4e0f8c1fe825b109a214c7178997011a279c43287c7006a1d6c561839711fa239c4cf86bf017206ac01f8c851d2507ce2ff85b50f3d07867a4860e838b0ff47a484230656107a0cac10912c5005653d801483272f9c63e8c45146e2c146ba8c4682bf04d40838b050f6e3cec26086030f81055647387e111f900566f4801481e3187c42d885f11da1f1c4528ea715550266122861f067619c41128b0316b6213442988f713ba2d743808aaa802b27040aa8011002a00144c48099134a08944af80050afe03c4036815f0806258c0e281d30a6e16d463b87fb105a238468785fb0bfa040c4de8709136e35520afc0f100da257c0af800483130eb4112802311ce2b0c079823d0bea18ec53f842d0c42018a0afc57f044a258c4de89930a6e19c419d8b0318ee30dc5da885510a61fec416842d13e6277476b8c631c5a31146238eb71df103c6002857f044a257c011861f0cce258c04d81d30a6e100c1e78c770d9a23e43fd8649186204d204dc9930c96258a04cc09b0e3a26944ba8993064a15fc4c4895f1ff2258c0f180990422086c07881930f3a)) (q (ReplayFast.packedGroup 6 0x16140008755077a07fc3d18a67127623bc45c811b13561abc278826f0cee112c3df405f800a3f847d880010e9a00b43d1804b077a299c49f88e5127622e44a08813126a28a449e8585005e258c0e987550d5e14dc06c88bd00b228545498a2b1c5a06a45798c7d0e76018402f84c5184222a445387b70f8a08641478246809700147d880050dba0004025802d19ce267c35787a30eaa3b2c49d88ef14d622e40178963126a230449f88e5025a26ac33b8537000a0d3c2808e2d1452279c1108bd70862098c1ea876706ce1d34321874d132e02bc1a1832c809702b40024035855a0002017c38b000900b653d8004801f150401a8f2e800b000400787550d5e262400283b7045226f40258065005e00b44b188d5109a214c4ea89e70f8e21044ee893b17b21dd4523856d0af216344d28f0b133e1afc0238c5b19523f7c13a89391bbe22741838825146e093c0e583f1113e042c0a687e4805b00044de8989000a003c025802f00ca1d540fa838713260cec52c802d0ada2694785854d0d7e00043aa86af076e08a401185070be20aa442688530ada15e42c6883f1292279c4ee861717b232a42da88cf18ba239c55e879480cf15340fa817106323334362402f800225e4017894080cb29ac47a802f90ae00bc1e88962809726f4000800f0eaa1abc3b38005131208a44ba8fe1067600b44d2804b0212258c1b8884d10aa214c4288a591d562304400884113ba15b42bc858d1e16267c033873b00ca18ea033c679076e008c000809f1e4e019c2678f6104a6029c6c486c8813f008c293853f13562efc08687850a25019e33c86171e4e16d426d80671356043480140678ba63dea032c0d706760edc1148023124618fc230845f1dae2bbc09b81d1030202ec3de82bf05162272025c989000a003c00087551fc20cec01689a512ea26f435787670452008c30f838d00ca258c1b8837b01ae213442a88530a9609643d488f7145220044ee86cd0d1e02ac69b8ae5086a3e4c22084511ef20724327836d1e0500b635780e5148e27d46eb400f801e104c4e0401f8452308c00f8d2b11e9007e06880e1067a00043b083b70452308c47588f510ca084c421817b0f6e2f641448ed307da1ef200acea10001003e4e08989000a0edc11489bd005201b42bf861f001e199c6a2885510a61f244f989dd1a32038c65486b1002a258c29b8a15181e06bc15b873f1865005609583870152264a007c9bd00522624002800100da05d42bf80e5076e08a44ba8fe106762b84426885513ce20043e4838d12c614dc76b8a15176a3b1402f8fd8800b00544c4800f07721abc00289bd134a007c77d859f1f26267c35f802d12c6011c01f83670096019c39e833d1d36265c47a83f710660d24182893880cf0ee435781bd008e08a42fa8a050856109c42688530f8e27745d1827512723a6c6548c5b060e1cec2c7899d1c52157c08280cd017d012e1dc86af14d6207447a833d1066265c49c83f7060a0d2201fc263071d00b62a6838708f23914391401f87721abc11480010f46299c4a08857108600b44b18da7042e2ff47568b3f1d6220e419f801f0ce621e423f849505820afc183829a805b0ee400087a314ce250442b8507142100564c4800f000a012c00089bd002a264c0168efb09e20ee43aa86af045200fc426885510a627544f9884113ba24ec3ba856d00ce265c1fb83c7069211b418282b080cf23044de84f100460cf413580ed08a6083c3b189631c9626ac1048f95149213942da84311d8d012e4c48005001e00544c984f1077229ac47a8857007f08a41ae83871c9500b60008e9f153500564de84f107721abc000850706762ff452c80ed109a207477d856d041e1d8c4608f831f29003e4e08413138226f4014802d132627041ee8005131226f403683870cce258c29b8c37085a10c401f83f707460054007403f8c3e26240008997033e2afc19e881d109a1a7c1098feb1d6900b66f489a5138200144c4836700020f741318229137a01b404d82451ed60bdc01683e31c5e2db44f782b912fd00b621183a3002b058c5534005931208a44de89751fc20ccc19d80051382005477d802d134a167c7c9899f156200fc426899713ce0d241c683e314b6258c26d8e4106be187201fc00107d20ee419d8229156229640ad805d1c3e21342af828913ce21946b98a89104602e40d58c82805b00544de8989000a27047f0897500023bec19d833304522ac452c884d0ada15d42c389e7005a265c1a4838d07c6296c4b184db0876390430e899f0a8a26aa016c22906762ac442689e700020fa4544805d1c3e0a4405c81ab198900564c48005138200047f0801186762ff2002c9891fc20cec4de897506661c74114802900da0e343a1861f12c604044d28e4b066214dc426885510a6279c4f989dd18fa3114002800f14b633ec5c284310b11003e1ee8423074606340b58db10efd001643289e713120cec11480230002265c0cf876107d22a241cb8075195e398c634868a8003003c36e8005009600b400a80010022003c0598fb103a619c43d386a10dfa036429b850b149a178c7fe899f13561fec4708135140e160c08185b5013e265c1fe8fbd0f3e39cc54140358b4215a40cd402d8002004400780b300960054002847d132e00d47d8875b0ce21e9c350834f0afa14dc76586eb1276) (ReplayFast.packedGroup 6 0x2e4d28069005e001400080bb09de265c338830f044235441ea80110f421d5422986a507160e0c4b189930e9a02fc00589ab0a5a043406186cd0dae1b4432f84411682232c461883311da27b44c78c750c8213fc01d40c3800a19c41878b6f018624844198c74801715142258c110cbe002c0b38b3b074d030e086852d000a2dbc061891511821cda01dc52d061e31e43b78575119e228c44287df107a111c14d8b41182a232c020803b10860af2061c0010e9a0014338830f0d4a2dbc61d8c71124102fe131823b130e2d5c39040bb934a02b4034c001000a00bc3d087550d4a262411483b91006250449d893d10ae210c47788af01760c3c33889a918b632a43548b6f09de298c15d89650dae024c034829b106a1f6205dc98904521d9c1b840a58f4204a2008c005000200bc3d080a5002202e609487ea802302940178fe10e8e00040088988814b001401780010f421d5435289a50afa3b2c49a893b127a24fc51488ef115e239405280b9044219c43548acd19a2316c7758b6f0b6612dc39d86d717d20e2c4b185370816359c31340b9815a029600286a5000200bc3d08755134a3b2c4a088570ece26241dc8f15131208a41b8402f9bd200bc4e080b90e8a0014338830f0442098c37e84d91bde16941ee8efb0d4a262405d80bf12c6392c05289930196265c0cf833d157e0aa45228b5b10a620fc02d87c713ba0aec0d0819d1746316c14480c302ee068c4ce40cb87ba001437e84d91bde3bec00083f704723b7c1a48e0302c60bbc1788c650dee2d0c2f240bf800a1bf4000838701123bbc26486c70d221a3c7b982f70476197c448846a81770014338830f0442000435286d3184633b447588f511de264c47b8857106624641c38ba71b861c3c4b18243096a369c5d18c6f0c3a18643d985450bca068c3f140b98002270401784d9134a001437e897514f63f844c48229071a258c7258331109a215442989e7100227746f1867b015e26ac2968e41021a0e7c4e140af975a15ac790808d85fe1bda017cde914f600ba025c07f1b9100be229802f00960232053c0df0a6e08a400080050f4a1a940538ae0811b0014000812b131208a43d286a51382269472583dd0a6e0234057830f186e10c421680b3132602e455983591b4e067c39e833f07ee0e8c555814b11d623bc61589191886275a05cc2290d4a215442989f30f8e27744578c451cbe316c5b787f705d6389a059c537186e10c4011833b16062d6c426885510a6090411e89e7100227cc4ee8193039e2f8a057c9a50a6e04ac4c48e4b000a000411487a50d4a3f8419880a7909a215442989e7145220044f989dd115e311431d8f3b05be1fdc39a8dc8811b08a400080050f4a1b4c0fd80a31fc1012e0178031800a198c3388661000204ac4c482290f4a114c35289a51c963f841988975118e14dc426885510a627544d589e7145220044f988e513ba22bc2258c7d0a0a027c31f84250862012c04680a70e2212d42f78030809714dc01187a5009602bc38184c10f161e443ae83ef07e21f5a057c537188a1e9438886010dae1b440eb8d16814f1b343c489fd0cb902362df853706120c443828be9043a34f4147868c80971e9418887070e0a18040e78e9c805f258c002815108a600bc0258975131227044d2808d13562a4450884e5000216ec002830f04521e9419d8a71014e03540578a1918ea1ecc44287d1088e012439988c513f502be27280010b761e94415882d1062230451d88ed11ca300c7328d30814f0cec1148b0316b6213442a88530482230447287c713f6300a046c00500021e944c4844b0a923dac1c38993014e067c19d83dd134a08a405780b30ada220c34280bb029202e40818bb5054e10f404680bf11d623cc4f389f311fa2e046b240bf800200143d286a51832190439a8425085a2f4c23a8be9096a17e45b140bb8a9204fc29040b9867615247b58001000a1e94352814902060a9c21e808d01723f7c47588f513ce215c47e8b03176603546b240b9884a13f423a8b03096a048c42940b38a92112c000819b02c605ac2f0851c815f112c4e740a786760c3c11486a5168e17d41548853084a24643e38b631a662862025c001000a1e940fd8194805f19c44ba4005800a26f2016c58d084e3a5c3ba4005800a3ec4053899f005e000401687550d5e012c1de805880970014025802d005e029c4cf812b09e2083405784290d5e0e0c77d8389132625d411086bf008e19046408939150223ac47a88f317460c1c46087cb112a11a45d284b50166143c43a85551f6502ce2248a57110a359c64d40af8d5e199445b88eb11ea0e0c1c489e70f9620cc4c9821f12e9029e05389a50e8e0012054cefb0b3e3e4a053c04b005e04ac000802d0eaa1abc3b38005014e0ef42c5816f0ec607fc05640a780961354017812b005a001400083831df60f544c9874d071225d405386770ec626ac104810d01523e3c2da88751196230c3e5886311da2a244cb80af0e520dca057cefb07c60fbc1f8846d0bb2076a054c04b005a1d9c1bc85a30b2e333442340a78442012c26a802d0d5e1d9c00089eb16321b3418287270846129c0558d37038e05fc30e402f805e258a050c76115cd027e51489e70bce344c54440658f76275c404815d0919017e1b3843e809726f40178963000a00b4025805f1f62)))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c3aa842d003e086c31b8ecb126a248c6578fe8803f14dc2be87a30eaa213c63b87fb11c2251c6e38492802314dc0088cbf1c3a18cc21040118c6a18c4580400992ea00040028325021226947f089c112c614dc004806d137a1e9400884290cde28c453d898901be0cec00f856d0ade15ec013802f132e00ec1088a5d00860f04368803480773fe42818ca10075010e33780010f4a001452e86f307821a6401ac871180d00be25d87a50e9a306c48985e71a9e17b4021813b179611a2013c0df129e251c42b89d911da367c6d1401f8002231c06f84bb0cde10a43d285370e9a00145698bdb116a22fc45d88b90086279c5148fd3112622bc471884508c61bfc1ed40119592267c33d800100da26f43d289a50212258c29b8fe101be0cec46389ab089600442bf802f004e2ed400f821b009231f401a86d1035d01260e988bf11721f2c4718d0f027629f40838c56806b00043a68a290f4a34e410d833b0a6e15fc5da80df000a303c63e80d31612319c39d81af1b1e1e3440f883907de0a5200fc57f03a6037c29b8c770ff623846878d130bf900467f0810912c62694000806d137a231c4d5867b003e00444cb401f9fc204244b189a50002231c4d5844b0f4a1d841f48bd080230014192808304f60042004c9a50212258c29b89c10e3a3f840008005006a26f43d286630da6002421484bb1462293c53d86991312037c19d8049180e21c400f83c113b60d0442b80e6803f00041f4801e8093000436987a50976293c34c86a30852198c30f85370e9a14245ed88b5117e010c47b8a291fa6271c69c8a36801300044e08035137a1b4c3d280050212258c7f089a5064a0024741857f01b2074c33185370676028c5da821b0129002600086d312c614dc00289c11ff23f8453d898901be0cec05182110456086c28180090092265a04ac57f012a303c2848c4518ce38dc47f88f70f96218c48a81f8812b198c30f88b5117e22ec45c88f70f9622bc47189c702bd002600086d30cc61e9430f874d0ec2244c0048947129615ec41088a50d9d020e7fc850300933284441803b855e1222004c0010da6198c30f874d0ec2244c4a3894b13b220844528008806b00147fc810912c61c744d283250d7a2fc46a9874503c600d4227855702022d3c10882d9095e16b426f8488806b00145f886bd1ff20c947ea8b85158e132c01a8005000216b4015848705f61bea01acbf10d7a3fe41928883045a137c37386930462022c16a800d023e05840cb80c6803f187c21480230cca000436984bb0f4a293c34c86a30ec230044898249128e27644768c9f10f610e2008c67b1e41002e20989a6800b002c3f58011000a0004052801f002337a4005c00b133e001437e832300021a944d280110eaa1e842858035131200ec6a88221061e2f3466f88eb11e623bc1de8a29112a24ec48c8efb18f21dbc3548b6f188615b42ba84b5097e353c44e88cf110e012436e80618e9a31745b44049800216d42e1861513561124293854713c22e9201dc01f002100d611483b919bd0046741800b133e00144d28011179a23d442b8035138226cc4b18d450016267c002800114a207d4508800b133e00140008a510b4a0f745e688f510ae1bf41318683061e08843528b030192294c0d0823b094a3a0432d401194f625d44d2800b133e00144c48229191223d442b8010806b00d4005899f134a001435288b711ea20cc18780010c3e23ac47b86690dfa0c8c47789190da61c3c22c8938806b29ec00289a50d4a002c4cf88b712ea23d442b8989045200461c683308017002c22980050d4a000400887550f420ef44018941127624f442188ef115e00ec278803504420c3c33884ef18b62dbc70d82bb195219044b286d700c2220201dc01100021d54002800b077a1e84401893d115e24ec4778941108624d422986a5134a00d4110830f0ce213bc6618bd91352316c5b782bb12ca16cc36b829b107220ec3db88ab010612040ab8c2b098500d6008801f92ea00ec7f0401193821d146f4800b13120edc0028011061e08844e084530d4a26940728095107e0aec143801f006a264c05384530016039401a80050d4a08841db830f012a20fc160806105762f644348001067a2c74144828d1da6214c1f687c7133a355201ac0050d4a08841db830f012a20fc160806105762f6435588690ce200045a3833b16b629fc2fa884d10a6090411e89e70f8e277450c8ca9006a0a6c41c883b106e1f4c3db808309023174024810f02ae072c44f87e8803f001418782210d4a26241db89a501ca025441f82bb050e19ac00f80a7932e0f2476f409593aa3a92008cde913821d1400840698a5a13940008af719821044616885b0b82111c31089d918aa2212018c61f00021b4c1a187610e9a219447b8a2901420e5c576879509ce053c2228f4f0b8900be225809f004f14dc0e9857f01b21fe445a88df027614246e98a92802327044ba80051312002c1db8fe1067608a44d280e506b6214c4ee8de30cf621344f3845300021bf40ca8011005e26ac2a2844b0062265c1e480af0a463cac3bf8607004d00c67ba8a88805f0cec00084e51cd626ec50e8e6f0a5a29c42e183ef012900464c489a50062029a005c001000a00bc3d0800b0172002c0178fe10e8e001400087a1002100ee00280010f420e24008ccfd1311) (ReplayFast.packedGroup 6 0x27744e08029137a02342b68cbb1fc2249c44482e30402028c018824d045610c473440a38d461a6404ac33d075a00043b0800507d2249c44482e30149023601489bd000a00047fc83ad18be214c4ee884d10ca279c3bf8fe10d2e0fa44938889137600c417182011ae60934411822b086220dc31f8621052d00c600083e9116e00c2036c1bf07422e5420c8ca080cf1354393872b0d9a2d7433b40378002275c3d982b518860c4c62e40358f661ee44428bff069900ce046865a805b00d40028001006607d43a3802d0b3e3d2407a8037009a083c6f48989132e26f43d08bc4805b00cc1c38033006a37a403689bd0e8e2a344c4812b132600fc426885313ce1f1c4ee802d08a6019c30f8667048a222c706863c805b00d400280331bd215343a3898903ea01b44c9803f109a21944f3833b137a05c400087550776008c54686bf133e00b404a856d0b262d24244869d0146265c1f4805d12662b0c052c20100c5028e1e28f7d1b29025601f884d145221944f3833b00021d541dd8023000a185c30e85b509b6020c4cb83e900ba24cc561879504021a24031402d8d5a00b2041ca5b078901b6000874713120eec04a403f8776349a019c033007e02a44de803f0e8e262477d80051e92167c6f480a3075e01b201fc747131202944de8005006600fc3a38989014a020c4cb8de9077600d44b1822501ae0d7442989dd0f8e21543e4884d11ee008c2a5900509aa029c2b6859301562d4439386610cee1b3430f86470c9218f42208243084a11d40488d4c814f135411280230a96098c7858f930c3e199c611863d0d2e1094393850d0d9a05047058646807f00fc3f540a59bd20eec05140338fd60014019859f1e923bec052803f137a401421183f70802136c0be8618814b00cc6f480a3075e265c05380a4815f1b4c47588ef145224645d440a7800a3d241fb8b871df6167c053846501fa066a053c0051e920fdc5c98048814b37a405183af132e00cc00280a7019203ec4ab80ef014a259c00640a79df63d242cf804c814b000401a89e90f421d5419d8bd30d421bf411280230d7e098c2788b03109a214c4ea89e714521f1c4ee893b188e316c3b784910b1e156c5b4878b1d7e1b3458a823b0d06195a019c035044a1afc0008de90eaa00141dd80a312c6267c06b804706ba213442a885313aa219451487c90f8e277449d8e9304ea0b7401f83670106265c0528533012216342bc80a70c3e00cc11f82c30d3a3dbc2408bc31db9029e2bc858d067a0eec1128023014e1da431d8c5b0c4220a41274091997232140e88090814f00043aa8ab91b4a358c0d686ad1881029606b83bb044a0d7442a8801000a318c7238137034a3212041d00107ee020c4de403f869e00fc01a40a3806a37a400080958f423c52041c8111bb101961ba8377068e3592026c143009900d64ba838d006a001400089631fc21d1c4c48de90d421e8403e859f1df601944cb8f1707d2329a032d00100c901f600083bb1e0227d46ab406d932e01960a18049009b066c0d0816703dd0126077804c808701e4244403b853a030420480c5074900d601a8974806f00147a48f6b056500d61c689bd000a0ca40248fe10e3a258c3a38989067600d426a80a90a9619f43d486cb0776035c05588d31e163e4c2e581c913561144086847b006e2c6a01ac9890676258c002832900021d544cf80350cf200ec02189ab0a6601b42cf81df1df60f8c720885b139a219c03289971b2a296c68f832f01f901961d789f1019201f2021c679000a14fc0218ec111a612243718998807719e40028001200200ec0328997109a26ac1f489e70a7e239c021823b1d82404a01ac9890676258c000874d000a0ca43aa84f10c3e199422780831356028c01a8f010776035c426885510a6279c43289230f9227741618095132e33ec791822303920e9466b814b030502561f48a89126602541cb40a38cca187c19d80010eaa00141d48f49200200ec06b8997109a214c67b83e913ce21944ee8b9d11ce0e5c1618095820e09240a988168107199430f833b00021d343aa80050a6604342218d710a2a0924032806d03be0f8c7208c0b10be213447588a51a0a191c36c81fc80db0eec71e81c3177d0196002800107523d248008e7d177d00d629f8034809309c44de40438b3a133c793403b87523a447a440359a860b2a017cd0d0a39009e00280010eba1d8451e4011802225d200cc53b097619bc19d80230d4200043d18755000a187c3698a85036628b466d89151242245c3b78b890b7e23dc49187cb11da17b44e38dcb06a20062008c00100121e8c3aa8109134a3f844b1857d0e9a14dc01386a11d9624d449f8a2911ca06a417c89a512c61a84765893f11ca29cc29b857d127622e4716893d115e23bc49a89e71c960cec63e8c4500220b7c772402785f204244b18fe1134a0024725802f0852009a017c009134a15f408489630a6e3f8419d8bb500021e8c00280b50eaa2a64725834f0e9a32fc70e869d0d5a22d445f88571fa60cc410d862d189a0192013c57d0a6e0cec5da80010e9a1e8c3aa8027043618dc3178ecb1b5224d44a0893b10b61fec4708947195e3f4c45c845d1b1e1ecc0eb87bd18ba2612013c53700021d342be87a30eaa2c0463b869d0c56216c4a3802707de2612013c57d0a6e0cec5da80010e9a)) (q (ReplayFast.packedGroup 6 0x14802861902d2174c20a40558eda01d200dc03d12c6000401887550ece26f472487a1196a006c229805b1356018c02a89351419016e1a1800107d2139403484110cb230b202ac031137a006c01e867100021e843b38e4906860fa43a6896300563bec031854511d6245430e8c3d135212d442e8ee918e5006e1a18001007a00c43aa87a117a632d433882630e9a258c016802b1df6267c341852b085214e428789950aea01545dd8c6910b62764476801b1b05015600087a1196a3f74446403d80621d9c016802b1df600147a48975064a077c1c4803d132e296c1fd814300e2015402d85a301561b0c1528f8919ba003202dc0711a3e05cc1ce8f8880ab01c416a806f054a05cc2d18254807b258c4ba800100563bec00283891312037c01883af13e20d5c426885313aa26ac4f3886513ba24ec49988891aae08ec14389bd007a234c01c84d5123900f60028f49064a0e244c487a905a60b544cf803904220a0403c8c09202500c601589630062001474180df00463bec7f089c100aa098c11289b3005213644cb80b109d21a5c694833d007a0d644d5884d10aa214c272852d118227cc4ee8a7112061644611871680630014000802d1d060cec1b3834f12c600ac77d8f49138200a42d284d91ade34a436083e3059a2fcc4cb84150ec2021c18082fd071e00c401e89ab200e272201ec545154100c627084c68057016c018858b000a00ac80089631fc2264c06c83f707062624546803d077626f41ae8dd9078a215414e81c90f92081202dc07d04c60d9c1c7896301b201f4018802b000a020402d80850156234c04684d502ca08244d589b5021a22d445f88c10f9621d409a85b503921862046c05b000a00ac018807d12c6020404288d3015600b406c82630b161d9c0db820d0d7e267c09384b508b2339426387fb1afd02164b180d900021d342c587550ece001480089bd0f4226443b789ab126a24ec51488b911de3a3c4cf8545011a39341e586c307f212b47b08084811b000447b89a306ce289c534408587c6296c5b484d71f95016e015803100fa258c0408001000a400402d9005010a135403387270e5623e4330867711da187c31d821105a60a7415286fa810b0014802896301b201f413180310b161d9c01581b7041a1afc4cf8127096a11642148ce50e5605a4284885b0ff61a046ec88bb18c63b5c59583e313ba295c31c82411ca5016e06c80010e9a162c3aa8767005a001480089bd0f4226443b789ab126a250449d88f71452204c45c88ef13463a3c4cf854500b602147b385b1094228bc7b885b515ea2d9c5b440858a8a400430b861d0ba6135c57a8f8480b7001480081c903ca3d8457a83f9053a0f2c16a814b00b60612040c0d900021d342c587550ece001434b8e49200a02044cf84d500ce1c9c47f88f911f61b3440989d9129226d44d58545010a02341e2861b07c63bfa046d00520023d8420d83eb053a2dac5c68488810b00043aa80052002184c30e85b503923d8420d878b053a0e943b58e58810300143b38e49200a1a84356869704c6114c29c8047197a339425a87fb111e1cac5688b2b174a1a0404e8877089101f6018897505f2258c4ba80010eaa01f478089bd13aa24ec52386970f5208344cf84291d2900c6002802b0062015680089c1132620441fb8edf1ec2108c5c382c7201a1dfa018c96300560364018826317ed00c60188fe1000a3a0c1a78963200225d44e08d29064a00a42ca8d3500aa106c52d83fb133e23744bd839d1f7226aa018c9c100521c740028001005a3a0c1a78963200225d44e083250efe1e3c2b6900d03c60a946508695042209ec14086f906623c8442a8853133e0c8c614402b932e00c4046858b00562624072803d17f627dc4b1884d10aa214c34b869d0d5a26cc4f989dd136a01664cf8001044a00144de89ab200a1d8c26a861f0cce1c9c57d8eb50d9a139c040402b932e02341da858b006200043b0874b00562f243ba8059135624d44cf86dd00c7279c000802d16a63ccc4de87a1013d00ae002874b01b200041e98997011a0ed42c5876700621a5c350869d0d5a39248028383010a264c3a680630ff22034415802b10d2217447d8ac3151224cc033809101e608f41068c6f18c62c12015c0050e960ed400083d30706264c03188b5136a26ac2c580d9101a32e4475834307d240143b08889072e0a1c0a982d300561eec10884cf11b61c6439385c50ec61b345114063868600041f4874d0ec200144f38865158624cc11e8062811b265c01880010ec200144b180d91d0608945fd83ad13660cf4426885510a6219447b88010f9227cc4ee808d13823fe401484e90bea18ec62d842d08621cec3108095014a02a465d80a7137902a619e83ad0aee120441d8f6f191a3b72052c431085a03640008761000a07247b082db00c60fb45d584fb1ede061a046c0051d060cf447b886513660eb406c869713823fe4014877f1e5613a42b6859501c632ec04680a5137a1a8c34c80a780021d84002899f1356264c2a2812115ea108c1f1837d072e29a45d38f6e814b00140f28f6103ee2bd4015829f09110236011800110ca279c1d68005124e3b645618889047a1a1a018c0310b1602b44c480e513e227dc426869d0d5a219404a8fe0806300044b180d91d060eb462f884d10aa214c4f3886513e6) (ReplayFast.packedGroup 6 0x80c4d5857d0f461d54002803910b621844ec89ed11ca010a00ec01100021d3400a85370afa1e8c0028031004200dc00e8047197a12f442d87fb105a0162014c0110036258c000874d002a14dc2be87a30eaa1d9c4de8e491dce19c47fe8ecb10b61fec4708947126a24ec01481a914e628ec47780dd019e1ef462d87b680bf255400886bf0cc2006c4b180151406000202ec01500021e8c3aa86ad1af1007e37e80150036258c29b80110afa00043d1875509e2008c74c82251c9626cc61b884f160231dc4cf842d086218ac34e87fb105a251c00f8dc70fe2385464e889d0b76309c33b8a0280b331fc594827d18de09da02ac03910b627646d486310a1100f600880f3002a15f400087a30eaa00144a7894710c627644f689cb126600f2021c9cb09ee00f67658eb3077e18c4437887b0f7500e6000874d000a3d24499803380be265a010c011002a14dc0008005006200dc01088df11d223844f387cb006500de00880150a6e0004002894f128e1f2c431803393b2323c241402180620084356869d0022000400a82030e9a14dc2be87a30eaa00140d4803313b227b46478e2d196e3114314873f119e22744eb8871110a3e2c1df844507260a4c48986b7113500ce000874d002a001442d87fb17ce124c56183ef077e125c770403180420044000874d002a14dc3d18755000a0374067803111be23a447088e513ce28a43e588331fa62764113812f0c5618dc27c80411c261d041b482748063033c06e8021002200043a680150a6e15f43d18755000a00b44a789471292218c41982270c5618dc27c8ec310962f04779402d819e0374000874d002a14dc008857d0f461d540d4802d0c4608541a2802b104223b45aa402d819e0374356869d002a14dc2be80010f461d546b389d70b72189a015c82d10b600043a68015000a3b0c13e8a3280430044000874d002a14dc2be87a30eaa00147fe8ecb10b61fec41688e1128e24ec0d488b91c5a00a406e8021025e12e477a4029802a00043d187551d9624ec45c80110a6e001465f843109050086008801500021e8c3aa8ecb127623bc62d85370afa22e47168ffd128e1d3447081a9126a20b43fd885b000a03746b5812f0f7213e4761886f0c5e02841df401b8036004627880110029006e09580150afa00043d187550ece0e2c54689890046006c1dd882f137a39246438671175e3a141c38ecb00ae10b421888e5132624ec5708917128e23bc06a84fd18b63f0c01b401b8716262400a857d00021e8c3aa88490ee5005601689a5000a006c0fa8015004200a44e0803104c60e1c4c9838b131200ac4de9005078a020c01283e300e2136c717892503e2365401c81470912168c30e402b802a001400d800103ea008401489c103d21d541c58031151a40044c480230f421a843388063175e015c0648429128e01344cf85970aa226340b6842307c6296c5b485b503d900a680085a509b20b346944021800a006c1c58031151a00041c3899313120394581884d10aa214c4ea88f713e6277449d80210eaa01cc2c58a47200a1c6434b8066804300c4002801b0716262400a838713260394581885313ba2a341319001138200a44de84e90132311c010900d054a01b2010c02910a6277442689e7000a0e2c5468263070e264c800898903ea1dfc34b8d290c82316c2ac811d04da154404486170ad23c1a00ac01b14220014000802b1e92006c1c5899700622a344c4833d0ec207d41f4803313820ebc671805d002a213442989d5050e279c43289dd12762a246968d57137a4014211803d0eea1a5c03a802105aa1564021403d932e006c1c58989006627041d7800100622a3467189d51276355c4de885313ba34b442689e7151221941f4802b067a1d842b68575041e01540764033800a00040158f49132e00c4131801b03ea00a42d284d91a521ae408e89ab09ca0b8401985510112185c2b485cf0336067457a808b01d60b3c6d68422806700043418fc7089a00ca015c01b0716265c018898917f6213442989e710ca27745088031000a006c1c58989067a00041f4802b031227040518029137900c6084801a80570394588858b109a27dc432869d0d5a025200dc03100563bec002896300363f844c9803d07ee01641c18989151a037c03183c51379018e00087550f421a843b789411276215c4778ea306b1016600d8993007a0fdc0158efb000a3d242b684231e92171c57a403d8036264c7f089630062265c01e83831312037c4f889f71366213442a88530d2e1a8434e86ad13e6277465d805880b7112c28e403d932e006c4c98fe112c600c4000802b1df600147a4856d0706262406f83af13e226cc4ea899f1276355c4de900509aa108c30c817d0801006e1b3802b1df600147a4803d04c6006c1c78cf1009a168c2cb8489054a263466e8d0102da08bc0c882d08037258c000802b1df600144cb83e90686006c02d80ab11a6018c26a8619123a0442031c9970036001402d88d3015600f4018802d00563bec10684c7096a018a02dc997007a0004002900500b61354033872b11fe19dc4318b5280b700ac77d80051e924014211803d04c60d9c018820d00c612d4393872b00b61a042d185971999016e0168001098e186402d81c70bc9018e4b1899f008e10a435f8263036e11a42c38897111e1f2c3f7405b8002))) (q (q (ReplayFast.packedGroup 6 0x220c30f87490cce3a0c5468685186e392c4d9809b085a267c00689970ec20cf41ac884d10a6248c4ee84e70d66308a009c015000e14dc0958005000213c400889c11ff20024009874513122a3472589b3133e00344cb833d06b2215442989f313ba006c63e8c45137a2fc4092888318461a14359401b800e005427880110012001400089c100261d1429b812b1312392c54689b3133e00344cb833d06b221544008be7004621345148b7b0ce230dc00d842d09ea15b42b78dfb03ba07ac04582db120628da00dc01509e2004400486710026001c29b812b138200040028023044a392c4d98c3718ee267c21687fb128e2f9c0068997067a2dec567835910aa214c4f989dd188a311c51b400d9ff220440a1823907ee12140b38163087a2e1c0068af500e207ac02784888027001c0958005000213c400889c1002a002400989bd17e2014404d8e8280270044741801509e200440048671000e264c000874d0a6e04ac1128e4b1366026c691833b016630dc581899f13560c2c189842d0862213442a885313ce20044ee809f18e6311c1cf87d6800f00444e0801509e20024000800512c61d2c4c48013000e1e941c389bd13262fc409e8050800f258c1c380050e96262400980e5002a15fc278801100122a344e08001132604f45818007109a215442989bd14761f244f988e513ba22bc33880e3188e34fc00d875f0f621f6400e807f039a2574593401d80021d7c33880151a7a3adc5e381d50e261e1c2ff401b802227043a58989002a13c4004801301ca264c581884d10aa27cc000813d000e26f4338857f10a6277469f8a8d188e007c4cf899b1356112c4b18ad511ca28ec514801b0fee012c00a8001125e2f1c0ea8b8f0bfd006e00a80010ab200ba009c0050e962624011801509e200440048a8d12c600044e08ff91ed6006c3d28387137a39144c9900517e20144211856d0c3e199c1f18b6d165e216c63b88ed0a862d543c180128037258c5088963000213c47b580050e96262401180150022002454689c11ff20cec00d89bd200a2fc402888830c3e199c12284230d0a0f8c1938b6d10b6217c47687c7114a308c31e89711b2210b404b8316803700143a589890676258c00084f11ed600540088009151a27047fc8671003e00742b68021132e32d400d89cd11da2c0c06a8bb31cc9006e00089470036179a010c14301d6013200ec01509e2004400480050e96262400f867106762a344e08001003a2a444d58021139a23b45d98b0306aa03545aa84fd1b1a18f435187350c4632543db87b30b72206443687f30782179c0ac894f022a3d6a010c99f12c63dac0028ff9000223e44a389a30232006c2f38997028603ac006804d02da01dc44186b911a1007e00a80010a8609a447c89a2803b1d2c4c4833b176a00542788011001219c45468001003a0d54426885510a6279c5148a3b11ca1f1c445801b0bfa2cf44ad401d8e96262419d8bb5002a13c400880090ce2008c5468001003a27644768c77170237f45aa842d003e1d7c013401f8022000400a800517a620843118c950f6e16e443688190782179c0ac894d11ca256a00ec74b13120cec5da801509e2004400486710046000442d882d11c2251c4458fc30036314c2fe8d31004e2cf45e981d88037267c4b18015000216d42dd89ab1f4a016a008c01b002200542be80010f461d5400289630a6e007406c805d00421bf400f8c170ee62bac4a0893b11c2204c45c8a93142a142404984c5115a1f7c218806a803f007c00e83bb12a9008600d8963002a007c00889bd1dce255200fc01b12c6005400087a3003a03642be81d3144a26ac0088005132635ec60e8989133e0f4c00f86fd005200ac01083b5004900ae0088015183a036402e81d30a6e15f400087a30eaa1984333844b0f7e1a7440540298022005460e80d900ba14dc2be80010f46253c4a3894d0f9627644f688e518c631147598c2115250096000874d01b2017400a8537002215f43d18755000a00944ec89ed191e089c7fe80d3181e31147598fcf192a18dc39f89d7107a08f43f6829905ce3dfa012c011002a3074000874d01b201740e985370f46001442d87fb105a23846318ed7026a331c549827d020e2ee426282730e5a22a200fc01500021e8c3aa87671c92007c765401d804a007400a801b12c614dc2be80010f4629544aa4025802a15f400087550f4600743b989351452279c0088c17133e11544d580051e92006c4b182631326007c01080f30cce00e2010c6fd002a15f400087550f461dcc4a089350a6e24fc4728011036a1d3449d88b91c5a1f2c51489e713da008457e8be70a121cfc2188c7300560fbc6b282151609008637e80150afa00043aa87a30ee6250442b8bcf126a14dc49f88e5002206d43a6893b117238b44778a2911ee279c4f68c1708aa098c06e802d0056332462d862f09f22cd405080350065007e00a8941126a006c4b18537000224fc47280110afa1e8c0da874d127622e4716893d115e23bc4f38767137a39243388a3b13523bac62d89e5160a019200ec01b12c6004400a801d06ce0e0c4c48ee7137a017c00f401d802a006c4b185370022098c2be80010f46264c10189ab00521bf4012801d0d7e03cc333803d00aa005400d89630a6e264c00882630052009437e801d007a199c07986bf0002) (ReplayFast.packedGroup 6 0x120441d87bb044a001c00a80050002306c19e8ea91d6a28dc0018815008216ec13c853114bd002600880170026005400087a30eaa003c1b3800d0e8e2624011822519a6007c35086711d0a018c3b7805711ca033406d893b105a245c4a388ef1752316c36b87b31c52002413a81310351007e4cb801d800a1d1c00a8001003a1a5c4de859911a50076002801b9e920fdc5c3801b1e9226f400f900500920a841d2818f05a9005e0098015001a00443a380170a7614c42f480210d4200540028001003a267a010c0050e8e262400a8001133e008400ec5990a8226aa00bc0150b02004c00687471312005c00e894f128e215c61a401d802e1a84009874713120894011801d002a00043d180250da2311c6ee88ef0bd63c7a012c00f0e8e2624009800d002a00043d18017178a1a8401185810ae21d541b387bb10e600940138b311c2a0fcc0e7899f044a005400087a30cea33d2013c0150b0215c444e88870026003400082250b76112400a8001133e38ac5de4025932e0fdc00287471312008c00a80010f461d541b3812b1e9216642a089ab007616ec5368e1507e6068c239401780260014007874713120894006801d002a16042b880010f461d541b380250daa0ebc4cb83f7004e188431d88eb11ea28a43e58833002e267c023827904ea0b7411d83810206384c09c81cf1909005e3a389890046005400080171bba1b340028f4907ee2e1c3a38015000226f42cc8c9111a61224024801b08c9009e112802300021eec451889d0fea221c01380ff129e251c42b88ed18b618ec4df8b96804f005400085bb0b7e17ac2f680170892267c0238467112e215c3e58da71915009600a85810ae2000434e876d0042227400c85bb0bd6005c4438855133e112444a8c7a803b00542c085710ada004c00087a30eaa003400380050d7e19c44d287471312008c1128017137a008400e86851b2a03fc4cb8fa1129d008601180150b0215c400087a30eaa1a743b6889d01fe250c00c401d800e19c44d286bf002a001400089bd0b32234c244843500f2341a00cc2251ac227e200bc007134a005400085b50b763cbc4d540138e3a003e0088de91326005400087a3000a003400880130e8e26240078017137a00847a48143009200640ee81eb0036022c52d88d3053a05ac1d24019a00a3d24026801f0ac20a9416a807103223e0200bc0010da6198c350861f002a1e8c3aa8007000a00640d98d570ede005c48a8921122e23dc51487cb11da370c6028c4b1b960dac2f485ed06a204d2007c00d000a004400987471312005400087a3003a26f44ba800f0043265c1f483af04ce02d42b88a65016e36cc49a85bc801f40147a48d9504a20124007801f809a11942d08488803b004400986a1000a1d1c4c4801500021e8c4ba801d132e0fa405a8f170ae224d453280b6803b001419282510092184400680051e920054000804d084600747f289aa8027004400987ea803b0054000856d0b4234ec2a0899e80373d240ee81eb15ea296c045829d00f60b52009c00d069e023a006c00d12c5000e00180bd172100361c3800b12c60034008874b1382264c084801500021e8c4c480051ed63d2407a846504c627a454680f9137a099c2d09005132e122446982a5131a0b4c46b8077046d003654d800d00171d0c3b380070015003e0ee81eb0116296c543400d832a005400089c10f4600143a58989000e264c19d800113821d541128f49002a099c4cb800d12c63dac00780130ce6149c00880f5037211942b685a1091236544c689bd1c9205b40318baf18b2108c215885b07c60552009c005002a00041128267132e3d240038f6b001e004c4d280f5037226f423285a10039004e7b580010eaa08940028f49002a19c435084bb0036004407a81b908ca15b42d08baf00ae24dc2448427128e16e42df8685125d003e7b580051e92001c00a8001134a03d44cf800f1355003600289c1002a264c000874b1312089413389970a1e0034293852f12c600147a48f6b0022004c07a85a70b42267c244898d054a05b47a984230292014c52d400d800200544e080050e9626241128267132e003400880130b4e16844de801d9b2a1222006c01500021d2c4c4833b0b761d544c08671001a1a845e984bb126e28b42b885810da2233c00d8061146e31744a7894d0226218c45889c4803719c400a83131dd6011449088331431004e0008015000a03e4008c00713490036338874b13120cec00087550d422f4c4b1899f00021d54002874b13120cec4c08007002a290c4d280f918b215b44708947123d002641187e300820c4c6354007802a13c4008800904c6000400289c1000e04ac29b800d0afe036400987a5137a2fc402887450e92199c4c48a8d1366026c3258c3718ee10c447c87fb1202040c00d899717f60eb450f885516ca1f2465c811680370fdc12f4013800e003406c801503a615fc29b812b002227042788009000200145128013137a2fc402887450c3e1d243338989151a26cc61b8c77085a23e43fd88e112022f9c5498d9d0bfa06c461086d91411004e0088e83002a001c0068a31133e13c4008800903a603642bf8001144a26ac29b812b044a31dc47c87fb11c2240454985fd020616d43128a82801b005400385370256001400084f10022270400480130f4a26f45f880510e8a)) (q (ReplayFast.packedGroup 3 0x1454d800500021d1c4c4871d044a000c00a8d031bd1001600389a513261d1c4c48de90002000c00a89791282215c01f8f010329000e00589c1001e003400a80010eaa1e8c009800900221d1c0018989044a334c00286a114c2356a002c997003a0042001c0130012199c0008749002a1e8c3aa800f06ce1d1c4c480030d42356c5e280ae8007004c00787471312089400680090cce005400087a300061b541d78997000a1d1c00a8001137a1664469801a800700140078747131200542c085710026002433380010e92187c3d18755001a1a5c34e876d0006006c4cb4003913a006442987c710aa23944268a2910ca) (ReplayFast.packedGroup 0 0x7134a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h50 h60 h92 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u96 := (R (R (R Z4076 u32 32) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z823 1),(R u96 Z1585 96),Z2460⟩,⟨⟨(R u7 Z305 7),Z3641,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 Z1011 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z492,Z3801,Z492,Z492⟩,(R u71 Z1175 71),(R Z2138 u58 58),Z2863⟩,⟨⟨Z667,Z4017,Z667,Z667⟩,(R (R Z1393 u89 89) u123 123),Z2343,Z3211⟩⟩,⟨⟨⟨Z61,Z3483,Z61,Z61⟩,(R u50 Z877 50),(R u96 (R u92 Z1649 92) 96),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z362 71),Z3668,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1054,(R u101 Z1933 101),(R u50 Z2764 50)⟩,⟨⟨Z538,Z3832,Z538,Z538⟩,Z1215,(R (R Z2220 u105 105) u123 123),Z2901⟩,⟨⟨Z704,Z4132,Z704,Z704⟩,(R (R Z1495 u89 89) u125 125),Z2369,Z3266⟩⟩,⟨⟨⟨Z158,Z3531,Z158,Z158⟩,Z922,Z1765,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u65 Z415 65),Z3716,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1102,Z2031,Z2799⟩,⟨⟨Z583,Z3879,Z583,Z583⟩,(R u57 Z1245 57),Z2251,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z746 71),(R (R Z4165 u60 60) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1524 u32 32),Z2394,Z3328⟩⟩,⟨⟨⟨Z264,Z3578,Z264,Z264⟩,(R Z967 u67 67),Z1834,Z2647⟩,⟨⟨Z457,Z3759,Z457,Z457⟩,(R u7 Z1139 7),(R Z2060 u103 103),(R Z2832 u39 39)⟩,⟨⟨Z626,Z3955,Z626,Z626⟩,(R u92 Z1328 92),(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨(R u96 Z790 96),Z1551,(R Z2432 u103 103),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3446,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),Z1590,Z2465⟩,⟨⟨(R u71 Z330 71),Z3647,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1025,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2716 37)⟩,⟨⟨Z497,Z3818,Z497,Z497⟩,Z1186,(R Z2143 u58 58),Z2879⟩,⟨⟨Z678,(R (R Z4031 u60 60) u124 124),Z678,Z678⟩,(R u96 (R u92 Z1431 92) 96),Z2347,Z3231⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u50 Z882 50),(R u50 Z1726 50),(R u50 Z2544 50)⟩,⟨⟨(R u71 Z366 71),Z3691,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1067,(R u101 Z1937 101),Z2768⟩,⟨⟨(R Z545 u67 67),Z3840,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1221,Z2224,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z714 7),Z4139,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1500,Z2375,(R Z3288 u32 32)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3550,(R Z163 u3 3),(R Z163 u3 3)⟩,Z932,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2616⟩,⟨⟨Z440,Z3722,Z440,Z440⟩,Z1107,Z2048,(R Z2804 u114 114)⟩,⟨⟨Z594,Z3883,Z594,Z594⟩,(R u57 Z1253 57),Z2258,(R u57 Z3010 57)⟩,⟨Z758,(R u96 Z1530 96),(R Z2408 u39 39),Z3337⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3593,(R Z269 u5 5),(R Z269 u5 5)⟩,Z976,Z1844,Z2653⟩,⟨⟨Z462,Z3764,Z462,Z462⟩,(R u7 Z1146 7),(R u57 Z2074 57),Z2837⟩,⟨⟨Z632,(R (R Z3977 u60 60) u124 124),Z632,Z632⟩,Z1355,(R u101 Z2317 101),Z3172⟩,⟨(R u96 Z796 96),Z1566,Z2436,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3456,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,Z1597,Z2476⟩,⟨⟨(R u7 Z337 7),Z3654,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1032,(R u37 Z1910 37),(R u101 Z2736 101)⟩,⟨⟨Z509,Z3824,Z509,Z509⟩,Z1198,Z2191,Z2883⟩,⟨⟨Z687,Z4046,Z687,Z687⟩,Z1447,Z2353,Z3235⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3514,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,(R u50 Z1732 50),(R u50 Z2553 50)⟩,⟨⟨Z386,Z3703,Z386,Z386⟩,Z1076,(R u101 Z1941 101),(R u50 Z2772 50)⟩,⟨⟨Z561,Z3866,Z561,Z561⟩,(R u96 Z1225 96),Z2230,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z723 7),(R (R Z4150 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1508,Z2380,Z3318⟩⟩,⟨⟨⟨Z182,Z3566,Z182,Z182⟩,Z947,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2626⟩,⟨⟨Z446,Z3735,Z446,Z446⟩,Z1123,Z2052,Z2808⟩,⟨⟨Z605,Z3888,Z605,Z605⟩,Z1305,Z2267,(R u57 Z3014 57)⟩,⟨Z769,Z1536,Z2414,Z3352⟩⟩,⟨⟨⟨Z287,Z3604,Z287,Z287⟩,Z989,Z1864,(R u50 Z2660 50)⟩,⟨⟨Z477,Z3780,Z477,Z477⟩,(R u71 Z1161 71),Z2117,Z2850⟩,⟨⟨Z644,Z3994,Z644,Z644⟩,(R Z1363 u28 28),Z2332,(R Z3180 u58 58)⟩,⟨(R u96 Z801 96),Z1572,Z2446,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u50 Z871 50),(R u96 (R u92 Z1637 92) 96),(R Z2485 u128 128)⟩,⟨⟨(R u7 Z341 7),Z3661,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1047 u5 5),(R u37 Z1914 37),(R u50 Z2754 50)⟩,⟨⟨Z523,Z3828,Z523,Z523⟩,Z1209,Z2201,Z2888⟩,⟨⟨Z699,Z4105,Z699,Z699⟩,Z1472,Z2362,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z153,Z3521,Z153,Z153⟩,(R Z916 u114 114),Z1753,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u1 Z398 1),Z3710,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1091,Z2026,Z2788⟩,⟨⟨(R Z571 u28 28),Z3875,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1231,Z2238,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z739 71),(R (R Z4159 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1518,Z2385,Z3323⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3572,(R Z191 u67 67),(R Z191 u67 67)⟩,Z958,Z1825,(R Z2643 u113 113)⟩,⟨⟨Z453,Z3752,Z453,Z453⟩,Z1128,Z2056,Z2817⟩,⟨⟨Z615,Z3940,Z615,Z615⟩,(R (R Z1312 u28 28) u58 58),Z2276,(R u57 Z3111 57)⟩,⟨(R Z779 u32 32),(R u96 Z1540 96),Z2421,Z3372⟩⟩,⟨⟨⟨Z293,Z3632,Z293,Z293⟩,(R Z996 u28 28),Z1868,Z2680⟩,⟨⟨Z483,Z3786,Z483,Z483⟩,(R u71 Z1169 71),Z2126,(R Z2857 u103 103)⟩,⟨⟨Z652,Z3998,Z652,Z652⟩,Z1367,Z2339,(R u122 Z3201 122)⟩,⟨Z806,(R u96 Z1581 96),Z2456,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z827 1),(R u96 Z1586 96),Z2461⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3642,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u92 Z1016 92),(R u101 Z1891 101),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z493,Z3805,Z493,Z493⟩,Z1177,(R Z2140 u58 58),Z2865⟩,⟨⟨Z673,Z4025,Z673,Z673⟩,(R u96 (R u92 Z1421 92) 96),Z2344,Z3213⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,Z878,(R (R u96 Z1656 96) u128 128),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 Z363 71),Z3670,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1056,(R u101 Z1934 101),(R u50 Z2765 50)⟩,⟨⟨(R Z540 u67 67),Z3833,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u96 Z1217 96),(R Z2221 u123 123),(R Z2906 u128 128)⟩,⟨⟨Z705,Z4135,Z705,Z705⟩,(R (R Z1496 u89 89) u125 125),Z2370,Z3267⟩⟩,⟨⟨⟨Z159,Z3534,Z159,Z159⟩,Z924,Z1773,Z2594⟩,⟨⟨(R u65 Z418 65),Z3718,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1103,(R Z2033 u39 39),(R Z2800 u114 114)⟩,⟨⟨(R u92 Z586 92),Z3880,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u57 Z1248 57),Z2253,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z748 71),(R (R Z4166 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1527 96),Z2401,Z3333⟩⟩,⟨⟨⟨Z265,Z3579,Z265,Z265⟩,Z970,Z1839,(R u50 Z2648 50)⟩,⟨⟨Z458,Z3760,Z458,Z458⟩,(R u7 Z1141 7),(R Z2061 u103 103),Z2833⟩,⟨⟨Z628,(R (R Z3957 u60 60) u124 124),Z628,Z628⟩,(R u122 (R u92 Z1329 92) 122),Z2299,(R u57 Z3123 57)⟩,⟨Z791,Z1553,(R Z2433 u103 103),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),Z1591,Z2470⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3651,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1027,Z1905,(R u37 Z2719 37)⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,Z1189,(R u122 Z2159 122),Z2880⟩,⟨⟨Z680,Z4033,Z680,Z680⟩,(R u96 (R u92 Z1432 92) 96),Z2348,Z3232⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3508,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 Z884 50),(R u50 Z1728 50),(R u50 Z2547 50)⟩,⟨⟨(R u71 Z367 71),Z3694,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1070 u69 69),(R u101 Z1938 101),Z2769⟩,⟨⟨Z546,Z3841,Z546,Z546⟩,(R u96 Z1222 96),Z2225,(R Z2911 u128 128)⟩,⟨⟨(R u7 Z716 7),(R (R Z4144 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1505,Z2376,(R (R Z3289 u32 32) u60 60)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3559,(R Z164 u3 3),(R Z164 u3 3)⟩,Z935,Z1799,Z2618⟩,⟨⟨Z441,Z3724,Z441,Z441⟩,Z1109,Z2049,(R Z2805 u114 114)⟩,⟨⟨Z599,Z3884,Z599,Z599⟩,(R u57 Z1254 57),Z2260,(R u57 Z3011 57)⟩,⟨Z759,Z1531,Z2409,Z3339⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3599,(R Z270 u5 5),(R Z270 u5 5)⟩,Z977,Z1850,Z2654⟩,⟨⟨Z467,Z3775,Z467,Z467⟩,(R u7 Z1148 7),(R u57 Z2076 57),Z2839⟩,⟨⟨Z635,Z3982,Z635,Z635⟩,Z1358,(R (R Z2325 u105 105) u125 125),Z3173⟩,⟨(R u96 Z798 96),Z1568,Z2437,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3458,(R u1 Z37 1),(R u1 Z37 1)⟩,Z865,Z1598,(R Z2482 u128 128)⟩,⟨⟨(R u7 Z338 7),Z3656,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1034,(R u37 Z1911 37),(R u101 Z2742 101)⟩,⟨⟨Z512,Z3825,Z512,Z512⟩,Z1201,Z2193,Z2884⟩,⟨⟨Z691,(R (R Z4047 u60 60) u124 124),Z691,Z691⟩,Z1449,Z2356,Z3236⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3515,(R u65 Z71 65),(R u65 Z71 65)⟩,Z907,(R Z1734 u33 33),(R u50 Z2554 50)⟩,⟨⟨Z387,Z3706,Z387,Z387⟩,Z1080,Z1957,Z2777⟩,⟨⟨(R Z567 u28 28),Z3868,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u96 Z1226 96),Z2232,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z725 7),Z4151,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1509,Z2381,Z3319⟩⟩,⟨⟨⟨Z185,Z3568,Z185,Z185⟩,Z950,Z1818,Z2639⟩,⟨⟨Z447,Z3739,Z447,Z447⟩,Z1124,Z2053,Z2811⟩,⟨⟨Z609,Z3889,Z609,Z609⟩,(R Z1309 u28 28),(R Z2272 u124 124),(R u57 Z3015 57)⟩,⟨Z771,(R u96 Z1537 96),Z2415,Z3353⟩⟩,⟨⟨⟨Z288,Z3610,Z288,Z288⟩,(R Z992 u28 28),Z1865,(R u50 Z2663 50)⟩,⟨⟨Z478,Z3782,Z478,Z478⟩,(R u71 Z1163 71),Z2119,(R Z2853 u103 103)⟩,⟨⟨(R Z647 u69 69),Z3995,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1364 u28 28),Z2333,(R Z3181 u58 58)⟩,⟨Z802,(R Z1574 u32 32),Z2447,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3469,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u50 Z873 50),(R u96 (R u92 Z1638 92) 96),(R Z2486 u128 128)⟩,⟨⟨(R u7 Z342 7),Z3663,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1049 u5 5),(R u37 Z1915 37),Z2757⟩,⟨⟨Z526,Z3829,Z526,Z526⟩,(R u96 Z1210 96),Z2214,Z2889⟩,⟨⟨Z701,Z4106,Z701,Z701⟩,Z1473,Z2365,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z155,Z3524,Z155,Z155⟩,Z917,Z1756,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u1 Z402 1),Z3712,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1098,Z2028,Z2793⟩,⟨⟨(R Z572 u28 28),Z3876,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1239 57),Z2241,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z740 71),Z4161,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1519,Z2388,Z3324⟩⟩,⟨⟨⟨Z247,Z3574,Z247,Z247⟩,Z961,Z1828,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z454,Z3754,Z454,Z454⟩,Z1129,Z2057,Z2824⟩,⟨⟨(R Z621 u5 5),Z3941,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1313 u58 58),(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨(R Z782 u32 32),(R u96 Z1541 96),Z2424,Z3373⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3633,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 Z998 92),Z1869,Z2683⟩,⟨⟨Z484,Z3787,Z484,Z484⟩,(R u71 Z1171 71),Z2128,(R Z2858 u103 103)⟩,⟨⟨Z657,Z4000,Z657,Z657⟩,(R u92 Z1372 92),Z2340,(R u122 Z3202 122)⟩,⟨Z811,(R u96 Z1582 96),Z2457,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3443,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z830 1),(R u96 Z1588 96),Z2462⟩,⟨⟨(R u71 Z320 71),Z3644,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,(R u101 Z1892 101),Z2700⟩,⟨⟨Z494,Z3811,Z494,Z494⟩,Z1182,(R Z2141 u58 58),Z2866⟩,⟨⟨Z674,Z4029,Z674,Z674⟩,(R u96 (R u92 Z1425 92) 96),Z2345,Z3221⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z879 50),Z1712,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z364 71),Z3674,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1058,(R u101 Z1935 101),(R u50 Z2766 50)⟩,⟨⟨(R Z541 u67 67),Z3835,(R Z541 u67 67),(R Z541 u67 67)⟩,(R u96 Z1219 96),(R (R Z2222 u105 105) u123 123),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z710 7),(R (R Z4137 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1497 u125 125),Z2371,Z3272⟩⟩,⟨⟨⟨Z160,Z3545,Z160,Z160⟩,Z926,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2614⟩,⟨⟨(R u65 Z424 65),Z3719,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1105,(R Z2034 u39 39),(R Z2801 u114 114)⟩,⟨⟨(R u92 Z588 92),Z3881,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u57 Z1250 57),Z2254,(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u71 Z749 71),(R u96 Z1528 96),(R Z2404 u39 39),Z3334⟩⟩,⟨⟨⟨Z267,Z3589,Z267,Z267⟩,Z973,Z1842,(R u50 Z2650 50)⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,(R u7 Z1143 7),(R u57 Z2067 57),Z2834⟩,⟨⟨Z629,Z3959,Z629,Z629⟩,(R u122 (R u92 Z1330 92) 122),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨(R u96 Z794 96),Z1564,(R Z2434 u103 103),Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3451,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z849 65),Z1594,Z2472⟩,⟨⟨Z334,Z3652,Z334,Z334⟩,Z1028,(R u37 Z1906 37),Z2722⟩,⟨⟨Z503,Z3821,Z503,Z503⟩,Z1194,(R Z2165 u105 105),Z2881⟩,⟨⟨Z682,Z4034,Z682,Z682⟩,(R u96 (R u92 Z1437 92) 96),Z2349,Z3233⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R u65 Z68 65),(R u65 Z68 65)⟩,Z891,(R u50 Z1729 50),(R u50 Z2548 50)⟩,⟨⟨(R u71 Z369 71),Z3696,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1072 u69 69),(R u101 Z1939 101),(R u50 Z2770 50)⟩,⟨⟨Z547,Z3854,Z547,Z547⟩,(R u96 Z1223 96),Z2227,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1506,Z2377,(R (R Z3290 u32 32) u60 60)⟩⟩,⟨⟨⟨Z179,Z3563,Z179,Z179⟩,(R Z940 u3 3),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2619⟩,⟨⟨Z443,Z3726,Z443,Z443⟩,Z1112,Z2050,Z2806⟩,⟨⟨Z600,Z3885,Z600,Z600⟩,Z1256,Z2262,(R u57 Z3012 57)⟩,⟨Z762,Z1534,Z2411,Z3341⟩⟩,⟨⟨⟨Z284,Z3601,Z284,Z284⟩,Z980,Z1852,Z2657⟩,⟨⟨Z472,Z3776,Z472,Z472⟩,(R u7 Z1149 7),(R u57 Z2080 57),Z2841⟩,⟨⟨Z637,Z3990,Z637,Z637⟩,Z1361,Z2329,Z3178⟩,⟨Z799,Z1569,Z2439,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3460,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 Z868 50),Z1605,Z2483⟩,⟨⟨(R u7 Z339 7),Z3658,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1044 u5 5),(R u37 Z1912 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z515 u3 3),Z3826,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1203 u32 32),Z2194,Z2885⟩,⟨⟨Z693,Z4049,Z693,Z693⟩,Z1469,Z2358,Z3237⟩⟩,⟨⟨⟨Z87,Z3517,Z87,Z87⟩,(R Z912 u114 114),Z1749,(R u50 Z2557 50)⟩,⟨⟨(R u1 Z389 1),Z3707,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1083,Z2011,Z2781⟩,⟨⟨(R Z569 u28 28),Z3873,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1227,Z2234,(R u57 Z2923 57)⟩,⟨⟨Z728,Z4152,Z728,Z728⟩,Z1510,Z2382,Z3321⟩⟩,⟨⟨⟨Z186,Z3569,Z186,Z186⟩,Z952,Z1819,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z450,Z3746,Z450,Z450⟩,Z1126,Z2054,Z2813⟩,⟨⟨Z611,Z3890,Z611,Z611⟩,(R (R Z1310 u28 28) u58 58),(R Z2273 u124 124),(R u57 Z3106 57)⟩,⟨Z773,(R u96 Z1538 96),Z2418,Z3357⟩⟩,⟨⟨⟨Z289,Z3613,Z289,Z289⟩,(R Z994 u28 28),Z1866,Z2666⟩,⟨⟨Z479,Z3783,Z479,Z479⟩,(R u71 Z1165 71),Z2122,(R Z2855 u103 103)⟩,⟨⟨(R Z649 u69 69),(R (R Z3996 u60 60) u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1365 u28 28),Z2335,(R Z3183 u58 58)⟩,⟨(R u96 Z803 96),(R Z1577 u32 32),Z2450,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3477,(R u1 Z44 1),(R u1 Z44 1)⟩,Z875,(R u96 (R u92 Z1643 92) 96),(R Z2487 u128 128)⟩,⟨⟨(R u7 Z343 7),Z3665,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1051,Z1931,(R u50 Z2758 50)⟩,⟨⟨Z529,Z3830,Z529,Z529⟩,Z1212,(R (R Z2217 u105 105) u123 123),Z2891⟩,⟨⟨Z702,Z4109,Z702,Z702⟩,Z1487,Z2366,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z156,Z3525,Z156,Z156⟩,Z919,(R (R Z1761 u97 97) u114 114),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u1 Z405 1),Z3713,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1099,Z2029,Z2794⟩,⟨⟨(R u92 Z575 92),Z3877,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u57 Z1242 57),(R Z2249 u60 60),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z742 71),(R (R Z4162 u60 60) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1520,Z2389,Z3325⟩⟩,⟨⟨⟨Z258,Z3575,Z258,Z258⟩,(R Z964 u67 67),Z1831,(R Z2645 u123 123)⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,(R u7 Z1135 7),(R Z2058 u103 103),(R Z2829 u39 39)⟩,⟨⟨(R Z623 u5 5),Z3944,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2281 37),(R u57 Z3116 57)⟩,⟨(R u96 Z787 96),(R u96 Z1542 96),Z2427,Z3375⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3635,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1001 92),Z1870,Z2692⟩,⟨⟨Z489,Z3789,Z489,Z489⟩,(R u71 Z1172 71),Z2132,Z2859⟩,⟨⟨Z659,Z4013,Z659,Z659⟩,(R u92 Z1373 92),Z2341,(R u122 Z3203 122)⟩,⟨(R u1 Z814 1),(R u96 Z1583 96),Z2458,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,(R u96 Z1589 96),Z2463⟩,⟨⟨(R u71 Z321 71),Z3645,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R u101 Z1901 101),(R u37 Z2710 37)⟩,⟨⟨Z496,Z3816,Z496,Z496⟩,Z1183,(R Z2142 u58 58),Z2878⟩,⟨⟨Z675,Z4030,Z675,Z675⟩,(R u96 (R u92 Z1426 92) 96),Z2346,Z3225⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u50 Z880 50),(R u50 Z1724 50),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z365 71),Z3689,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1064,(R u101 Z1936 101),Z2767⟩,⟨⟨(R Z544 u67 67),Z3837,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1220,Z2223,(R Z2909 u128 128)⟩,⟨⟨(R u7 Z713 7),Z4138,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1498 u89 89) u125 125),Z2373,Z3278⟩⟩,⟨⟨⟨Z161,Z3546,Z161,Z161⟩,Z928,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2615⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3721,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1106,(R Z2035 u39 39),(R Z2802 u114 114)⟩,⟨⟨(R u92 Z592 92),Z3882,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u57 Z1251 57),Z2256,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u71 Z751 71),(R u96 Z1529 96),(R Z2406 u39 39),Z3335⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3591,(R Z268 u5 5),(R Z268 u5 5)⟩,Z974,Z1843,(R u50 Z2651 50)⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,(R u7 Z1145 7),(R u57 Z2070 57),Z2836⟩,⟨⟨Z631,Z3963,Z631,Z631⟩,Z1341,(R u101 Z2311 101),Z3158⟩,⟨Z795,Z1565,Z2435,Z3386⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,Z35,Z35⟩,(R (R Z859 u89 89) u113 113),Z1595,Z2474⟩,⟨⟨(R u7 Z335 7),Z3653,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1030,(R u37 Z1907 37),(R u101 Z2729 101)⟩,⟨⟨Z505,Z3823,Z505,Z505⟩,Z1195,Z2170,Z2882⟩,⟨⟨Z683,Z4045,Z683,Z683⟩,(R (R u92 Z1444 92) u124 124),Z2351,Z3234⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,(R u50 Z1731 50),(R u50 Z2551 50)⟩,⟨⟨(R u71 Z370 71),Z3701,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1075 u69 69),(R u101 Z1940 101),(R u50 Z2771 50)⟩,⟨⟨Z548,Z3861,Z548,Z548⟩,Z1224,Z2228,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z722 7),Z4149,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1507,Z2378,Z3317⟩⟩,⟨⟨⟨Z180,Z3564,Z180,Z180⟩,(R Z943 u3 3),(R (R (R Z1814 u67 67) u97 97) u103 103),Z2620⟩,⟨⟨Z444,Z3733,Z444,Z444⟩,Z1121,Z2051,Z2807⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,Z1288,Z2264,(R u57 Z3013 57)⟩,⟨Z765,Z1535,Z2412,Z3351⟩⟩,⟨⟨⟨Z285,Z3602,Z285,Z285⟩,Z986,Z1857,(R u50 Z2659 50)⟩,⟨⟨Z473,Z3778,Z473,Z473⟩,(R u71 Z1158 71),(R Z2086 u33 33),Z2843⟩,⟨⟨Z641,Z3991,Z641,Z641⟩,(R Z1362 u28 28),Z2330,(R Z3179 u58 58)⟩,⟨(R u96 Z800 96),Z1571,Z2444,Z3408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,Z869,(R u96 (R u92 Z1633 92) 96),(R Z2484 u128 128)⟩,⟨⟨(R u7 Z340 7),Z3660,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1046 u5 5),(R u37 Z1913 37),Z2753⟩,⟨⟨(R Z519 u3 3),Z3827,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1206 u32 32),Z2195,Z2886⟩,⟨⟨Z696,(R (R Z4062 u60 60) u124 124),Z696,Z696⟩,Z1470,Z2359,Z3257⟩⟩,⟨⟨⟨Z141,Z3519,Z141,Z141⟩,(R Z914 u114 114),Z1751,(R u50 Z2560 50)⟩,⟨⟨(R u1 Z392 1),Z3708,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1086,Z2025,Z2783⟩,⟨⟨(R Z570 u28 28),Z3874,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u96 Z1228 96),Z2236,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z736 71),Z4158,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1517,Z2383,Z3322⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3570,(R Z188 u67 67),(R Z188 u67 67)⟩,Z956,Z1822,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z452,Z3750,Z452,Z452⟩,Z1127,Z2055,Z2815⟩,⟨⟨Z612,Z3939,Z612,Z612⟩,(R (R Z1311 u28 28) u58 58),(R Z2275 u124 124),(R u57 Z3110 57)⟩,⟨Z776,(R u96 Z1539 96),Z2420,Z3359⟩⟩,⟨⟨⟨Z290,Z3620,Z290,Z290⟩,(R Z995 u28 28),Z1867,Z2679⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,(R u71 Z1167 71),Z2124,(R Z2856 u103 103)⟩,⟨⟨(R Z651 u69 69),Z3997,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1366 u28 28),Z2336,(R Z3184 u58 58)⟩,⟨(R u96 Z804 96),(R u96 Z1580 96),Z2451,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3479,(R u1 Z45 1),(R u1 Z45 1)⟩,Z876,(R u96 (R u92 Z1644 92) 96),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 Z344 7),Z3666,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1053,(R u101 Z1932 101),(R u50 Z2760 50)⟩,⟨⟨Z532,Z3831,Z532,Z532⟩,(R u96 Z1213 96),(R (R Z2219 u105 105) u123 123),Z2897⟩,⟨⟨Z703,(R (R Z4111 u60 60) u124 124),Z703,Z703⟩,(R Z1494 u89 89),Z2368,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨Z157,Z3530,Z157,Z157⟩,Z921,(R (R Z1763 u97 97) u114 114),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z410,Z3715,Z410,Z410⟩,Z1101,Z2030,Z2795⟩,⟨⟨(R u92 Z580 92),Z3878,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u57 Z1244 57),Z2250,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z745 71),Z4164,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1521 u32 32),Z2392,Z3327⟩⟩,⟨⟨⟨Z261,Z3577,Z261,Z261⟩,(R Z966 u67 67),Z1832,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z456,Z3758,Z456,Z456⟩,(R u7 Z1137 7),(R Z2059 u103 103),(R Z2830 u39 39)⟩,⟨⟨(R Z625 u5 5),Z3951,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u122 (R u92 Z1327 92) 122),(R u37 Z2285 37),(R u57 Z3117 57)⟩,⟨Z788,Z1546,(R Z2430 u103 103),Z3380⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3637,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 Z1004 92),(R u37 Z1876 37),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z490,Z3792,Z490,Z490⟩,(R u71 Z1174 71),Z2135,Z2862⟩,⟨⟨Z661,(R (R Z4014 u60 60) u124 124),Z661,Z661⟩,(R u92 Z1375 92),Z2342,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u1 Z817 1),(R u96 Z1584 96),Z2459,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
