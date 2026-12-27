import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2424422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044888) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 12544200349672429731908) (lf 2056371)) (node (node (lf 1695903) (lf 17046683702) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 51133398294557) (lf 1040481)) (node (node (lf 10330573015638421454868) (lf 123159664394326) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12819341473) (lf 1062977070778040484) (lf 3359035)) (node (lf 10625756950164884652048) (lf 8560226109437932765320) (lf 139104127639781) (lf 3375481))) (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (lf 130304812884109) (lf 103367511432038939215052822) (lf 17114783959)) (node (node (lf 7674638256168252833928) (lf 647235) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124558541550600218) (lf 123710025195679) (lf 3482023)) (node (node (lf 120409073885339) (lf 138553901154406) (lf 120409073885339) (lf 120409073885339)) (lf 46734412161093) (lf 9076870068535266394310) (lf 3408201)) (node (lf 12013854883) (lf 1053962173398220994) (lf 1957999) (lf 196615))) (node (node (node (lf 1237127) (lf 126455380754476) (lf 1237127) (lf 1237127)) (lf 16040452263) (lf 48934106505241) (lf 16980598971)) (node (node (lf 46730922074131) (lf 13422420040) (lf 46730922074131) (lf 46730922074131)) (lf 68723570860077) (lf 123710025113761) (lf 3162391)) (node (lf 86322065875085) (lf 125908377247941) (lf 132506789404901) (lf 3473751)) (node (lf 15369347237) (lf 1712335) (lf 9372026984762365821102) (lf 1105999))) (node (node (node (lf 95118293082253) (lf 16107044916) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 123159866671304) (lf 16980476092)) (node (node (lf 116558232961156) (lf 15302516836) (lf 116558232961156) (lf 116558232961156)) (lf 139100905906333) (lf 15772475619) (lf 3227943)) (node (lf 10805829787) (lf 40136939708425) (lf 16040943787) (lf 3539301)) (node (lf 1450151) (lf 8855378520966094717072) (lf 974947) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 10469408796) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 119311307530437) (lf 1126035161941164210)) (node (node (lf 2214731785) (lf 12482895930) (lf 2214731785) (lf 2214731785)) (lf 1387137825643986964) (lf 51132995575837) (lf 925793)) (node (node (lf 1269787) (lf 138552827412566) (lf 1269787) (lf 1269787)) (lf 1548449) (lf 1062977070777794724) (lf 3244349)) (node (lf 10805813393) (lf 647245) (lf 132507057823949) (lf 3473785))) (node (node (node (lf 10000375941) (lf 11543150636) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488486540) (lf 9076798002144061571222) (lf 206716105719896)) (node (node (lf 1812127763) (lf 14362894422) (lf 1812127763) (lf 1812127763)) (lf 102816351084699) (lf 140202699612375) (lf 3383707)) (node (node (lf 120409073868947) (lf 139654889193596) (lf 120409073868947) (lf 120409073868947)) (lf 55530236715013) (lf 9076870068535266164902) (lf 3244363)) (node (lf 29140078338083) (lf 7315497029) (lf 110620845065368920025317422) (lf 11543085063))) (node (node (node (lf 13745036271621) (lf 442420) (lf 13745036271621) (lf 13745036271621)) (lf 62125695672337) (lf 5973385289) (lf 16846250171)) (node (node (lf 29139004497941) (lf 123158724870216) (lf 29139004497941) (lf 29139004497941)) (lf 68723570810909) (lf 123709958062240) (lf 3522841)) (node (lf 846764701413228692) (lf 8412634141899923931268) (lf 16175145191) (lf 3244381)) (node (lf 1368103) (lf 1712209) (lf 132507192107217) (lf 14362402902))) (node (node (node (lf 918820095555379332) (lf 548918) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686353) (lf 6241869851) (lf 115457101795695841518534718)) (node (node (lf 47830433718291) (lf 16107823216) (lf 47830433718291) (lf 47830433718291)) (lf 34638576148511) (lf 57731139264581) (lf 3375413)) (node (lf 10671579287) (lf 99135754527523827993837576) (lf 62129722712109) (lf 3539303)) (node (lf 1908901) (lf 5704933395) (lf 1007699) (lf 442392)))) (node (node (node (node (lf 1597587) (lf 13087506460) (lf 1597587) (lf 1597587)) (lf 59926403964965) (lf 972894631594852500) (lf 974935)) (node (node (lf 9731940489) (lf 123157785346106) (lf 9731940489) (lf 9731940489)) (lf 34638307581975) (lf 105181121531399715726917660) (lf 3227907)) (node (node (lf 32437673615379) (lf 131956428636256) (lf 32437673615379) (lf 32437673615379)) (lf 581699) (lf 61029942616103) (lf 3547567)) (node (lf 1008894837821505680) (lf 1695949) (lf 132507057627309) (lf 3219847))) (node (node (node (lf 13221666949) (lf 13087637548) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 1777753) (lf 8523833451)) (node (node (lf 12013707411) (lf 15302418532) (lf 12013707411) (lf 12013707411)) (lf 9224227824150619963546) (lf 8265145767599913156766) (lf 3211535)) (node (lf 1286173) (lf 97926090784102505085681668) (lf 7047274597) (lf 3375445)) (node (lf 55528894341157) (lf 14027432077) (lf 132507192090799) (lf 442375))) (node (node (node (lf 9740205138888510980100) (lf 13422362676) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450159) (lf 6510288921) (lf 8389615709)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 12685107357) (lf 1859683) (lf 3490077)) (node (lf 1302559) (lf 98530627489893313900199942) (lf 15638241481) (lf 3277151)) (node (lf 10846928735012479320070) (lf 132505178579145) (lf 132507057856721) (lf 15301927012))) (node (node (node (lf 647215) (lf 1695798) (lf 647215) (lf 647215)) (lf 3557187619) (lf 104576584825608357357961242) (lf 140203773386943)) (node (node (lf 118208171532435) (lf 17047347326) (lf 118208171532435) (lf 118208171532435)) (lf 12819325103) (lf 59930162274341) (lf 3506485)) (node (lf 14966579351) (lf 119310502125765) (lf 62129722662989) (lf 3285391)) (node (lf 25841543503907) (lf 14430150867) (lf 679987) (lf 13422362648)))) (node (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (lf 130304007577771) (lf 47834326425623) (lf 7986798679)) (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 1531963) (lf 105785658228184424664121374) (lf 3326211)) (node (node (lf 102815008792731) (lf 131956697071716) (lf 102815008792731) (lf 102815008792731)) (lf 1630403) (lf 108203214782563847118798886) (lf 3342661)) (node (lf 11208532131) (lf 1794255) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (lf 11745452199) (lf 48934106603545) (lf 8255135803)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33539064504365) (lf 53332690051105) (lf 3326223)) (node (lf 85837127663781805736280084) (lf 125907840344261) (lf 7047274569) (lf 3490133)) (node (lf 11611185315) (lf 663631) (lf 140203773485287) (lf 1597575))) (node (node (node (lf 1155085) (lf 14362001460) (lf 1155085) (lf 1155085)) (lf 11879686289) (lf 123709622509769) (lf 16980590828)) (node (node (lf 117108525670547) (lf 14362001487) (lf 117108525670547) (lf 117108525670547)) (lf 139100906021021) (lf 6913024035) (lf 3457315)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 109412288176133265261609002) (lf 3514795)) (node (lf 15503581351) (lf 123709085524113) (lf 8892402629997261095088) (lf 16107233392))) (node (node (node (lf 1433745) (lf 15301640246) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 14698569883) (lf 1148555359906676926)) (node (node (lf 18143619768341) (lf 126458065109076) (lf 18143619768341) (lf 18143619768341)) (lf 17114325151) (lf 13134568224772871192612) (lf 3424567)) (node (lf 18144022470681) (lf 119310502109321) (lf 68726792233005) (lf 3359091)) (node (lf 58827831877675) (lf 14430134419) (lf 2023635) (lf 14362001432))))) (node (node (node (node (node (lf 1106053) (lf 16912449560) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 12544200349672429731860) (lf 1859795)) (node (node (lf 927837191354318982) (lf 12482797626) (lf 927837191354318982) (lf 927837191354318982)) (lf 102266595197074) (lf 68725987057749) (lf 8523751521)) (node (node (lf 10330573011789929414664) (lf 125358687682646) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1564849) (lf 8707908163813707907236) (lf 3391803)) (node (lf 10805829789) (lf 8560262138234951729288) (lf 130307900350637) (lf 3408249))) (node (node (node (lf 78582687194285503361908741) (lf 131951865233436) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6936768500368374268044) (lf 122610110881991) (lf 16577781975)) (node (node (lf 1204243) (lf 1597519) (lf 1204243) (lf 1204243)) (lf 94905178115550791936065562) (lf 140202833862871) (lf 3514795)) (node (node (lf 102815008776339) (lf 139653412798566) (lf 102815008776339) (lf 102815008776339)) (lf 55530505183301) (lf 9076870068535266394278) (lf 3457353)) (node (lf 15235113123) (lf 1679437) (lf 62129856929895) (lf 1105944))) (node (node (node (lf 1368199) (lf 131952938975276) (lf 1368199) (lf 1368199)) (lf 16040583343) (lf 5973401625) (lf 17114816747)) (node (node (lf 29139004465171) (lf 13893173320) (lf 29139004465171) (lf 29139004465171)) (lf 68723570860061) (lf 123709622460577) (lf 3375385)) (node (lf 88521223348365) (lf 117111747289221) (lf 128108608659657) (lf 3490135)) (node (lf 15369281669) (lf 1695943) (lf 9372022478413690945710) (lf 1695879))) (node (node (node (lf 112710479126669) (lf 16912449588) (lf 112710479126669) (lf 112710479126669)) (lf 1450129) (lf 1794139) (lf 2089087)) (node (node (lf 116558702747780) (lf 15435874383) (lf 116558702747780) (lf 116558702747780)) (lf 1135011022429847708) (lf 15504007331) (lf 3309863)) (node (lf 10805829783) (lf 57729259986953) (lf 9224444023324234498218) (lf 3359079)) (node (lf 1908903) (lf 1728595) (lf 974931) (lf 10469212184)))) (node (node (node (node (lf 1204359) (lf 10469425180) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 119311307415701) (lf 2023543)) (node (node (lf 5435957257) (lf 13893058618) (lf 5435957257) (lf 5435957257)) (lf 11363464594523139899412) (lf 68725718556701) (lf 1729451534465237088)) (node (node (lf 32437673631771) (lf 139652339056726) (lf 32437673631771) (lf 32437673631771)) (lf 1450145) (lf 1892455) (lf 3309885)) (node (lf 123705863938193) (lf 876611) (lf 132507057823917) (lf 3506553))) (node (node (node (lf 11074117765) (lf 11543167020) (lf 11074117765) (lf 11074117765)) (lf 8707709974640019669132) (lf 9076770979996205891734) (lf 2056315)) (node (node (lf 82814444134824463330082835) (lf 15033172035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7010609527555859234970) (lf 122610245099679) (lf 3178761)) (node (lf 837756402579759250) (lf 55531042086981) (lf 9076870067985174806694) (lf 3260747)) (node (lf 55528357404707) (lf 7315628109) (lf 110621361578709332567638062) (lf 11543830572))) (node (node (node (lf 40133852209157) (lf 12482723892) (lf 40133852209157) (lf 40133852209157)) (lf 11879702701) (lf 48933972287513) (lf 16846119099)) (node (node (lf 46731190542357) (lf 125357748158536) (lf 46731190542357) (lf 46731190542357)) (lf 68723570745373) (lf 123709957996704) (lf 3195163)) (node (lf 846764701413228684) (lf 8412670172895966150788) (lf 15638257865) (lf 3277149)) (node (lf 30239724199971) (lf 62128917192777) (lf 132507192074449) (lf 15033171975))) (node (node (node (lf 918828891648401540) (lf 1597494) (lf 918828891648401540) (lf 918828891648401540)) (lf 1466419) (lf 6376087635) (lf 140204578824415)) (node (node (lf 30238650343447) (lf 16912449615) (lf 30238650343447) (lf 30238650343447)) (lf 69823216705591) (lf 59930162520101) (lf 3391797)) (node (lf 12819095707) (lf 99135754527527676485877768) (lf 68726792478821) (lf 3359083)) (node (lf 1908873) (lf 6107619411) (lf 1007667) (lf 12482723864)))) (node (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (lf 90673421238059478307651620) (lf 117112082825364) (lf 974903)) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (lf 11437512784544503578662) (lf 1826911) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 680003) (lf 57731273252903) (lf 3178821)) (node (lf 2617548835) (lf 1679555) (lf 139104127590605) (lf 3391869))) (node (node (node (lf 13221798021) (lf 109962706092076) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 53332287348821) (lf 8523833435)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 9224218816401005428890) (lf 9371954918371161129118) (lf 3244303)) (node (lf 51129237069845) (lf 97926681079912863791333380) (lf 57731273498697) (lf 3391829)) (node (lf 55528357404677) (lf 15906480325) (lf 140203907735783) (lf 1105974))) (node (node (node (lf 13490004101) (lf 647220) (lf 13490004101) (lf 13490004101)) (lf 16174686383) (lf 5973286937) (lf 68726792364093)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (lf 16980091067) (lf 6913040483) (lf 3522845)) (node (lf 2214846491) (lf 98531217785703672605851654) (lf 16175145161) (lf 3293535)) (node (lf 10847144907794593103878) (lf 132506252353741) (lf 132507057660081) (lf 15435874311))) (node (node (node (lf 9961593105864873607174) (lf 14227767350) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 14967070931) (lf 1148555360443678942)) (node (node (lf 86871553228934) (lf 117661971955796) (lf 86871553228934) (lf 86871553228934)) (lf 12819325087) (lf 13134568226422340206660) (lf 3522869)) (node (lf 14966841503) (lf 119311039013063) (lf 62129722662957) (lf 3309935)) (node (lf 32438747504683) (lf 14698586323) (lf 13651140118577370775602) (lf 647192)))) (node (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (lf 130303739125925) (lf 103367511432038939215151174) (lf 7986798647)) (node (node (lf 11879587985) (lf 139650460008506) (lf 11879587985) (lf 11879587985)) (lf 94902964506261946789871642) (lf 105785658223678075989245982) (lf 3350935)) (node (node (lf 120407194837147) (lf 138553766936676) (lf 120407194837147) (lf 120407194837147)) (lf 1728707) (lf 108203214755541699262988326) (lf 3211591)) (node (lf 11476967587) (lf 1925327) (lf 8855504637150434525356) (lf 3383707))) (node (node (node (lf 319495) (lf 117659287601196) (lf 319495) (lf 319495)) (lf 12819226795) (lf 6510288983) (lf 17114833147)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 33539064504349) (lf 106389051217826615441096736) (lf 3440913)) (node (lf 85837127663781805736230924) (lf 125908377215173) (lf 7584161893) (lf 3539285)) (node (lf 15369281699) (lf 647239) (lf 140203773485231) (lf 13422362631))) (node (node (node (lf 24740957921293) (lf 15033172020) (lf 24740957921293) (lf 24740957921293)) (lf 16174686381) (lf 123709622493385) (lf 139105000063164)) (node (node (lf 117108525670533) (lf 15033172047) (lf 117108525670533) (lf 117108525670533)) (lf 12684992669) (lf 15504023779) (lf 3309861)) (node (lf 4228112411) (lf 8486466157489704943750) (lf 16040960235) (lf 3375461)) (node (lf 1035923583015338118) (lf 132505178546321) (lf 1085498367919390896) (lf 16912449543))) (node (node (node (lf 1302663) (lf 15435874358) (lf 1302663) (lf 1302663)) (lf 3959840803) (lf 16846119067) (lf 1148553160883421374)) (node (node (lf 13745439023113) (lf 131955623329876) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866543) (lf 13134568226422339960868) (lf 3473719)) (node (lf 18143888220177) (lf 128107668971721) (lf 132507057873125) (lf 3391859)) (node (lf 96218878664867) (lf 14698569875) (lf 2023603) (lf 15033171992))))) (node (node (node (node (node (lf 1204357) (lf 17046683672) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 12544182333624451366932) (lf 1859763)) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (lf 1387141674136125476) (lf 53332555767837) (lf 1024113)) (node (node (lf 10330573015638421454856) (lf 126458199326806) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1564833) (lf 1044961022799544484) (lf 3440955)) (node (lf 123705863954589) (lf 8560262142083443769480) (lf 139104127639725) (lf 3424633))) (node (node (node (lf 10000343173) (lf 138548935098396) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488486564) (lf 9076798002144061571270) (lf 139654554501334)) (node (node (lf 1543675923) (lf 14228676692) (lf 1543675923) (lf 1543675923)) (lf 94905178124557991190806554) (lf 123710025162911) (lf 3522821)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 55531042054213) (lf 8781695141208057757862) (lf 3490121)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 69826572574823) (lf 10469212167))) (node (node (node (lf 1630343) (lf 138550008840236) (lf 1630343) (lf 1630343)) (lf 8781505959783715651750) (lf 6510288981) (lf 17114816731)) (node (node (lf 46732801122323) (lf 116561655005256) (lf 46732801122323) (lf 46732801122323)) (lf 33538661785629) (lf 123709958062288) (lf 3408153)) (node (lf 103914654638229) (lf 125908377182341) (lf 15638257893) (lf 3539287)) (node (lf 125905692565637) (lf 1827023) (lf 1974385) (lf 14228185172))) (node (node (node (lf 95118293049477) (lf 17046683700) (lf 95118293049477) (lf 95118293049477)) (lf 1974449) (lf 6376104027) (lf 8523604031)) (node (node (lf 1237015) (lf 15436734566) (lf 1237015) (lf 1237015)) (lf 1564735) (lf 15772442787) (lf 3326247)) (node (lf 12819112095) (lf 57729259970569) (lf 1941613) (lf 3408231)) (node (lf 1450149) (lf 5839167571) (lf 974899) (lf 11543085080)))) (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 118761551708356) (lf 1040503)) (node (node (lf 5436088337) (lf 116560715481146) (lf 5436088337) (lf 5436088337)) (lf 1387141674136010772) (lf 68725718491165) (lf 3162371)) (node (node (lf 32437539397651) (lf 125359358771296) (lf 32437539397651) (lf 32437539397651)) (lf 104466222547104) (lf 57731273482311) (lf 3244351)) (node (lf 15100813469) (lf 876635) (lf 139104396091597) (lf 3539321))) (node (node (node (lf 13221601413) (lf 102266124582956) (lf 13221601413) (lf 13221601413)) (lf 8707709976289488437388) (lf 9076798002144061472918) (lf 8523849851)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 9224227824150620029098) (lf 140202699612319) (lf 3211529)) (node (lf 981871590655615122) (lf 46734412128261) (lf 1908841) (lf 3342667)) (node (lf 55528894275619) (lf 14027432133) (lf 132507192090855) (lf 425991))) (node (node (node (lf 40133852274697) (lf 548916) (lf 40133852274697) (lf 40133852274697)) (lf 11879702701) (lf 5973385241) (lf 2072701)) (node (node (lf 29138736029701) (lf 126457259802696) (lf 29138736029701) (lf 29138736029701)) (lf 11658900734477227884572) (lf 1013431976446263456) (lf 3244315)) (node (lf 846763051944411276) (lf 1630279) (lf 132506789388489) (lf 3211615)) (node (lf 56628540137507) (lf 53331750363153) (lf 132507192074417) (lf 15033491552))) (node (node (node (lf 918828892453707908) (lf 13422362678) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691421747) (lf 6376087579) (lf 140204310388959)) (node (node (lf 47832447000599) (lf 16913129596) (lf 47832447000599) (lf 47832447000599)) (lf 69823216672815) (lf 55531981545509) (lf 3424565)) (node (lf 14966579355) (lf 99135754527527676485861384) (lf 59930565189677) (lf 3441003)) (node (lf 1044931881714614408) (lf 5839151123) (lf 811091) (lf 548888)))) (node (node (node (node (lf 873787397950718084) (lf 10469629980) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238057828838834188) (lf 118761551593620) (lf 8523800663)) (node (node (lf 14026940557) (lf 126456320278586) (lf 14026940557) (lf 14026940557)) (lf 11437512784544503578646) (lf 69825364418591) (lf 3285391)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 811075) (lf 56631493189671) (lf 3195205)) (node (lf 2886000675) (lf 1794253) (lf 139104127590573) (lf 3416479))) (node (node (node (lf 1105927) (lf 11543371820) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 48934106603593) (lf 8523833403)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 9224227823600260169882) (lf 9371950412022486253726) (lf 3260687)) (node (lf 51131384569883) (lf 97926681115943859833552900) (lf 7584161895) (lf 3424597)) (node (lf 55528894275589) (lf 13758931085) (lf 132507192058031) (lf 12482723847))) (node (node (node (lf 13490069641) (lf 1695796) (lf 13490069641) (lf 13490069641)) (lf 16174686383) (lf 123709622509781) (lf 14020088513050138345532)) (node (node (lf 46732801122309) (lf 14227767375) (lf 46732801122309) (lf 46732801122309)) (lf 103916399599773) (lf 7181475939) (lf 3178785)) (node (lf 4228128799) (lf 127008023060679) (lf 7449976939) (lf 3318163)) (node (lf 11745419427) (lf 132505178579089) (lf 1085498367919587536) (lf 15436144742))) (node (node (node (lf 1187975) (lf 14362001462) (lf 1187975) (lf 1187975)) (lf 3959873587) (lf 16846151899) (lf 1148555360443678910)) (node (node (lf 117657878806662) (lf 123159530176596) (lf 117657878806662) (lf 117657878806662)) (lf 17114325179) (lf 13134568226422340206628) (lf 3359031)) (node (lf 8191210140627843104918) (lf 119310502125705) (lf 68727060930605) (lf 3342703)) (node (lf 58827026571307) (lf 14295916691) (lf 2056439) (lf 1695768)))) (node (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 130304007577741) (lf 103367511432038939215151126) (lf 7986667575)) (node (node (lf 14027071633) (lf 13422362691) (lf 14027071633) (lf 14027071633)) (lf 94905178124558541550665770) (lf 123710025195735) (lf 3416479)) (node (node (lf 102814874558611) (lf 139653278580836) (lf 102814874558611) (lf 102814874558611)) (lf 1859779) (lf 108203214782563847118569510) (lf 3227975)) (node (lf 12013838499) (lf 1794243) (lf 9298240007368015970476) (lf 3441023))) (node (node (node (lf 581639) (lf 123156845821996) (lf 581639) (lf 581639)) (lf 16040452267) (lf 53332287348761) (lf 16980599019)) (node (node (lf 15944596496403) (lf 17046683715) (lf 15944596496403) (lf 15944596496403)) (lf 68723570860085) (lf 123710025179345) (lf 3358995)) (node (lf 88521223397525) (lf 117111478853765) (lf 7047258185) (lf 3359063)) (node (lf 125905692565667) (lf 778319) (lf 140203773452463) (lf 13422878792))) (node (node (node (lf 24740957888517) (lf 15301640244) (lf 24740957888517) (lf 24740957888517)) (lf 11879686289) (lf 119311374647496) (lf 16980590780)) (node (node (lf 85771907383428) (lf 15034081376) (lf 85771907383428) (lf 85771907383428)) (lf 16980091053) (lf 15772459235) (lf 3162407)) (node (lf 4228112407) (lf 1646665) (lf 15906726115) (lf 3391845)) (node (lf 1368229) (lf 132506252353681) (lf 1085498367650955440) (lf 16912539772))) (node (node (node (lf 1433735) (lf 16107044918) (lf 1433735) (lf 1433735)) (lf 3959840787) (lf 1126021967331868826) (lf 1040509)) (node (node (lf 48929945346069) (lf 138552693194836) (lf 48929945346069) (lf 48929945346069)) (lf 1144019321196232862) (lf 130307497435301) (lf 3506487)) (node (lf 53328528777241) (lf 8560262142083443769540) (lf 139104396091627) (lf 3539315)) (node (lf 102816082665643) (lf 1744981) (lf 2056419) (lf 15301640216))))) (node (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 12544200349672429617172) (lf 1728691)) (node (node (lf 1140957193) (lf 109963645616186) (lf 1140957193) (lf 1140957193)) (lf 1387141674136125460) (lf 68725718556749) (lf 1024097)) (node (node (lf 10330573015638421438472) (lf 131955757547606) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1548465) (lf 1062975421309026468) (lf 3522875)) (node (lf 15100813471) (lf 8560262142083443753096) (lf 139104396091621) (lf 3449251))) (node (node (node (lf 13221568645) (lf 139648446742556) (lf 13221568645) (lf 13221568645)) (lf 8707655931444491223180) (lf 8191327264458147414166) (lf 860249)) (node (node (lf 1812111379) (lf 14362001475) (lf 1812111379) (lf 1812111379)) (lf 105015911211163) (lf 140202833862815) (lf 3547567)) (node (node (lf 120409073901723) (lf 139654083887216) (lf 120409073901723) (lf 120409073901723)) (lf 46734143692805) (lf 9076843046387410583718) (lf 3195211)) (node (lf 1351717) (lf 6241755205) (lf 61030076833839) (lf 10470088732))) (node (node (node (lf 1122313) (lf 139649520484396) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 53332287332377) (lf 17114816699)) (node (node (lf 15944596496389) (lf 117661166649416) (lf 15944596496389) (lf 15944596496389)) (lf 68723570810925) (lf 1013431976446263456) (lf 3490073)) (node (lf 720662262378037388) (lf 7822338331541218279556) (lf 132506789404873) (lf 3359067)) (node (lf 1026915284114751620) (lf 1958095) (lf 7584194641) (lf 14362001415))) (node (node (node (lf 112711552966797) (lf 12482723894) (lf 112711552966797) (lf 112711552966797)) (lf 16174686353) (lf 6241869907) (lf 69826438225983)) (node (node (lf 30238247673875) (lf 16107044943) (lf 30238247673875) (lf 30238247673875)) (lf 34638576148527) (lf 1876069) (lf 3457325)) (node (lf 14966595743) (lf 99135754527527676485877828) (lf 62129722712165) (lf 3457383)) (node (lf 1351817) (lf 6107603027) (lf 1007715) (lf 426008)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 118761551708308) (lf 974951)) (node (node (lf 82209907429036952849055752) (lf 117660227125306) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3195139)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 565315) (lf 57731273482279) (lf 3277119)) (node (lf 15100813457) (lf 12175328519692063703106) (lf 139104396091565) (lf 3187075))) (node (node (node (lf 11074183301) (lf 11543273516) (lf 11074183301) (lf 11074183301)) (lf 3154468903) (lf 9076798001593970114710) (lf 8389615675)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 9224227824150620029082) (lf 140202699579551) (lf 3162383)) (node (lf 981886983952621714) (lf 55531042021381) (lf 62129454243941) (lf 3195219)) (node (lf 29140078338053) (lf 15906513101) (lf 140203907735787) (lf 1105972))) (node (node (node (lf 9739988966106397196292) (lf 1597492) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 132503030849709) (lf 6510288969) (lf 8389615725)) (node (node (lf 46730922074117) (lf 131954818023496) (lf 46730922074117) (lf 46730922074117)) (lf 12685107373) (lf 123709555343520) (lf 3277083)) (node (lf 846764701413179532) (lf 56630687899719) (lf 16175145189) (lf 3244383)) (node (lf 56628540203047) (lf 123709085556937) (lf 132507191877809) (lf 15301640199))) (node (node (node (lf 647185) (lf 647222) (lf 647185) (lf 647185)) (lf 3959857203) (lf 6107586587) (lf 140204310257855)) (node (node (lf 84023517546408279781031942) (lf 17046683727) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11732696719070832476190) (lf 59930430971973) (lf 3473717)) (node (lf 12819095703) (lf 114912455614661) (lf 68726792478765) (lf 3244399)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 811059) (lf 1597464)))) (node (node (node (node (lf 1089541) (lf 13892812828) (lf 1089541) (lf 1089541)) (lf 97318390292621) (lf 1761367) (lf 8523800631)) (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 11437512780695877238806) (lf 105784551419033653416149022) (lf 3293443)) (node (node (lf 87421711769747) (lf 126459138850916) (lf 87421711769747) (lf 87421711769747)) (lf 1614019) (lf 108203214782563847118798918) (lf 3227973)) (node (lf 87650737709102135901454371) (lf 1925325) (lf 130307497500845) (lf 3441021))) (node (node (node (lf 73735) (lf 13892943916) (lf 73735) (lf 73735)) (lf 12819243183) (lf 5973401685) (lf 8255266875)) (node (node (lf 12013756563) (lf 16107724912) (lf 12013756563) (lf 12013756563)) (lf 1548349) (lf 1843297) (lf 3293455)) (node (lf 51131384569877) (lf 117111747322053) (lf 62129454243913) (lf 3473749)) (node (lf 10773348923200854310916) (lf 15906480269) (lf 140203907735727) (lf 12483354682))) (node (node (node (lf 900799099506311300) (lf 14227767348) (lf 900799099506311300) (lf 900799099506311300)) (lf 1450157) (lf 119311441764553) (lf 139105067180221)) (node (node (lf 83418980732527781374738436) (lf 14228774996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 139100906021037) (lf 7181492323) (lf 3244321)) (node (lf 6375612447) (lf 7896134315035445444742) (lf 7449960547) (lf 3490145)) (node (lf 15503515811) (lf 132506252353737) (lf 1085498367919587504) (lf 16107044871))) (node (node (node (lf 1302673) (lf 15033172022) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 14967070875) (lf 1148555360443547838)) (node (node (lf 117658348609670) (lf 125358553464916) (lf 117658348609670) (lf 117658348609670)) (lf 17114325167) (lf 13134550210374361710628) (lf 3408183)) (node (lf 1318945) (lf 114912455598217) (lf 68726792429613) (lf 3482023)) (node (lf 32438613270563) (lf 14698602707) (lf 2023651) (lf 14227767320)))) (node (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (lf 130303739076749) (lf 103367511405016791359471638) (lf 17114783975)) (node (node (lf 14027202705) (lf 13423370312) (lf 14027202705) (lf 14027202705)) (lf 94905178124558541550665754) (lf 140202833862875) (lf 3449251)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 1613893) (lf 131407143297191) (lf 3342663)) (node (lf 11476983971) (lf 1925339) (lf 9298226494919463764140) (lf 3277185))) (node (node (node (lf 1122439) (lf 125355869110316) (lf 1122439) (lf 1122439)) (lf 12819226791) (lf 5973401673) (lf 16980599003)) (node (node (lf 29138736029715) (lf 17047249022) (lf 29138736029715) (lf 29138736029715)) (lf 33539064438813) (lf 123710025179297) (lf 3178773)) (node (lf 88521223397517) (lf 125907571875973) (lf 7584161865) (lf 3408215)) (node (lf 11611185285) (lf 909391) (lf 8855513644349823500462) (lf 647175))) (node (node (node (lf 42334217805837) (lf 15435874356) (lf 42334217805837) (lf 42334217805837)) (lf 16174686381) (lf 123159866687688) (lf 139105000063164)) (node (node (lf 116558702747794) (lf 15301640271) (lf 116558702747794) (lf 116558702747794)) (lf 16980091037) (lf 15369789603) (lf 3211559)) (node (lf 6375858207) (lf 44535120453701) (lf 15906726059) (lf 3457381)) (node (lf 11208532105) (lf 8265082710607389065360) (lf 1085497268139327664) (lf 17046683655))) (node (node (node (lf 1433759) (lf 16912449590) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 53332555817045) (lf 1040497)) (node (node (lf 18143619751945) (lf 139652204838996) (lf 18143619751945) (lf 18143619751945)) (lf 1564861) (lf 1062977070778040516) (lf 3522871)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 132507057873069) (lf 3252619)) (node (lf 129204361732267) (lf 51132995625029) (lf 2056403) (lf 15435874328))))))
set_option maxRecDepth 524288 in
private def p2424422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25ae37689a3103a14b440b87a70c7625ac40f853b0a62208c41083d704a616cc30f82670cea19cc0b9808292d718ec37689a3103a205c40887a70cb219744c98587104614d44108a5b0ce619dc2de82f90602020c1ec84ca8ac71bb44d1881d102e20444b588230a7614d440f882114b61a1433f882514be209a103c63b09b616e42c085230cea158c28081d703b20bd40e0820692d7298437689a3103a0f5c132852d102e20443d385dd0bbe156c4b5882106b614c440f85890b0e0e84412849d0cfa13344138187031e27e2530c6ed13462074296881710221e9c52b8a61104214d42988823103e0f5c1be8385067201541d089a504ca177c2c388250cfa209c2db849f0106061c2664a6194ae1bb44d1881d0a5a29841eb89a512d7205c3d385b5098a133c0b3896a94c3268c40e86ed0a5a205c40888230a76207c26d8a5b0a42149c12085c10d0a209452fc9930c76132433b8a5d8602197252bc6ed134620742968a5707ae208c29d8535103e208426d8a530a42296e30f8a5094af1bb42968a57104214d42988823103e15ec52cc2650bbd295e376852d09c2294c290861f104e19fc33e8823104a29562be85d494a716b42dc882314a319fc4134a4f893e19ca526c3f3081929260dd8500948f15ec522c4dd09fd268e34488231346286251ec5fd0ce9268e4d1863b1479268e37689a3147b1a0441349a3934616cc41085311296207a4d1c52d147a19d430f88210a62268c40f4a3d8a5a205c3d382f705f2020c52085d70bba161c1ed881f0a7a204a376c6ed0c26202a4fac63b13e91bb640b88110c5210c437688270d0219fc33e881d104620945228a4910261f8c22684431032206c1f8849d081a28f419b8a469497154c2ef4a4988a61f8a523c63d0741291621884c507ae1f8c22988128ddb18a4376881b08861f8a521c337081929061348255010528f632c857d14791bb6376881d08a21f8a51fc3db010528f62c683a08ddb188421888170f4e128c37688230d0a209431d86730cee090c17c8083031e1322376c431102e20443d38a3d127219cc33b85b705f21bb40414a3d88620f4c2624a3b89a613d251cc35b0a960d5a509c6610cba15f42c68a128aaf0d544f986030a4d15562aa855709e528de1f2841c946b0da404583669467034422582870be21012518c6350539179e2f385eb09ee1e1e4ab828484a716dc12985dc8e6b1e5c3c38734945f185c1758294945b0cec27f4a2b85d60a7a514c355085d1c9e393838e8da31a8c3684a27823205d2512c867057220aa511c6811135288625186210ced282610082b293c3190432389288d371a6c396416585e227820b0c161055e0acc0b28a08943f092c0414a1d85b2197250dc603081d28663438824942f0f3c2674a158c7a284e31f83a0942318ec507c2df0cb9283617b82f90105282e4bf8404941308ec0414a078b1e0b743304a0589b613fa501c5950a0128062c3850093ff159432c49fd84b6163c2ef49fb876619624fcc5b7010527de2c389c093eb16cc33a49f386aa188c21549f18c7619724f7c5f5055d27b619d850483ab07540f649eb93160a224f4c26d0511279e269853109ed279618b83190705278e4ab84f693c30bcc04147378ebe1ddc39b49df846e059404146d38d4e1b4a4eec68711f91b9e3bb86e6928b25143ae49db84a2020a4ecc7950eb9275e3438862937711144dd89be93ab163c32d49d387e6103a4e8c38507060eb41a549cf8b1e19824e6c43713970f9420249c98b16097c4e3c3d70bbd2716310842893870b242458654938318ec32c49bf890a111420349bd8766177a365c7910d9526ee4d68628937326b420349b784ae099442149b58b2a196a4d9c1c10aa207b24d8c3390a0d26be20289ad929a1e0a452c8a5002926ae1eb84ce81730fd405c49a9910a1edc00a49a784ca175a4d2c2650bb9268e13285870bad264e31d849f0cb216044c946c18f1e1b024d0c16d02591bd637a879b0d85267e039838f0d621e4439344098c061024282499d8c76196a4cdc2eb10d91d5e3ac875693330fc421546ff8d4e1bfa3ccc79b0f311e163c38784932f136c2a28522816705a405980f2932b0fc421446f98f0e1be24c9c593074126462c58261045a02542ef498f8886231a4c6c28713171a9c379498987e210924c3c2970a26107a4c2c5c90995260e08189818dd61e54362497f92ca1bc24bec7790be525ee03980510d5e1e3c355497980c208b235cc0730d361ae24bbc10902e925d6163897383620a124b8c19f03b525be12f830c92db061c4b5c18f010525a637986290d4e1e324b3c69f0f2d2596351873892c709bc14347938f2a1e4a4b0c3dd0995257e4ad878092bb163432c47638f361d8a4adc79b0de9256600080730d1e1e44358469380021a46349869092af1bbc4aac7770ebd254e1fb842e92a309b4143494f81ca0a524a6c7950e65252e2c386588e5300041c786910efe1ca24a4c69d0f0618a2376c3dd031e133234fc69f0dd9099e1ee82670bb91a66000869b0d31251e04c81ec928b1e543c149438f0625063ca86ea927f14b449ec25b0bad24ee34388d09273190c32283a0926f0b6c0c6830c926b10742f88294926724cc21d844f118d24ce480843f119124c621d84510ff124be19d840c925b24ac48b8535123124ae29d8531123d) (q (ReplayFast.packedGroup 6 0x187414a469d869e146a2e3c25d143d0d0e31d85c1154623fa115c63b11e222fc2e088ff142a190444d85fd15422454115891d0b260d044c984ff0a0e198421884550a5a069c15b890b10ca18441378a66845718ec5508915100a23c445f85c111fe2854320889b0c5617fc4328a810d920d0c207843108b61154469890b0d7e18444a4822a868718ec3f085c111fe02ec5528a4311e222fc2ff86c90cc22854550891515320514206834301ba02b42fa863f075a13140b384b508560d641a6831f11a62194320889b150209bc40284530d7e0a1c37586ef0d3a1a8439087830ebe0d9c31485e109e613dc2e381b1124e211c2a489fc954b18ec4328641113622fc4788a15150209bc55089150b8223fc218845b08aa234c48586bf0c222a72364c63b0c82226c45f88f1142a2194540826f154224542e088ff0bfe16342cc83b3124e211c20681b108621154485853b0c22299a353c6a70d912a8e21884531486234a358c6b100e52a8631d88650c76201447888bf0b8223fc50a8aa1066e0ecc46986bf154603243518826954318ec550891d11e222fc2e088ff142a17fc20980bb154614b429d853d124e234c2c683d114b12a8e31d880508a2190444d826f117e23c450a8a81050e1bac34e8783150618a2550c63b100a114447888bf0b8223fc50a8641113617f42c9834109fe1984283852d056e069c432826f14ce1a2430789270a82248a54fc4d30a2d299e5338628845709bc3758703050e0a1406481a7036208aa54ec969050d2a6e3448926953317fc26783ad08192a5e0b6812e952b0f442ef4a938bda13d2548c3af0cc11d762a085008e6f1d7434e87830c5217842f184f70e6e1012544c5650cc11d76399875d15112a3e26984f2897312e4080422b908e08ac4134a8989ee17b42024a7d864a272a4d8c325080d1de60e085008b8318ec43288bf11e22854320889b0bfa170454482df15221e0c34e86eb151e1de40d38a7d136224723bcc26f0ef20a2253ec1a7036229f2547c6410c76226c13788bf11e22a3c50a4a918c7622fc4788a13124e190444d826f142a2a0433085650b26166448e88470a7606c414286ef0d421d7c27a85e10c5211344024a8d8bfa15442804a898c76234c22488bf11e217044328641113609bc50a8a8905be284c493853f0c521e0c34e86eb151a2a3e2c98599150224744b98846951b1a8c2e04a8b8a8a1402115c2e104552a2631d8a838c26220239cc0d108091a8e16f86608b8318ec4328641113609bc45f88f1142a17f441382bb01a60a1c37586f10d3a1a8c3c187391506248c2e088d308921afc31485e3080a0c7c192891d0b26151427f46bf8c7622fc4788a150bfa14b429e853f123a249c2c986a989fe0eb452c45c18c762014320863b11360aec069826f0d52242c14386f10d461ce4375869d0d8a152c22683550c7622fc4788a150c7a17f42fa85270a4209042e0858d07a2177c35f837d07021164023891502fa041a35fc8f10fc20c7c4df891508b2285c35f84c4950718ec43286411136209c15d80d304de0a1c375869d0f0622fc4788a150bfa183c54388d3100a1134314852d0a6a14c4493891d0b1a2a0a543c60f08922a1629c862895070ce427f422b80ce0534115810903de0a8a354c63b0d521de606888048d5318ec320889b117e23c450a8a81086e184413786a90b1a164c2cc8927123a211c29d81b112d20a2a354c63b0c82226c13788bf11e2285454083e5086e184431585fd050e1ba437586f10d521a7435187790f061ce42f98629139a13a4296831f09fe2472540c2b70572211c53fc5990cc1290e31d88bf11e228542ff8a4294fb211c033825704591cae3a58695871e1a543954a7b80ce08b253cc5ff14ef0cdc22b840c94eb08e40cf820c8d8f1d643634a738bfa1962538c33f0a09292626d8545149129be2c9866094db136c31183550a86149a535c613089e18a2534c943050d299e4a1828494cb0344146473d8f361cf2531c2c705091c3e35a87710e1d1afe0b3809b0105035e00080d70d1a1e3c35f49938bfe264a530c3410819297e1f984129347136c19d85430a09264e206863d0c7e0d041d046ed83860d1428243718f4e204440b86ed0a5a268c40e8371102614fc4118539104214f440f84db13260f4c52b88270cfa099441285870bae16b41d08a5b8c7e196252bc5b30c3e24e4290867309460d5a52ac4a30ce5264e3768371102614e4410853d103e14fc41189a3103a14b440b87a704ca294c2ef88270b0e158e33e882486e3268c40e86ed0a5a205c40887a70ac611641b888250d0a19f4411882707ae264c529882106b614c440f826504a627242ef858907422954041818f00aa02841c0833f00d9295624f81870995294e2d9861f0bba290417c84a70cf5264e4d1881d0dda158c22c8371104a1a1441183d70cfa209c296881710221e9c52b85af0c860d6c2ee861f148225ae17c867486e31bb44d1881d0ac61164296881710221e9c4b58a5706e60dc41ad84e114a62954411853b103e160427f496b8dda268c40e85630a5a205c408896b104e19fc4118993103e161c32c85fd0c7e13fc19c83a093270f5c40888170a5a1e9c298882113fa09942ee85df0b6a16341d0899313f325b42654993902e1e9c25084bf01060154050806d005a00ac1c0851f03d9) (ReplayFast.packedGroup 6 0xf742674b2d87ba177a584c2011612004a595c3f508192c863b684430eb12b8e498890108861fea517c26d0f860a1c509c9410ded27be325847c931f21b422987e8917f201422988d2917722ec4c787f0917710fc22987f8916f22cc3fd8453119122ce228844f0fe122c621384290c460d62456c4dd0c1122a6140827f0739229613882730d25228e1d98412913f192c3d382ae90d7191c156424d859e093412e8810909f13544be48318bf627ba408c1650106046415547ef84fe0aca3e2c60708251f0e13682948f7309b414945258a4a17dc29447a782520e723cdc0110f1d1e5618b8412840f1514103408180f602023c8c61d164100563ec80148ef71f343bd47778fba1dda3b6c7a30ed91dae3d9876a8ecf1ebc3b3478f8f8a22923acc7c90eb11d563ea87548ea71e9c3a947478fa21d1a3a1c7e10e851cbe3d5872e8e4f1ef4393477f8c7e2caa3bec3c3145d0e863e183a08e4b1f043924319808a0c6211cc04304710d6e1e1835a86af0f0c1ab435987860d621a9c3bb06a50d461dd835086a70c441a9435186220d421d0c7b90741004e00983a0801300241d0401180220e8200ac8b700291dee45680148eef22ec00a476d8fde00523b5c86b00291d9e42780148eb322a400a4755916600523a9c81100291d1e45880148e8722fc00a472f90620052393c89f00291c964518014873b0e7400a43198632005218dc31b00290e4e1c98014862f0c5c00a431d863a0052039c75500e500063aa80008e471d543a946e18efe1b8238ec77f0e390fbe3c883ee8e2b1e44393468f8f221a3a388c7910e291b763c786dc80471c4401146b38f2a1aca381c7950e051b663ac87428d7b1d6439241978eee065a35dc7770ecd1ade3bb87228d4b1e6c35244718f3611c2055c79b015517ce3be85f28d671dec2f945598eda1562352c76b0ab111c63a3847087df1cbc1f741978db2065a055c6bd0155023e35d808e80e71adc03946978d6601ca011c6a50045000634b800093cb2cb4571475f80721d7a103c61f040d058618b8a12810302040b049d193ca27424bdc03712f52c8621c8b2092c711344b145578c46155a596c25f15c9140e2a2850296570fcc23e4a398a6228ea517c3191471272613a8a2e92e315344e441d1807607420e9c03b03a50fbe18983ee8b570efc2d54333861e0cca2d4c3bf0b51126e1de849a892f0ef424b4499877a126219ac30f06690cc6187833080a300dc028404f806e013a1a9c03d06a50d4601e835081df00e40774347862e0d1a02bc03f00ad0f861e083e087bf0f041ef40f3808203ca07bc04101ed08e611c89708b7f0f1c2df41db8086076a259c3c509650d2618b8348896b0f1425a44b1878a12c21adc31906b50d5e18c83568b870f1c2e1435986320d6207ac04101e92ad611e8ab4816701040594b2987b2020a593c8950a72221a592c4a309912c8e31183550a412c861f280ed08391ad635a8072963f04240a54b1d83b20912347c68f00012c6e05d81488e0f0c941b346e58e221c1a34dc29f13be0a121c7c38f0d361b9258cc29f13bf1ba4380c79b0e01026e04d89de962f137c0d24b158bfa148a589c5ef09e92c4625183d708b21312587c4a70996173e2e785f492fb1e6c4be4b0d84c2093c0414b0b84020ab2584c6490559096612c80828d23044c00086910d990a9e15382228e6710dc22687f88de71e343c187110f2a1bcc39986c98d920a1a583c56515e52c162d7867496071a1c4884b018b16142257dc6490ab6157c57d867495ff14f43144af58cfa211a571c2d115ea2b8a57ec2c9057a203257dc5fb05592be62a785de95ef0bd42fa4af58c8e0bd416882551482046415582af0bf609fc55a867495e716cc2eb46af8d5e01ca36ac449088a2322357c6af0f1e1b52578c623132d2bbe2c581c10a112aa603c807705f928f60f5837e899b16e433a442d878a0f042664427884e17e421647718c460d54216470f85de1c3c03946b58ee21ad2158c5b3147a2aa2155c2b10c020aaa541c60d15052bb6222844d0ff52bae1a6838095d31844309887495cf16442ed434b862e0d2a572c2cf15c70bd41864ae18a8e2b7e2d985dc95bb14c43144acb84d22b2a56dc17706192b6602a80a095af16bc2bf85da929f0b944a745038382136c2814ad587ca100a569c5a10bb92b46342867d124d2b3e29a853f11992b36168880a94af16cc30f854109b6148c554804306320f0c52983d314ad2b2e5208ac9941a129c2fa49db84c6276a563c685120d19ee342887c8cf31cf43c045f58cf617d433c4ac58a9e2b0e2bd8ac189ba140255fc3c70782177255ec3e5083d15d62bb857512312aee2a684fe95731a144884ab7850e09b443b493989b62aa2442c647110a24e255ac56104112ace0e18500956306e41008222955f09bc15e828a8d1b1e3c34680008e2f1dfc38b4aad8cee0b941494aab81da040a4d6c9ad08012aa630f85b30a41138e30f84e30c112a9e2ff865c954b17d44ae4aa387ca2a86143897f08052a66209841507e2117a396c72d071d2a3e22380d11503041c4c08286948709b414b4a1f8bf2103250ac0c905760a1a4c9c45b08290dd62148375085d258e068810692b317a4201494984da298a3afc0eb01ce256239ac2bd12c51bae1928a8e8d9317c420146bf8caa1cd420146a181da))) (q (q (ReplayFast.packedGroup 6 0x1a1444b867d11361c84446850b13f2223c6048887069e10fc593860f0c521e043c5873d0d7a2e8c5f48493093e106c1f185cd079212f437d83668b9b1edc28589f9111e10fc307862904ca1e0c4ec85cd0bb6224c5648a39105a06c44254be98cfa226c34288970d0e224444587b70bea0bdc506896d12c12e8e390888d18121e2c35e87810ec61cf43db888b0d0e224434288970cfa226c28589f9111e221c1a7843f164e183c2d085b70a2e25b426885ed09a6106c44984930a9e132c1e485c917d20d9a2e6c88b0f6e2ffc5d185d50b9a176a5d1c88b17452ffe24f85f517fe132a604c7b711161a1c4488685112e19f444d8721111a116c1eb84c5099e129c4b68a410b6e154c2ee4c0794722fde4a2862893f31884251845513120d641eb84c48e431a1444b826517ee19f444d8685112e1a1c448888b0f6e27e4253849f09461c841eb8ae10bba177c1ad85af0b6e2cfc04183b3180b01541c047218946223c1f284370c22127c253849311161edc443872114a622541a7841b0e7a2fe63c08a868e43221c21b888b0f6e0f241ee83d3141a020c4428b3f0b6e175c33a857b0c3e224c44a8b27064a134c1a7872093f32fdc33e889b0d0a225c343889111161edc6028887089227e41ee83d3141a22142fa8a210b66223c44a8867150e1e0439e8bf90fd527e633e889b0d0a225c343889111161edc2ee85b713f130165fb867d11361a1444b86871122222c3db83d70bba16dc4b68b7c97ef1a1444b8c050aa6221a564c88b15ae2fda2e6c269148217345644c058fd61a1444b884b180a224c1928a330a921e0c5438894980b1a142a78896930710e4076826d01a2260c5a44c03869e1082600c74d09312ffe17b896c8e8305c407941c584be162c27f85010bbe07141d683468df70c7c20646bb8c3603b4220834f0d76107c2f885ed052e1bec28d46bb8c361d143a086ff0d760a5c2f7851a97fb128c21284270bfe0fe4079816f0ced2fee2f8841e97f3186c076834f15792fde2c88b3e97eb06c4416472189e61c841b34bf389b6137c0ed4b1396260a125bfc5a116fd2fc6111855f04192fbe05d840e97db0c7c2794beb885610940b880ad01e52fa618f84fe97cf0f9420d4be587e210325f1c5ed0a2d2f86270860897bf1d8c28b4bdd84da034425c8b4896832d044164bdb911619842be80e38b1a2f3c59f40df81be00140714bd98c7a196a37ac2970dea040a5ebc6d90de12f56509829697a703445174bd183620a325e7c63f0cb92f3620e8b5b02012f2e0be81009793161c32d81610bfa13fa5e3c4db0a4d2f16115894a9403153c5004bc390ce18bc43f4bc18bc60f941f4851b0d1e1c6c1a84bbf836a0a22505c0190036282a585c27f16152ef6140811d055d2ea63508ba90f2128ce4a0894d1465282e5058288977703b40804bb982c603ca5dbc3d7070d1bee35d86fa976b10345d9c40f176300c41a44b2987a6133a573c4c9099e129c59443d587d60fb4394427784ee09e4347426184c20f545734bad86762eb42824baf894626225d6c603082116ee2dd86749757097c16d830c97531b6437e49cb8872272a5d3c43915a90dee265837b09912e9617482e70d2d2e8e2c4857b167d2e6e46d8b9a97432454469890b173f0f5c22c84ce92f323241aa890084bb09744bc415382a60a7a2b8c27501d615c25cec5af0c8619ca5cbc4a3172d2e6e3e588ab133d1cae22988c4891f1cac247440186260c3c2004b99806e2dac4cf4b9788b213225cac3f70c112e4e02681069453188c5144b918b46145a587c30d161e29025c7c27505292e362f486370c722dc43964b8b84620a5a2b8c2e90529159e2b8856709e21cb434c83e90182101246bc8ed0026002400887768f37235c3cd4b438c7e18f43fa800916852e2631e863f16a32e0c5a84b8787a6132a5c2c58f0b322e025c1c5870b262e0647480130012004400a4b51923223842c6801300122d425b9c58f16e52dfe0e48518946f184451b4b7d87ae132a5bdc8430b0e20fa5bcc26f16912dde309884896871fd431e863f16852dd65b484030e972dc43a54b738b2a246218ec31b063a1822385c0010e152dc620183a708091d2e34a874b09212dbe34786de88e30f9c087848116d211c25b6cb69092d2dae189830f08092da61f3846508051abe3578180862b0c4c18a897c96cf02bc070447f87ce11fc2014abb86722aea5b2c3390a8613fa3cdc0090f352d8e08682a295d72bac20d4b3d80122cf25b0c3d30bbd00de01c803702051c864ec872096bf1d8427b4b5d8b2616045a5c85516951dae4388013001200443b54b5b8e7a1b0a5acc44701961214201471d8d2e1c741a944b981da0f9422386e90de21cf436389650f2212e42014b3f80122cfa5abc2dd16812d560b5817308f902ae1f480e701552d4e41b88430b1a2d160048b4496a300443a34b4f87d2100a5a6c8550cc219742be858d0c7e2d2e009801100121d9a5a0c88b16812d2606882869637042458d4b4196821974330863d0c7e16640044b4783f21ca25a2c01100261cba5a1c01300221db25a0c65d0cc218f431f8599167f004c00889a8967b004c00887528f37004c3cd4b3b8d421e4417284930ced2ce637e86d9083d2cde282850107660d1a30bc61705252cd630f85b90a412cce16a806104452cc62ff840e965f) (ReplayFast.packedGroup 6 0x2c22375c59114f50ac630f82b084f309bc50a40ab84f202aa094c64b025114ce29986ea867f154419f4a558c4229523aec4db0eb92d9626d8b649577162455d425d85b6097251bc437146d2d4e5c18b52810301dc0404b278a8e2c9a5c2c58717452e0e2c28b8496f716045c14b7396e62dea59ac4e116692d1641b8b44967f222c59f4c138c92304a3bec0450ef90d6e022835a86b301141ac4c4785aa053c0a48065023a1d0a620c8f1001231025c8c3e707d21a6438f872d06a22e422f9c6a10dfe17ca622c2030565310e19d8410887b03b421e8bca89ef0ca40da84f6988323c400980110e8530fe3538100987b0eb41f04c3b89a614cc27a489f85c21614330423b85e20acc0cd8208825304a4140800f000a0e7c44f823b056514de29b834f17c71cf43b18be3083d30e62fb8500986f0344192840497db15945f64c358aa213fa522c33b0aa22912619c0db01b21d9a5e3c545178d13c60d684f086af01141ab4c27836215cc61346a583f21a9234ec53309a61a721e6c3cd06d90c8e19183290e51168e2d181f90ab130c61a286ed01b6180c209433f80a60cfc1c04c2f985e218c15c8844985f0af41608828985b0ecc1a5423b84760822615c55f041130a617b85b70ce9309e269852f09e93096269852f0a3105862c381610cb617f42834c23819a012c0834c2188aa103a60fc49f0c8a19da60ec48b174d306606980c90fed2cf60648286902f205c59e4c178d1219fc48a4c1584de18bc58c8a628a53188c2a583550a51304e320864b11ad304611d823f03492fd62ca899c972b19143108b9497b70afc14f4953873a1d6418c80410c42254a4fec01313f92f661fd80af08f92d5e008800901b92bae136861314cd27f6008800907420a0c18e49ab88b626aa2b3c4050bda13ca278c4f10ace0f9c20247b78bca17bc608862881c7038c44887b708a21faa3dbc7b7112a183c29886290f0627f444c80e311221a2444b8bdb05ba20b40d88681045627644ff8a38910b16342ef47b781c62244344889704ca1a0444d89fd1132222c3db8549110a2bcc443858f0a7a219c4168a898c2609b41628bd893fb038c3438890910b2bcc57085b3075e0f6c44240e39512305c071862915d6099412888970cfe27f444d4aeb982a2a240718aeb112a134c3f58c15182e2a24071862908621134221888d111e304c1f88b5717ea3032575cc170c52222c3db8c1915d625b40ec87eb08a6110c443888f0a9619641aa86230bfa149a575c88b183619fc44b85490bae177c2d683d315d62cfa60dc22b0cb1306660b86291832225c33f889b0456303c4fec7b7111625b42188ae7164a27f2607c61f181d306644587b70a9216342be8b3f15d625b42da87eb0ef2114c4434aeb8862133c26483d7093a27f6443843f111d038e60a8c170262222c3db852d0a7a14c429d8627110e225444b80e307ae09944e3877913fa16342be85b5105a2cfc4b681b1173e133c5be87eb111e116c24984a101922234041828d07ca015437480a10e7a01b40168aea95132a2460acc1511312a263c6898b11161edc544852d0a7a14c429d8887112a225c1eb826513fa1de441685b5058a06c44b6828d099e034c22d888c95131fac0648a8903622d5c4164a898f0627643c6898b051a0a2415b85ef151213d260bc61310cd305616483d48e6f0c94224873693eb18ec275861f13ea290417b8a3e98270adc1628b4086631a3438983309823251427a4c0f8b7a0bdc33a4c0d881e103405d831f13c60a32605c3d51131302630f89f497ff0a142f784f697d306b43494bd98362299a5d1c541140924e60c48938964f16b42708b2295b716b4270852294f7096c53d4acb85ca2b6a49cc1830105221630f8885141a19d23bcc3d70bb9193e26d858b0ef1038e07188990d0e1a1433e8891112e226c3278887164e14f452b88928c9f1a1444b868711220f5c49c40e3856e193c071888695930adc32e464f8a5a222c29e853f11262f2444b40e3856e198429682b71116294c44b864f01c528fe57084eb147d294e33f89f98456197249cc6870cfa224444d855312720adc44587b70bba16dc4b6896b861a19c45be4939856e222c3db8255148225b417c8b0e8c9f0adc44587b70c9e24e444c86870cfa224444d85af1596177249cc2b70f6b15f45ec464f87ae224434086871136226431d857d0cb5173631f865a8ad7150449c44eb8b66187c4b543d58d0e224434288970cfa226c2e689f90aca222c3db826510ce184c5348ac9174616bc2d983d509d6020c2b585df07ae0f4c4438b27110a2cfc5298677101a17e42e5c11b08f915ae2e584ca89d71edc445826514d225821eac67d11361a1444b87b711161a1c44885cd0aca27e41328ac9174616bc433884b04da184c3f5864f0f6a220c44484a7093e128c0418b3f111e2cb41d184430a5a153c3148a6711261e0427581b5035a15ac1ea897c9747176c2fa83dd094e020a564c565111616dc2ed85d70bea0f4c2a781e3093e224c1228b3f0aee07fc4164a6992da16dc2ed84c10be9294e3f58453109618a413680c914d127e62b2888b0f6e0be417b8a0d148225b41ee85db0e4319c44b045cd8cfa226c34288970d0e224444587b70b9a22544fc8a0d07ba1c824fcc61f0b66222c3db8675110a0f4c390c54914a517363db86871122)) (q (ReplayFast.packedGroup 6 0x319e0088013062d3196008801300121d52631c59313813186064880698b70d042cb8508828b18ec25183f108aa2dd44e288f10cba1324056814501b9316605680dc98a716cc2a385d4986f004c3934c158682104a1e3c98b078d3046064882097fb0104022842a979316dc0414bb186b210920aec15d02092e8e26d81c10a09276e2d985228897112c61b47418e82109242ac3f110a907860f089da8137078404d416183c205825abc1e116ad27f60f089fc94d307845344a3f83c228fa49cc1e1127127d60f089f4966707845e44b0f83c22c3a004c1e1001100460f080108b8f07842e3424d83c20932408c1e11021004e0f08012941b078450649e583c22792586c1e1161929060f08a4092db07844b6416583c20592041c1e101052abe323827f09c52a6642382c7125129760338223005e053a51dc44b14762d22013c1bf03da009c0128414947725fc61b48f1881a00c420748ed881a103c4fd8bb091d3262c5a448dd88ea182242ac457125d0f1e15b8284878b0cec20a43c1889a18a20f0c8dd10aa23b40f083c1078a132c33f88f1045629741e348e585a6196a470c31f0701237646e868903c1230e1628950911702fc066869890ab1a140f047f581da2f4a1e3c3c5078e17d23c3c34f083508ee11d82ae8c2f0fd418d453385b219820f0c1e111d20f041e383c384ca176a1cdc2750c2d0e66628828c872318845fe41e393b214ca0f0c8e903c60e645c18be303c2162c47083c311ca14c442a825b07862394307839907360f041c883c70cfa177447885531532230c4458787102e1fd4229883792d209e23c3c68711ba0f041e28a3a83c71e1c0f0c8e903c60f041e381e10bb91e1e41b88e90f0e0e6c1c88aaf0b3d1e1e474839907362d4455f83c311ca15941e083c7134a14b4445885509a609bc0d882b90f0e13d255fc2d3189d27ae4f586ee955f153c1328abe95330f141e38af6878715241e14a3b831a132a50ecc2703621e1a50ac6411439259e1ca812114111fbe0ae81008d1b2604080461589460d5a272c61510b1100620080c50d1d096634686aa81370804006800712ce0b5404d8a150556019c08c800d0b8e2ac211bc229044615940d384f4813700343f784e5013608dc51d816b04b128ee16a814a944b09b435047ef801a01840b244e584020034003896705aa09fc0dc8ab11666019c00984e50fde30440b58082941305240a6809300d5185e175861692cf0b54090864b11522822438c60307e6141c2808551068d13c60688bbf09e20a22060c0c1169d21ae17a886a8d370bc415542478b821972014c029031a21dc34d8aaf048e21fa34dc6610d0e21fa12ac647185108262ee83af0bad04462098a990a9a2e8a014c8710f6600a44f28254805300a4503887f04be1ecc43881110412053a088c8670052281c43f8849057a09bc5e1825f0f6621c405d87350222082603082090619044637487010296042414f82e5175500a63d98871105600a41348111029e052403180950212259c44089e5061a219c17289f910fe28943b5869b10f228ec4244adf8f0a18a251dc2c103623052512c967005204440a78095029211dc26589f9155e21fa4f5c9551471259e0148111029e018c0a482690cc619f443f87b5061a1dac0908aa882232124088825591020954241c67d10fd044612a887f10560b1c05d802904d202143d9887113ca0c344338bc305ca09bc39a86e90dde1a7c38089550f2e0a7414f81f903e607dc084814b00c60254241887903620442241c69b0ed6120c2b285db0ce2132c55744838906195234dc57b0b5e176a241c6450906127c557448388fa132c1f98877090621ca187c54115bd044643f882b10de1ec443484e70aee259c234869b0b3e156c2ee852d09f613d41d384d3133e21ec0888ae1061e21b234dc5db0bbe16cc2968a3b10f5095633082478f6a16345e7876a84270c942248566833727ac3c6402990561ecc438869b0176066c4338c5f05ca28344408635042621fc33085870b1a21e44248a2504de06c414486e90e020a7c084814b005201aa109c8710f66317c104ca0d18b1066e34d882b0f6621c40b28c4f10fe084c43c830d1482095408c8811029600a40358397076a0edc10484df0336141a109c8710f6602ec424857702ca0b1c0d8828d0dde1b9c186824704aa084c0f788108d37053c34d83b1076e052463087b310e22904041830d0486176a34dc1490212053c41587b310e201ac0158c6314820c341728a0d02ca22044338c530c6a316c438816110f221240d8826f0d35318e0a48c6182d6317e132830c98bb16bc2fa4b058c862c1262dc87f18b319f44404aaf8d0e21da4b3c2c70aee06c44b347ef8c921fba4b3c62f155e259c32a4c5783d2175a62ac1fd0445314e629887f10ce0af44244c53856e313c628858f144a2122628c2b70cc1313e320865c989b15f43b54c4b8b1215ec46b4c498dfe1d82610c5b70bad2f8e2c8857f11ad2f0624280d307ca10cc5504ba38c0613fa505cb6b14150c8e1898322815703040554129801604a25bac3f118412c2632386430c8a2cfa573c043008a14921e1c3c3078e1492505c3bd16e90c8e2f68bc0861f0c3c19149358c3a24d231cc0d5141510b62168ae688e318e42384a7b8c322f8a327c5410c9d0cc6187833090230b444084a1584fe) (ReplayFast.packedGroup 6 0x84a691c599138134864fd85931409347e0d88d1d8f6e299a68dc95d18d915862b0823d0b7d34662be89c0863b0e84008831c9a2f121409c4d1582da11dc2584b5b877a2f223e3c439082e1f1c5ad80368fdf05543f74d1381a233cc21c8d1181da1a325ebc0d10f222f5c4a84ca581da2f32640c6430c8a00246528c8097930eec5f388d895b319dc33a84a7179126865208ad8865b11dc4d040cf819e0cb213dc4930f2107de13d81f71461194e329840699c30ed46704b6196c22aca06ac0d5035e0a32452c693114a06a45314cff867233fa687c00b00061db25efcbdf0f0134361498295039e07343af4d0b81922542684c5ff0c7a18fc634c8f1081a0cdc6344d07817e02a40804d0598d6340e31f894a972317fc31e863f1721340621780b308f933fe2c485088af315e42b7872c97df09b45f7828699fb162427f4cfb8c9631aa5fdc0ed12b61cf45fd4cf9819228ba67bc0db029d2c1e583841497f72fec3504ce9881e103447880d9062d119623283eb083533460198316989b18f432c4b9198d6103258dc58d18992b5629c8531119500f601e803b0a350c7600480130639280e13a863519d20e6a196c32d080d18ce2a28a028bc72c6c14f45a385b20b5c40340c787ca178a011c0c70045100606a84008ad315a42d1443388662b522f1c5e3172118b631686328be718742f940238652008a29bc6190a6d311e04d8c468b4718dc2d14a2f889628ba533c44b14cd1df6310877c8feb18743fa4871872a21c25e9c44b17a5330626d8cd088df1864237471d807a1c7234ec6190d39311616a8c44974715145d14bf585ba2fd23e1c44b0f851ee622587b89647188459144cd8c3e133264dc61f1935239632088e497c7163c5f14c4b8b0e312a583c3b51981280e26d8a02818b03143a5c273050d09de13b82948c6718c431985e90e9529f62c78b06886b10d44a8897f14f933d64a0894d09e133ce1368b4899e310d453e4cef8b262d12676c011001230da675c63d0c7e205a674c29d032b06540e94c45988a19240084b5f870211641ad402380ba06cc025802316bd339e2a7858714e613fa672c565147111be1f284350f0d045623783e90229338e010840699c300b41a34cdf8b16177a66ecabd16b6040a3a5c74b12b12d0632e864116812d0e32e8b430b1a198266dc5930cbd336602381ec8e930f9c1f4811289231a4c3a48490998b09cc6624cd78e220cca66ac1b903ae07b2669c1d70631326626e8c988aab14f42aa4cd18a8a14125d9cbb317c92a7e2988a9e999f064c0e94ccd81aa0cbc665897f080d33160628cc4999703545df4cc9838230e2125c24b18a92d3e0628b4e809f09640274cc78afa1e6a622c281023a31140084cc587d22a82661c0d312a133060168348997f0edc0354789837e1d0a35bc6b70f110e0e19d855107052ace559834709fd32f6004834699770b5c4144b9b891a2e6a65cc33b0a9a0df21d4c3a9066132de1f680a5083d1a0e3418860996b1a3c36f81d0939f19e4210479586361e52170c2e1139d2c1e3208b068d9325044a686c899670d3c4094cb18b1a2d2a56ac48501a62b52657c0e311251c761dd871c8f8f00e401e8abd0f8d32b6320865a89cb112c27288648897184c22587e886d30da451a804e9943328433b4cab958e2422654c7fb0d0e200a653c84505b620924dac2dd136931ce004801318e5329632186450025027e2c3809e99470f6c57045e18c8a1782266c643099932862578082992b191c5de493d8a9224f2591c645095219ca04fc4db0a822e1459185d50bae27ec04f83de98fb07640414a038382280a639c0110ed9314e004801100261d1a583c2d70cb52a0e04f85d694af15ac2c38b8506ae0dbc6294a3b8b2a141a456c64518d519ee4568c6a8bcb0b942d084930be9178625486768897183c309887b192a2a0c309860d0bc617945748b1510da328451d887f0bc221cc5a486f112ca112c43c8a570cf51786309860b150632545748a3b10fe18346508b1510da17941f88c7f18fa202c43c80c90a7a1a14143887d0bc209942a48b069477183464a861315062ba46508b1510da178c2f2863b028a31cc4398a3b10f13286650887f057a0b1c16488671056202c17a8257126d32866508873056e091a650c14518fe21fc164880a98ff11540c68b248bc3182c251845507e210a42f086ef12aa13cc18f8415164a02b40c380f298fb31f4321864518fd31de2c089c0962b116463b477d8b661df2395c44d0e551df62a48b148a5714ac3be8522993f0fc422a8bee993b15242d98524962b2c5452a4c9b8b7213842954c95992a183c309887a993316042834c978c1e18444824c958c2621dc343861315d22a0c305887f0c761a2443e82650a9216cc6048af3041215f433982f5095227f2649c6891249324631d8ac8991f190c4564c899912246429e88ce991b04846364c8b874e0d9a644c53f0a76232a643c645190b31ac2824c838d0e24a253bc3f114ed3206008801498ff11546358be498fb11545fe8a2105ee25b45924c7b829e051c168812e98f3116c50b4c7786aa0e4263ac2bb104931ce309860f0c16283c6318ae90946288433982f905ea21ec26d85b90ed60fdc5ca847d18e302dc095475980120044009875898df0b7c1234c6d80220024009877a98d70d141a08c698742)))) (q (q (ReplayFast.packedGroup 6 0x2484340892304561ffc2288d6d05be0b4c16e8821112a2104064817d04f206c45f4868d15021bbc6a0890501d61b9c46686211852085402c8301110908563108a0d19410166042807707b634d44d085650b1a01640368215002e07cc4bd4d6d8d0e24846b5c68113f122160bb87ff08a21a1c49086810456248c43d885f04ca112c0c4809d104203245f48951120a25043108bf10f0619dc2d78d4d095214b44428c649ad314f43db8d409ac709bc0d88d4095fb0184032806702ca1d5457e8bbc9aa724e434d81fd027e08a2151c26f054535462c386a29a47245c3408687178a248267cc54d145933de03c807f03211c7608680aa88d71ad438e875108d524d61eb845b19711fbe3918b6c82af03ac3c686a70f021cf44ad81010fde055c49a4cd381d605e40804cab85ea191c5104c9788aa0e4263cc5870cc131d631f863d18c92fc6310867484bb171c041806117e20972633c06519ed312631e8d32987f19f44904be185aa1a6c0a54bb98bfa2ee41ca83970d0a247c2a78cfc97732d5c33e892296af19143218c6495fb192c3248c64952f16dc4b64a8b892628f638e84208bcb183c29c834f0bc9286e30f8be093270cec4c9474b817e1d2a50bc4db151527ee23b8a96869700b41da834a80e703b4068826d08961cc439d895b0e7a262c3538a25052e2af4144810302021fbc1188019011225ec039834f0dc6333a495c44b04de18d44be475b85ba196a216c96d0859179e2f382c90fc60dc440d878d01da30fa2f3c68519562fa440045bb947a0df22afc0ad17710cf66978284866f0cf419b8c668a57190c2dd44e589ca2bf463a44e590c60b0c40441a581da33e20ccc22b1aca14ac0cc845b1436103c2fc83f5082a0cec19e83370c0e358c32c855b0bce19d42af865d08b6105419d82b713a6348c2b2833d063e103c1fa8607143613943ad886116a606940d8876113160a14136887c8eb7116c4e9841506761394691856506020adc22d84cf07b2283400687af0f56354c68f44e58fa213922f3c52d125a2cd4669852289cb0bdc180842c834b13ec27981a70362134c39781a510810666115865908b614ac5ba8a1b081e181c2fc8415067608ac19b8d631aca249c19e83f50e8616142af855b07c6211c48e831f0456197443284e5056e0b4c0d8889b04de066449184d3184e14bc3ad85e712f914ae6b2845b045602ec6b4892b124e219432c865d13f6159415b82d305ba359c44d88470b0209bc48e81b105161bbc4a089550f0614ec27d831f17ca242c48e853b10ca112c3148443100906660d281990a5527ee22d89fb142e0f3c2068be51aa1278e61389571a9d24ae32c865d14222d5c169814508b6348c15b856501760c2418382ff18f2359c2af855b099a19d464b85f9143e23c418f80dd001610b412281c912561f9441d8829100e20b44158d2f04f203b45ea492b92561f9c40087fd0ffe34bc29781b109a6278a495c92b10be2184424885910962174269852f01da09d42798c49052d24ae6978d6b036225cc3778955125613ea6b5c903103e224c221892d106d348e69185851acd347e29d8d1e9ad3116c1f9892f073e0e546b2822b0cb2197416e859a9acb116c115865912ba15f46b38d6513a5359e1d080130012004418b831b0819359605d845b045619741eb84cf0cb20adc2c78565098a059c4a583f3093e10343f0891d108e0c7c4408865036209b414586ef12aa13e427d84d30a5a248c52085dd0b6a25b26b1c9d3081e0c762fc831c9ac317fc31f863d0826228c00483489abf18bc4be4c038926300a5c5c95b17161c3a6aec0c90879108e21183569ab704940ba4d59863e297a616c0890d5d00ce2ee85df185a001c01981ed0482076a2f2c0ed0e7a2fec53d85e50841278e4f1828a99f7192467d4d578c8e0ab42b086749aab0f6c2ee4d538862103c20a83f107ea0cf4590461789b6268c49786ed0376185a6a8c4c502ce2ec25c8c43108922e443fb4a4f8c8a293a6a7c26f03620ae4142469b85aa24e40fe869a96af0cec22d8659125e10542c0859307e62d5a6a6c4510c512bfe2298afe9a9715244edc61f13b53526210866714f5351e1ca839f0b35351622a8be49a870e541cf859e9a8314f466fc45314cd323e2a78cde98fb108433c8628915b104c64788ad0c112ff63228643002204ba3a3c7550a621d1a5f0c64317c10c4e1fa83f3025d0576308834f0a72146a0aac15502b90c461888313083d1df622a84a307e227143108bfd175e2c9458884c502c60d641ee8c7d0ef934fe2c485de9583160c5604d3d89521dfa346c68d12a12c9622a8b249a77154c0e0833b160133f66358cfc990f17f46434d1198d613fa61dc1b118752ebe22a8bae88d7107c210846b09312fa668889508b9706d45f444ad895a172a69cc62912be1a820d2c1d7034905360a6809302912d4e5c18b530afa210a67ac0d1129a276467a85669a6f0fdc25484289467112c226853d064a18a4519878288eb11d425a4bb188e612d2230c461176123861a688e09a4f349c482497f92fe33ca60ec0cb183934d61ed8a4a9a6715f432c4d3198c616044fe4d2f84da09bc4334d2d89262ea2680c3f709523402695cc6d0afa24425bdcb7b16a215f448c4bfb8c3a2fea694c4ad0ced349e42f87f510f534965be845d0991251629e8629128a) (q (ReplayFast.packedGroup 6 0x2be2178c07500060b440a7806b076e194c29982f10fc1194e16882f5061a28543ee86850ca50b5616a8720806b1f0401a8101185a040a3e9c25706191df606487a28ef30aec66143b187620f823aac045007e0f5c1c04721829e0524033812107411b9e021803f0aa619b613281ec8ca709943ec45f7819a2efa178c67d0fb90a9e29682c901920a1c34289410fb21e0c2a9862908a61ef2127c95b0d421f2463f867d0fc102be05789fa82e71124575414592d2330a007c6470cea19dc0078ab5055a0aac140832c801f003c13f832d055d01661278c208067016448f80330d0a24820a0c1e1061900ce42f803311f2016448f887b04da1ffc53f8d6d108205043c6898b12a225cc05d80c9122e0a9c5078820828300cc0a288f880b305044918059061219f449086610dce197202cc14112460164487803311f2217c3ff844b13562334229817305e22414132887b061a03b42fb878d0c522bfc296867d122e24844a58d030b0e29cc63a863d19f917de15b885f0ffe262c37f8951139203243bc42f182e60164487803311f226ac466814112461f5422a84cf165213241ee84a5093a29040418c65061a16c42fb82f110f517de3ff845310be112c3148aff0a5a19f448b8c4b0bad0bc615b803311f2217c02c890f0f1a262c64f895082e70164487803311f2050449182ff02e6115459484c9093a31943da8c3e82e70b943ff8059121e00cc47c89ab119a0504491885f08961f54482817312c205942fb4173919a2414178830305ca1ffc229814100b2243c42f844b0faa05cc25a839f0616020c1ee85dd0a5a18a43c0895b144a21ea178c2e50ffe0504491885f08960bc42fbc8951a5e21ec35086f712b625043c0827915fe208433e89171aa22482185c2430b85050602c890f006623e442f87ff08961f540a082e506060c1417a8a0d1a5e0f7443d877d120a110c350895b0f0218a429687210bb9050602c890f10be1ffc22587d5028205dc4b6818d061616dc41085f50192128c26089050bba110c29686290f1a1a9c08080ed10f5050602c890f006623e43ff885f0faa26ac5928b0f119a22ec15b81410aca17dc24f866d18ca15ec2bf86528cdb15943ff885f0b121644329c917108206c46b445f7930a17d20a0c059121e1f545878307006623e44d58b251176198c2fb89410f0635cc0a089208bef016448787d5161e0c1c15b803311f2217c2fb8653094e19b45ab8c650b5e19d42ed887b0bf212f45f7466d80b2243c42f87ff0faa0f4c2ef85db0b6e020c0f58063104203244a8887a83d707ac050465380b2243c62e84cb07a631922fbc03311f2217c3ff8059121e1f541f98645093e17d44b085b710f6020c4a884ad18210506466803311f2217c3ff8059121e112c3ea862915fe14b448b85df165a175c5dc83d315b216bc2db85f70bf230e43368c6501061bb423e81bb024a1d52019c059121e1f5401989210d0a19f448f89230ca60504183830306162c3a329c033124219f44918685123e194c1fe8059121e1f542c4857b16ae319424f87d3060a258450647d3944217d454b8d24828300cc49087ff10be112c0a0867d12461a1448f844d0c5214b41fe8059121e1f542ef8b2d0bae0f4c50685af16ae29a45108c65093e34920a0c03312421ffc226885f01a21e343c1898b1aea1cd4410889505a21f4c0a088408fa700cc49087ff10be0b1c679887a8ca700cc49087ff089a217c06887d30ca61e343c1898b1aea1cd43bcc82105a22252329c7ff0fa60c1c184885f0066248448b8653119a113402c890f08961f54314867d0a5a24b449189c707ae2df43bc8253093e129c2ad808318ca0edc4d047d390be1ffc0198921122e194c466844d00b2243c22587d50fa618a433e852d125a248c1eb825304ca25b44b587788fa7245c01989210ffe217c3c6898b028221040d882c714c905063ff8059121e217c068844d006624843c18d75104206343c6898b0e6a22541fe87d515fa0502329c44d01a2112c57f8a33064a1e0c4a68653128900ce01987ff10be35b46b846b3929a0ffc35986310c5a1ca409a80aa88d709944e340338ffe113437886c710be112c4a087830c5200cc48f887b01a20164487867f18de208466985c1124635b4567853f0dd21cf447187d3157e197444a8309172e241469389831a2603b4173808908d500ce42f87ff089a112c4a087830c5214b437886c70dd21cf402c890f07fa35dc48b8aff119a09941eb887b173e05dc4b1804700662d7c5db4b9f80b2243c1eb8b9f099609ec4824d7780b2243c63ccc79060e2d826bac2c909161b2253fcc1505ba29fc63a4d7380b2243c42f87ff089606645e288cd15fe245a0a2c85f00b2243c225867f124606640a288bb159e18a25b0c58714e6271c5b04d7196f22afc44a4c1585ba19720a0c14f02822f82549ca930839016602c8689123d2bf604d87d515f90cd619a801f00420a2a51dc1c114750a9e2ff8c1518e9050606f8d6f015e04640a080e10b8e00bc153830c9adf04f434d4d6d90be0adc32e8c4f0cc231d444a859905722102691c2d30cb932861d9859c85af083c14c82d71681221613782bd05091b9e2c68c7480b3016442f8885112a0aec15e82b90dce2082442c0590d0e248415b8c4e8dcf2484170884080b3217c43d826d04ca348c47187d50d0e) (ReplayFast.packedGroup 6 0x194e5148032861f0c3c01945298a5200ca327cbc70065189660780328c47193c019461f947e00ca158c2b10065173e50280328b872c9c01945bf95b600ca2dec75d006516e660480328b6b2e1401944eb89d600ca2d9c9f5006515ae2b580328b5b25e4019455796ca00ca2a5caf30065152659a80328a8f2c7401945038a0600ca2a2cae10065138e27180328a8729240194541934600ca293c557006514965368032840f081c019452393e600ca0ecc1d90065147e28f803283af075c019435586aa00ca290c5b5006513862de803289b716e4019446b8b5a00ca213c61f00650f0e31180328743152401943918a8a00ca1bdc54b00650d6e2a1803286b3151c01942398a1608e2178c50b0b7d076e28581da85ab149401942a78a4600ca127c5270065087e2908032843b142c49641c78b6600ca03ec4e10065011626d80328087142c1ad40418a16170a01fc50b06b100d62a08032801b142c312400b85ea191c5f84003843a1ecc309803f0c521e344c587af00821f74001800b001a00d43a987b304da0b243be8286807f01043ee86850fb2002c0068003007e1cbc12f807d0cfa1d0c296821f15e61f5201fc21d00821f7434287d9001a000c005867d0e8601140218c9d00fa00cc10f80030016003401a875300821f7416581c700821f7434287d90f66010c01f82650a9e07b43d781a715d5087e02087dd0d0a1f6434387cd0a5a14e423587bc838f01043ee87d10aee071a03ec21f00821f7434287d9001a000c005867d0e86162c03e87af00821f74001800b001a00d43a987b30c260b243be895112821e0c10e8628843f1ebc3d980410fba000c005800d006a1d4c3d582cb0d0e1f343be895112821e0c13686850fb219f43a18613008a010c01f82651a1e0874153862903da01f42b584fd00661d5429c87bc843b01043ee86870f9a0034001800b0cfa1d0c022843107222c820e3c7b30006002c00680350ea601043ee82cb0f5e03861368973036227aa020c0030016003401a87530f66011402180410f5e09b407087d90cfe1d0c64d8033038e16142c087ab0fa20b1450e41c7989a0102070cc49008101f60068003001614b407040418006002c00680350ea61ecc309807d0fc219fc34087d90f9a281c3d587af0efa0b1410e895112821e0c02086290a5a071c3e885871a0629cc688404180fa1f8433f87d90d021f3410e800d0006002c2188b21008a01044cc8427154a12741d0421d8006002c00680350ea6281c3d587af058a1df43d986130f1e08744a8898b0f1a18a422687a2843b281c29681c718f21f420e3c52d008600fc006800309ce071c336407d8c76197417f863b043a1f643d786890f9a000c005800d006a1d4c3be87b30cba0adc4a886ef12aa0b743d589c10aca0b4c510807d0c3e307c69887d11642347a03ec7d900fa00cc2df8c270bea1f4424f8c63074108764fb87d10006002c00680350ea61ecc3098a070f5e1eac0e3826d058a25cc4a087830dce1ef457f8d0e806b0034001800b006a1dec34087430d0e28443ee412f81a206c44f440e18e8e16cc573407b8af6175203ac44d0bca2fe201ac075001a000c005818d043a01ec0978395043e1d0c24f84c9099600d41f0845b01c100d6005812f0006003403d821f0e86127c4a98417031a132421880350f66184c170896f0e422df43ee82e505ea00cc3de89a90a7209d43148d0f1a4a093c3c0421f8cfe19f4329412f85e201ec01a818d043a02ec3d98613001a000c005889f0fba19f434287430fb2190c4b7825f0afe2b5c2d782f507ae295449f89a90f7a1f2421f86290f1a262c39a87ae80f700d40c6807b00ea000c005821f05aa04bc178814b072e01aa16ac2d50fba1a143ec800d0006002c33e87430f56087c4d482c10c5e00d40c68075072a127c390806b0992132c5be8033029610c43de81090a720dec17285cf06190dee3d982750c260a7c56f870485e30b543ee86850fb20034001800b0cfa1d0c10f8035031a01ec1d0812f07a62e1c0a583b705e219c41e142f1831a0b543ee86850fb200d462f42d5806a198416a87d90f6a16341d082d98c7e283a16ac03514a5087e01a821f189e1f7210fc035031a0034001800b0cfa1a143a187d905ea317a01ac2d1056e063410e80bb096e04c43d98613008a0034001800b135209d416f87dd0cfa1d0c3d789510dd21bc44ad86c71a1e03842b88c97049e1f2459082e701da00d210ec07b00ea000c005821d072e0e7c10f87dd113e01ac0a7814705b204ba10fc21d073e0e5c03d8075001a000c005867d0d0a1d0c3ec821f00d631ea10fc07b00160b6c4b7814905ea04ba10ec7b30c2601ec006800300160bc416a89a904ea0b6c0a4810913f604bc2648431043a1f7433e862f0d0a1d0c3ec896f16fa1c8417287bd006614e431487810e020a7c15e87ae843b0bc416d814900160b544fd84cb029e01d4021803f05c219841d8821d043e0dec0f646538fb20b843ee42f180ea000c17887dd05be198465f814e85e30034001800b05e21eac3d986130cfa1a143a187d90ca60e8424f895309922df421887bd0e4200cc29c86290f0217943d147218c3e16cc52746538d0a1f640068003001619f43a189a905821ecc03d839507a604bc267814708620edc3d785330fa206c457582650a5a2bcc3a3453384ca))) (q (q (ReplayFast.packedGroup 6 0x232437689ed067606ec52f877b016218242138c168a930fcc31f844b1222197432c894b141e0adc1698565121a207444881b104de353c37486ef12b61c043cc8955147213ec29e88c90b66245443b863505d60e6c5ed8a31021207cc0fc81950efe1b84249876f0b5219a227dcd1d09f610c437d43ef8eb620f40b0891310ee0fbc4888c170ff6112c31d8a11103a0b1406489510dde25044aa87830a9218a429685350a7624343d7820718d915263fd8431116e2b8c229844307e231a42a48c27125a24f22a4c37b0b5a15221f7c87704da1fec1fe844b04ca24fc4a98a0f103a0b1406489510dd225044ad87010ec61e0c3148431116e2b8c22984430aa60fc4634890f125a239452285d7112224342d085af09a6145c48a892b06a20bac31a89c90e362f6c073810f07dd254e43b87fb089618f4320822b18da22442c686a305720bac40e81a504f224044a08a790f0622dc314493f84ca14b449f85fd0c7a190463688910b1a33f415c85df121a0f440d88d41119124fe4a5890d0a62243c68d493d948a2432487c3a1121d24e60dd8c98925b15942c080e1121916c62d88082921f09942be846b0bad1e3e083810302f61d7a3adc913140e244416e8a528e8f20745088c168b9b09bc15d82848a4b09e41ccc94315fd027e0e3809f0e8d09763c6898b073105863fd88f51226097443b85c501a2112c292891502c20f042e685870b1a163c695890d107a2bfc29881b1119227a4374895b0f322f3c22582b705a6224431a82eb073627243fa81c901ca240429483f70b421e3c32945cd889603442268161078214b4292891504da09943e588ab11b6175c2d085cd121a2ccc47282b705ba0b7c4488cf3107a207431a82eb0dd21bc43fa8a2f0e021e644b280eb01ce07dc14e866908e207e45b6874f0e9a1a4c38a80cf8912033a2e6c265089603440b083c10a5a175c2d085df0a4a245457f8531119211ac1e88c6d0eb620f40d889e90dd2256c3cc85cd056e0b4c448863505d627243fa866901ca240424983f70ca51d6e31f875a920b050415741618f1a262c0b0452584da0344225852502c327a44a881a7056e058448681b1140e20f23bec52d0a62152a292c63b04ca2504491878312020f04310852d1852085429285310a72243446485871a6914962e281c70a9608245918d2a84bb1fec47a844b1226244443b826d182e243c17282f9065a0bdc17a825d19e61fd437489411202256c3c182930782072429f85350a762324292890c84bb2244042813d04da1134068844b0f9622ac46d82b705720aec482883d103a243429d83c10f021e343c1895b131633d44f48ccb064a069c68688c904ba0dec02a877c921f0344225826d121e32444a8490f8c762504491878312020f04310852d0a6a14ec33b84cd121a12a4487492381da1134374894112b61cf43c18b3b052e2af41e08513084d24861628bd0923f15944724917865a19da487c7af18d9241615c82bb107a207447cc5950d45238e07689c8919b00542f38c4f112d22c61f883c30c11179e5688924802b225c2f380148007000c6b7421580060852454c0031aa50976001825c913f000c5f04033800600ca34dc0030d350cde0018336885b000c21648958006334243dc00319d1210600189a08f2b000c3ca461f8006187a408c003127116ce00185b28f4f000c3d347bd800622a22e3c0030b8d0c5e0018316873b000c1ce431b80060c6a126c00304990e4e001839289c7000c40844bf800622c2196c00314190aa600189e48433000c58641e1800629020b2c00312d9050600181648107000c041413d8006078200ac84105ea191c57d813d10d60aac2fd860704fe0a0433b8015065a11dc06d88a3170104f617a8647027a17d433b8561084d04f600182f51082086457d847702da2e041d982a916561054196813d02810aa600182f5043205b415484bf02810aa617a8841043211dc15486471222345431083f100161ef443d84e3156921ee5c186871249086617a864710620abc33a827f189e2ad449282191605210643d8860843308640fe884090f7000c47d82f50c8e21ec4118c95189e249444a8b0b002a01945f081190b8e2c0c0c68ae4912b000c49282f50d0e24440c68afb061a16741db83af0296132c0b681e090f721f443d82c9112921ee136887b112b313c492487b90f6225448345e7912e0b4c49285e7112b32ac58145e7912e218443e82d3124a0b4441182b70cc6239c3eb85e690f7034c24584371545217e21f8a848bcf241c400826d089603240d280ed088625442f386e902f605e45c54841800625b45724821889621823ffc2df141e2e2433047e18572358a014c80b005221f23eec45708491f660648bca8fab154c1ed8c048fa303243a0c2c912a110ae3a0842a8f1f124c334476d80061db418b831b08621134206878e8f9b16dc17b85f48d7f122c06982c90a160a2c378869f12ca1e5c30bc9590ca9142e2f585f10d7d0c2e285830a8ac3142c2b040338c2e00ca3e4ca1700651f0650d80328f7b142c6ab47b59a9600ca3d9c9db0065118628584608f5f348401947ab95e200ca319c63300651e8e66080328efb33540194771932e00ca04fc09f00651d7658a80328eab328c0194753927a00ca266c4cd00651d1e52b80328e432e8c01946e78ee200ca336caaf0065) (ReplayFast.packedGroup 6 0x7be02482db11521a6c2c8857f191903f60b08ab90c2e245402482db10ee03f43098257061a20443fd87cd032616dc48681ef0f022bfc46485530bae15fc1ba840915c62b720f7c617122a012416d825701fa0c3440887cd02c2216c15e88770c26060c0bb82750c5e1fec09888ab0f96256c3808571045207bc0ff82a306ea240457184b101da2fa42318645052e033405f8625039a1a421bac0490c4212a4636872d03d21baa114c76312b6012412b82db01fa0c344088193121a185c48a85b70f9a21dc309816104ea18bc2a382450a62134c0e481dd12fa146c14b86eb044a10642bf8901095231b20dbc70112b609d4149829d039207bc12241938382162c2a78225047a175a07ec049032606fc0dc877b0ff60b6c43b827505ca058407e885b034e2214374895b0d4224041fc844b052a039437789550382243415e82571a821a144648911036e08a42b285910afe28e433e8c6d0ca612a448a41b780920dd40b0419382c203f402482db04ae0dd411140fd85ca012443b827502c218bc3fd820f11561f2c0f7885b0c260af414e87050d3e1be43c2874b0e6a221414982950d4203340e4819301fa240400086290d0a19f436d8911122a15240db437580c20cb42344255808a33e203ec25500fa003a108c4250bea00fc0e340498092216a0afc55114e1044613a8d5e814b078430f407d90220aa2024c877089620f403e82e5014a0dd42a784870ca2178447a8617122a0124480811112821e0c314853910aa2322088c62104da05841638949050e069c05d8ac3190e19dc2548110809320f403e80a506ea121c32887fb01da0b942f088f50a9e09b422588db11561f2c48a85ab0c52084437486f112b61cf4363829704620734289841f08420fac1f6815f09321d3c3a886930d6a03340248102842309b40b082c712920a1c0d380bb042116ae3fd826d02c20b1c3c0878d0bca262c4648949050e069c05d814c846b08d42d545e18a9e058416382650bc21fec136844b16921ba44a0895b0e7a1e0c3148a8711921b5448086cf18da162454a46d587ca03b44c345e182c209b433e8915058e112c32285e112021fec4918b488ca3194457688f48d9f058433e89150b5e190c5f845e18c421782328c8b706ea2154571448780fa0b94052848706e9185e33e8160890f0584234854f081111865ca8c6a8813071c09984cd0c8a099436a4375907a01f405282e502c219344868699074219f448a8265038e133436740a781a6122c55040a59572058203ec161107a029c03e81a7035e1a144888161089609b414a87b908121a6448681c901ca236c45582650a9e07b43fd8a251a1a240404284690c420cb43288621042a020c2ff8643190e12bc1ba846080fb058441e844b04da029c14a87b908121a64486894912821e0c342891104ca153c24386290cfa14e448a88c90ff62894480807d0aca175c2ef8d350b5e16dc1e882150c8a31b203ec161089620f44a489410f0609b405382950f72102434f87970d322434243867d122a1a1448882650a9e18a429c88c90ff6289448086210de22594163885511ea034430b80a500fa19462db8b230e5901f6225883d02c225244a0878304da029c14a87b908121a7c3cb8699121a121c16386f112ca039434289110cfa24543148539119209943fd8a251202215447a80d10c2e029432886bf103a1ba438088110552224403e829f0106042425781748e5b14ac2db86d5841231b234cc2c70aee0382243c161090e2b8c3108468890f10c407284870daa24cc01f899911e9121e5718aed10aa23d2204c1610d0a07240b08911081211a633e8914881309b40b0842701521ed448684d10bfa15dc0d889750dde255427a853d11920994614861e815300d402287b2814f029c448826d02c220f416386f71282298c0d38973121a0a1c054891101761fec064881d05a2102406888f48813153c5618c3112ce04466368c6b0b120442108c44b029a232445b8a84829b0cec5d68409082504ce21381c70ce902a63428160814f058441e82c704da1bdc4a082870176298c0d481af034e25cc486895b0f021e4c38188db11561f2c317829d053e08440fc8109014e195434c846902661cb440e86910746121c0a888f5027a2ae40b0844b0a9e30c45618a0918da0fcc4e9841308620cec4648309028e01ac33e8629012a245429c830e814b058433e891505ea2244317868512220be40f0832d04da20f416382e500fa1bdc4a08703050e0a7c05d81330212207417f814c80fb02140b08685122219f448a864d04da112c41e82950f7201f405280eb195102960b088910c5e0b1c46d88ab0f961a5c05480a508d22c6203ec1c902c219340e784270f6a0e840e3877100fa1b3e2a582090b3d02a60b088910c5e0b1c46d88ab0f961ad434b86cf014a1ba4380829d053e07e40548b9b02250296163833d050e007405288a4922701143044217849a171c10b8119113d027e31d809e8eb726bc3144747838e19ca0b0c16110b51b861d082d48a9314c429e81c70a5223221f7c4570a45058648981610eb60fbc31f86590c7e2b242a488768b5b0cb469480828a930e5441e85490b8a0e7c2cd85ad0dc2112c3fd88b70c521e344c5895101921d1a370c3f3089624bc19d843114be18a405d878d13162ada2d6c3f30c7e14b429a853f008a)) (q (ReplayFast.packedGroup 6 0x1bc460819911aa027c22687f2813f237c03788c103322354477801d077a112c2d988e70a761fcc1e087810e7a1d745e4406f8fe603ec46a8449013e14fc0378049077a112c06883c10f021e3439e898b1792086c475824d0e6a23bc65588888437007407d88d508920ee41dd809f0a7e112c1e0878b0d7a0d9c19288df008a0c7c3c6898b01a228ec3d18835034e121c14640fb813e14fc0378049003a112c33f868511de23ac31d8a110c4a197440a816505a62c9444488d9087e20dc3f9409f80de01241ae801d11ce0e8404f88ef038e099c19681c7056218542fa409f813e114c3f9409f91ce112c00e806f0092027c3c0824d0f161af43c6898b0e7a0e841de83bb0772243c10d88df0a7a0dac1b3831f064a23546a28a070fe6236441a841b084206c42f880fb0511086e1328b611a0a339a04fc3a10c5219f429e88eb11be02661328ce71a06243c6358b6080df1a0403788ef096e007404c853d013e237a04cc099063e113c1dd83b901e206e635b8366813f027c027409991de0d7400e809911aa06e446f8391008a1bb428285cf03761c9434488e70ad6071c523858906ae2c8c00841b980de14f447780f10f1a262c00e83a10d0e23ac2dc826505ea152c444858f1a9e20d2078c44f089618a204cc44f07760ee4225809911be14f4192807106cd026600e868711d616d403740718d6e18a200ec01d0092013c03881b911cd01c600e8689009101be34488e6809f1a1c475401d8132134c46f807111ce00741b9809909a6237c1ba88ef00e2239c00e821b0bde1fcc1de844b169211343748b110e7a2f2200ec09909a6237c1ba88ef00e2239c10d84d90bda17bc450806f0f7e0ef41dd83b9089600fc460853901e223643108baf11aa2a1c224878d0f16299c4c586bd050e2d24062836b003a013a078c0f10cf2217a10dc487106a086c40a82c9078d086e17088eb057a22240c682a880e314d41ba88ef0132134c46f84d90bde0efc1dd844b0fe6086c3c0878d0ec6262c28e833500e2104441a4071914201c43df8487050a1d2c0d78cb4866b14d41dd87f304361e2c35e878d13160dd4477809909a6237c26c85ef11420e243df83b908d220d42438951169202ec064888b11aa205438c8c7f13260cd446088bb06cd121e16382b9058a23ac4448a15102911a646f841197ea0fae34288ea878f2fd4475437581fa09340dcc09909a6237c2f784d1037228042a7878d034e0f1c59940fd8cfe239a04cc37511ce0fac1268099140e20d204cc0fd11be14c422580990eca27643b4898b0362353c51c891f11110fae07e88df0a62112c04c87630f0218a4218837511ce1d944ec8769131623bc1f588eb0d0e012420888350aee06c427a441188d22054208886e88d3097c0c68937165e0cb2208c2c912a203243f943eb889603f446f853101321d8c3c0837511ce18a447783eb11aa1d944ec8411009235343f94419858a25ca208c22b0cb235945038565118230ec41a43eb888a2a1c21b804911822c4446c40fd81fa239c1bac44b0a6a02643b187810fe6086e29a844b02c235341e086850cfe230402488d5033223aa07ec54f089606e43c0878d0ec6262c04c8539118203f412687f30b0e086c599424d8cfa23aa07ec1b90f021cf422588ef049a1fcc07e88d5089a2c445ad424d849a01220dcc1b90fe50dce07e88d4837306e41b980490dd21cf422581611182153c13289c70b0e23ac07e88d5089a2d6c33e8b1111dd0dce340824d8d0e23bc4fb88ea837306e402486810d0e23bc4758587133a086e47282df111209e440a41b98896058446080fd0a9e2354068826512e22d8441a88eb058e2544437416188a62a1207ec93510aa010a078c43f0f0d02661dd83bf0a2d025e1b9836f08210206167824d0445016616781831022171c62a404982c22ae40b08081112202640d3804910b622144a087830dde255422581b9037e1dec10d890d012e03f440e82570ff60fac464855308120dd43be80590bae177c31480830b5e0f442188ae301e231b43108d36881334d467287548133086c48680970102224407e881d0092095c04c885b0ff6112c13c83eb0dd223243b1855300aa0f6c3aa85dd03da14c42698b7e87d7112c2924099812e026410d890d0102224407e881d10b60dd6024857f0b2231b4322832d0266134c298860f0aca058431787fb04f21bbc34f894112aa1e5c3c184f3138618a418f88f508622b8c50f8c290429026610d890d012e020444880fd103a012412b877d0132182c310885b0ff62b8c41b40998132154c46483a10c1e086c4868081112203f440e885b0a4a1fea04cc21b121a025c040889101fa207402482570a9601642eb85df0c1e16bc04c820118da1fec1e888c915fe1e3442d8229931609e210dc0970102012412b81c10b16153c5808c8f00b2175c61c83ad0b5e31b41008099812a02641138a7503d9080632285ac810301241678081040209fc43580978c2e2452040c85b10ee08a40b080fd103a0b242258049059e1fec67b80c912a21bbc4a089550f061a1433e8911122a191c17a813303b6025c0c88167010217ec33b40978092095c04b809d0126323c486853115fe134c46482371a6a154c10d81ec8453012412b816115ca11a20f7c3c306aa2faa07ec0fd1122058455c804904ae05840f782a908d1) (ReplayFast.packedGroup 6 0x1b1c3c18aff11a6115c4408d5d12151e3e343892902e6196434389290b0e2a6a3c3c0c90592112c245844d0de60f023bec165079d1dee2a889ec8693104c0b283488ed304f41318119120900865688928803f008400f828c8ecb06c4575475f8a72117c1a78bde8ebb062c04147558cfe23ea27fc4ff075a1752275c3bd07d50296275862501490bce0c182f306191d462a581c7041217742cf8389065a13323a3c187066a01221f5c367049a02643e683eb00911cee17083d884a7154c129472d8cba18fc37286608e47021425144a18cfa23f224bcbf107b911b613a863509420a7c371846d0e46125a086c10d021e187a394c357043d096e12d8a4a8e4b09342124719831a09341ec4715877a0f4a10cc2190bb51c3e0c3818f01051bae1e383d28dcb163466346db8aa6175a36ac2d10d9f063418646b9831a0f6225ec55309791ade310824d0ced1ad602a81ec8d670b245f446b1888623ca357c17312951aa61b384a68d2f0d9c1ac83bd0961129e0c78187094d1a565618c848cf30fcc49744cf87e20f0c1aa87dd06b2133a03dc46b00f5194e21387468ca31a4c28e44b9889609bc14386e912b615c425c86a11a26260c1738633811217c200ec01d0f1d18b600e86b280e700740394579803a15e230fc01d0e51128e00e84a28c37007431640c7803a031a278c01d09e1185e00e870e8c2b00745c6460b803a2e922f8c01d0d5d179600e899e891f007424745e1803a2e622e1c01d0d2916e600e87148b5b007435c45ab803a1ad22a3c01d0d61147600e869689cb00743af438f803a25ea0cdc0d103360f02145c4490c5107a610d83ce82e716b42d585470bfa05cc19c8c3482e708ac0f4817309c907a62a385fd0a9e1aa20b9c2dd05be0adc1d1851d034e07a411586410c5611ec00e8d2f02e614fc29c88fb112e210c43e87d7116a208c22482eb01a60a2414586e90e76256c380847107360a7411781f9071e12820b9c67f11f605cc43e45ad8a8e1474115863f0c7a17f40088013112a13fc2a7867f170116ae2a386608a9319fc42145478c7e18f411584e70a8d0a2e00e826f13161b941458bdb053a07dc0d7810f021a2d1a28ec22b0c7e17f428e8b5d0a0219fc2a788608a3b147415b8a6f0c7e18f432085fd0022004c0048b3f062e0ae4283859516891476115863f0c7a17f4273851d0022004c00483170a0e151e33f8b508a3b17f42c985010a5a141c19c831f03d208ac30686410a3a151c14389410f0618a43958b910fe1151e2f8826f111a221c224875a8a3b164c0f486410a8e09bc351851c8a8f164c0f486a3183214961b889430725147644680d310190e4e40c8b490fc507a631e863f18d617fc2fe81e909fe1bb42c980110725145609880dc83d318f431f8c6b0bfe17f40f485070b260044004839388260374098839289cb19fc43044e38cfe20021c9c393098b19fc11543938c7a18fc63585ff082617f42738b510a0e13fc017854f0376208c5c080d9072511ee33f88ce88e711cc46e447988f211ec30444618e7a256c309844d07ca03b44be841f0a2a0a5a1f5c187010502661b9818f0091013e1aa83bd06f9007600e8099009d01be1f887c1008a118200ec09911d6214c037801d07d62304473836704ca151426244cf86ce05941e383550b860cdc1be44cb86ce0f4a264c3f11765131e1c4832c898b19f447743eb81320faa1adc35b008a28b204ec3d7013a0f4a261c621049a2e72260c46908b234ca25ec3670bbd12de3c0845e8133026442944b388b21972258c3d3079e059c0c784a781060784252c5210bb9128e30d8d0c89430bac501449f88821792053c2c9014d12762b98d1e890f0e5467e407d85ea01f2234c16518d100ce1c8803288bf186442f445b80ee210222cc1651a11115614c84e4885b153c5774191896e064220dc4b708bd0f7e25b83de882312dc25943dd896e12c2024c4c700910f66265804887af132402443d3898a01221e7c4cf0091063e0c78048830b06140244187830e01221e3c49d00910efe22a8048877b116402443bb897a01221dcc4c300910e261ee804886eb1304024437387b201221b3c3d700910cd6252804885c3129c02442a989420122133c49f00910936251804884370f4c0244199879e01220c5c18b009106360c6804882cb116c02440fd80fe01dc27140df8552063440887cd0c8e30a42fd82d1031224142db800b1a29027e2c985568133007404f8633106a01bc46080df0092121c07e80df00920dec04c88e70cfe23bc1158625085903f603788c1077a0eec225843108b2116c3f988d911aa2f9c3a2898b157e2de4444409f813e012400e806f1182037e34488e70b661a04477409f8332027c03788c1077a112c3f9886f01be09b422c845b11b2235407680d117520f9417282eb179a19fc444817711ce0b4c62f40df813e1fcc0cc806f118221bc06f80fd003a01bc460837b02ee05940c681d9102a032410d88d50612093415d8c4f1111093603788c1003a1a3468980e50a4e236210dc06f118234245ba826681bf21bc3f9801d00de23041bd80bb043609340bb8165031a076406f85271a12099e46c865d056e2fa2126c06f118203f626783d701f9086e2af80ad01e605c42644199803a01bc46084310fe6113422188d511b20fc40f78b7481f70f0c1aa824e813f))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc57f878d1316037c41680f31681037e0258829015320ac3f28613107e2bfc3c6898b0f02256c1ae8279100e02a45088846815320ac13a82eb0d021a8441d83bf1081012e0ab80a9105a012c41587e506ba184c41480df108a1a1c34283a9108620ec1ab82110ad5037e41587e509b2184c4fb88430a7e18a43c6898b04f2284440340a9809620ac3f284d9053202a442380df04d60fcc1f88b45107603b440388471056184c3d4882904da0324631884505922544517813f17a909ae403882b105209b4135884513ee210c627853f056e146a135c82b04da0b2428d868505ea14e41cc884281bf02a442386470096037c1f886210826036c06c872f09be09fc30440df8152211c025882b0fca184c41d80df0826036c06c872f0cda08460b0849f0f01037e09888470c8e0fcc5a280df108a168c66d40df908e1a1406f8842837301142828507006a1672025c04b18d50036168800c83430fcc1df83c7097e02cc4f7404b8096055e054884681e70adc65d8d0b0b4502a633e884500df1abc2a4404b87e60d1418f882b0fca1364322806f0176102c02580a90c1202c43de882d1052037425680f31a6e20ec0768a11108a30bc34681770d0e11d2054c3f310561f9426c835d0c26011426f803f0e5e2fac5ec883b092603b41a789cf02c1012e4158613105e1ea421386210a7220ec076834f0d7607340e781a10f021e343c581570e7a1a9c35e841f020628d41f6804b0ca101be1a287e513a601bc0548427034208443c041a19056184c0b040a990561f944e983bf107619141f9826708fa0d741ab861303421cbc3d380b7105a22b413a80a9008a256c3c08160834320ac3f2861309be22b413581a10152256c3c081610c9d02a641586a105ca19da037c64507e60d1418f882b0fca13641ae8613083612a4310847d1a020d3401f806f016e1cbc0d080a9108614fc1e581b91a9915164f8884689b3114c3f2430f8c9a0b242a288068563071c1d085f5056209341ab421190560efc41d849f0fc905762e2882b00ea20e43098687112220cc0ae87810c5214f429c883f073226dc263830e82bb037c416862f00ea20e43438891106602ec415826d12b61c043b188b705fe08441cc81cd09b200fc3d980e5106a057441d48358c4220d21ccc6870266133432283991689084603a88390d0e2244419882b105e1ea43f280cd017e1a3c36f88c110760fc4310824d077e0842460c95b04da03b4350849f0f6608c40e948b7831a0524084829f11530b9462f4545985e22da122c521048901d6414807504f703443f240758d0e01d445440f58c8e0bd41868bbd0d6e01f609e80f505c2289a03acaf51056184c03e883b07ca01d40bb870f0f9a1f942498ca480eb01f441d83fd1056184c3f280750c521e0439e827b047501d63f2826507fa1934296807506ce12f42a285dd0ab614c441f8589168a099c11d4075907620ac419835700ea15ac3a8407d8986188432684eb00fa20cc132882b0c2623043148a870a5a071c591820916892306415878d13162544414407d856e01f4617882c916f037c41648ab82e61972454c685108522861d085dc913f0e241ec4895878e110c41d441187e2115c2084891831a068a444ca0f157e201c41682790fc9221e34288448a37112c209840d017610c454e4399843622142ff86470a3620b42c483b3073220fa442c7cd0e1e0f6228dc66b05c207842ed43998896104c20680bb02ca1cd43f2839910650ea61df8be483a3145c0e8851a84671a3c28b851b0dbe074611981d084e719f4422401f850a2ffc589827104e6007c1d448778bfe18f431f8337082521be0b2865913a62d4a435c4df0ef510461aa85230822262242fc681108d10460b8841090b705cc50748538b0233ba420c18d17ca13241d683ce907b18fc1f988ec86fb05941be483788ae00fa1edc3db08b520d61df8998903b23c462c840e86fb154c1b384bd0bba0df46a1855b066d05a60b4847c88f311e423e48158b26160400845eb8cfa218a150cb7116d216e4600429b853617ac15047fb8cfe24623f9c67d11a11f7633f80208f971a2434089268f83014c06e4725877e0fc43108724829b15440a647bf87ea0c6a373ca9106e6166c041855b05c219ca293c373010511d613383d6854f072429685a10a220f0c153447381f61b9c0e480e50f650ace296821d19120ef4293423b87b20f5c1b3845c834705940cfc367079d00360c6826518be0bcc0a0838907b212d423a839f024205240a580d901b60184048839d0f7a08ec15981a3033e11cc0f6800d07411e2625383d8842f208c4218217112d057e0e1815e8d3701142804633820218cc0814203836215dc6b4413f852208c406489510de21b1c66981030d1a022430b41238c9a0af41648a991136000c413409b8722063c253818706ce020c29081d905aa1eac1ab4081878e310202cc58b0ea500be14089050246020a012c1410619000e04d8003072e0e7c1018c450e8601940df808080070b3c10b805900060094620864b0242227c03080650f7a2412012c09b00ce052c08e81190e8600bc52e8025045a07f41d780a10105016604d8c470d3604fc08e878900b10a9e02282a68f67112c52147a38a9e2aca3c7c22b141d0b5e064868712521e3c48e87a304f2226c49082d7108d1e8e22586f11282) (q (ReplayFast.packedGroup 6 0x253422980d1128900761f8841a801f21140378829110e210c1878af4800b003c4228687001e211457a8005107205940078845003a20b403782f507d601fc41482c9100e04f436a4005801e211400284ad1075003e03a8549018e001441d80750d02003c41c88290fca20ac30984370c521e34353878112b601bc15b8a2501da05b445440c7800a20ec41580750d02030441f800f107220a4136806f056e14b429d853110860d9c13284a7061a0b943f28d2d0475030603780a9856e22aa03ac00f10721704564806e801f01bc15b84b30d021512002c829000a0ef403782b700ea201c15d882d0d02211c31082f5001d01d609880050862115c41c8075108a1f941de885b107e02a4060841110bd0306068882b04da01d4422806f0c2620bc3d483c103361e043c181b5035a256c380894d08fe031c06089590b961c2416685710d221a044238621045609b433b82e5065a1ee414a82a5010a08bc27240c79056184c1e0878313b22534136819b0f02034403a884500de0adc33085650ace13b41ff897d0c561972054c43100ea211403782b70cc202a4254885e815301d40f78844803b01bc15e8828800b02a441c800504d62112002c00518a201ba002c565000a08ac31f80de800b02a441c8145100e1f9412a800509a614c4415861307821e0c4ec84f5034e13cc197832b129a1e04065844d00de20bc3d4882904da06b400e8b5908060df4240862d108d0076415861307821e3435387810ec6032c226835d105e1ea419180c70392073c42189b7003a154c66c400581520514403825509ce01bc15b83c306aa0dec41482bb105a19045538523085602cc0028281120a01544e8425580de0adc455883e828b01bc15b865d045618fc35180df8cfe2d4a054c06f056e02a432e863d0c7e037a054c06f185e20b4054864b0c92037e53b8b448153037c403806f015220b415d88288153201c414806f056e0b24627884480df09ec13980a91072095413d882b015220e4309806f066e210c1bf814510660f7437489410e7a1e0c31485310d021a5c1b3883b094e0f6424987910fc90f76414882b01520f7441c4145905220ac03780a91072184c26c853d028a201a1bfc337108620a441580a91072184c29685530c5220cc3c684d91316103a19bc67f04f501be41f806f04f720ac414826d015220e4309884704f620ec21b8075108a170419b883306fe201c6618bc112821e0c3148411107e1abc42189c10a6a214c21386250402099c387843586e60f621bfc0a9107209ec41d843700ea2114414882b05be0dfc3f287f517ba0b94367437f905202a441c827b107610dc4158075108a216c41f826d0c2626dc29d86290f1a23a43f24337815220e413d883b086e01d442285c1066e283c4034337815220e421b8075108a20ac414861301a6330c21a8941107e1e0c35785070c5109ee423882b105202a441c8613066e21142e0827b106611241bf824d09b2201c66189410f062a1c31486530a0f14fc42144d9905202a441c885b107e28cc3f2440f9986201a1bfc689105620a40548839108626dc1bf878d13160f7667987e486ff29ac543852d0a7a2dcc2a5427b866e2114310882b105202a441c861306fa111413d89510d12250442189b70f0616cc6148629042a14c45b98d3484f720a4054827b10710df61de824d0d6e02641964337815220e4135c07504ab11343f241ef8d122d4a0b6c44d02ee063408080cb100d012e31e804a815302a441440f387e207bc4e980f282bb11dc0b683dc815320ac054884702ba095441f837d142218ec13588430d1214ec0b286590aca351c1f5862505ee134c35b8043081e14ac2cd8469066e06641fa84150f820dfa207c5f9143e103c18f80bb09e6255c4a843eb8e1e0f5c1e782e10a4d09ae054837d04d6306a1ccc5c5136e1b6a135c0a9108e057412a883f06fa16cc26985070b8a20ac13686130aca2d4c1f9851b063e13cc4ec878304d618a21bec0a9108e057412a88450d0e1a14421837d06b21d441cc82f903c10df60ae88450d0e1a1442180a9108e0fac12a8043136e0df212ac33b09b22114343868502ca1004421854d148e0fac1b38b4519721624021825489b318ec35788430d1219642008852882314c429d85b3108509ae42187e508a2110c1f5883a82bb02a4423815d0822210c0e3826b108a1a1c1cc82f9065a07841c488a0882309ac443415d84d62114342882b0c2620cc26c85390c521e344c5895104d6211405488471086057463087e484d720cc26c80a9108e20ac3098a11100e09ac314878d1316254406487e484d714f429f826a815319f442280a90b4620cc29e853f0821168e29685070b4620fc29d88430d02182635481a28b470cec2e788530d021002283c5350a62104642186af107d03ce1e18410815302a433e88450a0e1e344c580f28a0f20ac309867f0c521a04421843108b20d9c32c83d316a622543f240f38cfa21144158951017621dc340867f10dd02a6415883309b2184c314878d1316141c33e8845009602a43f2863d105a03cc32e45078cfa21140b9888887d7115c1f544ad886e01d223ac3f1077e103a200c1650cf10f2e5a7868f0802338c4f4426b90862f1441f421186ce0122019c1650065055e2988bf713cd037e50788450d0e1a144488842809720ac3f286130096) (ReplayFast.packedGroup 6 0x3d44938aa90f9618d433088ab0aca246403a88cf01fa241c1de83d7066a0f1c0418b53047e090c15c80e10a5103f6068826d07ca01cc5d485f309aa282a07ac07d1422249203ec015112e2184400806311f6034443e826d089604c43eb82bd0e6a1a1c25c86e91282063456889070e021e0c38c824d07820f5c29683bd119e32240b080f500fa0bfc35b8c81075e0eb42e740f584c607941f08c3d075e142203ec62f061a149c1728095163e0a7a00ac2d100c623ec430844b100201f449280f505e6005418282f502821f2c33088ab0aca246403a88cf00aa0dcc05083cf07b201841de8d470969005616882990d9e1f2c00a88e481eb19041688257027a09443b480fd04fe30ac472407d85a21a1c568818d01e9018e031829905a2233465689250d0e2b440c682f5192a18ac03e86d480c70ff4031800f041e0b7c5e78b530d45018e44b886110fa09b4225880102621f5c49282bd00c602ec14386e90de2256c36385710d0e2b440c6862b120e03b422186a105ce18ca031c9250d0e225c49285cd10c20af4400818d00c60bfc2f38005124a21f4430862b076205941f58b31078a189448c857501c10ec64838443000a249446783570406246424f8045084e13341c8864f03ba1f24650850480c7063444b85cd000a218415e8801029e0524568862b120e110c1da8165119e080c48c83b100ee098c04a806306262ff418683d9082619bc13389fb016e19ea1d8cad10a4e0ec439d813c876b10541e7802d076a0254035462b877e09341eb45cd84ae0b6c343818d029e0184293cad1065a0c32262c173136907f60fe8004883309b434c84191049088e1118004881f103c3f344358c762fc4508881a88230fc41df8621049a10a2204c7e301da206a1a1c6af120e0cde42a88ce86030fc420842dd8686305214dc5530812069c35a4201878e0f5a0e9c7e70a4e20040e984c50cb1074e225852710021e843f6862b056e0b7c16982dd0cae1f8c3f5800504de138c40283370ffa164c2c0830118e61e043c6878b04ce08044ad898b0d7a173414387e9034e06bc0d480bb1832030c23a814d14be1dfc34787f90fe222ec18f81090d5a1b7c1b4829b069e109c0e98aac866f0b7400282b7066e127431284310e1e0fac1eb824d11750c0631584e3100a195c22585271002164c2c08c7304ce0804314843107ae0f4c04e830107c21adc33c87330fed080613385350a7e189421387f10e1e10d410044e38a4e138a315c52714a62002145c53f0515172e1b38359094d149e2e588050fce281c00286af0ffa06c45a182d30fd609bc15b844b1a9e1ba4377879912aa149c3f8853d14ce11243fb83090b15149e132863506ce154c25e85dd0aca168451c84a707b2149c3f445cb938216342be8c7304ce22142c6857d18e6099c2d9c3890b920cb42fa45a7870e0ef402144ff806a162427f426184c200122d1c165125d162e21883cf0346086c26488ba8ad3162c00245599322001214dc2e712b61c043dc822f053512de17381cb0f71127e24f84b68a93072435a45458c1e2a7a0fac5a703ea1562297c54f19910b3e213863b1225097e12f82cf061914ae07684390205149e24982eb0cd1146e1f280ed0d4210e459c45078b7e11ac1e1835705a913c605880dc837b06f400244e580260024008831886d71914133836a89b303b4068843919b9130621381c7049e011448c41c183820012256c4d70ad1125e42e853d10a110ae13a82eb1461103e218845108862164226885708a62144207836f10ca0fc433f886108230d9c37584c086df2f94310824d13120dbc1e9440f88a6214422688570886216422885eb10ca0df4321864514f22d2a201c2d309650f765808004876f191c17a8674871b097c002437f8afa32c21bdc2cf00090dae04c8916809f0d9c1ac804e866f0adc16e8a1d00090cbe2b285730cb60c8e16e8004861f0c3c3428824861f207c1b8878d13160a9416e88091a9e0012152c67f13e2209a151c279195d09ee064892084e70b3c16e8898811b1e2c35e878d0d4e01341b5808d020909ae1df898884ab1fdc1df87f883df125c2fa415b857e18d45ed81f7021905160c2875c81832a0c1ef400f85be0514025815b1422234c340818d0cba285406085ff0c7a18fc06d80d9001e30da0b6c1bb10d5056e0a28d6b096505160a288fb05be1cb20a2c04b118a00140a288730cfe0b7c45588f70a7600142b985c511fe08ac21386250d12204416f88ab11ee001442b81b108960df41f5866111e610c437386290fee0f643c0878301da124c39e89d91525051642b82df115623dc61387611316353c446864113b21e0c297844b0cfe1a2431487f711fe110c1be88f28097001402588570fee0b7c45588f70fc2285444640f189260f62025c2df0095037e29f862880df09bc1c681f90c6e0a8c14e815b0d21012e025806f169a1a0c4fc401d8826007420a40c7816610ba060c8ab0cc23584507406f8096001403786890ffd01be5088a15144614f46a789410f0603c2025c005031a19744558c4f0bfe18f431f800f167e004c00880090f2a314c63987e11865003e3308a9111460edc1ec80d913f6052a002c06f056e0014419800f018220e4025865c8183003c03782b70cc21594060883f0fca0014419882b0c2601d4414407f88a613c403acaff0f06))) (q (q (ReplayFast.packedGroup 6 0xcec65c840110aa291c62080430b12155a2c8c443089a22fc48588ff10aa164445f8451089a23fc221890b099e2474269853106ce10c43a381e10b2a1ba4377876312aa154c25e85dd0aca16842798545063e0d342dd459592a222022c8c8bf08a2113447f858f81922244413458584da34bc56680288b07034424582c912fe101a2bcc5ad0af115fe06884b88aeb047c0a3452f81921aca262c90317ba1ff2206c6131a710ece1d9840c800b131400242dd85ba0012294c52f0009097e12f8004841f083c6a3400f841e003a025c20f009509ce13980048373083c0dc452791f20012001c003000914461078c2e80b3016400242198432001212dc25b0009143653e80048327064c00245038e420012277c503000913563a9800489831f4c002446d98ce0012230c20f1a85116664780048497092c002442d9582001220ac42d00090fbe69d800487c3275400243b598b600121d8c6230009009e0138004875b2f8c0024237846e00121a9cb0b000904a61078128838b071400243439756001219bc5c700090bce503800485e32ac400242e395ca001216dc20f15690b3e4d9800480c3018400241ff83fe00120fdc1fb000901b6107806c8567083c2ce422184420012141c585000909fe2c1800484c7083c2cf4259841e166a032c0650009095e12b800480d7083c035420b841e082a113c2270009019e033800484a3165c002423f8b320012112c225000908b61168004842b083c17142078afe00120dfc591000906762c7800481eb165400240cf837e0012058c2db0009018e57f83251371005640080b1124a018c00a88230d0e2b4433e864705ea1adc43089070592110c00a88230192018c14c87d710fa25440d280ed027e1ba44ad87b2816b0b94391814081632afc031c87d10c2112c05a8063019e225c00a8823100211440be868704f203243408be9124a250449389070f0602c46a68161066e0872058c861089602c405a8063019e225c00a882308a205f413c80c912822fa43468783120e039431483f107de0b3c64440b190c2005441188971042018c05a80b1119e113c43e88010d0e24940be8601019e09e4064868112822fa44938783120e2bfc0b08919040e18946318b81042a34f403b8c70816b225c00a882305762182058c80110fa03d41418861112e005441182bb016a02c4410860700c6033c228817d04f203245f48941120e1e0c1f784570c52310c10e40f590fa2084303860500c6033c44b801510460674430877b05762004228817d04f203243468be912820394483878307de0874314406390fa218403180151046032440040639002225c13a801510460aec14386f10d8e1ba44ad8613019e1f5c2b880f5124e08fc03189070d4203b45f482e5052e040c0bb817b04a20b9c2d642518392241c4a087830c52249c374873d019e1c7c128849308420d8c289835284a314b42fa83d702ca233c1ab85390a7a1302031c3f1049a018c072868d02ee18aa11fc0cf002a10c4221890707e2093440e806281eb225c13a801510460aec14386ef12aa1ba44ad8613019e198c31a82eb073627240d280e5120e0efc1f880f508a6233c29188cf120e0fc41df85e70c4e0d0c22c89190cb210342698bec81eb0fc41df81c9050e25043c186e90f3218a415982a710aa19a424984be819f225c00a8823116a1f5c47d887d0c2609d406788610576034c14386e90de2256c380873d0f32259407a8801089a01f42b88471047e094412c863505d60e6c4e481a503920394483846d05660a9c3344259924a1f5c49385c10d16109c3128b3b0f3e241c2d580850429094613a82e7052608bc215829d0d1617a431b879f16e2170a11fc27501a60aec14386e912b6184c2b8871d00fa1bc44b286d1090a26fc0be8a8f02760d9400d8087071e014425b825881eb200443088fb112e21f413a80151046034c15d82870d3e1e5c317848b0caa15943788965019e113403e84070a5a0c7c27785cf1231033e07a89270d02218447d80f5124e225c00a882310fa2004226867d124a032c11f82eb0c6a184c45a87d7057628bc03e827901d6039c10e86e90de213144ad87010f32259400287b9085611c40fb851103f219a45b6874f0e9a1a4c06785b8847f225c43e80f5124e0bac31a827511f620041f284370c26146c23085f30f02143431441e584860bc207ac86111f603d422280151046121444b887d0c2622d43eb82bb01a61bcc3438629124a08745fa80051002034c15d8cc30de225944df8613088a121437986290a621b4436486c50dee2a1c13a817d12c604ec00d805b00be0ccc25187170c1503d6331887d11f6225c00a882301ea1704400844d10c201f429c88cf01fa0df448340fd87ca032c13a82bb17d206944c1817b02f20b9c31c838e81eb225c43e827511f6005441189250c5e03d429c88cf01fa241c4008c1d08c21cc207ec24d077a0df4640819907a503d644b88fb002a208c430880100fb112c13c89430781018e1df89c4802b01f449282df002a06344f887ca802b01f449282df002a225c430880100c623ec068887d04da04c43eb80f5061a04f41318251136e0ae467984b90dd2241c4ad870101fa18ec10a40fd924e1f2c31a82eb13920cd414f80e512ed03d603e892505be005444b880100c623ec2268861089621f409887d705ca) (ReplayFast.packedGroup 6 0x6bc4a8874b158a229405d80ff01f231043a784750f86118c4858155069e1264210400d812224a4432802d11fe155c46980a7104e000c2a78c31024602040bb88bd0fbe01ac042807900ee0e241e783d900f60efc21184b51216003407b847701da226c10580a30e8606ec0eb8b170bf6193a051c62f04da028c06c80b90bf6193c0e487b30dee25043818951019a229436b860b02a60602035c54f1862099415a855700ae01ac07487430f7e21ec06c80bd077e104c0a38117037903a60dd81d703d902f606c8574814f024449488650246153c13282b50c2600b447f8557117e234c04081770fbe04c406489510dd21bc44a0895b0d8e1e0c0b0804507621bb403680a70af6310407480bd09fa0ea448580ed034a1ecc172813f18be0a6410a40e9805a23fc2ab88bf010205dc1c483cf01420efc0238aab121502f602b81ed039207640eb87b30f72020c3a180e505ca0aa46ad40a78a9e011437683b104ca0ad42e78543134e177c3a187bf08d614841c480110106049415489ef07ae11f410a840b0c02317c0b780b8805b02444948081117a1f7c226802d02f205ec065848b017a21940918d750f0e3314362852d110209b46798583014e1bc4377869f063e0c9c19085e90bda0f9c4b28797082a19542b2856f0a12187c2f081a703e2072c0cb40bd805a0244494808102ee234c5d08367183a0f6439884930e7a1e44440402d812224a40408177005a234c5d0836710ca0f64091849317ae2202016c0911252219422580d1017a25043c18161005902f60918594805b0d741fe808102ee00d4022802d1566086c15a83cf07b2078419a845c805b00d41fe835d008a0714413886501a202444948123010205dc3ef85890af6310401681a7051a1ba44ad82650376070c3a183fb023e00c41c4806b0296051c44082d1015a226c25c890b078605d405e4031879e0f641e3845c805b16242bd8c41006a0ff41ae8045038a02440408177166e06e4018802d028e11dc08d86b904760e241e180bd8326020a048c22b01e602043c7882702fa024447f8177017a317c172888110ca0bcc1628a330fea2e8205ec09111fe2194040878f104e11340be8177056e0b4c519889b174203f4440409181021e3c413817d045605dc179894b034619742c5891d11a60adc2cc8864810f03a405e81008103219404082b7024624a43c7822b104e0b141f040818102320c3c78827019202042c8844b117a1f7c2cd86e90de22504048895b0d8e1b444b2878311fe1f644b18d1716b226fc31484850866341c0ac8365003604ec0438051071e1ab435586cb0d1e1b0408a84b701dd0246115844b0de2250436387830c520244079c94b123902463c7882705ae03242258aff0a62234c44080f3087a242a040c09111fe16442258081123a28cc469810512821e0c31485310d2e0754485410581a21652040c09111fe03442ca83130342226c04888ff04ca153c15a80d10b22112c37889410d8e25943c189630c522a1c1b286af0136041420389290916209c36a808102810c4e0d0889b0a9e024447f826501a216444698367097a17742b285870af624a4189830b00821b54120882709161afc28581a719b22a02189c8d3012223fc2e58ba103ab344c44041a1812223fc13287df16f21a7c3cb81a106ba12f42b28587125218bc4e18827031a2e842bf88808343164404888ff01a22de437886c70202039422589410f0618a44b286e912b609bc54082650a9e0ad44698a8706ca1abc04d81050e72101c49483c307c6122c413819302ea020c040c38900f602041ec41758786153c15a833507b210bc0d081c90a3e175c440857b0f723104172811b02e90686022854f0f56172455941938a4207643b840918b22112c1a888d30b3a24740c981a1113609bc132854f056a024414386f112821b1c3c1810102c2039404d8105077e0fc41e183cf097e0e2419a83c7010631040ec85be820b165c485409191a609942a782b5089602ec0648827031a30c423a890b03aa051c0358077071202441ec85df09262ec420984fd03da22040e480ed0f661bf44ad86c70db21e04082842106c618a215ac21b1a7d07562a78c3103aa046c08b874309be06ec34a41d588ea153c618818d04ca0c4c20981bd08ee047c35c8743071206ec041805703a906f62a784b518d60f642bd83890b62269a0d0c1bd0342064c2ce891d06a2234c22582650a9e269c2ca85df12820e243c1814102c201142a185cf08d61bb416d8cfb18d61e9c3de82b48343167448e83510b2216242bd8c41037a22040d08be9121506f605d80c908ea003441341938b3a24741a888d30006209c0648595089625043c181610761000e00289290ad2112c0c680b1000611b444d81930176036439a8743128206f43c181610b79064e0c6838d01620d0c28b814900c205ac0c980828b3b0d44469859108962bfc3c0878d0e02262c2cc82f31252166c413818d0162000c1a1889b05ca09bc31785e30e69166e06485948b3314f43f081b10406226c68e892913c20b4c2c7c5650cbd145e0c680b1029d133e1df84c886a30ff42c8844b117a1f7c1ae83670aae24742a9858f082e133c29884d30c521e043c687830ec6262c4ec874b003e06b40da81b10d1e0e3438d835115a6145a2c7c58f121616442cbcbe91101155e0b283670a9a)) (q (ReplayFast.packedGroup 6 0xa7c32a81f3021e042c2bc40ef8bda13a420240df9286248205fc0d3124102c600587bf10f50086058800a800702fc432888104da201400189270a76112c06f819b03620084191824681bf037c01080e98456039e191865c80432014001802081bf201400189270fba20140018927017e15cc43281b111fe14ec440826d018a12744b984430dde242c4aa83f109f502fe05f88050006249c4408865089624743ee822b000a039c47f80c5001e196400585810b26032462089510802250446988bf0f06037a073c8050006249c3ee891d10ca08ac05f8881089a2afc455865911360adc16f85810b2633cc0058c410dd201f44ad852d0a6a14fc02288d301fa242c1de83c708e502fe05f880481ab0b1466140c5858a003c00540bf800602e6344801481031114069847e806b05942e5819e805b0634005400d81c6212a005c00b10460034187880d0d0a2afc412400b8016209c016867d006901ae387825e805b00b4406800b104e0b4c2b1402d801a207c1b8878d131600b40354035904a197401a8824805b002c33e8826801702e4040829910162024006881f005a071c29883710f021d8c2d0800b1036184426985190392151465985b7017210ec331878313b21e34353898b12b6203c3d2826d039e073413287e308121a842fb829b0106054430b82ef02fe1c3408080bf0d2500b640480b9005a0206062880c805b00b41ca80b9001a207c1b8878d13160bd432385f5026607bc691880b02ce106412f402d8172002c40d843b001a207c016880d16120bd41db85f50102202c2fd853102ba0abc40482b70eca0dea062c687001a207c1b8878d131601ae0358824801703140058265038e0e8410480811016184c07340c58016188405c860f01ce0354062866b005a203469188250d0e02e2073c3710f02256c17282f5101a2e3c40540c5817219dc31d8a1880171884005881907e2039406280e70bea10a42178837038d039e31080e5018a2c1413284a9102e039c0e383a10411039e006881f09a614c430780e5018a12bc05c83710f1a262c3c0876312b6203c3f180d50b4216dc28c8083010a202c1478291094617dc404402d801a207c1b8878d131600b405c82f31431035620b843514310316132862106e21e044ad800b10320b9417a832d101a021440582750c260a4c0e480c5095219c407380e9007e266406a87e281d309941d082090b7e205a073c5531aa903561b8878112b6184c14981c9001a207c3c189d90016206440784570846204c29e86e109a6128c27b8808818b18841f88429085e115c01f87b50bfa194a05cc3710f02256c00588191016184c05c82e505ea203413a829501ca104420440b99016184c1b887810e7a002c40c87e30172124c126881b0812110c21080bd19660ac205ec16506ce094c1f540b9801a207c1b887810ec6002c40c87cd0bea1c3c2d081c70a8a031440d8cb302ca0842006c0bd0172209434288230cfa209c343800b1032099425e800d102603143f1881b093e202a05ec0bd0172209434288230cfa209c3438589102e099c2d98884818b1c94275803e817b02e44128685104619f441386870016206426e857b098633e4405881b06ae204c2b5849f0fc502e605c86af104502e6002800b10320dc43c6898b0f02203c3d2867f0d12209c4558c63157e31dc15b881710122034200826f1026202c19e8287035e06a405d847510361f8c3a58b6f1181029e39283bf06de00fa051c4f509e606cc0d5833080ef119424783a51915002e03b88250d0a002c41183a100ee209413280a3104e071c10485dd01020cb43438388814701dc2b1408182661334322881680ef2afc404880d04de020415b8076812318dc4274081854a208c40689f1104e0bcc405880905d6002c40787a505720dc43c0878d12b61c044c5839b085607dc06a80c503e62dbc0ca407b83320f3a005c00b101101e63c1879313b21e04307853109a615dc279897d07fe1952005c00b104a01e4163868507fa0dc43c6898b0b0a0e4a03cc079101a0dc43c686a70016209412b86870cfa209c3f1864705ea1adc171880b089a03440bb8409020101e61b8878d1316002c1fe845504de0e4a005c809157e20340058005057209bc03bc3fd0a49002e307881f0a62002c411807710121f8c2c2819b0362143203bc80d0016208c40f83710f1a262c035c02d05e500d6330858d19d500b66a788088017207c187880d0c820dc43c189d9005a002c0d88808805b0cbc51c400b901a202c1b887810ec6183c0058c25039a294412b880d10161f8c1b8878d0d4e262c226864d101e1e9417181771012034467981b502020b34073870a80170dc43c0873d0b421694413800b15ee206c2048493146d003601a854a8007000c0488c828007024449488650246000c48e808102ee22040168c5f001a0d741b3877d11fe0f645d0849317ad00b6048892910ca220413681230896000c48e808105ca00b44698aff0f021e344ad898b052a03e42ca402d85ca2204132809112522194091808102ee0d9c25e85530bba156c185877d11fe1a5c3fa890a801b048c22588d3117e080c57f80b106f61e3441382291135000e4408613005a23fc2ab88bf11a602444948081117a1f7c132854f10ca0ad409180a7104e000c00681610a721e043c68aeb12b61cf44c586a7034e) (ReplayFast.packedGroup 6 0x2f61cd8a130ef101261de83c7009102b61bb85d8814f2dec6258924814b006c468400f866a020a004c009014a000a004c7f308a21cac45d843100121324007817307e223c423a80a70eda02b425f83c7102a1962053c17301ba233c26f80bd014e19fc001400f889a003c2934009814a000c3f980a5000611441ca800908f502f61f8847511e213c445840a588a210c4052824d017a1cac392803f013a0f5c196870f09c217d205ec451014a0934310844d08620df41b5864307a606646b3879a814b03c42288663088610c401b88bb111e103c13783eb017a2424052863b09660b744838625056e28744818c63080231dc3ac40bd888622ec2288037017a2b1a078c4510886191c17a86b7006e191c17a86b71176100c4848685117602f448340b383fa1c3c260404f8d0a218a019c53b0a7e246c01988d0804b0594265401b801218fc691801b001218fc027865c8037037400d802508ba0e240c783ce809f013c15b83090aca006c012835701ba117407b800b00120bcc35780a500060f3c11d85d10b920aa4041810b03b20b52012c01b01ee002c05280030c1a138c004863f01ba0bcc35783c707ee11f408480f107920e2402785650ba602cc25f83b9004a197415b810b078610bc1a681028217138c395860d15aa18a4091878310ba215c0f18850804b0b4c01241038206125c1518d2f0dd21c04085889310f218d4515410b801a14f431a899b053d040e39580f90c521e343c5898b0d7a0a8c015885d0e0e2142078c0090c7e27fc081801b0012037431f80f700160294001860d09c60bcc357872b01f218a43c68783131625344ec802b01e2197416982a28207006c00480dd00621abc2968ad5094d03c642e821310a1006e0048367003602fe1e38714803704cc2b280dd014a000c271801b006f1134358401b81ba029400184e301ee002c07c860d05e61abc00d86c30d8a1b1c39e89410f1618a401580371092248443c403786ce0374052800309c603dc00580f905e61abc461885d10b214c43c885cb01e100ae42b8873018a254200dc35d01ba029400184e301ee002c07c860d05e61abc00d885711ee23cc43980c5021603844908cd317d20694374817b0cca0bb439e8a3c8037040c023826506ce0d7400480dd014a000c27180f7001603e430682f30d5e00ac00d884910f202fc08b85310dd2172c39e83d909260aa40a38a36803700dc30680ed19a604040bb817b07b2124c3c887450e7e1bfc4a68b6b139a006c028838f0d5a0bb413b402b8aa60d9c4d2826500120374052800309c603dc00580f905e61abc1ca885910ea240c1628a89198606c407080130de21bbc2e5896512aa0f6407782a909f2020c18f845b070201b428f802b0d69040e2a98367134a099400480dd014a000c27180f7001603e430682f30d5e0e54083810302ee0f6424982a90216051c42c887512060b1454480e10026020c22d8055069601b41c0802b0a3e07b20a3c55307ca03b44248879017e045c37486f100261cf44b2808317ce1ce402a88e0821723cc076887281f3032c064885681ef0b6400440dd81ba00243578395077e0c0426440dd80121abc31f80a500061834271865d05a60374218816501ee2174425885110b22bfc3c0895b11c6212207bc0090d5e18fc05280030c1a19741698a0f00160a8c374894112b61e0c31480f701c614f443688c705d6289207bc8931206238c43c40dd80121abc31f865d107a0c240d1402392fa13d401183ed01f1013e52d8008802714b429884a48023058c2af847501ed002608585c50d5e002429c853116f604cc465400980261abc17983fd001e0994085852d121e182402785df0cb2086c2ff80090022359c06e8348809f17142c6815316a1004e085852d014a000c2e28147121e05542c68b510dca004c0048011062e0c640ce853d0e4e013c1b3875916360e0427180470ece06c413680d1051226042954155828e243c132810b0a5a04cc2ef86af0436314c0a9c53d19d9051e132810b0a5a171429c853116f604cc2ef88cb0436051c676415181a625444a18a86828f15f41cb84dd0f4504ce13284bc821731240854125819611c208ac3c101a20972085c115014a000c08583a30436198435186af05e60adc169800b024a21744258265097a177c42883a109a6138c20780230f5a213430688490c520bac13a87810e0210ac0fc815a824b042c08a86a30016198416982b704360bcc35780a50006099425e85df0742048e30684e3054625043c1862902c210c439588bb11960fc426981b11819042e5a58265022a12f467680a50006183408584e302c21e344c5866105a60b7c59f82790015042e009800900220c5c2da8c530ed6042c0d882f28217002400980110eda029400184e304da183408582f2822b0294001860d0b8a16340ce8b510026002400884e30eda2c6c1bf81b104da042e08a8764814b171468c89c10aca16340ce810b049a099c3ac8b5106fe02940e98117836218442218d1d0f6e04560cd80c482172214263810a814b163431d85c516a214f429880a519d9043e298860f180d042e2fa85c913810416133867d0005033e19b80cf044503fe2258b7681470ebc12c4087888615dc30886290f1a1e0c35389d90f26195424681a302ee172c04384d3014503e60d5869281e718bc3828797053a)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c15b87fd01fa23dc43c88930036083c42e819906ba058c48183f105ee156c234416388960a8c374895b0ae21cf4064826f0886058c07686a117d2080c17282e702f62a2c13b419990ba112c644800902b103f643c801b06960a243fe885d05a6224c03e821d191214b422582a312821e0c48c828b0dd2256c1988323041e03f40cc890318a61574141434b8036294c48c4283877a042c239423f81ce217415c8c4f1125039e1988283047e314c31f80e6819f001c10680ce868703441a14349842e09da1a1c073174d0cd610885d68663196411587fb0cb2040c1154199803621740cc807d0ff9066642e8919191214fc0cc87fd01fa240c0858714865f082c1ec432d861a0dd42ed432783ea097c15682770ac2080a0aec1f504be099c0fb815c8233241408c8082852f184c22180ed0c52257c14b4321838e1774104838903990a9624982a486331a1448c43158312020a189c25f027209740f083150bba08241b38b4b10a207e41894315862a154c428431584be042c574885909260e8421f830e8627097c0858859087e2ba4249826704060c3e1a782b390921f9c0768c7c855f0b94123821704d20e24425884907b209d4085820b10b217743f3852d03a908c600d81df8cfe00520e6c203038e091c17180888397042c17a825f069a16842a281c682eb1a1400a411d84ba04f207dc10b04ed025e02282030d360acc12c81f9043e0bdc1ab4089838e099a00cc91b00320114468855101f6242430880331006110c04488fd10fe03b431487810e7a072c55e408988861844022855106b6150419d816d0dda140c0d387bf0eee218c314878d0616262c43f81d514ce27a417282b7058a0ae405d889911460a0408e8c13055d006648d804511a2154401981c903ae21fc0e689090462200c076817511fa150419d86ed0112077c1c387bf10c6025c05d8018846321fc0e48033100603b40ba88fd0d1205920bac8030c2605d20e6c91b0066073434483bc839b21fc401804503ae07341aa86130392022429188fd01ca05d61e0878112b61ecc43140338a5a14ec29a853f123601144688689100605d40e481d710fe218c019801912120f0c1de8355039a109433f810a839b0fe40af831a811315040ef83828033184c22180188067218c401868901a200ca00cc0ed0f661bf436386f7129a250413688d112361bd44f48101034e006404489ed00a223f435683e50e722dc466b41758a6a14ec48d80450a5a14fc46880fb12121a243ed880310c60c2c43f8175006700cc47e41758886184402283e501a201cc5b889cd02ea072e1a6824f0cfe080a0bac0d107ca03b40e68abd03961d1431c898b0dfe0ccc4f482970e2608c436e8cce80cb05d4030806502820d4c3bb8281023a2412185c26d10fd0c061df802d160e03c2158c3bf05610bf62d0854485f707f40fc8cec85f318441f289ad0c510bde08581f700050bd608581f704d50bce13a81d483c7200c48d88d10c52032c3c1894d03c50bbe39584490fe1091e126824701050bb62a9836713490b8e10185fd03fa07e4272821e85c30b8416c89f885c30b64101822b038e0bfc133417190da2124439887914661fa20b4c17102d10b7e3ea830906960f6a16ec3a114b10b66340801a85af0d646aa42d587e20efc0fb810b03e212fa168c06100150b360e785f08583110455542b187e20ecc26442a58b42097a150c05506e6018405041e58006079413b418584ba020a04ec3d7013a0614041418b83160f620a9c55306ce020c0f082a100aa054c2d342a183c2154c0a987d48537081c10c42158426099a0c8c5a1038e134c0de4131826206420a5c131042901b6098806c80d304c4034412d826204b2095c1310255002e0a5800a829305240054185830a002a0c5c18b0015060e0c1800a80c30184005406580ca002a06dc0db0015050e0a1800a83130624005428f85a2002a144c2df0015036606c800a80cf019c00541218242002a08dc11b0015046608c800a823f047c005411d823a002a13ec66305f901063318040800719cc00142778cee000a133c6750005097e2fa800284bb0b84001425989b6000a129c2fb0005093617c8002848f0bdc001422f8952000a114c4e10005085e17a8002842716dc00142118b5e000a0e3c1c70005082e33880028407109c00141fd8c8a000a0fcc643000507de310800283eb191c00141f188ae265203fc44b00fd03ce16080f281fb10e407e406f871601ba0f7cb6b05410456225811483c711244a240338a6a00ca0eac4430819073630e851a8397112c26c4075889601d20dec6190ebd01ce21c8072829f12140a740dd8c6e03720dcc4d703e9068602284fe832f0e3410b41618c1e05820cac0d31ae906361c68458814f139c05341818a9a33fa0bfc5690a5105e6117819482eb0c8c653400988a600220b7c5f907762ed20b1c44b043a0a8c221896882b7006c00a415990ba032431481459286230a09dc145001504e61338002821b04e409d805d02190556154808282a7086c4de414f819605f409d403b872e121a01cc03900761ecc3d841478802059419d83670a9a32e452384e5090e180c5304123889618bc137831482170934001404b81920344025800a82071a0433e801b123503de28e85e50d2607e413e8b62818303042ea40f1829e002a06ec56d0d49) (ReplayFast.packedGroup 6 0x1e344c580f101d2212a078cd4f022e223a074c84905e6216206ec0e9004901ee1688b6701e101e610a8048804b009443f804910c6200c136807900f6032406e81b111860b146a086e911a2256c3b1812d089a110c47e8909043a0bd400a8a1d06a904b61628a89093a14c40e7801481bb0124012887f100601e403d88630c26095c09682a30dd225043b1878315fe234404386290782110c47e890905ea042c1a6835505fa097a043c53b010d01ee01680dd088601ec48481f901f707dc07d40dd80fe218c06e8265027a005412e849d05ee0446288889881bb01fc016830d056e12743b2808785ae005203fc25704c501e6012880310c6012430982e5042e091c44c807905460aec4a081a50f06242457f810b057a234203cc303048e0b94012886304da200c024807905ae0e240ea89090216062a03cc305048e0b94012886304da200c024861311721f6c00a853b03aa242408583d905060dcc31488d10f021e343c1895b1316253414a807f05cd00960248685002a099416b81cf041605c4012802d0e1e084c140825f0216021a012c577004a073c269860f04ca0b5c62f826f056e052c314810f0f021e0c0d889d90f262134425884909e618bc13a81110caa01e41d38467091e0c4c2d080dc82e30994131817102ee1c3c18482130502097c196810b0272081c0df88bb0eb22d2c639852f0ed505c613282630092009400682c30c5e073c30782d704de18a43c0878d0f061d8c4c5894d030e105c0fb810b039609dc12f85ff0b4215141a68425077a05c40c882a301f2214442b848b1361064612a87e702a21fc20c3c1cf0c1e012413282d70c521e344c58263030e097c0c8836707b1061e0e7860f0092099416b86290f1a262c3c084c104c60034249818704260a040cc82a310a20c3c42c41998ec61cf43fc87e90fe206dc1a7869d052210820c3c25d039e010c13280830712061c0cc819102ca0b7a0c8c04903d60a8c428819110b107ae3fc81910fe1066610c85dd044207aa0c3c389079d021e45d8086804b099415581cf025a0094207826f0d321c3c140898e804b0994155812d0aee07d40e7860f05ae18a408787810f0606c43b1894d0fce021c12f82770b4207dc2a28859069e3074428802510ad021e2bb810f03621f9c42487ad0c1e18a43c0873d0596124c085885901da28dc159841d10ae0d3c2f4808710a104b60fa837b0166130415681870bf60664096420b8416091c0c7889f02e9082e0858ae9048e063c126813d042e01241058261001a0b0c342801505360b5c314878d055e262c6978b3c84c3012417f8247031e085c0578685002a00a40e78699055d02be03082d1015e03c2105c2ff0416091c0c787e90fce1a1400a81cf0d32098217bc1f5051e058c13b85fb064d0aae016828f06190a0610982ec825b07d41bd80b3055a0aac140812c80f710c403d42e781ca0b5447e42d78a5a14c419042bd877a026214dc431088600240cf8906850710c404c800884df10c41e783d706ce042c45d4263805a0084186407b87ae042c09c8909087e234403d88d684b3080c0fc825904cd09861c6830d049a091c1c4826105360f6409c8c7280230efc08582d500220f5a129c1f5069109260f78790847f112c06887c70afd08d610b84c0843b184c16a894f0395023e0e388a0804709d439e80ed083a10842f485ed004613cc305836106be016c124817b011d085629d8014833304e413b4195889609b4350829701da0b940e4825f18061b820acc1c709a904de21b86110c521e0c4a6832519e204dc17c415383f2084417b40fd83a6200a024c0fd009104260fa82530429039e1ac82d700ab08240e640498092015433e891a8093015443c804901ce05640e7813305da0d9c2ad821304c61c3c0a9825d07b101260ac80e702660bb41b38207037e084c629870f027201240d1823a81cf05640e7885d00aa246c07382c9021225444a08783119600fc0a8845f043a23da084c0e710ba03243fe410388920652073c0e702061fec073c87901fa21743fe826d00aa246c07382c7089622bc3e7802d021205642e282650346232c0048163112606643148aeb0f021e340d781a90e02262c3a588a500de073c3b7803f03e2087617a890283e303b40ea834f046a29ea0e7c26507420c820ccc52d15aa0c820b1c02d042e0a3c62f415980aa0c6448d410990ba1ff4016826d00aa246c07382c7089623dc5a489410f060f04342852d123209941908ad502660bb41b38461042608441ec8c5304ba054a073c0e701fb0154343891a81cf008401684c100aa246c01680e7112619f417280551236217415e862f04de0084123806105a203c408480bb053e277c14340e7805a008402a891b098219f410b40a184ee0c3412e833680ab015434080fc80ab21e402a88f701ce058c07e87fd08a22174198844b01420a240be80c902b22fa434686891206039448c8b7b03ee0b8411781f115a902865e7868916f5015643c87fd10ba0344073816301fa11441158331089622bc3e7826d19e6131434486e90de225040fb891916f6256c38089650f060b84132858d045e353413b800315aa0b9410b82470b9228bc3dc8893010a0154075850f039e128c2d68547002e0c1430a86cb014225f414f806d0e91058e15b823e81fb006c48c867f06620d2c32b82d30512)) (q (ReplayFast.packedGroup 6 0x2be01082990282065c18640a5814a233a013c0c7004d0196609806480d7036406d8776806b0b242978acb0349009e006867d002a006c0478863071a00343068049100621fc136802711a214f457f87810f1a256c4c580af006a03a448481d5052e238c17281c9113201ac059824481d30e841df84cf043612c201ac08f0092006c431880310fe003430688d115fe1e344c580af0f021cf44ad853d001209b445c84d3006a2424076834f037a07543338420815f0adc6858020806b0fc41df803f006a00b418081e907ae0f3c0b78bea806b09b402485f7011e0e3406482a313d202d40d380b305620892013c08f071a00341b380af02ca154c09982ed075a06fc1038035079e0f4c020818f078e090411e8043004e0e14034830903ce088a073c19b089a1eda047c08f018f19fc00640af805a068a049c67d0019023e0068081011e0246430801b0bd5023e006867d011e020400a80fd00920034306827b12821e0c57f86ef12aa0b140d8801b11a20d9c00d80490266154c2b28a39006a1e2434b88fd092624245eb887e811f003433e808f001a218416c8862811f003433e8015011e020400d80fd10fe012400d800d061600b40d8860d012223f401a88d10a7a337c57f82b70f021e3462f895b13160b944f486a101760c044844091803622e400680490362183422680d1025e066c37486f10a7a2594468861b01de1a5c4be83e51211023e00a800d0c1a012404080fd00f200b400d88b90a6206c4136819b11fa068c468800919be1f8457f8157056e22643c0832918be256c05a40818d02003203cc87f051200a202dc2e50555015623b8148804707dc0fe822f04ed007e10985d6801b007c343800c803f016c0118863003e003402a80c900f21e344c586a701020a8c0d381f5042e0dec0648257061a21fc344843d002a24240fb827702ce08bc09883ad012608b203cc0550092016c431844b001a353457f853101ba01e2040c98b13d221fa02ac05b1005008e00f802300b6003402480811926080c12b802101ba071c0478159074204241ae83af00aa0b8c1ef80af0005020664988630042095c26985311006112c6a6878313b221fc136878112b622e43c6898b0bee038426081890306020c040873d08a2084c12f809111a200fc0ca8909045e031c1d68c5681230e642b283ad1ab213ca040c0db01b2050c3bb81fb046d008e011805b10c623f4401800d009221fc45c87db0d12005404085310a7a0372040c447090a09b4666834302fa034c22586291376066c3c687830f160c940d6898b0d4e25343ab83cb020e334c040805080b7007c0484023803e0034024805b10c6200c47e844504ae1a2400a802301ba05642b280748047218c43f826d11fa200c068844b11720084298862903361e043c681a7036a256c35380c703fa0384260817703060624080808301da084c011890881c30b943918246818f00841d6822d044a0184033824711ae13040ff81830105021e17080b8803f003400f808713ad007e0638087003e003402482c503621a2400a868701ba0c2c29e844f14cd03760e380dd11a1031e0438049003e003405c81b1018e1a1c401830b004a11440888a66818f071c296853d018e022202ac1c7030606240f0805481bf071c06ec26501cd031e1718265041102260e38203011209340f080e71275021e00f82e1010e0052062cbd71211016e14489f8807b09d430584a2803f0034024801f13ae183c29886890d0e200c6a6878d1316353c44c827b124a0096132821703ea0a3c084830d0bf620c40c482ad02ba046410282da803f003405c80e90092003400f80c5004a212c1698b4c804b08ac024800d003e03143d6884d081e1f9c30785311a9a134c3c189d909e628e40d581b30f02256c424857100b6215c4ae831f0f1a1a9c132803d0cb20dfc1f98024807b08ac2a9803d0afa0dfc0638a4d0176115c21e8858807b175c52d803c80b70afc3c1894d0f1a1b4c3c087010f0a05f4242814f01960cac092810d12b2016c0dc80f6818b183c29880c508a2032406f8628818b1a2400a82c5045614c413287e91512038422785650fe2257452d8553066a31ca00fc01f01720a245a6403d84222d2a00fc60f0a62134c0d8810f08a2353406e87810f1a1e0c062876313162764146803d0096007a087c68903620a241158029023a0ae406287eb088a247c087411d8b1e0382084c1f5042e0a3c084830d04ee059c18a411b8fe221b408ac0c91185022e1e888d680a31ab43a680510936022c25d40e98aca306a06ec531021e159408a40c794be1f1418e8412804b003401f802503ee08bc063877e8147046c23e4091810e00540ce8c1a810f1a24006402588362ed2011c1f704cd0036012801b0456012400a81d301ba03a415b828905a60bfc184800d01f6021c32c820f00f203fc0488849081e216431482f30f021e0c3c289d90046124c12f83d90ab6028a011c73d01da1eb44268573083a008c1f185ed10a213cc0b286fa8123278c24e820304b210c44fe83af079d021e012822b01d20bfc07d82d300920a240068307056e03740e9801b002a03e4043807901fe00dc314849d0f021e0c424885910ae1cf44a6827505d203b41f28a37012207ba08bc13d04ba09da078c2f7023a0aaa074c9f90049021e00d80150ae6021c07f80370c52) (ReplayFast.packedGroup 6 0x22605780e680b71a0402d81ad040601143438689010224941ae81c70e51020606e8013002900ce10182290065016e0d682030d0e1a2449281c704ca08242eb82e300b6029a024c0030382095c02481c280eb12ac0b48428809704c4024cce1045900ce0ec81a28033048c441401183ea085c1bd80a08007012400188b90fda21a40b986130066003c04f80110cba196444e8009114e0d5c15b80f501da0064188826d009626343a240338006012406388b8801705cc144865c8007002c1018045000605cc007865d0cb203c40888abf051227f409c807504ee1dfc0b58094803305cc32c8203008a06b4097819d026a075c09c8075073a02dc3bf400f8d1204f400a400380160124401887f010209b4001808911a2003c0e78925006600640d38cdf05720b140318898801f0704007408980920d740dc81b50026029a001c049001602243448203008a24940e383a103420b8c0608003043e029c117835680b3071c02c408986ba06e40098925014e07f4044400b8016031e3408230813f06e40da8165013e02760888d6680cf031c00a4019833206b40e78066801f00641018045035a04bc00781fd07e601d409c87bd04ee11f41268095816e04aa00cc199040601140088357035a04bc0dd8019049e075c18b405b845e000a01dc11f045e11f2007c10f0322059a005c67d01b2020433e887f04da200c0a485c50016069c01d82c50d020a140a380a50dd21bc40048cdf0e7a1b1c02a809b12120f0c1df8193074212c41eb8389001d00ee1d0804500761a040a3805b056e0ae444c81dd025e043428387770252235a02dc803034e21fc13682850dd20994086895b00d6016c23a890880170e84040867d10fe200c0a4844b008a06640d988d10012002c16286810192230c37486f11282026c39e86c70f0618a402a818312110156064844b01da0694160866506c61082005c3a1008a043c07781b301021a04016809d056e0ae444c81950f7a04840058055120a025420584b0813b21fc02283a103661a04016846310061714040826d0fb6112c132809d1212016c37b86f912821c0c3ce89510e960a1405d80cd0352222c34987750d9a015444c863505d610ac14f806f03e6044c2d484950cd101561f9828f024201544f7405b91c61a8402d8c0a813b0f0c1df83c7032602720c1c3bf0401002e147812100150526013867d01b319fc492401981b206ec0d6819102ce095c022812f0042047c0a481830312015c04181d903d900365f9800c8027004c00c41818302003201dc03b0019051e0a3800c814f029c00641cd8a6600320e5cac50019064e0c9800c838b0ad400641c18382003207ac0f500190016002800c838713bc006417f82fe00320d0c1a1001906fe1da800c837b168c00641bb8a0600320b6c16d001906e61ad800c836f0a9c006417382e6003202cc0590019026e04d800c836b100400641b38d2a00320a6c14d0019057e0af800c836324e4006409f813e00320d6c391001906ae3d5800c83471dc40064045808a00320cfc7af00190676327800c833315040064197878a00320caccfb001906360c6800c832310b40064187882a00320b8c3ef001905be559800c82cf31ac00640a9815200320aec8550019056e438800c82b3312c0064157987200320aac33f0019050e0e2800c827b1abc00641379576003209acb5d001904c61ee800c825f1bb4006412d951a0032092c2cf001904762bd800c823309fc00641118b020032087c505001904360dd800c8213070c006410780260cca080c589001903de128800c81e3164c00640ef868a0032074c5010019039e284800c81c7137c00640cb8ad20032063c54f001902ce2ac800c815f0ce4006409786760032049c5510019023e0fe81f916950206024886280eb07f409c83f308f1019e00680450a0a0d0404b40498d0a0122032c84b00c7085c0784049801a00540228391007619f40e682690d0e0c82013c3b10019004e273800d8102003400980270942009c00980928053019c0324013801a19f4009802d011e0084006860d0092031c00a80db01fa00a422680d100c602cc0658075015e029403083da80c7034400d87db0686018c48480a5077a067a065c08f002600841c680fd01a21134016830d001a183402480b300ea02941b382ed02660f6412183ad055209f2059c01b11721f6c2b283ab0266234429e83250e6e1d6c0d681b507ce0fa42484013801a004c01384a1004e004c049c00d00361d52031c44d00c5004e04980fd011e02cc00980c7002a036c00d83670fb6096c1d680bf121202ae1a1887e8027023c05980fd0092031c00a80db071a0d9c12d8553075a02ac139822100fa14c400985cb0f120f6c0aa40ab811e0d9c12d85650aa6006c45c87db01fa012443f826d015614c42e586970f121304484849305ca2ea2055c26d09121204065844d001a183402483c101ce1e043c68783036a06b44c5894d13b233cc2b3813507fe13b4055897d0c62187a059c0fd01961134006860d009202cc0638063014902ce07e80cb089a00343068049011e120424480c7002a036c052801b071a28cc29e832515fe1f6c45c81e30e6e0adc15d81370eb61e043c687830aca069c0da81ad044a038c2f483e90f321a9c4a689d910fe187c34980b319a615543a782e516da19a206dc15b10c5))) (q (q (ReplayFast.packedGroup 6 0x6ca006c689002a04f4001800d001e22cc307801d13ae24ec29c86290f1a262c3438803022a21fa00ec003001a003c459860f0d02275c49d85850a7218a43c6898b002a00743438803169214440128898803b000c4eb800f1166183c006893b0a7218a43c0895b00721a04343887f000623f440188b9001e22cc30785390c521e2c35e878d13161e044ad802511320ae457589510e9606bc0d480bb0d2600f402683cd063e0072006c003001a0ff400780130d0e2344431887f00560542006c00f0d02277400a838d0196019c0e0818d037e175c07483df042600344a34013802a004601080670022004a015c2b70027003c00a82650382005403380488023000c132800f0042032c0c381c1045a03bc11280610472015c0f6400f8006183c008800f03a6002c01780f9000a006c11880150a6a00dc31487810f1a1e0c3c2873d13161a9c4a6802b0066004c42480a9050e2afc69740138006002c00288c319a62afc4258859095a004a019c01102e60ef40194037805e00440b98431006e00ce08580fb0132091a017c011004e05cc0da8165013a1962007c00f0021004e1f282488023000c01788030c1e004c0088863008200cc4928535007623f422683c100fa1e344c586a71006218c064804301aa21fa021c89903ea085c07d8909100609cc11a887f02ee2eea019c02f0026051c01988fc808300bc02188fd01b200ce0178803089a218c008801300660b141b3880301920104099817702b202fc4848be910fd010e0178013028e0362017c685002a19f4001802f0086004c1b3803300220a0409981550e1e040403683d907b60612017c013077a042c0fb8099048e008c07d85ff03f21094272802f002900ee009801102ca06f40cb860307ea057c28a402989a21594074401380261a1c40189091262218c3ed8011005223f424280aa8053218c008887f019205f45f482c502e202e2009c6870022200c43180c902fa114420b835d10fe09b40ae88fd090a1a04344801311860b14378868d15022a8436889650eae03ac1f3814f080e017402f80510e22041a009c925002207040c38045063e1bdc4a689be8023004c0148863100600b401d8041124a004447e887f0097000c307853507821e344c58cf30572226433f8062802300440b6806a8083000c0a3836702660bb447e8159023a0f6409c83c709260104484887f04862f5c15b8c5e807700b401980d9012900a600980290076012c3428015058e00b40998367023a04041ec83cf077a19f4031813907aa31cc3b5823f0eb1012e0168175028e04cc1b3811d02020f64082879a807705d4019c0cb026500a60098175005a04cc1b3811d02020f645a585eb0271007e0f0801f0105004e01480130066024c343880310c621fc44c851116f208fc34086890dd2242400a895b04ca011408681090eee00ec05385d7039a08440454045802a09940498181008a008c053833511ad00ee1fc81fd0075011604982e5048e15243dc40338052004c04981c100661a1c4018863008a064446b404590fe1f6c0e080930042011403989090d121a0400a80b3048e008a022c0d104ae008402280b90006001c0e08187019605fc18f812d044a08b40ad89cb047207ec0308909024a020c1bc8074808b0e7c05c80030382024c0c380cb044a08e41068125047a02b2017c5fd026d00a601486890d02009400a4029851e1a1c01480030126095c0e0803305e2092c60981db03da1ad4029802f0eed004e00989dc8067070404980f70111004e0b6868700d600460b68097029a104c08487be8007016c00180110025009e0b980f10cb1004e1018173035a00cc0cf870f0026009c17f865c804f080c0b9827704b204e44fe401382e60b4c10b81170619004602d82310007011403d8027000603fc02d804f11fa21fc0698011118625043c181cf002a0a2c0094011800623f4019820300b20054009828b0f1a262c3bc801111310126065804a808b000c03d802701fe016c33e88fd10fe034c02488d10892020416288c30dd21bc44a0867f0e7a1b1c3c180150c52026c07e805512120f0c0c9804502b200c41e383f70712172404181ab010e072432580bd113101160d68265038a000c022816e810f11f45aa81270296317a040c04903be06b400180450285012600188fd035a0d7400980fd002a026c132804906ce12f4162815907b202fc24980c480231c3c008407b8bd6218c027c05b039e05d2024c367071a032c2ef402780b6009c0e7801500c6021c00180ff0092013c34288fd01fa020444c828b0572250c5bc404980b6018c019813b000600842608049049a091c08c8061019e01ea013c09f010e000c07f805b0bd634bc33e88fd01fa21fc44c82ef01a20bac31a867f002a009c15c8cf3047e2f4c37486f112822424075895b0e021e644b2878307360a741e08179036e1b8c3f78668813f016c043828f005a000c33e867f002a317c0a0838905ba00c40534087810e0d7406f81750101025612b807f0542091a043c05b012a17ac0438482812b027c241408784da06b404a8087002a0d9c3c484b109260ef433e890901fa22641758ba8810f0d74043409f80b600b414780950bd609b40d6809f18be0d9c1728789096219f424983bd01fa2ea4484409f86ba005433e8012812b000c25040878d0a004a02dc08700b5) (ReplayFast.packedGroup 5 0x1fdc3fc80bb01860d3c34781cb0d5a31cc6ac836880470bd40a980230f350066001800f003a183c29c862900ce0054016802100310076001803f11760bd400e402184ca00da00cc0030b0a1e344c58a63035206bc0d3878112b600e43c586bd0f061e4c00a816300321d8c39e87010a72099403381c5058e1934307800f005622ec01088750fd2219c5e1834f0e962de4037868f00ee1b7c32a802903a10086001800f00ce09940e2878d1316298c0d3802b117606a40d782c7050e058c3c080190e7a1c0401685390c1e00841a78cb7114a1dbc1ea806f03e2035c1fe846f092608ea010c02b03961d6409c81fd004100ae001803f05ea03ec0a980230bfa32f40874009800609940068013038a003c01f87f10f7621b417d80090056046c374895b0066231c17a80fb02a6091c676818f071200c2019c2c70c9a03b401a81a50f66052c14c813e8057000c007800904ca0714307802d006618a40158037848e0e2419785dc8057000c00482fb0c1e03ec46380ed006e1ba44a481a7005500de00182fb01f6231c4ad873d0f66144c20f842107c6124c12f83d90422084c1c48ced0146020a019c003001e00b41368265038a0bec44e87810f1a256c4c58949034e06bc070802b839633b409c802184be09dc1ec85c902ad007e00a800d0026032c033818d02fe07041c48247003e097413b85fd01d1001e0018015001a004c307800f10a2103c3f3853900ce09940e2808f109205843c0878d0f161e1435386bd000e00ac0108859069e03b45fd82b314f60b9415240218006003c42887ad109a00fc17a810b03ee03ec42b80f904a60b942458021109609d4079402b8006212400788510a7201940158859069e03b41798a7b05ca1684189402b811e042c07d82470712062a003c00d000e0042009c67f00260054001800d0036003c20b88bb0c1e19f443180fd014a21fc0768539069e117c136878103aa1cf46a440138cfe004a010c17b1725007600482ef0fed004e0068015003600ac009801500420074001800d0036003c33e88d1100621fc064814502c10076009800d002a0084016801b00ce007433e880311fa00be001800f00362344543878d13161e044ad8539117200b4307858500f2066c5a481af056e144462f80b5113100ae33e89088027000c00a838d001a003c01f8013001222ec3f8844900ce05fc0e087f7038a09ac0e583c718e5004e009800d0cfa009600180150036183c00788d10a7201c4003c003071a032c0338187031a07042eb81c5063e0f241c4836d008e07b411c824103b6089c00380688043003433f8090803b0efc1f888f107ae02c41e380e3021a)) (q (ReplayFast.packedGroup 4 0x75400b80e510b20b5408581f7068e10bc0f283f903620c6a005c003109203ec42c834f01da0acc1528536800b000c000800d000e03f40078013003a001443188d102c203243c6898b0d4e09e4021400980060004006800701fa003c009801d0c1e029406d853901920054012862900361e3443f898b11850006001800d000e03f40078013003a00fc005800910c61f6c45c88d110fe226429c81610f021e344ad898b0002004415c804b067a1d2c47e81af03520bd43498909007a0d3c076808c8023000c006860f0026003c00e800701fa002c43187db1172234443f80091a5e05843c0895b0f1a1a9c44c857100fe000c172824701c20a4c04282cd18450006001800d000e03f4005800f11a205843c6898b0f021c0429c886300260024697889910fe22e43ed802d003a00fc492801100ce099401782b90042071419e874b004606bc0d4890900de00043b981f0800f1a140034009801a018a003c003002a0994006801300ce071400f8007001e0074307803f001214e4314878d0f06262c00c810300520bd460c874110e500a6001860f0a7218a43c0895b00721e344c58763058e00a43f4886910ea1d2c064834f050e0a342f78271035e08ca014c0030c1e14e4314878302061e2c35e878d13160b1c57587d112a2069c0d781a90fda) (ReplayFast.packedGroup 2 0x1800d000e03f40078013003a183c00080090a6a001400580c90c521e344c582791186219c55f887e80170024006800701fa004c431800310922afc4258275004e05cc0078851109a14d42e2801d0c1e00fc0b0878112b6002c17280e1052a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2424422 : (runProg 6 (evenMask 217) (s2424422,get4 s2424422 0) p2424422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h96 h110 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u90 := (R u96 (R u92 (R u84 Z1431 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2424422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3956 u76 76),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,(R Z2138 u58 58),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z331 71),(R Z4049 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1280 121),Z2336,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R Z569 u28 28),Z4140,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u96 Z1635 96),(R Z2589 u122 122),Z3589⟩,⟨(R Z782 u32 32),Z1867,Z2784,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1122,Z2195,(R u121 Z3037 121)⟩,⟨⟨Z386,Z4081,Z386,Z386⟩,Z1471,Z2412,Z3335⟩,⟨⟨Z635,Z4160,Z635,Z635⟩,Z1723,Z2641,Z3653⟩,⟨(R u65 Z851 65),(R u101 (R Z1904 u69 69) 101),Z2806,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4012,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1174 71),Z2232,(R u121 Z3138 121)⟩,⟨⟨Z444,Z4103,Z444,Z444⟩,Z1509,Z2470,Z3422⟩,⟨Z683,Z1755,Z2674,Z3721⟩,⟨(R u84 Z903 84),(R u101 (R u71 Z1988 71) 101),Z2856,Z3919⟩⟩,⟨⟨⟨Z287,(R Z4030 u90 90),Z287,Z287⟩,Z1224,(R (R Z2275 u76 76) u124 124),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4121,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1546,(R u121 Z2525 121),Z3501⟩,⟨(R u71 Z733 71),Z1822,(R u101 Z2742 101),Z3783⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2060,(R u57 Z2920 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3962 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),Z2145,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z339 7),Z4054,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1312 u28 28) u58 58),Z2347,(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,(R u96 (R u92 Z1644 92) 96),(R Z2593 u122 122),Z3601⟩,⟨(R u96 Z798 96),(R u37 Z1873 37),Z2791,Z3862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3999 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1126,Z2219,(R u60 (R (R Z3076 u28 28) u58 58) 60)⟩,⟨⟨(R u1 Z398 1),Z4088,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1490,Z2420,Z3341⟩,⟨⟨Z644,Z4167,Z644,Z644⟩,Z1728,Z2645,Z3665⟩,⟨Z869,(R u37 Z1911 37),Z2829,Z3901⟩⟩,⟨⟨⟨Z152,(R (R Z4017 u90 90) u91 91),Z152,Z152⟩,Z1198,(R u60 Z2237 60),(R u121 Z3149 121)⟩,⟨⟨Z452,Z4107,Z452,Z452⟩,Z1519,(R (R Z2484 u110 110) u128 128),Z3439⟩,⟨(R Z701 u110 110),Z1761,(R u84 Z2680 84),Z3745⟩,⟨Z917,Z2011,Z2888,Z3924⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4036 u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1228 96),(R u37 Z2285 37),Z3237⟩,⟨⟨Z497,Z4125,Z497,Z497⟩,Z1565,Z2544,Z3563⟩,⟨(R u71 Z742 71),Z1842,Z2757,Z3792⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u57 Z2074 57),(R u57 Z2924 57),(R (R Z3943 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3967,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1083,(R Z2167 u122 122),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z361 71),Z4058,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1358,Z2353,Z3321⟩,⟨⟨Z611,Z4149,Z611,Z611⟩,(R u37 (R u1 Z1672 1) 37),Z2601,Z3620⟩,⟨(R Z806 u76 76),(R u101 Z1889 101),Z2795,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4004,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1146 7),Z2223,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z421 65),Z4092,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1497,Z2430,Z3384⟩,⟨Z652,Z1734,(R u60 Z2649 60),Z3707⟩,⟨Z882,(R u101 Z1935 101),Z2836,(R Z3905 u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4022 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u96 (R u84 Z1213 84) 96),(R u60 Z2242 60),(R u64 Z3161 64)⟩,⟨⟨Z456,Z4112,Z456,Z456⟩,(R u96 Z1529 96),Z2488,Z3456⟩,⟨Z705,Z1787,(R u84 Z2689 84),Z3754⟩,⟨(R Z938 u20 20),Z2049,Z2897,Z3928⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4040 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1244 57),Z2299,Z3257⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,(R u96 Z1581 96),Z2560,Z3569⟩,⟨(R u71 Z749 71),Z1846,Z2765,Z3823⟩,⟨Z1024,(R u121 Z2093 121),(R u57 Z2928 57),(R Z3948 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3971,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1106,Z2185,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z367 71),Z4063,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1447,Z2406,Z3327⟩,⟨⟨Z628,Z4154,Z628,Z628⟩,(R u101 (R u65 Z1698 65) 101),Z2616,Z3641⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),Z2799,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4008,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1167 71),Z2227,(R u57 Z3124 57)⟩,⟨⟨Z436,Z4099,Z436,Z436⟩,Z1505,Z2439,Z3390⟩,⟨Z675,Z1750,(R u60 Z2655 60),Z3713⟩,⟨(R u84 Z891 84),(R u37 (R u7 Z1962 7) 37),Z2843,Z3914⟩⟩,⟨⟨⟨Z247,(R Z4026 u90 90),Z247,Z247⟩,(R u84 Z1220 84),Z2254,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z473,Z4116,Z473,Z473⟩,Z1536,(R u57 Z2503 57),Z3483⟩,⟨(R u7 Z716 7),Z1814,Z2722,Z3763⟩,⟨(R u84 Z950 84),Z2055,Z2908,Z3932⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4044 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1251 57),(R u101 Z2320 101),(R Z3261 u128 128)⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,(R u96 Z1589 96),(R Z2566 u58 58),Z3575⟩,⟨Z759,Z1859,Z2773,Z3833⟩,⟨Z1032,(R u121 Z2106 121),(R u121 Z2937 121),(R Z3952 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3958 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,(R Z2140 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4051,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1282 u90 90) u91 91),Z2341,(R u64 Z3272 64)⟩,⟨⟨(R Z570 u28 28),Z4141,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u96 (R u92 Z1637 92) 96),Z2590,Z3591⟩,⟨(R u96 Z787 96),Z1868,Z2786,Z3859⟩⟩,⟨⟨⟨Z61,Z3976,Z61,Z61⟩,Z1123,Z2201,(R u121 Z3039 121)⟩,⟨⟨Z387,Z4083,Z387,Z387⟩,Z1472,Z2414,Z3337⟩,⟨⟨Z637,Z4161,Z637,Z637⟩,Z1724,Z2642,Z3656⟩,⟨(R u65 Z856 65),Z1905,Z2807,(R Z3896 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4013,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1175 71),(R u60 Z2233 60),(R u121 Z3142 121)⟩,⟨⟨Z446,Z4104,Z446,Z446⟩,Z1510,Z2479,Z3432⟩,⟨Z689,Z1756,Z2676,Z3722⟩,⟨(R u84 Z906 84),(R u101 (R u71 Z1997 71) 101),Z2858,Z3920⟩⟩,⟨⟨⟨Z288,(R Z4032 u90 90),Z288,Z288⟩,(R u96 (R u84 Z1225 84) 96),Z2276,Z3211⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4122,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R Z1551 u90 90),(R u121 Z2529 121),Z3505⟩,⟨(R u71 Z736 71),Z1828,Z2748,Z3784⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2064,(R u57 Z2921 57),(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3963 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1073 u69 69),Z2158,Z2999⟩,⟨⟨(R u7 Z341 7),Z4055,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1313 u58 58),Z2348,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z602,Z4146,Z602,Z602⟩,(R u96 (R u92 Z1649 92) 96),Z2594,Z3603⟩,⟨Z799,(R u37 Z1883 37),Z2792,Z3863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4000 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1127,Z2220,Z3105⟩,⟨⟨Z410,Z4089,Z410,Z410⟩,Z1494,Z2421,Z3351⟩,⟨(R Z646 u69 69),Z1729,Z2646,Z3666⟩,⟨Z871,(R u37 Z1913 37),Z2830,Z3902⟩⟩,⟨⟨⟨Z156,(R Z4018 u90 90),Z156,Z156⟩,(R u84 Z1209 84),Z2238,(R u121 Z3150 121)⟩,⟨⟨Z453,Z4108,Z453,Z453⟩,Z1520,(R (R Z2485 u110 110) u128 128),Z3443⟩,⟨(R Z702 u110 110),Z1763,(R u84 Z2683 84),Z3746⟩,⟨Z928,Z2028,Z2891,Z3925⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4037 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1235,(R u37 Z2287 37),Z3251⟩,⟨⟨Z499,Z4128,Z499,Z499⟩,Z1566,Z2548,Z3564⟩,⟨(R u71 Z745 71),Z1843,Z2758,Z3801⟩,⟨(R u92 (R u84 Z1016 84) 92),(R u57 Z2076 57),(R u57 Z2925 57),(R Z3944 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3968,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1098,(R (R Z2168 u110 110) u122 122),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z362 71),Z4059,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1363 u28 28),Z2382,Z3322⟩,⟨⟨(R Z621 u5 5),Z4151,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u37 (R u1 Z1677 1) 37),Z2604,Z3632⟩,⟨(R u1 Z814 1),(R u101 Z1890 101),Z2796,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4005,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),Z2224,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z424 65),Z4094,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1498,Z2432,Z3385⟩,⟨Z659,Z1735,Z2650,Z3708⟩,⟨Z883,(R u101 Z1937 101),Z2837,(R Z3906 u91 91)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4023 u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1215 84),(R u60 Z2243 60),Z3178⟩,⟨⟨Z459,Z4113,Z459,Z459⟩,(R u96 Z1530 96),(R u57 Z2490 57),Z3458⟩,⟨(R u7 Z707 7),Z1788,(R u84 Z2692 84),Z3755⟩,⟨(R Z940 u20 20),Z2051,Z2901,Z3929⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4041 u91 91),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1245 57),(R u101 Z2313 101),(R Z3258 u128 128)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4132,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R u96 Z1582 96),(R Z2562 u58 58),Z3570⟩,⟨(R u71 Z751 71),Z1849,Z2766,Z3824⟩,⟨Z1025,(R u121 Z2096 121),(R (R u57 Z2929 57) u58 58),(R Z3949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3972,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1109,Z2191,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z368 71),Z4064,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1468,Z2408,Z3328⟩,⟨⟨Z629,Z4156,Z629,Z629⟩,(R u101 (R u65 Z1703 65) 101),Z2618,Z3644⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z2802,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1169 71),(R u60 Z2229 60),(R u121 Z3132 121)⟩,⟨⟨Z440,Z4100,Z440,Z440⟩,Z1506,Z2457,Z3394⟩,⟨Z678,Z1752,(R u60 Z2658 60),Z3715⟩,⟨(R u84 Z894 84),(R u37 (R u7 Z1971 7) 37),Z2847,Z3915⟩⟩,⟨⟨⟨Z261,(R Z4027 u90 90),Z261,Z261⟩,(R u84 Z1221 84),Z2260,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z484,Z4118,Z484,Z484⟩,(R u96 Z1540 96),(R u121 Z2516 121),Z3495⟩,⟨(R u7 Z719 7),Z1817,(R u101 Z2729 101),Z3775⟩,⟨(R Z969 u91 91),Z2056,(R Z2909 u128 128),Z3935⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4045 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1253 57),(R u101 Z2322 101),(R Z3262 u128 128)⟩,⟨⟨Z548,Z4136,Z548,Z548⟩,Z1594,(R Z2567 u58 58),Z3577⟩,⟨Z769,Z1861,Z2780,Z3835⟩,⟨Z1050,(R u121 Z2109 121),(R u121 Z2938 121),(R Z3953 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3959 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1060,(R Z2141 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,(R (R Z1310 u28 28) u58 58),Z2342,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R Z571 u28 28),Z4142,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u96 (R u92 Z1638 92) 96),(R Z2591 u122 122),Z3593⟩,⟨Z788,Z1869,Z2788,Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3978,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1124,Z2217,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨(R u1 Z389 1),Z4086,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1473,Z2415,Z3338⟩,⟨⟨Z638,Z4163,Z638,Z638⟩,Z1726,Z2643,Z3658⟩,⟨Z859,(R u37 Z1907 37),Z2811,Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4015,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1177,(R u60 Z2235 60),(R u121 Z3143 121)⟩,⟨⟨Z450,Z4105,Z450,Z450⟩,Z1517,(R (R Z2482 u110 110) u128 128),Z3433⟩,⟨Z690,Z1758,(R u84 Z2677 84),Z3724⟩,⟨Z909,(R u101 (R u71 Z1999 71) 101),Z2859,Z3922⟩⟩,⟨⟨⟨Z290,(R Z4033 u90 90),Z290,Z290⟩,(R u96 (R u84 Z1226 84) 96),(R u37 Z2278 37),(R u64 Z3221 64)⟩,⟨⟨Z493,Z4123,Z493,Z493⟩,Z1553,(R u121 Z2532 121),Z3506⟩,⟨(R u71 Z739 71),Z1834,Z2753,Z3786⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u57 Z2067 57),(R u57 Z2922 57),(R Z3941 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1075 u69 69),(R (R Z2164 u110 110) u122 122),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z343 7),Z4056,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1314 u28 28) u58 58),Z2349,Z3317⟩,⟨⟨Z605,Z4147,Z605,Z605⟩,(R (R u96 Z1656 96) u128 128),Z2597,Z3609⟩,⟨(R u96 Z800 96),(R u37 Z1885 37),Z2793,Z3864⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4001,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1128,Z2221,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z415 65),Z4090,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1495,Z2424,Z3352⟩,⟨(R Z647 u69 69),Z1730,Z2647,Z3670⟩,⟨Z873,(R u101 Z1932 101),Z2833,(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z159,(R Z4020 u90 90),Z159,Z159⟩,(R u96 Z1210 96),(R u60 Z2239 60),Z3158⟩,⟨⟨Z454,Z4109,Z454,Z454⟩,(R Z1524 u32 32),(R Z2486 u128 128),Z3445⟩,⟨(R Z703 u110 110),Z1765,Z2685,Z3752⟩,⟨Z932,Z2029,Z2892,Z3926⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4038 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1239 57),(R u37 Z2291 37),Z3254⟩,⟨⟨Z503,Z4129,Z503,Z503⟩,Z1571,Z2551,Z3566⟩,⟨(R u71 Z746 71),Z1844,Z2760,Z3805⟩,⟨(R u84 Z1019 84),(R u57 Z2080 57),(R u57 Z2926 57),(R Z3946 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3969,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1101,(R (R Z2169 u110 110) u122 122),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1364 u28 28),Z2401,Z3324⟩,⟨⟨(R Z625 u5 5),Z4152,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u37 (R u1 Z1678 1) 37),Z2610,Z3633⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),Z2797,Z3875⟩⟩,⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R u7 Z1149 7),Z2225,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z427 65),Z4095,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1499,Z2434,Z3386⟩,⟨Z662,Z1737,(R u60 Z2652 60),Z3710⟩,⟨Z884,(R u101 Z1938 101),Z2839,Z3907⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4024 u90 90),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u96 Z1217 96),Z2250,(R Z3183 u58 58)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,Z1534,(R u57 Z2493 57),Z3469⟩,⟨(R u7 Z713 7),Z1799,(R u37 Z2703 37),Z3756⟩,⟨(R u84 Z944 84),Z2053,(R Z2906 u128 128),Z3930⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4042 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1248 57),(R u101 Z2316 101),(R Z3259 u128 128)⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4133,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,(R u96 Z1583 96),(R Z2563 u58 58),Z3572⟩,⟨Z754,Z1853,Z2768,Z3825⟩,⟨Z1027,(R u121 Z2100 121),(R u121 Z2935 121),(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1118,Z2193,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z369 71),Z4079,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1469,Z2409,Z3331⟩,⟨⟨Z631,Z4157,Z631,Z631⟩,(R u101 (R u65 Z1704 65) 101),Z2619,Z3645⟩,⟨(R u65 Z845 65),(R u101 Z1898 101),Z2803,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4010,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1171 71),Z2230,(R u121 Z3136 121)⟩,⟨⟨Z441,Z4101,Z441,Z441⟩,Z1507,Z2466,Z3401⟩,⟨Z679,Z1753,(R u60 Z2661 60),Z3716⟩,⟨Z897,(R u37 (R u7 Z1973 7) 37),Z2850,Z3916⟩⟩,⟨⟨⟨Z264,(R Z4028 u90 90),Z264,Z264⟩,(R u96 Z1222 96),(R (R Z2273 u76 76) u124 124),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4119,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u96 Z1541 96),(R u121 Z2519 121),Z3498⟩,⟨(R u7 Z722 7),Z1818,(R u101 Z2732 101),Z3776⟩,⟨(R u92 (R u84 Z998 84) 92),Z2057,(R Z2910 u128 128),Z3936⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4046 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1254 57),(R Z2325 u110 110),(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨Z550,Z4138,Z550,Z550⟩,(R Z1605 u91 91),Z2586,Z3578⟩,⟨Z771,Z1865,Z2781,Z3841⟩,⟨Z1051,Z2117,(R u121 Z2939 121),(R Z3954 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3961,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),(R Z2143 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z335 7),Z4053,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1311 u28 28) u58 58),Z2346,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R Z572 u28 28),Z4143,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u96 (R u92 Z1643 92) 96),(R Z2592 u122 122),Z3596⟩,⟨(R u96 Z794 96),Z1870,Z2790,Z3861⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3979,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1125,Z2218,(R u64 (R u60 Z3069 60) 64)⟩,⟨⟨(R u1 Z392 1),Z4087,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1487,Z2418,Z3339⟩,⟨⟨Z641,Z4164,Z641,Z641⟩,Z1727,Z2644,Z3663⟩,⟨Z864,(R u37 Z1910 37),Z2819,Z3898⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z1182,Z2236,(R u121 Z3144 121)⟩,⟨⟨Z451,Z4106,Z451,Z451⟩,Z1518,(R Z2483 u110 110),Z3437⟩,⟨(R Z700 u110 110),Z1760,Z2679,Z3733⟩,⟨(R Z915 u90 90),(R u101 (R u71 Z2000 71) 101),(R u64 Z2873 64),Z3923⟩⟩,⟨⟨⟨Z293,(R Z4034 u91 91),Z293,Z293⟩,(R u84 Z1227 84),(R u37 Z2281 37),Z3231⟩,⟨⟨Z496,Z4124,Z496,Z496⟩,Z1564,Z2541,Z3531⟩,⟨(R u71 Z740 71),Z1839,Z2754,Z3789⟩,⟨(R u92 (R u84 Z1010 84) 92),(R u57 Z2070 57),(R u57 Z2923 57),(R (R Z3942 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3966,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R (R Z2166 u110 110) u122 122),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z360,Z4057,Z360,Z360⟩,Z1355,Z2351,Z3319⟩,⟨⟨Z609,Z4148,Z609,Z609⟩,(R u37 (R u1 Z1666 1) 37),Z2598,Z3610⟩,⟨(R u96 Z804 96),(R u37 (R Z1888 u5 5) 37),Z2794,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4003,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1141 7),Z2222,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z418 65),Z4091,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1496,Z2427,Z3382⟩,⟨(R Z651 u69 69),Z1732,Z2648,Z3699⟩,⟨Z881,(R u101 Z1934 101),Z2834,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4021 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1212,(R u60 Z2240 60),(R u64 Z3160 64)⟩,⟨⟨Z455,Z4110,Z455,Z455⟩,(R u96 Z1528 96),(R (R Z2487 u110 110) u128 128),Z3446⟩,⟨(R Z704 u110 110),Z1773,(R u84 Z2686 84),Z3753⟩,⟨Z935,Z2048,Z2895,Z3927⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4039 u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1242 57),(R u37 Z2294 37),Z3256⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,(R Z1577 u32 32),Z2553,Z3568⟩,⟨(R u71 Z748 71),Z1845,Z2762,Z3821⟩,⟨Z1023,Z2086,(R u57 Z2927 57),(R Z3947 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3970,Z35,Z35⟩,Z1105,Z2170,(R u57 Z3012 57)⟩,⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1365 u28 28),Z2404,Z3325⟩,⟨⟨Z626,Z4153,Z626,Z626⟩,(R u101 (R u65 Z1692 65) 101),Z2615,Z3635⟩,⟨Z833,(R u101 Z1892 101),Z2798,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4007,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),(R u60 Z2226 60),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z430 65),Z4096,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1500,Z2435,Z3388⟩,⟨Z671,Z1749,Z2653,Z3712⟩,⟨(R Z887 u20 20),(R u101 Z1941 101),Z2841,Z3908⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4025 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u96 (R u84 Z1219 84) 96),Z2251,Z3193⟩,⟨⟨Z462,Z4115,Z462,Z462⟩,Z1535,(R u57 Z2499 57),Z3471⟩,⟨(R u7 Z714 7),Z1813,(R u37 Z2712 37),Z3762⟩,⟨(R u84 Z947 84),Z2054,(R Z2907 u128 128),Z3931⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4043 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1250 57),(R u101 Z2317 101),(R Z3260 u128 128)⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4134,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,(R u96 Z1588 96),(R Z2565 u58 58),Z3574⟩,⟨Z758,Z1857,Z2771,Z3830⟩,⟨Z1028,(R u121 Z2102 121),(R u121 Z2936 121),(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1121,Z2194,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z370 71),Z4080,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1470,Z2411,Z3333⟩,⟨⟨Z632,Z4158,Z632,Z632⟩,Z1712,Z2639,Z3651⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),Z2804,Z3890⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4011,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1172 71),(R u60 Z2231 60),(R u121 Z3137 121)⟩,⟨⟨Z443,Z4102,Z443,Z443⟩,Z1508,Z2468,Z3412⟩,⟨Z680,Z1754,(R u60 Z2664 60),Z3718⟩,⟨(R u84 Z902 84),(R u37 (R u7 Z1974 7) 37),Z2855,Z3917⟩⟩,⟨⟨⟨Z267,(R Z4029 u90 90),Z267,Z267⟩,(R u96 Z1223 96),(R (R Z2274 u76 76) u124 124),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4120,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u96 Z1542 96),(R u121 Z2523 121),Z3500⟩,⟨(R u7 Z725 7),Z1819,(R u101 Z2736 101),Z3780⟩,⟨(R u84 Z999 84),Z2059,(R Z2911 u128 128),Z3937⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4048 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1279 121),Z2330,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨Z557,Z4139,Z557,Z557⟩,(R u96 (R u92 Z1633 92) 96),(R Z2588 u122 122),Z3579⟩,⟨Z776,Z1866,Z2783,Z3854⟩,⟨Z1053,Z2122,(R u121 Z2940 121),(R Z3955 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2424422 ok2424422)
