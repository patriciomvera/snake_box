import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2424422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138551887888456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16174686353) (lf 1135030266031145164) (lf 3260687)) (node (lf 1140957193) (lf 11732696719070832476190) (lf 108203214782563847118569510) (lf 3293535)) (node (lf 1286173) (lf 119310502125705) (lf 9298240007368016167116) (lf 15301640199)) (node (lf 1368103) (lf 1761367) (lf 17114783975) (lf 1597492))) (node (node (node (lf 4630814725) (lf 17046683727) (lf 4630814725) (lf 4630814725)) (lf 1387137825643986964) (lf 140202699612319) (lf 3359011)) (node (lf 12013707411) (lf 104466222547104) (lf 7584161865) (lf 3309935)) (node (lf 6375858207) (lf 1794243) (lf 140203907735727) (lf 1597464)) (node (lf 1044931881714614408) (lf 48934106603593) (lf 17114816731) (lf 647222))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 9224227824150620029098) (lf 7181475939) (lf 3522871)) (node (lf 29139004465157) (lf 55531042086981) (lf 16040960235) (lf 3441021)) (node (lf 53328528744465) (lf 1712335) (lf 1085497268139327664) (lf 10469531676)) (node (lf 90673421238057828838834188) (lf 5973286937) (lf 1148555360443678910) (lf 117660227125306))) (node (node (lf 112711552966797) (lf 11658900734477227884572) (lf 13134568226422339960868) (lf 3195211)) (node (lf 48929945346069) (lf 98530627489893313900199942) (lf 132507057873125) (lf 1105974)) (node (lf 1351717) (lf 6107603027) (lf 2056419) (lf 11543273516)) (node (lf 16040452263) (lf 15101288661) (lf 3293443) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 14362001487) (lf 1597573) (lf 1597573)) (lf 3557187619) (lf 1135026967093543068) (lf 3178773)) (node (lf 9731940489) (lf 17114325167) (lf 9076843046387410583718) (lf 3391845)) (node (lf 10478020867438799912972) (lf 8560262138234951729288) (lf 9298226494919463764140) (lf 16107044871)) (node (lf 10846928735012479320070) (lf 103367511405016791359471638) (lf 2056315) (lf 14227767348))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 34638307581975) (lf 9371950412022486253726) (lf 3309863)) (node (lf 15944596496403) (lf 680003) (lf 132506789404873) (lf 3252619)) (node (lf 14966595743) (lf 12249124497688531337228) (lf 8855513644349823500462) (lf 14227767320)) (node (lf 32438613270563) (lf 53332287348761) (lf 2072701) (lf 15033172022))) (node (node (node (lf 9739988966106397196292) (lf 126459138850916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 9224227823600260169882) (lf 15772459235) (lf 3309885)) (node (lf 83418980732527781374738436) (lf 97926681079912863791333380) (lf 16040943787) (lf 3383707)) (node (lf 15100813471) (lf 1712209) (lf 974899) (lf 13892812828)) (node (lf 8707709976289488486564) (lf 123709622493385) (lf 1040509) (lf 131953878499386))) (node (node (lf 647215) (lf 103916399599773) (lf 1044961022799544484) (lf 3195219)) (node (lf 10330573015638421438472) (lf 8486430125394151096454) (lf 130307900350637) (lf 1597575)) (node (lf 29140078338053) (lf 102157552558725185994768402) (lf 1859763) (lf 13892943916)) (node (lf 11879702701) (lf 14698586269) (lf 3449251) (lf 16912449603)))) (node (node (node (node (lf 1597587) (lf 15301640271) (lf 1597587) (lf 1597587)) (lf 3959840803) (lf 105785658228184424664121374) (lf 3490073)) (node (lf 14026940553) (lf 1144019321196232862) (lf 62129454243941) (lf 3539301)) (node (lf 10805813397) (lf 876635) (lf 69826572574823) (lf 17046683655)) (node (lf 1035923583015338118) (lf 9076798002144061571270) (lf 8523833403) (lf 15435874356))) (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 11437512780695877238806) (lf 15101321425) (lf 3424565)) (node (lf 46731190509587) (lf 1728707) (lf 16175145189) (lf 3449251)) (node (lf 12819095703) (lf 1679557) (lf 62129856946257) (lf 15435874328)) (node (lf 102815948431523) (lf 53332287332425) (lf 16980484285) (lf 16912449590))) (node (node (node (lf 900799099506311300) (lf 131956831289446) (lf 900799099506311300) (lf 900799099506311300)) (lf 68723570860085) (lf 1876069) (lf 3178821)) (node (lf 30238650343447) (lf 117111478853765) (lf 59930565189677) (lf 1105944)) (node (lf 15100813457) (lf 132505178579089) (lf 811091) (lf 125354795368476)) (node (lf 8707709976289488437388) (lf 1794139) (lf 1024113) (lf 647235))) (node (node (lf 1695889) (lf 16980091053) (lf 57731273482311) (lf 3473749)) (node (lf 10404368998033204142098) (lf 57729259970569) (lf 132507057823917) (lf 1105999)) (node (lf 10773348923200854310916) (lf 14430134419) (lf 1040503) (lf 125355869110316)) (node (lf 16174686383) (lf 15101239453) (lf 3547567) (lf 13422420040)))) (node (node (node (node (lf 2483101701) (lf 16107044943) (lf 2483101701) (lf 2483101701)) (lf 102266595197074) (lf 140202833862871) (lf 3277083)) (node (lf 1204243) (lf 1564849) (lf 62129454243913) (lf 3359083)) (node (lf 2080595991) (lf 1794253) (lf 140203907735787) (lf 426008)) (node (lf 1908903) (lf 9076798002144061472918) (lf 16980599019) (lf 12482723894))) (node (node (node (lf 1122439) (lf 131955757547606) (lf 1122439) (lf 1122439)) (lf 94905178124558541550665754) (lf 15101206689) (lf 3359031)) (node (lf 46731190542357) (lf 55530505183301) (lf 7449976939) (lf 3187075)) (node (lf 1318945) (lf 663631) (lf 1085498367919587536) (lf 94568469331996)) (node (lf 1053937981860438178) (lf 48933972287513) (lf 115457101795695841518534718) (lf 109963645616186))) (node (node (node (lf 42334217805837) (lf 139654083887216) (lf 42334217805837) (lf 42334217805837)) (lf 33538661785629) (lf 59930162274341) (lf 3227975)) (node (lf 118208171532435) (lf 7822338331541218279556) (lf 68727060930605) (lf 11543830572)) (node (lf 87650737709102135901454371) (lf 132506252353681) (lf 2056439) (lf 139648446742556)) (node (lf 7449600047) (lf 1794259) (lf 3162371) (lf 14362894422))) (node (node (lf 1695903) (lf 1564735) (lf 56631493189671) (lf 3490135)) (node (lf 120409073885339) (lf 99135754527527676485861384) (lf 139104127590605) (lf 14362001415)) (node (lf 15369347237) (lf 1531272257522515988) (lf 8523800631) (lf 139649520484396)) (node (lf 16174686381) (lf 16980287693) (lf 3227913) (lf 123158724870216))))) (node (node (node (node (node (lf 1106053) (lf 139651399532616) (lf 1106053) (lf 1106053)) (lf 16174686353) (lf 1008926177527169180) (lf 3293455)) (node (lf 2214731785) (lf 12819325103) (lf 9076870068535266394310) (lf 3318163)) (node (lf 10478020867438799962132) (lf 8560262142083443769540) (lf 9298240007368016167084) (lf 15301927012)) (node (lf 30239724199971) (lf 47834326425623) (lf 17114783959) (lf 13422362676))) (node (node (node (lf 78582687194285503361908741) (lf 17047347326) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11363464594523139899412) (lf 140202699579551) (lf 3309861)) (node (lf 10403111059) (lf 1597507) (lf 132506789404901) (lf 3482023)) (node (lf 10805829787) (lf 1925339) (lf 140203773485287) (lf 13422362648)) (node (lf 1400875) (lf 5973401685) (lf 17114816699) (lf 1695798))) (node (node (node (lf 13745036271621) (lf 131956428636256) (lf 13745036271621) (lf 13745036271621)) (lf 9224227824150620029082) (lf 7181492323) (lf 3359035)) (node (lf 46731190509573) (lf 46734412128261) (lf 15906726115) (lf 3473789)) (node (lf 10625756950164884652048) (lf 1695943) (lf 1007735) (lf 13087506460)) (node (lf 130303739125925) (lf 123709622509781) (lf 1148555360443547838) (lf 123157785346106))) (node (node (lf 918820095555379332) (lf 12685107373) (lf 1062977070778040516) (lf 3244363)) (node (lf 10330573015638421454868) (lf 98531217785703672605851654) (lf 139104396091627) (lf 12482723847)) (node (lf 29140078338083) (lf 5704933395) (lf 2056403) (lf 13087637548)) (node (lf 16040583343) (lf 16980386011) (lf 3326211) (lf 15436636262)))) (node (node (node (node (lf 1204359) (lf 14362992726) (lf 1204359) (lf 1204359)) (lf 3557187603) (lf 1135030265628426396) (lf 3162391)) (node (lf 10805715085) (lf 17114325151) (lf 9076870068535266164902) (lf 3424613)) (node (lf 88521223397517) (lf 8560262142083443769480) (lf 9298240007367613317292) (lf 16107233392)) (node (lf 10847144907794593103878) (lf 103367511432038939215052822) (lf 8389615723) (lf 14362001460))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 11437260579116744491030) (lf 1843297) (lf 3457325)) (node (lf 29138736029715) (lf 811075) (lf 16175145191) (lf 3375481)) (node (lf 10671579287) (lf 14027432133) (lf 9372026984762365821102) (lf 14362001432)) (node (lf 58827831877675) (lf 5973401673) (lf 8389615677) (lf 15301640246))) (node (node (node (lf 9740205138888510980100) (lf 131956697071716) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1548349) (lf 15369789603) (lf 3244351)) (node (lf 85771907383428) (lf 117111747322053) (lf 9224444023324234498218) (lf 3277185)) (node (lf 10805813393) (lf 53331750395977) (lf 1007715) (lf 116558702215196)) (node (lf 8707655931444491223180) (lf 123159866687700) (lf 8523849825) (lf 138550948364346))) (node (node (lf 9961593105864873607174) (lf 139100906021037) (lf 1062975421309026468) (lf 3375445)) (node (lf 32437673631771) (lf 8486466157489704943750) (lf 139104127639725) (lf 13422362631)) (node (lf 55528894341157) (lf 14430150867) (lf 1728691) (lf 116559775957036)) (node (lf 132503030849709) (lf 16980336797) (lf 3482023) (lf 16913031292)))) (node (node (node (node (lf 1597603) (lf 15302516836) (lf 1597603) (lf 1597603)) (lf 3959840787) (lf 105785658223678075989245982) (lf 3522841)) (node (lf 14027071633) (lf 1564861) (lf 7047274597) (lf 3359079)) (node (lf 6936696433977169445004) (lf 12175328519692063703106) (lf 61030076833839) (lf 17046757502)) (node (lf 1368229) (lf 8191327264458147414166) (lf 8255266875) (lf 16107044916))) (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 11437512784544503480342) (lf 15101321377) (lf 3473717)) (node (lf 46732801122323) (lf 1859779) (lf 15638241481) (lf 3473785)) (node (lf 14966579351) (lf 13758931085) (lf 132507192107241) (lf 16107044888)) (node (lf 129205167038635) (lf 6510288981) (lf 139105000063164) (lf 17046683702))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 33539064438813) (lf 57731139264581) (lf 3195205)) (node (lf 47832447000599) (lf 125907571875973) (lf 68726792478765) (lf 10469212167)) (node (lf 1008894837821505680) (lf 132506252353737) (lf 811059) (lf 126454307012636)) (node (lf 3154468903) (lf 6376087579) (lf 1024097) (lf 1597519))) (node (node (lf 1302663) (lf 16980091037) (lf 57731273482279) (lf 3490133)) (node (lf 10404369013426501148690) (lf 99135754527527676485877828) (lf 139104396091597) (lf 1695879)) (node (lf 11611185315) (lf 1744981) (lf 974951) (lf 126455380754476)) (node (lf 1450157) (lf 16980385997) (lf 3383707) (lf 13893173320)))) (node (node (node (node (lf 4630585349) (lf 16107823216) (lf 4630585349) (lf 4630585349)) (lf 33538661720085) (lf 123710025162911) (lf 3490077)) (node (lf 1543675923) (lf 1564833) (lf 7047274569) (lf 3441003)) (node (lf 4228112411) (lf 1925325) (lf 132507192090799) (lf 442392)) (node (lf 1351817) (lf 9076798001593970114710) (lf 16980599003) (lf 548918))) (node (node (node (lf 1237127) (lf 138552827412566) (lf 1237127) (lf 1237127)) (lf 94905178115550791936065562) (lf 1013431976446263456) (lf 3408183)) (node (lf 29138736029701) (lf 55531042054213) (lf 7449960547) (lf 3219847)) (node (lf 18144022470681) (lf 647239) (lf 1085498367919587504) (lf 10469408796)) (node (lf 1053944579064422562) (lf 5973385241) (lf 140204578824415) (lf 12482895930))) (node (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 68723570810925) (lf 13134568226422340206660) (lf 3342663)) (node (lf 86871553228934) (lf 8412670172895966150788) (lf 68726792429613) (lf 425991)) (node (lf 11476967587) (lf 8265082710607389065360) (lf 2023651) (lf 11543150636)) (node (lf 11745452199) (lf 2056411) (lf 3195139) (lf 15033172035))) (node (node (lf 1695919) (lf 34638576148527) (lf 108203214782563847118798918) (lf 3211615)) (node (lf 102815008776339) (lf 114912455614661) (lf 139104127590573) (lf 14362402902)) (node (lf 15369281669) (lf 12544182333624451366932) (lf 7986798679) (lf 442420)) (node (lf 132503030833297) (lf 14295867549) (lf 3162383) (lf 125357748158536))))) (node (node (node (node (node (lf 1204357) (lf 14227767375) (lf 1204357) (lf 1204357)) (lf 3691421747) (lf 1135030266031145116) (lf 3326223)) (node (lf 5435957257) (lf 12819325087) (lf 9076870068535266394278) (lf 3490145)) (node (lf 10478020867438799962124) (lf 7969930299079227113608) (lf 8855504637150434525356) (lf 15435874311)) (node (lf 56628540137507) (lf 103367511432038939215151174) (lf 16577781975) (lf 647220))) (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 1387141674136010772) (lf 8265145767599913156766) (lf 3211559)) (node (lf 12013723795) (lf 565315) (lf 128108608659657) (lf 3359091)) (node (lf 10805829783) (lf 1053962173398220994) (lf 140203773485231) (lf 647192)) (node (lf 32438747504683) (lf 48934106603545) (lf 16846250171) (lf 14227767350))) (node (node (node (lf 40133852209157) (lf 138553498501216) (lf 40133852209157) (lf 40133852209157)) (lf 9224227824150619963546) (lf 6913024035) (lf 3440955)) (node (lf 46732801187861) (lf 55531042021381) (lf 16846266603) (lf 3539325)) (node (lf 10805829789) (lf 1827023) (lf 974947) (lf 109961632350236)) (node (lf 130304812884109) (lf 119311441764553) (lf 1148555359906676926) (lf 125356808634426))) (node (node (lf 918828892453707908) (lf 12685107357) (lf 1062977070778040484) (lf 3342667)) (node (lf 10330573011789929414664) (lf 127008023060679) (lf 132507057873069) (lf 12483354682)) (node (lf 55528357404707) (lf 6107619411) (lf 2056371) (lf 109962706092076)) (node (lf 8781505959783715651750) (lf 15101288605) (lf 3350935) (lf 16107044931)))) (node (node (node (node (lf 1335431) (lf 15033172047) (lf 1335431) (lf 1335431)) (lf 3959873587) (lf 1826911) (lf 3375385)) (node (lf 14026940557) (lf 140200551866543) (lf 9076870067985174806694) (lf 3457381)) (node (lf 10805813403) (lf 8560262142083443753096) (lf 1957999) (lf 16912449543)) (node (lf 15503515811) (lf 122610110881991) (lf 8389615707) (lf 15033172020))) (node (node (node (lf 13221798021) (lf 131955623329876) (lf 13221798021) (lf 13221798021)) (lf 11437512784544503578662) (lf 12986944728738332016672) (lf 3375413)) (node (lf 46730922074131) (lf 1614019) (lf 15638257865) (lf 3408249)) (node (lf 12819095707) (lf 1712333) (lf 9372022478413690945710) (lf 15033171992)) (node (lf 102816082665643) (lf 48934106505241) (lf 1711436586065690684) (lf 15435874358))) (node (node (node (lf 13490004101) (lf 138553766936676) (lf 13490004101) (lf 13490004101)) (lf 33539064504365) (lf 15772475619) (lf 3277119)) (node (lf 1237015) (lf 125907840344261) (lf 1941613) (lf 3342721)) (node (lf 123705863938193) (lf 132505178579145) (lf 1007699) (lf 117658213859356)) (node (lf 8707709976289488486540) (lf 119311374647496) (lf 1040497) (lf 139650460008506))) (node (node (lf 1302673) (lf 139100906021021) (lf 1062977070777794724) (lf 3391829)) (node (lf 32437539397651) (lf 1646665) (lf 139104396091621) (lf 13422878792)) (node (lf 55528357404677) (lf 14295916691) (lf 1126035161941164210) (lf 117659287601196)) (node (lf 1450159) (lf 15101239501) (lf 3514795) (lf 17046683715)))) (node (node (node (node (lf 873787397950718084) (lf 15435874383) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550824099) (lf 123710025195735) (lf 3195163)) (node (lf 14027202705) (lf 12819341489) (lf 57731273498697) (lf 3408231)) (node (lf 1302559) (lf 1695949) (lf 110621361578709332567638062) (lf 10469212184)) (node (lf 11208532105) (lf 9076798002144061571222) (lf 8255135803) (lf 16912449588))) (node (node (node (lf 319495) (lf 125358687682646) (lf 319495) (lf 319495)) (lf 1531963) (lf 123710025113761) (lf 3506485)) (node (lf 15944596496389) (lf 1613893) (lf 16175145161) (lf 3506553)) (node (lf 14966841503) (lf 1941709) (lf 132507192107217) (lf 16912449560)) (node (lf 102816082649251) (lf 53332287332377) (lf 2089087) (lf 12482797626))) (node (node (node (lf 24740957921293) (lf 139653412798566) (lf 24740957921293) (lf 24740957921293)) (lf 68723570860077) (lf 57731139264549) (lf 3227973)) (node (lf 47832446984211) (lf 125908377247941) (lf 62129722662989) (lf 10470088732)) (node (lf 2617548835) (lf 123709085524113) (lf 679987) (lf 131951865233436)) (node (lf 4228243495) (lf 6107586587) (lf 925793) (lf 14227767363))) (node (node (lf 1433735) (lf 139100905906333) (lf 61029942616103) (lf 3539285)) (node (lf 102815008792731) (lf 99135754527523827993837576) (lf 139104396091565) (lf 14227767303)) (node (lf 15369281699) (lf 46734814781461) (lf 974935) (lf 131952938975276)) (node (lf 16174686381) (lf 15101173917) (lf 3178761) (lf 116561655005256)))) (node (node (node (node (lf 2483200005) (lf 16912449615) (lf 2483200005) (lf 2483200005)) (lf 1387141674136125476) (lf 140202833862815) (lf 3522845)) (node (lf 1812127763) (lf 1548465) (lf 7584161893) (lf 3244399)) (node (lf 4228112407) (lf 1794255) (lf 140203907735783) (lf 12482723864)) (node (lf 1908901) (lf 1777753) (lf 16980598971) (lf 1597494))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 94905178124557991190806554) (lf 1859683) (lf 3424567)) (node (lf 46730922074117) (lf 46734143692805) (lf 8255299691) (lf 3391869)) (node (lf 18143888220177) (lf 778319) (lf 1085498367919390896) (lf 10469425180)) (node (lf 1417261) (lf 6510288969) (lf 140203773386943) (lf 13893058618))) (node (node (lf 112711552868493) (lf 68723570810909) (lf 13134568226422340206628) (lf 3457353)) (node (lf 117657878806662) (lf 1630279) (lf 59930162339885) (lf 1105972)) (node (lf 12013838499) (lf 1728595) (lf 2023635) (lf 11543167020)) (node (lf 12819226795) (lf 1794203) (lf 3227907) (lf 15033983072))) (node (node (lf 927837191354318982) (lf 34638576148511) (lf 108203214782563847118798886) (lf 3244383)) (node (lf 120409073868947) (lf 119310502125765) (lf 130307497500845) (lf 15033171975)) (node (lf 125905692565637) (lf 1531272257522401300) (lf 7986798647) (lf 12482723892)) (node (lf 1450129) (lf 16980287645) (lf 3211535) (lf 126457259802696))))) (node (node (node (node (node (lf 1335429) (lf 14228774996) (lf 1335429) (lf 1335429)) (lf 3959857203) (lf 1135030266031079580) (lf 3358995)) (node (lf 5436088337) (lf 17114325179) (lf 8781695141208057757862) (lf 3514795)) (node (lf 10478020865789331144716) (lf 8560226109437932765320) (lf 9298240007368015970476) (lf 15436144742)) (node (lf 56628540203047) (lf 103367511432038939215151126) (lf 206716105719896) (lf 1695796))) (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 30239992635415) (lf 9371954918371161129118) (lf 3227943)) (node (lf 1220629) (lf 581699) (lf 15638257893) (lf 3539315)) (node (lf 12819112095) (lf 7315497029) (lf 140203773452463) (lf 1695768)) (node (lf 58827026571307) (lf 6510288983) (lf 16846119099) (lf 14362001462))) (node (node (node (lf 40133852274697) (lf 139653010145376) (lf 40133852274697) (lf 40133852274697)) (lf 9224218816401005428890) (lf 15504023779) (lf 3244349)) (node (lf 46732801122309) (lf 97926090784102505085681668) (lf 15906726059) (lf 3359103)) (node (lf 123705863954589) (lf 1958095) (lf 974931) (lf 10469629980)) (node (lf 6936768500368374268044) (lf 123709622509769) (lf 1148553160883421374) (lf 126456320278586))) (node (node (lf 647185) (lf 16980091067) (lf 8707908163813707907236) (lf 3457357)) (node (lf 10330573015638421454856) (lf 7896134315035445444742) (lf 139104127639781) (lf 1105987)) (node (lf 55528894275619) (lf 5839151123) (lf 1859795) (lf 11543371820)) (node (lf 11879702701) (lf 16980336853) (lf 3416479) (lf 16107724912)))) (node (node (node (node (lf 1335443) (lf 15034081376) (lf 1335443) (lf 1335443)) (lf 3691405331) (lf 105784551419033653416149022) (lf 3408153)) (node (lf 10805715081) (lf 140200551866527) (lf 1908841) (lf 3506533)) (node (lf 10537361549) (lf 876611) (lf 62129856929895) (lf 16912539772)) (node (lf 15503581351) (lf 135804653084887) (lf 8389615675) (lf 15301640244))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 11437512784544503578646) (lf 15101321433) (lf 3391797)) (node (lf 29139004465171) (lf 1630403) (lf 132506789388489) (lf 3424633)) (node (lf 14966579355) (lf 15906513101) (lf 1974385) (lf 15301640216)) (node (lf 129204361732267) (lf 5973401625) (lf 139105067180221) (lf 16107044918))) (node (node (node (lf 13490069641) (lf 139653278580836) (lf 13490069641) (lf 13490069641)) (lf 33539064504349) (lf 15504007331) (lf 3547567)) (node (lf 30238247673875) (lf 125908377215173) (lf 62129722712165) (lf 196615)) (node (lf 15100813469) (lf 132506252353741) (lf 1007667) (lf 123155772080156)) (node (lf 8707709974640019669132) (lf 123159866671304) (lf 1040481) (lf 13423370312))) (node (node (lf 1433745) (lf 12684992669) (lf 1892455) (lf 3424597)) (node (lf 50031738724379) (lf 57729259986953) (lf 132507057823949) (lf 647175)) (node (lf 55528894275589) (lf 14698602707) (lf 2023543) (lf 123156845821996)) (node (lf 16174686383) (lf 16980386005) (lf 3522821) (lf 17047249022)))) (node (node (node (node (lf 1089541) (lf 15436734566) (lf 1089541) (lf 1089541)) (lf 12550824083) (lf 140202833862875) (lf 3244315)) (node (lf 7674638256168252833928) (lf 12819341473) (lf 7584161895) (lf 3539303)) (node (lf 4228128799) (lf 1679555) (lf 132507192090855) (lf 11543085080)) (node (lf 1450151) (lf 9076770979996205891734) (lf 17114833147) (lf 17046683700))) (node (node (node (lf 581639) (lf 126458199326806) (lf 581639) (lf 581639)) (lf 94905178124558541550665770) (lf 15101272273) (lf 3522869)) (node (lf 29139004497941) (lf 46734412161093) (lf 1925227) (lf 3539321)) (node (lf 8191210140627843104918) (lf 1679501) (lf 132507192107185) (lf 17046683672)) (node (lf 837765199746654370) (lf 5973385289) (lf 8523604031) (lf 13087752250))) (node (node (node (lf 24740957888517) (lf 138554572243056) (lf 24740957888517) (lf 24740957888517)) (lf 68723570860061) (lf 59930430971973) (lf 3211591)) (node (lf 84023517546408279781031942) (lf 125908377182341) (lf 62129722662957) (lf 11543085063)) (node (lf 2886000675) (lf 132505178546321) (lf 13651140118577370775602) (lf 138548935098396)) (node (lf 7449468967) (lf 1827035) (lf 1729451534465237088) (lf 14228676692))) (node (node (lf 1433759) (lf 1135011022429847708) (lf 57731273252903) (lf 3359063)) (node (lf 102814874558611) (lf 99135754527527676485877768) (lf 132507057627309) (lf 14228185172)) (node (lf 11611185285) (lf 1531272257522516036) (lf 974903) (lf 138550008840236)) (node (lf 11879686289) (lf 16980385949) (lf 3211529) (lf 117661166649416)))) (node (node (node (node (lf 4630683653) (lf 16913129596) (lf 4630683653) (lf 4630683653)) (lf 1387141674136125460) (lf 140202699612375) (lf 3178785)) (node (lf 82814444134824463330082835) (lf 1548449) (lf 7047258185) (lf 3285391)) (node (lf 6375596055) (lf 1925327) (lf 132507192058031) (lf 548888)) (node (lf 1908873) (lf 53332287348821) (lf 17114816747) (lf 13422362678))) (node (node (node (lf 1630343) (lf 125359358771296) (lf 1630343) (lf 1630343)) (lf 7010609527555859234970) (lf 6913040483) (lf 3506487)) (node (lf 46732801155093) (lf 55530236715013) (lf 109412288176133265261609002) (lf 3416479)) (node (lf 53328528777241) (lf 909391) (lf 1085498367650955440) (lf 102265050841116)) (node (lf 59926403915789) (lf 6510288921) (lf 1148555360443678942) (lf 116560715481146))) (node (node (lf 95118293049477) (lf 68723570745373) (lf 13134550210374361710628) (lf 3490121)) (node (lf 18143619768341) (lf 56630687899719) (lf 68726792233005) (lf 442375)) (node (lf 11476983971) (lf 5839167571) (lf 2023603) (lf 102266124582956)) (node (lf 16040452267) (lf 14967070875) (lf 3252619) (lf 15301640259))) (node (node (lf 1187857) (lf 69823216705591) (lf 108203214755541699262988326) (lf 3277151)) (node (lf 981871590655615122) (lf 119311039013063) (lf 139104127393965) (lf 15033491552)) (node (lf 1026915284114751620) (lf 972894631594852500) (lf 7986667575) (lf 548916)) (node (lf 1974449) (lf 16980222109) (lf 3244303) (lf 131954818023496))))))
set_option maxRecDepth 524288 in
private def p2424422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4c03240dd882e052414585c305420f742af8277026e092406e800f0371258628e85810a7e252c145841d0b8d257e46d874f10f625941e382fd0eae17443aa83530b921d6424787490e861b544b085190b3e0bac29f85811296257614585c085fb21ec46d874f12ca0f1c24787490e861b544b3896105fe0bf4175844d12ba257c3aa849d0ea2139c231496791b61d3c3a48743110d259643d88db0e9e123c3a4874312ce1d5424e84970ea21d4c4b285d10b9a1d5c3ac888712d3165c223852309ce12142e084cb08ca06340c7828702f206da4b3c96910f6236c3a7835303fe259a4b5c51912bd259e24787490e861b5429f85410982259c3a982eb09261d4427784ed064a1d5c20a85c908761d640a48151123125a643d88db0e9e123c3a487430daa25844b48753092e124c3aa875106a60c0c18582cd009e0c9446e81ff0a8213b43ab85c90eb2148420b807d029210ea4b4c96110f6236c3a7848f12d20d4c46e89678e921d0c28e87590b92259a4b4c8db0e9e1d243a187550ba2259e443875692c321ec46d874f091e25841a98755093a125c3a88753088e257424189658b02256a4b0c87b091e25843a9849709261d543a884e112c707fc2a0496190f6123c226895d090616043ac85cd0b921d543ab895f89c614e24aec5170a461d544adc5cd0eb1256628b844d0905255e0ba846492ab13844a9c44908c5236e2ea875511b624b24a7c5610b81236e46d8597129d236e43d88db129f173c3ac48db891e1d243a186d511b6147429085190ea6124c24d87510e8a07fc27687150b661504446824b04ce0cb41ab874b0e7e1cec192807d017e081c1eb828b043e170c31a855b0b0617b4231874d0ce60ad447948db891e253c2e085810ea6124c46d8750929f123c3a486d505120a2c03e894b0a7614fc27683570ea2127c3a2487b90f615dc39e49178b2e245a43dc58710f61d642e785c90e9e253c3ab4951896a15024a7c94f07de1d2a4a7c3bb0e2921ee2c3887b0e9a0ebc38a494b840607c403e487b8e921d0c36a858310f61d3c1d985d50ba60ef43a587550eae1d142cb894b08462234271851911aa170414a82890a7a25361ab807c9297165c2c187490e8616fc28c888c90f7160c1ce87490daa106443d87550ba21d5c2cb85bf0b86078c145807d02a210ec1aa83ef129521ee1ce87490e861b544a688690b7e170c290828b10f601f24a6c3ed0e2a0eec3a5494b8e960edc3a24949887e11724a3c22f045a03540c38185112d251617584ad05cd159e17289150ace122225cc4b90976116a4a1c35f070d0bd617a808505e5250605f83b9043e15541bd493f8b2208da44ac895043907be29081ef0a7d24f6360866f8d6219ba49dc57904fe08ba491c1ad124524e61678462926f0b941cd46618cc20c4a49ac41d0b85186e2f6861a851f0a34147807c92671064498c5830b85248e07a807c850b06c4123412785060a12091c1230486091c0938922925f079c03e492d8ba61d5a495c5990b360c92494c289051601f2493c8b906f5249610b82150029248e0ee807c9243111c231491f89da119248ec1f509ea150248dc449110d2466290807c922f14742e0491585ca16141cb49078d66224c48349138b9a1cda488c5590485243e2e887328d871a8c361490d859e11a2485c8c5044124261028220920f10fc249845e920b0ab41578308850b0a1403e49038d1a1a8c338461d8be21872480c5d3105d18ae351862a90e721cc34448ff83da01f247ec6bf0d1123ee2e9879491d30ecc47488ea91f30a1c2e148f789ea16ca47ac30b06120cac16d48f387460d7c1bd48f189e207e4477c3530a8123b62c1839491d70ecc1be46158d761852474c8e30b0d239e0f981ff0ee9239627d85b291c7222435647d78fae0052345c6b10d1523863db86e50029237e0ff853a91bb07fc29f48db83fe13b429d460b8d72182a46cc12f01fd235e03583130bfa1aec33048d58b2e16ca342c6870d09234e1b583968c8317c432046c78d921b1a468c6b10d5d233e22384a7090904ae44e86aa814704ac05180da919b0dac1ca463d8d6218f2465c4f103f60744046854091930fd41f28324918f0ebc3fb48c58be218da461c36b072123061188477071122fe07288bd8c5e22ee35f860e9173228c31a48b78d4a155a45ac06b009617ec35c85f48c0b016c0e845e580d6179430248b380b6025a458c25b115f05ac10e48ad82be0642455c14902a201f2454c6370b0e17c435b48a7840e16b410f88a590f21b02451c5ed0ce52286103821e82b707440e6815b03751af635f86bc913f226c355489d8d921a4a44dc6c90c712266084810300ae03b40758897800201ac2ed86bb0bf9177e00085dd8bbe177244ac63311271a8c346489186de0e6a447c205043d22361f383f90649222e066822e91131afc336488787c60fcc19248858582220e00083130bba1aa43314881899a123c43fc5ad0d7a179c43ec6ad0b0d21ee1ac8151087521e62f4863090ef0d64100853e8bc700042f285e290eb02440d048738d7e1ab2438c6ad10df1afc317486d83ea14ea435c5d3100121a62cf85a10649219e137814f054121963dc87c50f7e0aec1bb486387d60ffc192486190c20e9c1de87f690c320cc1d587f890bf0e9c1df872a90bb217442484971095217624e849310a1) (q (ReplayFast.packedGroup 6 0x193c38a8637018a136206ec71b040a15dc39386d10e4207fc0de80dd00de054415085c50876147428c839d03de150419a8869064a14242e183e507ba157c2c18277079a092402781b9115a05d40d045c78e4e1c8420c83d70e560e8c0f785410a7e0cd428c832483df123c258897102d61cba06ec1ff01ba0f5c20e807d0a4207bc29e819911b6079206ec0dd0b8b171c2ac85c481bb07fc2908519115601f415080dd0b4621a41fa827681bb22ac21d81ff0b86160c1e684b50a820cd419283e501b927661a0835906a60d3c21887210da21c8c43489290b8a170c28e85190b061cc4192872b09360f9438a80c5076e261a4ebc4b113ab13844e9c44908c927362e989cc93a30d1c1a0853e939f0d7c1c44317862e0c8420049cd86261cb24e5c07d0a4214ec29e84af065a0d6a205c5d110851016205831908090c4e1dd80bf0626096c33185d30ba2210c4e0821f040a1ea24e0c5c9108e203c37f87dd06e616a431786310c6a1afc35886870d5a1b04339858706f2123c2a6835f0b5a20cc26685831382271419688690b8616fc144828b0a3a01f4420835711e61fe24e0c41f084610044a5832d0a81198e2a4854713550c4e05f83bb04b6136431786310c6a1afc35886870c1e1ab4360867306fa0de41ae85470a9a0d7c1b085870b5a17442e4848f099a136c26f84d30626208c3898859107a1954218841b138119561dd80bf0c6a1a1c339837906be20f431786bf0d5a151c2c3848f06ba0df430786551006126c178885501ca07fc2c280cd0a8210dc1ca465586a626f2189c48f017e0eec15289c31392206442588390626160c33186a90caa272c16487ff00360f1c07280cd0729272e24782b50936248442849bd8c5e1afc35683bb017e18d4343867306f2151c2c3848f078e26f24e4c48f1392258c2c1834106a60d3c21b8395072200ec15782e910d214742df49c9891e20d43ec86fb101627141a982e70fee126c41b89c7888e26c24e2c48f12c5270e1a284310832107437d88391383252c2a044d984b6087c11288a10a92153c2aa820502c205ac49e8379099a136433686bf0d5a161c2e4848f0f5e258c1a08359069e10c43d989bf138216fc2e18521050e0a2c372807c9383156c23287aa937f168c3db8868937b10ec09c80bf0c5e18d435f86870c1e19cc4ce837d00820ad418649bb899206e24dcc17b08c926de0b981b1038d176635c85d9000126d635486549367033c07245f98d5217e2471c8e306ed26c62c0851d090526be2b182b10b660f6446d49ad86be26ae10f89a991720de24d3c33700c519963328312934b0ed405f89a381d222f410f49a1840a08c24cfc0b7049e087a180c39506020e6a4cec0bf01d11a362a785530b5a1a3422e499b8886111444149998a9a0de24cbc20512c9265606880cf112d228612888a092ff0aec4bf4993844226462aa8378927b16b449e8378931f034c2bf822e925f0b7c23f46c383ee24ba346c6c30d1922362cb88230b321fbc111888d106117c62f886128bfb17f4035498d887e11ea4b8c9710b0d262e1a685409313227c2c349878aea0d7c2c388e306f126162518464930715dc3d949818aa20dda45dc8bb0cd925fe21f845a925702fc1bc4863818a0ec61d885e68bdb103421645e785760df2295c17908c9114e15a837c8447165c3f788230b32218c2cb87970b3a1f3410387ef104624ac2b08759049e031410f862f0c6a179c2f686ad0ce6114c42a822310060edc29585870a8e0dec15a82bb109e13e425384628a57165c3f7882312561584247849f0942213c42c84f908c60cac4b142238b2e1cdc2ce85970f9a093c0628207044620f410f862f0bce183c25683bb05ca165c3f78823125616642b085590912120c0f0852b069a0cc41818307078e0104423813f01d1114e2cb87970b3a1f343ac824f018a081c10f862f0bce1ab43f78823125615842b988f310061cdc1dd8587091e125c2498859109e13cc22948f38ae60edc2f9c49b0b0d114e16684628447165c3f788230b32088c062897e8447165c2cc859d0f9a1fbc411892b13020e8c2ba820708a613cc27c84ff10b2213c3bc849d02d622a411144538b2e16743e682070b3226041af83a30aea16242b0821f0c5a18bc31a85f30bce17b435286ad0ce6155c2c388f308a6123c15a8463109d260641187ef049e25fe431875892fb01840e8415f83b6057c0dd46118d0e18422f5c2d308d117a631886330bd217ac360868d12f716b42a5845c92af111c253895692f3111c2c282e5094a12224bbc577077a161a4bac871043d25ce2d98331125525c6438821c92df1b2433b496584b6087246dc335098e0c92326c5a30abe16041208243036604bc29485c48c13180434f864c8193000406485d90d721822443c447059e1294234487b82f60b5c23442fd8daa1d0c3a4887b091e236c3a782fd0e8a12843aa849b0ea6127c3a8844712ca0d3c4b687590b9207fc3ab84ed0a76145c443496d8a3a160443484830b7e10641734967883216fa4b2c87b05fa1d1424d8753093e1d44250875511b61d3c24787490daa07fc4b085410eb213b44afc5c90ead0bf646d874f10f6123c3a487430daa25941e382fd0eae17442e487550eb20d4c4af89610ea60bac249875103fe07bc478854109de0c9443480dd00fa05440278097060e) (ReplayFast.packedGroup 6 0x18d427886bf0d0e1ab4339858711e60df424788b310a901c60a7810f080a0d1c1a0807100f61e8c3de881b104607bc2bb858f04a207e44e888810a79101632a84050dda1f3c3ff8457100519563ce86e10f5e1ecc22bc8c903f2236c4338359125110160f982050aee0edc08784570dd21b9438587131192163c128859f0809115e1378867076e043c32a87c90fce1ccc42c8251119202fc494845700b6212c274817903a119564338925126a1954494835911b5195610287370f9a02fc128821f08ae19544278431129f12c42a0493584de23243f789290512016c0ad49258202139427888c90cee1f843908251017e115a087c10f068e0d144118923850e1712087c14f021e07e40f481f70e160e6442c410f84de219c143871310b21fbc46484e5021d22ce15a8312880b146427288db0a7610c424785c50b7e161c13c855b0d56132c36481a30c8608da1ccc28704c60e644f7410f919206cc2d281cd04d2043a086c0dd021a174c3b741118b460a1c13281f1129603d411f82430abe08544dd85c0821b10e430f83730b52174c2e885c90dfe1ea442188470aee07e439680bf021a1f0c12889c111410436202826f050e0a840a5811102191ae628e853a8bf717ec035461f876e0ecc3fc45fb8bf61ae430f469f8b0a233a326c4f102f211b2304c50d0a750c160cf83048abb148c2e043998b46193449a4393872615741cc46018b0a0b941cc4409862a0c7420445658502182403542458d3e1802089c51d129e26c2086c40504de26f4089810d028a01f40d6823f848a159411f468983f2052c45944018ae2260a18bc3b30d11044e18b8405124a044c19a8400822726f418b8405124a100419b811312460732492c3dd1396044c02f892493970f6c1ee8242937b0c5418e8400923315d42bb87a691670d5c459488b93b6279216dc2ad05b51ede1318693850e0a8233bc7b711921cfa31cc4a90a3a14fa21cc0dd06e616a42e985d10b9210e43ae87af0f661e7437087a30f5207e444585ab06a6236c3d5867711921e9c39e857506be0e8c06283790cda1afc35686390952258231cc7ad08ab124c2c344398b9217442e980dd040a10e43bc87630db21da43b787750b5619dc3b6835f074611544f4873888ab0d4c3b486d90ec60f94464851908aa184e10189cc88ab1da43b189bc887317242e983730b5210e40fc8455080a1bfc407884704de184c1968357080224a41eb82a10b8a051448c46138b520dcc20285d30c7220fc309868987761cb2309c5d303f2172442389cb0aee161c35586b70d5a1b2432786bf0d26184c34484b503f2272c137880f0dfe150429f84cd0a1a1474420843f08f6116c16e82b5060e0104027872d133a24a44f8c1390541272e24784930a7e147442044558c7217244e58455109e27c42e483e50eb21a941dd873693e31fbc1a981f9137911564e58455073a0e8c4f983530b5627c421d84190fb127ce1dd86d093e307e41a985ab08760f5c4de445583f20d4c46d8639040a11543f08703102616ac33b883506be23243a889e984ba279e06289aa88ab07e41a988db0d4a272c22a86e911921b524e5c1f9096a274222ac6a503f20d4c2d584550e86219c494805b10d3013c04b44558b561a9433b886908aa02fc4e583e50e29272e1a989bd896a279246dc51909ca14f2434c353096a27a43a646a584ba031422b4677878e236a22bc2050aee087c31786310c6a1afc35886870d5a1b04339858706f20df42a684570b5916ae2198151115624a429085c4887318e42e485d10ba62164421881b0fce1c2c42589e70b56115441c83c711b610e44de45ab8ba202fc399445586be08142bb898706f219ac33986c90d0e1a9431a8221043e11542d585568c7317242e885d306e616a444588591086206c3f3870b13ce18e421c843708620cb41aa89cb11b621a449484cd09d220e42e185c5064a0d7c2af858107ba0f94294875503be09740628249127a163c3e446398b5217441b985d30b92222c4f38709103208142bb82ed137a20e41af8733017e034c1bc866b0cda19cc36486bf0d0e18e433b860f0c6a263c118894301c6039411081d50242006404188b493df24a403e81e9054126f62e8870b0fce206c2e988430b9221641028419078e236c0a787330eaa02fc4de825d043d279e1dd873293971c2c3f3881b08620cb41aa88691252170c2ad84b30a55222e0fc84f1095e15044e888f106ae101437f88471252272c13781450541119e13c888a821f017c0878925048d0dd62a8837508bd0c4e0bc844708cd037618980dd13cd27b61af837893d7143429f49e987ca27924f3c5c90e6d279629f8541066a130419249e38ba2172442c49e1892e12843fe49df86620cb418148db8b06106421d832d06aa21a446d468d84ca1cf22f4c68d0bd208724ecc51d13b225824b6c51d0b02128c2238485136200f4157834312c20d3c4b649dd886210744a5853c93b30d6421889d893b70ab4157830293b324a42e249cd929624a420e85c491ff07f447f490f8ba220e246dc9290b85037606e8313121d171e2e887ae89b325bc35541ef873a0e8c21d83450832107437d807c81bb273418989d903fe096c1b985a90e421b44393871b0aee08142e380dd050e0a2438e88ab0b1e10ec1ce81ef0a8214fc26683350a3216b419286c507ca))) (q (ReplayFast.packedGroup 6 0xaec22f46538bc2194c15349a986be0ed44d448c78012231a0acc1a9088a05624cec3a513d9027e1b180cf013d266e3b4877509e624d60048934932b0044334499186c60de24c3c013002200243434969817e087a49ac01100261982488c01300221a6a463c01300222382459c013002219e2364c0130d91225e4c786bb04f210342e147ef834a225a15ec2bd06f91fae31f8607071115e62bc822c8fcf160429184828fc706c430b80128fc31a9c1df869a8fbb217c41983af0e591bce10286f3043e21bc31d47d98e6e0f0440147d78fae231c39147d787560f0439547d38f9e1cb41e087f88f9f0efc1de87228f3b0e4c1ca858505c51e0610b821506411d8e104820b0bbd1d0e2d386d504851c4e2d1824083d3098c0f481f70e251c862af89108e27049c03e80f5047d1bde10a82468de7081411746e9840a08b2243c4870ab6122a36ac0fd06411b2600886a880f3129c4b4407380e601e235dc57f1165005638580148d4f1bfc35346a38e1e1a8a34dc6d10d351a6637086988d0f1b7434346a98dee1f5a341c6fb0d051a0638386808cf31b5433c46698e0619a2333c7130ccd198636c86608cbf1bb432f465d868624d2192c6f306490bae378865c855f00fc15742a38dce0a8a0edc03d03b50ba61a182ea85cf0d0c17342e386860ba2153c33b054d0b8619d82e0854f0a9c17142e1854e0b82192c6e90649004e009832480130024192401180220c9200ac7e700291a9e3ee80148d471fac00a469b8e42005234cc79d00291a1e3c080148d071f6400a46818fc6005233cc743002919a63f080148ccf1fbc00a46618ec6005232fc7cf002919763e9801486430c8400a42af855e0052151c2a300290ac61588014855b0ab400a42b385660052035c68300d5000634180008cb31a0c34046278d52189a329c6a90cb10da635d83688c9f1aec33045db8d76176a310c6bb0ca5008e32780228c0f1a1c33c46038d0e197a194c6a3065117fe351865c8bdf1b242f741598d92056204fc6c9013d155e3538556897f1a6c25f45ef8d3212fa1b4c66906d10ca6333832882b318840ac409f8c0e027a035c60300d517862ff806a804717bc01140018bc200024a3c57b128d22661298898928b0d144ee407b928a01ea445c9d11115260e019899492d316044b449738556266a482c3a3130d048e156897280f301e409148f5920a23d245ac031116922ce1d288b292930eec4ce491b8566246a2b3c5850acd25160fc87b68627129c18946778f7a19da49dc493129124d6157894491e3083449d48ad895e23c20c4c0350311062e01a818a86d30aa41b44515867e1452164c2a50591104e19e8412881f0cf42074411867a1042163c2a5058d012e018804a809300c402442e3806e0b8a170c03705c1035e01980d685b30ab416c4051807201421adc34106b5036e01d80da83b7076c4564529868e14a20c8c03d0321109e1a2842688530d142144425868a1092175c2af05d50b9e15782e68a5b0d1c29642e9855e0ba2492c1df1375028e01d80a291b710fc23e48c98f8e126c3dc48b78b0a0b9424148b386be034c1c34245848a01aa455c18f03c9176e2ed800091031acc44984608c871b2432148658aa6117235fc6c9116d1ac60fd81eb00f91a960d882408c2f169412045dd81e200042ee86168d270e8c1dd872a8ce70d7c41c466d8c6e161a331c3db07ae170a31bc6b70d5a193c35f86370cda19564c8821e8c630cd419b81cc8c5f148429e4457899a1ae221cc5190b8110161968111866a14f2086c5d310850376278846c80e3037421c810d00e21d743b28205076e044439c825d018a1a942e485d1043e1dc43bc87750c5e25b435f86550ee504462e8811083df169426084c703de1702088c10d01ba01c43b48763119210e43b283b70eba15dc36c83730eea04443af82510b921de428c840513ba1714494820306b214f2202c765099a13843b884050813127c2c3411181ba01c408687750ed2053c36c807b021f17243bc407b84ca04443494071821a10e41b985a90ba21724038840900f61e7c37087af0f661cf42d581f904ba03143db8799040e0edc3708663043e18bc35f86ad11e6161c3d6848f13b101ee2bb8205021e0e6403d87c90ffe1d542c783b7018a1a9410f884b0c5e18c431a86bf0d621a1c35686c10ce623cc2c385ad06fa214424784cd116501ee0878399040a01ec3dc87451006163c062821f0c5e18c431a86bf0d621a1c35686c10ce616b4266845707761c8a22bc0c50aee1a942c38379091e0d741af89c3139101ee1cc8205076e01ec22b86d5018a1a9410f87030c5e25b435f86550e0d115e2d4837308120e641db82050aee115c432858711e60bf4247849f018a276410f88490c6a05e42368687056a19cc1be4865840a1adc3278637043e0314357c0bf0e29195635688f288af0edc1b984cd09e210142c388f3091e127c4ec8848880b1abc35686b10d7e1b0433685ad0a9a163c432439984ba094439f410f8b520dcc204810f03f207a40fb870b10b222ac1cc410f84c616a41b98409080a043c37688030b561a4a202c2630e16216414385a3054210cc45585c3035a07be2af8240821f098c2d48373081201ec14385a3054210cc0a485ab0b86002c2af89cb01fe090a03dc3b7040a15dc3ac825d018a1a9410f884f0c5e) (q (ReplayFast.packedGroup 6 0x29ce21f849108f91866122861911ae03c42c98238824713b409185b30ac211aa538c0bb008a03a2537c44d0a2e1232013c02705b529b606280b70e5122ce43786bd043a153c2d647498e9222ca52fc24b1355294e2ea85cd108d122e2c284ad05ca122a512c59d0b4e27f250ec4fb11a92246129823886430c8434182af0076160c4484029802600a24b0c0110012032a431c2050aee25c2014c01100120c9410c89da804b000c0128029012e24a2372c0c512091b8e1bd855108b5133e22c84cf06c20dea328c5490aa629b42c346138dc61f0c30983bf0e39184e51287cb0dc61f0c2ea87c903fe1b943e385730926218c25a85870d5a19443df80c514e618dc0b5824b0c261d7c27a89608ca328943e5865110de2872431c6e50f8e124c2b986e30f8628943e587b90b0e1adc35688c51112218c3df8651143b1e641028a250f96087410f816b018a1d7c3df8271143926fe27985408dcb1b8c3e185d50f9207fc2e787cd144a1f2c3de86e5095626fc35c87b909ea127c3cc875f147715dc102825914bd289637185d30f8526fe35c86390a3a0cbc1ab89be8dc71c745298a710dc628ec512858694d716045354a3b94a61ef451d46e38dc6294e53787ca9477123c24f8493093a1ee43e387c903fe294c477851709e60f8c46346e38e3a1b8c512c3bb14491b8e3568889016e29cc0b5816702de1d7c1388a1d0f7e1ef437187b50f760fcc1f1837906fa231c1b18361058228ea539c6ad11121adc4628225044219442aa83790f7d29c62bb879894df097433b49178b2e1f042c0891712960a244a646518496096450e875e858f176432882c694db21cc22e4a6b8a4e0a242e04a698cee1f2a533c6270bc129962c0891694c708742a9845e94c3059c2ef4a5f82d625c252ec4a3124129560a58a5494b7145c22688b694af145c226848492fb07d44be49f184f227c252ac14500f926fe2c089bf12521702529c3530a7d14ae22384f10a55253631c87c1129925864b085409497173c446461384961ef43728a4b14a61f2c2e985c90f861f3428c86130a7d294e1258a4d89c628ba525c3530f86173c2e987cd0f96271e2cb897589c616ca4b0c7bd069a231c4aec59b0b65182625a86089193128c4e347c18a3a16044ae46778ba61f0c2e887c90b921f343e08961099a1ef437281ff0f3215dc5258a4d0a3214744ba854106a61ee4464867692eb1e642bb8a528cef25d433b4a53891e12d433b89750f71293629e85c506b2107403e4a4b899a1ef4290853d0a7617141a784b10332105c3e281e5118e136c0d7875e92eb1c741e0877d0b0e081405b897492c313343de86e5051624a44a583590a7a14644b08a4d0f7d25863de83ed07c2231a3e0c5c90f9a17443e485d30f861ef437287c10f8e292c494835912c1292e2c0851d0f7a1b942e089bf069e258625589608f831b943de85d30f8617443e485c90f9a29343df846f14aa1f0452b87b905be0eac46485730b0e1aac356889b12de1af45298a5b081a292c1c24a5b8b921f342e282790f3216b438e854f131d294e52687bf14ae1b943de85d30f8617443e485c90f9a11bc52a87c10f720b7c46485730a1a294a506c7bd1419296649d88730b0d295e2e887c90ba61f0c1a98a4d0f7e0f2437287bd0b921f341f085ab087610744a584b5111529562c184190786230c17183530b5610ea529c6ab0d5a227435e847b0a9616b2528c04f060d293e35588f2949b01c43be4a4b8a9a16b245fc3a501a6081405f88bf12d1292616f838a948f19ec2084a458266036a521c41907220e4c2b1837101b604c42e14a418aaa0e2251fc0a90bbd28f6223844b03212196432821c947712dc4414a39838e131c0dd4a3786be0e1251ac55108f528ce44e847a9463081405f89a912d128be2cc85b2945b228c31f4a2b817e1bca514c2bb1207116c4818376944f05ac1124a2587de1efa50eca2509d62872512c5b30b322872511c3870c1a038a50ec7bd07ce2872510c13f01c5287e27685b3024615842314a1d87f2231a48fc4b1123d286e3cc858f0f6128662a3835f06c611fc2ed865705c1285e0b78220924f006400d89268d4b08543524a15842e03dc1214607931e181c35d494190de22244a04927924e0882509c0d301c5284620c88c2941f14942e049819302116a303c6070c7d12ee25d86be84fb09f413d85e0941b13bc27088c694171fe417288328c0b07dc30244d5841a034426a4a098a32167c2df4a0784fe08f2502c3c10fe9280e15482a506ed280602380e8926f161449b450f8a1e11ea4ffc20d045d135613e822e899f135426784590cca178c1b180ad06f527f640f80130012004435146c9900e1b22488c59b0b321c9c0048910932b27e44ca49fb89ea13fc4fb49f989da13e44fbc81b002600240088014932b212c40984f3002600244ca49dd89ea27724a1c575128527d63ba84ed0ee127ce3aa84ed0ea127be2cc859b130d27a6103896893cb15dc3bd49118e4e16642cd891093bb13ec42549db85620acc2b64649800219224ecc5db0c4917ee4e5840e828717ec0a149cd85520aac35f49cb86c20de2364c0090d912726076823a9167002445949c3869e1502018c03300620392348c69108bd270627c84e7130f1e1c4c346998f46004c00480110d3118364b7860c937b0ed405c83789377) (ReplayFast.packedGroup 6 0x1e641fb824f0e79150e2a188a483330f1c0cc45e387762812246c48d0bc612123a1c3e10e852b46255851d090d2b3e291844d09192b3641785d110592b2656485730aee1eb2565c4e708d52b262bb87a90ba615dc48c84010ade1ec42cb85d50f5e07fc255851d14ca1ae419784e30b7e0a1c20f8028958f175442b4ac587f2290a560cac11096127c3ff4ac381f2290a560c4a1093a1fea55fc373063a0d0a55ec5a11577287c2344ab58ba6216a54dc3f907ce06e23a1c3ed07861d0c0048011055e230a40bc81706fd0056008801494ef0f1c21d419985ca066252fc24f0ead29562bb85730ade0fcc48c84190b7e1eb429183e30d312916004801100261a0a521c0110012004c3534a1f85ae0b5419289d18022004c15649af8022004c004868092c30b5427e846c929b080c1ab888a9297297c2d949298a3a12a429c491b8026197a1c2c8c50709245e171839091ff209c1fb874a912b211c1fb87589103111c0bc846890470e744d5481f8a3a12121bdc3b906f5073e5228390832f065c0e7481b832e23fa3a1c1970e8500960cb80248247065c0914817832e2582014c1970051204e0cb894c901f065c52a480b832e245a403c197143d00260cb80088023065c00846c3832e1b0a0f4c19703d1004e0cb8012851f065c14747f3832e24a22d5c1970b5501ee0cb807a8d63065c35847bd832e26ba3d1c19712951e1e0cb891a824f065c093407d832e01f2393c77904b6216a37bc8c512d10e16125821c868b0c8c1f38343905e1d5c1fd83e913f90c761fe83e707f21d220cbc31d032e0d1424b849d102e204c1a185810ded0d161c28807068a1c9c347c3bb0b0d0e163f9878707de207a1a3c2670b650d161c2868f10461e8c355889b04f21e1c40f8347068a248c3de820d0b2e29dc2c1880b131e1c9a3f9c80f0baa065a3f1c259111d0e160cb83850ded1a3e2e6819686870d0c1a3868e8f0f17440cb468f888e129c241457981a628aa1c2c345068e17121a0c2df0709065e0cb881b06820d1c0ff853c8a1705dc54d431f841a15e218ec5770f450c561db82bb1102161a0ccc5831485065e40d8199063a27d452e819709e2204c285881709261e1c0fa850b102e15cc18e831f06820c541a385c90a7e208c25a87e30fe61ef434787490e4e0f043b4c8a9041d1a3e2e9880f00e20fc440341998d1e065e40d819906820d1c0cb853e8d1f1da440d868f063e0c544e885088d1f206c2858817063a0c7c4ca868f0a16205c2668341068e237424787bd0f0e10fc103816b049a225422e468f899a1e1c0b5843f063a0c7c1a08345062a0d1c249845d0d1e228c46e8923096a208c3f985cf101e0fdc3a483ef100e03141db85e695472a8c31949d1896207fc4e847e3868a0d1c491450b8956142a37bc5cd10450a16248816b1129047608e80e2846720a405f872e839f08cc13481b10fc605cc19a81ce846709a40068007050a06c43f18013156a1bda115c2330a9208aa55cc8bd01c52ade20c82e6955f280c05985da8bb317642fa47e3801a001c142826900c22abc3f14ab581ea003436189b6956707340e384cd02c21172558c205131d2abe006805b024d2ab619a85b28af309fc2bc4aab87ce0fe434c4aa9917a0892142c26901f2169c3c08284954f194411044cf817e285c2678220954b02b44c84713850e1c4a141c283047d0cbe29f832f0a752a8e449893a95430aec1db86e29217242c35b4a9f83fe0a8254ec5190b8928be517877a9537017c0e84a9580d61a82517ca95153628ba337c4db0cdd10e62cf8438952b28bc1f88a94945f28bc3d849939112264a54ac5d30f511bde2d286f6945f0fac1ff8a95145e1a6254dc0710f492a5619a8a94914b22942d64a99833a14ea54bc1ad038d185e2638616952b0fac549c4e30d312a4627784e113f92a3e290853a94bb13dc27289fc943303141af839f13550aa61548a18813f02b404f40fd801603f252dc5a30b3e168432e4a35807a00fc243450b86860d1c24345038a060c6c2854a198aa22862512c0b91339249e0638926933f15ec51a452b894614aa163c2a5058d1f8e10a87e292fb13dc4be41138b02044a107c207133d05661088158813f083c04f40fd8b4e03f24bfc49512fd0b4e25982d292cf160c4b34985888e2612302c26f0c09250e1d18942933727d44cd407380da01ca4fdc4a914b527e62768a5c93eb13ac4fd49dd89ce27e249ac9dd13e91f9e22687e6918f1da449a465d8f7a231a320c5a51449178e01f865c85d300fc17442e3807e0b8a0dcc823001206e2287c36106c6178c32d866505c2143a2abc98f0c82155a546c1b3048d2a2e167837e951313ac2d943a981a60ea4510474387c20fb4009445f857e05bc22f41b99046004c008866681fb03f410b800f000a0c8c3a181b9048d126624c82df146b25bc44e8a3507112a1e2ad846486f702fc15d837a950b0b3c4a9c4b312a52a0e2cc8a8189ce16ca267c167099d0b9e01f82e6892305ac26b8490937702e41d8492f892a10fc4dd468b892a10fc497466f857619ba0eec31b03b919be2d686c10cde1a2c4c04a7f8b8216fc09a842485a70134169830694fb29f43ca824d0eed29f612882550eb507761918402837307740dc4a7b898e06e253cc2890a421702248c43f0922117253bc347068a16fa53ac4c10a59)))) (q (q (ReplayFast.packedGroup 6 0x20c45a806b05be18a457f4a5f86f6081c2c886be8fdf164411c893f01d603b43f749d184e216ca182c30506050b46596821c85970b4416589d0941f167c507439996be0e6452f4b5f8f2a095c39d4adf81a62b7a5aec49d164d29262068a4896b702dc1d445a7871a0b9a15ec4af100d02f605e82bc8a87034c4b7857f133e150c1c5450b837a239c28545a58b4a169a5acc3570a7d2b661f38ad896af081c0b5824d04390a0e134880f035a0a0a5aac0b907512d4e1df858688130f042044b518956207e2c0881e969f0c641918504969b0c6419185089697127c5a4c3c112e110162588404968f0e2c26c8586968b1a04334c4930cd12d0e2ba82df093611fa095c3ab0ae604ac3454a95867e2a5428a47438832160c5048742968313bc2a0426b84d60f9c4fa49d389d2274a55ccab9111d2cfe25a8179059e037258bca1f162d2cf6196888a96770cd42834abd8ac22af259cc3fd0ed52cde3b583f10edd28461e18a10946f28dc4474a6182de298259ac587113e263a4cdc9f51336138c3ba46e3817e222447e8b110dc52cce1b7841f072925061bd83bb093e0aec2c389410d592cc624f8587122f1ab444485e6879f0f3c48b412b8256161a45dc8bb07512cbe1ab8950965b081410387989657290c2718842948327744ca84e3109515fe2bf8a40884310842e14a7786a6106453b4aa180fe012a439c49f0b0e21cc5504b29866213e44904b2782d619444b84aaf81722412264c4c903be14a2287c3250022143a37cc75707ea2112306c12f07be10920fdc35103f62aba08ec33d11b100c61d283810df218340184117822e0472569c0bf151a0e9451bc0d3157100562cf85a100122b4c00a48bb9176267246cc33b146e2022434c7a310d10b0e1ef88d8842302f416141a9842206a449f4b2589da16ca591c4e30e9118c619986309387270c4dc40c7818e05a411247638bbe1d8c0b1896489bf0b3426f431587c6222a10dc2bb076e127c18a821b0dc52c8600580030d3528ce51986aa963f08b41178187030a260a58ec0b7111d2c6e3b98197008a1a0204ec0ab013a038a45cc8b904492c662cc8ac48ccb08344c744df89de11b2269c4df09a6199258bc4ef08c5169e2d38a1e9483034c44d896f14812b7e05b86f2955f13dc2a04a419482263a016c02d05592a4e2798a9293b70fec1f48044928f126c24987fa806f00dc01a847e8a1f002400989da831708342c8818b063d0b0e161837c816b0d7c2874023816a008a2abc0c7155d0c5624f8314873f0e7c56f450f8a8e143a115c22b128d0afe2bf855680470afc01144998af61262379c37b0de525c61bd897082fb000c0be426d87fa09b22bcc57f0af128ae1bd8a2a9603111c5804b0b8af62c2a329c0370ca52bbe0278aee8d1715ec345404584d20112440c4a7110128761388a1c8dd30dec3744b0588562c12562c3ef158925b62c1896c8abb16042ae4acf8b022b3a1a2c37306890d1e2ce834694bb13d452e4a9189da2a42059c0b3162b082c10f4b1389ea09aa013c331004d2c464378889099d2a361028968923713e446346918022002448d42ab8b32166c3a4418b846e055e0ab818a854b0a94155845a808b2a342d280108047015c0b6804500461a42587c4b109da1e1c2314b0d899a24ea585c35f07420d021eac35f07460de2079c3d506c603ca573c02106f918c601582d882fb05f4573440589e2150219bc631066e1014584c1df02b503e62d380f90f02090a442c16711092be602081a084db16741368af8930b26144fc40f186c20d8c0784b0785820df24c9c86f13252c161df83170e512c0e0b9818d03412b2e2248aca9603129c234498d8926263257fc15503152bf606382c5152e22e645c837c952f031c50b424782f22a1a0f3c1e7152d04b6120812d048d2bee1f38a1e932302cc4c840498bb20122096c12d01fd2be655685b307d62bde27186c8951b085c07b8a8d00212b161f38ac495eb0314447422b806600d41154af38ee20aec3b2490791e60aec48345ff8bfe1aca184c2cf09660c224dcc9b905b2118a577c4b515dd2bc600482d895df0d5c1854327859e12bc18142c7864e0b1a04dc36701360e22576c5db0c4a0622575c5990b360ffc5214ae987d6290a573c4f10d620742135c59d04d5195643788890ca92b961ff81b895c70b7c3a24ae189e6261a56fc0c513d92b7630987c48ca70cec32946f9806600dc4e786f8930b0cc44fc84ed05b200b44c24adb8b3a16ca1bdc57706f61c6a52aca550b852b661fc892895af1ddc137875695ab09c447249298012004c4944ad38b3e1684009409589da0252564c3570c7110062d084008abb167c2ae4a55884601f250ac2030a8128162d18a1490db12ac436496d8b42107c2df4095888e128c4fc88b70a7214ec198809506b524a6008869a90cf002400880130cd109ae13585b28b8f025429d4549919213b44fc82e705f624a227dc4fb08d5150e13c850d081a171222bc72b0af61cc2200c41f0b850dee2b985770f5a2b2420085770a8e152448c81990f3e219c50287b108ae1e944b4863511460dec3d5896d0b8d115e2bb84011592246450287b110ce15241f8873d016e174410f87af0a8607fc2558456940b2b24200859714a9219e50287b104a2096c12e87990eba1cf414381f310cd28162cb8933050e) (q (ReplayFast.packedGroup 6 0x1b46006800b00061c1c354832d066a0fcc35389c512c612c425a87030dda0aec001800b001a205c33c86e10aee23a405c86d08e0f0f9c383417f891e00e438181ff0c5500e6247803d00720034001845102fe1d0a40bc00d0006002c40b86a70b9e199c2e9870f04e6175438589c707d60ffc1924837968a147451a482b89c214e240bc00307ee1c3c006800b07e2205635480710db91ff61dd82db149d1f1e0ff894e8f5b07cc1504791816e1b423b9c24f15e90d7601f803b06ba0d7c3b986fa8f0f16742c188f88ee7160c1cd474383fe0682398c0bb142d15662ac88f68e0f0fe4192468187e60c920ddc01303750a764548af4801f168c2e085c3001e2494120823f042e0b0a007c00f042a0b0c12141eb83d62a3a012c02510a20a742e88852853b0a74340882a804b1c1c42a829d105600944bd88408a5b078c2964707804a210414e882b0f221cc43838279050e1f1c59687ad0e8620dc4c7863b10de083c57f4707804a210414e882b0e621e4438383ef07da0f8458a8817135e24cc28c8a9d106e10c420e8945075e206c26684e109ca14fc4248773091e2c9a3a9c19f012d0a763c8829d00e2214a382c9170811146e0ff88ee89f722244c9837d139626440b78884853b00944208731053a1e441fb8753041e1f1c133870510920fcc1f189af077602fc28d83470ee6133427184fa8e0b00945408840853b0094420873107761e4405f837b0c6a21bc45186ad0b0e0a74428885d13c20fcc1f18a8106fa26bc2d882b512a50a763c8873107760dec43786ad0b0e123c012884106e60a7442484090ffa07fc1a9854109c613cc5b3429d804a21045b5829d0c551a2612e86548a3700944208b690a351a0601283ef108118ae276878711de270a28dc025108209a41f98b668a170a1c0f74025804a175442844fb90ba05ac553426984e22a220bec17909f503e6530864680a7081c128821c804b1e44012824b0a161f1c07c87530ba6096442980530ee503e63838025049607fc28587c701f21ff413482a100f605f4093450b81f21ff425a802503fe1e441278251049a1d4c429877309ea0fac1ff853b135e14645b040f9804a1eb407c8791093e25dc35688890a161f1c12782510ea6214c39883fd0a35142e3c880250f5a03e424f89770d5a2224398862b0ea6142c28dc82b017e0ec2285c24b0a5e1e4428d850b10a6096c3b9462b804a1cc43d680f9093e25dc35688890a5e174c4dd88531056146e125879107fa16743a985b304b20a5e1f3899a84d312d401281ff08561e4414b8b7504d21f1c128824d10a61dcc27a83eb07fe14ec28d89ae84d300941258a670b3a09a214bc707004a092c3c8880f0ea6174c12c824f10a61dcc3e3805389ea2b6a012c7910f5a08140ff80f9102a1c1c2e988530b9e21544468731077e0094139826704e21d4c3e38773016e04fc107816b146e2ae44d18633169620dc068862b0ffa160c53c81c100a60a5c34041c18b061fcc52a405380fe01b41ab8b2f10d21334279805300ca070400b81a51169009639883bf0b9e21542e988530f5a1e4410281ff01f20dec3838931054209e4143828b0fe61f1c3448753016e04fc10789a30c5a21bc020889b0d5a1ba45a984090302123c3fe81a106ae2cbc4348025123a13cc03246898e0e21540ff82a10fe601fc14387c7051609e43c88205102a1c141fe882b128225a451587fd0c5a18cc068804f06ae2cbc434889b0c561a2426680530dd21dcc0b581c1034a28e2498c731077e174c42985cf111a21543d6879108561c1c14d868112621d4c1fe880f105614845188b72926304e43988791020202dc0a98a37025224c441b468182721cc41df85d310a6173c44688550f5a1e440ff837b0296024c3a980b7146e223c41b886f0b062d7c35685c30a322d4c20f848f137e26ba285c1970a16276c340450b8a5e142c27b84e507d226ba328c49f0ca22d2a2e5c20702d62d2a0bec35700de12d429f8a75165d03e64248b1b0f2203e442984ed16c60d1c3a9824f0f8d03e6125879104ba096c12887530f8e03e42e588548217203c14181ad0216073207cc773032e07e43db8287140a03e40a2817d0d012c6e4248b1b0ea6299c5b1c4ed07fe09cc5b185b28477081c11d4b1b909207fc3c88b1b0ffa12bc3d68731077e02dc2e9813f146e214c2e7883709da201c42a85830a8214ec1498519065a198c4d74b1b8b9e1e4425885d310a613b41a387c7040e07fc29d854105da10ac42a8519065a26bc1f383d707b220ac4dc8a190ab60f3c41b428f84e2048a134c3eb07fe2d942d940f98ee609a4383805f00b6018458d828f01f12dde257893896eb01bc03b815296e72d7c41b4a8187e60f8c5b18a81135d027e076809e96e30d4c1e4832696df19642fd4b6d81a204ec0714a77850e168c49945ab8b5629da5b5c4ed0b662da61f98b6296cf0f8c4d74b6589c626ba5b1c59b0b3226ba5b0c5cf10a92d7e2c185c094cf174c4294a3994ce055a302c6c300fa016c51c8604962b214c12e8aff87e21d4a4bdc3ef0b92214a40bc5a10b3e26ba329c4e109de00222a1c40d0ca60e2a199c3e1102d0b6e2b9849b05be150a08bc8fd0d7a25ea035c0ab162900ae015833305b5006606980bf040a0dec3358675113625bc46285f1156208c44e7822101ca038c08b81d50032) (ReplayFast.packedGroup 6 0x1dbc27a855914f2149434789050d5a20cc444800306fa2cbc15d87f88a4b123c249851e894f165c0ff886f10d21ab4419868f0b06123c53c8003094e124c24d883f0ff213b459744a78a5e01d428f832f12da2caa10dc72d104e0dec42288430f520814529821b04f20a2c3f98289050e149454685790c5a21bc419889b0d5a08b434781810942125c24e87f9094e20fa292c7c300fe1e1c10283bb017e0dec37e87db101a092c126824f10821dbc3a7883f093a1a3c35586b70d5a226c46286e312122a5c15d8161163e1fe4302835d009e1bea10dc3bb017e1bf4406821b102a20ca10dc0bf06f60814424888f0496165c2c18b5f0b86108c3c3821b054214944298b749093165c43788690d5a20cc3478583091e125c24e85c30aba20fc20f88488437165c10283bb017e0dec37e87db101a092c1508139101e1d3c12c876f143a20fc24e868f0d6e1ab446285f1111223f45888909152e2524071821b02ce034c06788330bb6000c2fb8aa090d3034c1dd862d10de226c4b786ad112e08c44e7868f08ee120a42ec259144d2156266834690a70ffc57448518fe6170a424c70714852106125824d049e1dbc3a78aeb11c9140e0de8502906f0dac226856c90470fbc421481b93c6215a0e0c3f907ce27da001c0030381042e001810a8b57000c2d5460580061812141c00305050b2e00182ca805b000c0164817800621a235cc0030d71203e001880e8a53000c29446d580061b523c0c0030f011b0e00186c2855b000c15642b380060aca158c003056107a600181e88f3b000c3ce47f380061fca03dc00300f51ac600186b08f47000c3d141278006049a03ec00300f91e1e001881a821b1e4c416810d0eaa1e1c03888568f0f0a1c0f7833507d627da086c7af0202043412e88570f0e20e41d18816821b0314080820515ea18d4451810d10ae1e1c1ea88388f0f0a1c2c18787001e107c4fa410d904620e453b810c904703141d189ac903f0eac2f947ef84a61fba40bc8190e121ccc3c980b9102b00644ce481386f61e4a2e5c24d0b95202e39e8a2f0f5d1f9e1e283908fc302dc51047c186f61a1a3c8c4b506ae29423a1c0b7072f097444741cf839e0e5a354c40d0b711a6e34d83bb0fc20fbc354470f8a420a242e2454f933216b2296c54f0aaa24f2237c46f0a59132623784c8804b2d44012470b903e00921e7c46f079d1c1e59480248d3f1a7c012470392b2009237fcb0100491bee58180248de3261401246ed919e009204ac095004906660cc802488af11bc22b46e795920092370c86d004915762ae80248a93152401246dd91020092246c48d0049180630080248db324dc012448b89160092368ca6b004914ae29580248d73204c0124681916e0092089c113004919e649080248cc327ec012463994ae00922c2ca65004916064fc80248acf1f04012452990160092293c8c90049148e50580248a3f1ae4012451d8fce009228dc8ab00490c4e18980248a2f18e401244cb93620092256c957004912ae44380248953159c01244a792f2009203cc0790049129648a8024831f063c012418d831a0092172c2e50049128e28f80248913149c01244878a460092242c5170049113e227802489071604012444d8b0a0092223c4ab00490e4e253802486bb12b40124325894a0092190c4a90049076e23781da85d311bc294419188de0642171c48700490a3e242802483bb122401241b7890600920bfc46f10b901d628e8024807f1134012403d888e009201dc46f05d100be23782e2801b128c012400b850e168c5af4003801a000c005802f0e1e174c37f817f00760c941f68814807700fc017870f0ba21c2c2e986ff001a000c00585c90cce205c33c86e10aee167c28c89670df600f401d853d08620d4c54e8a090dda09e4143855b075623842658587041a163c12b81a30d56190c11b403b805e1c3c2e8870b09ca00ec36c403d807a0094017870f0ba21c2c006800300161724333883709c201d20bfc00b005e1c3c2e986ff001a000c1f08814807f00bc38785d103fe1c2a01ec02f0e1e1744385800d0006002c2e48667007e00f45684075805e1c3c2e8870b0ba61bfc247849b0a361bb201dc00300160034017870f099a174438585c90cce00fc01e8acf09c2009438186e10006002c00688170cf200bc387825f0dba00e610288af02d62a8a017c00d0016000c03a86ff07de1aa401c88170cf21b8401f803d007600bc38585cd0cce2b3c01284970dba08143c886e50df629dc20c88e106ba0e4c1278822805f0034005800300ea1bfc1f786a9007212dc40b86790dc215dc37386f1005e1b743c8817f16420eec2c386ad0c6e264c27d825902c21c0c147866082ff01d437f83ef0072166401f803d001a000c005817f04e215644728a6f168901d601c85990646205c3708075007e0034001803b001610ac2ea85cf03ba1c2c33384e30a3209a446a83470db2092c0db86dd0996156c2248a7f0e0620dc469816b073a218a01cc00d0006002c19086a70baa00e4385432187c61a0201cc00d0016000c38386a90da20c941f183d70d4e173c33383210e8613d427680390e0520de00680030016123c41b40398006002c00688170cf21b7401c86e48e87003400580030e0e1aa41eb83e30d4e173c333835d07660f6c40b86790dc21b7410280c51295))) (q (q (ReplayFast.packedGroup 6 0x15dc07e820d0b1e146c0f28493087e06040c986bf08fe08c44be81c907061394419841f14850d96321889b041a08b411b8181034607920b8c17909e212c40e481df0a750386021817102ee05cc353872d04de1ea4106827901fa03843c6816100a618b444d898f10660dc41bd822f019a18cc4498179107e09440f98b4b0ba21fe44218365039a133427b84e51276172452186d9083e211a1b2c04306ca03f20b8c0fd01c2010c13781f306ca071a070c27900861ea410680fd0b1e1cb40de87db0dfa068c3c6857704a208dc32288790c7a234403588a100a608b4117898f017606040aa80e1106600042c385d10b92188c4218847091605c21b2c05b0fe61b8a18bc03d16ed0c0635e888904be153a021c0430f19048625985ea80871ea41bd876f060209e418b83cf0962181437d8401104e1ae442380431066048443786ad0b0e126c3fc83c50cc504862c1872d040a03f412d8997043e058405b89d5157a1d3c2e1841f0d51010e3b78301062e0f3c30286fb0e5a034c13c8401104e12c4102837b101a1f6c37e870b0b0e1aec3168635113625bc308823103aa061423b838907160d941b38121082219f433f85df048a02ec02180e48d771cb410280fd04b61aea385c72d040a03f412d86b7118a1aee4cb821f02c202dc4ea86bb0e9d07660ec8514880312c407e825b03fe1004396820506f625a4316886f113625bc356858711e61fe43e988330e16290c277898a8fa70d7c06988c0880303f410285c9108e096c1bd85a1080220cc396886912d11c2e07e85c9108e14642cf8b5e8803160c20046fb8fa60e743ee8663862e0f3c258830104f203f42e488470b0607fc331881511162534001834d0b3e290a302c30104f20c5c30283ce8d73172407e460581fa1b8c25885b780ea18242ae85a103fe1c2a1e7c76f06020c5c13c80fd0b5220fc30f84470b92211c0ff80750aba16da18bc40b01f90c0607e876f0c0a0c5c0b081690ba2210c07e837b040a08bc37486b90c3e20fc0c080cd101a1f6c0ff84b103421cb45588b1f106601fc37185830fe621042c1800300fa158c2cf8abd08460c041e7431781fa1dbc1bd82050c0a08bc37486b90c3e20fc4cb886f0d5a174442181ff09620c5c2c385c90936211c3fc872d156220cc37d84cd0a76150459785190a420d3400185a114851bee07e837b0ede265c43786ad040a181411786e90d7221e4360861f107e0c5c2e488470ba2210c258858709361fe43968ab1106618d445180cd04b61bec41380bf0a9d2106290896d102b283c290870b865e290a37dc58306d60f141ca8b330b5a108c4a6858914f201f230fc25b09b600e218bc0fd0ba2210c25880fd062e1f742c186e2862f0e7407e85d1108603342e48847062e187c430802f11a6209a18bc39d03fe1f7418b8b33104e0dac445894d072a0d343f984231486283c03e46b981fa17440c080fd10861ae4371c5c9108d1ae610280fd09061b8c012883f087a158426d816b116218cc449845d093e1fe40ff8a790d711b8e006803d0e15181610280fd0ede096c31d886f12ca0584457883f043e1814421872d016e1d3c37180bf104d1b8e25889d50d770fa4354c3fb1485182624180750b8118162e880fc8b6f147c19785088a4700f42b644a780ea16fa07ec0fd0f19124622382e28917124c24f807509161fe21b4c3c5094903f642280fd07ce0da2210c7f3084201f21b4c4a70ede03f442287a906d2210c529872d06f60ff43a78259016e223c319886f11261ab42488587091e125c24e883f0e0e01e452144918e5a1f4c1e083af158a148c24885b70c09148e1ae85230a390da63d482050e5a0dcc1bd81ff0c120ff43a78259016e223c316886f1136190c44e86ad0b0e1f4c1e083af096a2b142a485b7068e2a1429d87c3107e143428c843f08f6211c52f82e104fe164447886571122033c07783688c1307fc304883f092615245624609891e14bc4ee853b158a121424d84930ff21816542883e8a93111c2a445ef82ea2b2a2dbc4cd09ce00e441f454983fe138c242853a89f703a4072813d1305129e07e8845158a1664134444184e213d458c85b28437083c4388408812b01d404a8548824b264c35640fd8e5a209c422821b0f5207fc29783bb017e0dec10284a7108e110434784fb09da13cc27a8b2b107e1dbc204849302d61fe4484862d113625bc36386050bde1f0c07e81250c1220cc4c785b70d7518261b783d70db1049606d8131024a0a822f7c37b0b2209fc12685ee8c0b0dec12582670f86164413f85ef863e23c42bc8181019a20cc245836f0a1a1aa436c44fb86f602fc1dd84410d1e123c2538847040a07fc37e87db101a14ec28684fb107e201c1a3824b04e21f0c546876f0b2209fc31686350af21bcc32186c71146034406781a9046e16e44e581ab0bf619f433d85df0422193a27dc1ff06f602fc1dd84410d1e123c29d850d0a82129c423840909261fe4242834d148613ec3b7816b121218b444d86c712ba092c13387c30b2209fc47885790b720334419840d06de1b6227dc59b13a111660938242888307fc37e87db101a1aac35b86ad118a2224484888f02c2092c091883f02d61dbc27a81c909f60df44cc81a308820aec22c87f90c1217ba253c20503fe0eec05f837b0b2e129c484888f02c2092c091883f02d6) (ReplayFast.packedGroup 6 0x1274392868f0d5625bc0cc88d880cf1c9406c8805076e0254250806700860cf41bd80bf0d1e1aac35b896f118a236407e881d02be22844108a770f7503f600e80d9100a0edc19c833b012a12841bd868f0d6a180c17982bb102200f415a86b7118a02fc033804302fa1bfc3b381610436089206cc09500ce010c2e880d8812b019c02182ed003a20642238095104201d443b87f300ea044c55b85c4812b019c0218095076e05cc402409590320dec00e8067008602540af86b50c06111c19d83390a9203f4408849f05e60aec0c940fd83fe18ac58783e3143d025622385870b92127c40e8811012307fc58783e30a92287c31540678b9e019c410842b003a024424f80951021024604882b5077a0cec19c80fd0bfe0bca04ac0950091024641082ed003a0244402810b10220e4c01e887b08d219e40ba82eb0baa2064293807512aa13bc173896d0021042e033849f104203f435b88c5003a111c2e9881d0b0a07fc143851f0f7613d45ab876681fb0ef41bd858681230ef419d833906f60244408849f057601a41794091803a174c40e858100cd02361f785cf008501a62ff8586803b0074021804900d2024440c4069803a175402140678baa2062024c5d310390076046843f102201a440c801d095e012407e88048093023421f8811021620840348819003a04742a98725067a0dec4b483bb0c5a16ac4b788d8803b023421f8811021620840348819023a11142a885530fa2019c377833d06760ce41bd802f0fe2126c04788090b06284440288f3076e1adc35a8971118a180c10f896901660bdc00e8048811f023c26c881e823b086c3b3811d0e8e09740d8411d87ee207412887bb029e01ea034c49702162084046843f102211142a9833f06760dec392811d0d561adc44e88c50902085403481e90ecd01a63e880690dde086c10e806b02d22bb210ac725023a1adc462810b1042023421f8553042a1d9c10d888f12d202dc40283f10e8d086e12d8259103a0fdc3a34215902207a650e81c38ba220720d8ca1d1039042e085815f0123023421f88110aa610f4048891f09621adc0b08385100d042e2e68818811b06c440c837b02162044249808d113a1aac2c381c302be173c0f48767088220140f5c3bb0e4907a6085881109260dec046869511fa1a5c462816b16ae24ec42a87ba8387042c408849306f6023444e86ab0b0e06c440c8697118a20840e1880503d220742e9804307e21d1c3d0825d111e02dc39241e986f6042c4088493011a227435581b11032161c41081c3100a0fbc0218b530e49079612c88ae83870ecc47983a300861fc42d588088217042c40c81b186f6125c046889d0d560474392419387de201208ec49706f62d4c34785d100860364402410b89620dec04886ab0d6e2274462808d09361fc408e815f0e4a13b4085880682bf172440e411d81221ad434286ab12de12c41bd882102be1c9407e8805077616ac08e415f90420cf419c80430e4a0efc2e9815e8123024439241738b9203661f7881c8123036431a868502e6010c316896f06f602ec3f884b103fe23bc27684ef103a024440283bb023a17242d5882082e70cf419c83bf0b9e174c410815f903a13b446a8273085a04fc3a340d981b2010c2e785d31042207427688d502170d1c13987bb041e1d1a06cc37b01761fc425880d901fb0fb404840d98962201405f81ff115a18ac3b3881d04b6223c3d040bb878217ca048c2cf16e20f244aa803b06d60fc4199408f87560d02046c33b067e11ea039c2ff05f60dfa029c26303d2071a021c0fd081603f403987c3011a0584021878d00a621bc356863311260dec0b981770d4e024441f808f01761d3c0f9872d02be1fe425a8171021614940f5853b0a82161c03e8519069a0e743ee80d91486160c5994171965e2c34373415f86f6086a046c08d00e61f0c05d874f0f1a042e26680fd04ae163c39688a5041d024e53c8002811b024441f808f00e61f0c05d874f008607cc292808d0ade160c3c6872d0fba1da2046c08d096a1fe42238573012220fc03987c301761d3c3c6821b0e590236048883f011e01cc3e180bb0e9e010c0f9851f03d614ec2a085730a3202340498a430e5a0d343fc84090d6e1e34070c8c5041d02460478073008607cc0bc84f10962037420281eb0a762a1c19585191486024c046c08d0122072c0af81a08127168421040738086098c03981b1042a1c4c047c6b9108d01ce3c687a901c203f405d874f04ba0dec02182630e5a2dd405b888f0c6621bc44986ad0ba2172442188470b460a1c3048191011e054c09480730abe170a047c04303e6023c049808b080a20fc2498409087e1fe45598b2f096a070c0d040e1808607cc07e87b70dc502ee05d87c301fa102c02181f301fa038403d86e281c3010c137810b050613dc2728ac2817703f420586b9108e010c13787a901c215dc0f982a1101e1cb438781710a4220fc05d86ab08121fe425a853b09ca07942db87dd08a902ee35c8847008609bc0f980e10542203c38780fd0f1a09443d48577028a04e4106858f0e5a04043ed86fd1136190c26a8193034606bc11d81e510661f7421280d3146e0f442d08231017602ac36881850bb907960218583083e290c40a819d12f9064e44e889b008607cc13780e10542203c0b8883f0d72211c290870f0f52)) (q (ReplayFast.packedGroup 6 0xb94252813311851cb61fe815f06a7174c3bb413382660d4a393c02d04e616cc1f5872589ce246a165c095059510ce10684328e270f1401743c786ae0f1a165c4b505060fb429f8303169a1304165470b8b921e5237ec41d148d1bee2e6884a8ddf17244004433835210ca373c5cd0cb11b8e2ea85cf10b1123601f84c1106e12322f5c33906d6160c2f5436d86da0ac235dc9350b651a7e2c3835f11c519b60b9833d13ed199e1bd8435091e19b2147c181091e143423a844d051d180606c86010302033435843fb891e05fc560833309510f8624289fc85c70a0c29c40778022004c03b412182f604820eac03d08c906ce0b584db0ca1065e11481d5016e223c31a861116da039455c8083084901162d4825104ba1c9c3e680450eb105de1c9815107c20524141807d0946063c171869f05cd03ee27886e080a7085c22c80fb00f901160cb83fb06360c8c0d980450cce017c0bb8052851f00f414746b186f62682354c88d0d521ac235cc4b113711aa627186a88d6309cc2d946a987d62b92353c6370d1d0fee3cb86a903720fec1ff86a68d530fac1f486a790b61a5e03888308d2b12cc486453182be1d6225cc5d506790bd619e81b885e70b7c21f82bb0d561ab435a896f113a23f43018b0b139e1a2c23d897f05ea0bcc08f81d7097214c454a466389ba1344331467f876e127c15d89808187222447e837706fa0d841b180c306ea198e0b2842e8cc3222447e89808cb3278c42d40218042007c112464f889210d2326c10b106118f63d1853c8c5705ac431462389360f2416f8a32829b053403e46198b9a20b2195c463065614e20e1c333038518360ee843a852b147c03a832f0a7e142417f87f30ab9019e3d1829500cd125629784948bff0cf42ff4607829207ac02141c3850606c4048870f0386010a302c4b503fe222a24ac4950b32166c2ffc1730d9117f603f83ac881f172441740d581aa0e221e9cb5f069d062e1068591031608e431483d30cb2103a076c0ed01de10ba2f9c2e7036d07d60fa89508bd706c41c841cd961207322f2c5d510591786358853c8b6f05240a8807c8b5713cc57b4495905a16cc55684e3092915f625a853a8adf099c4ba430b85060c2a2b2c2ff008515460168b248a9f03f41504525849a1efa28dc58f10fd145e2c788a689f713dc27286c887db12d41f644f98b0606c42e144d9809e0682269c7a30a7d133e12e8a36894f0ebc4124495867a1b2222ac00d08aa11e2013c28306420ccc172802700910f860a8814907c1122e4ea8aba89030b3c4aa847983260cec0dc43f386d6113417287e706420fca054c0ed0152040a22ac485105511160a88203054110ee24184a680ef03fc096807714f510de1bd8207043e18b444d84d51352263c56988bf04f6020c0a1443588c6119415a81611171007600e84fa8033007400c4433803a1fba218c01d09a510be00e8882875b00741d640b5803a02d2215c01d099d109e00e8618884b00742b2427d803a09f20a1c01d0285108600e88d6883b0074327441b803a1792122c01d0489106600e85fc882f00742f04415803a25ca208c01d130508ae00e822a8817007445a4407803a2262201c0bf12161a3a198c3b70b0d00b62038403066222342cd85990ac20044009802d08c612c42e689f6880f292c0b944038b361664446845108050cc6446859b0b32158422883310022004c00482ad08d6100e2e689948663158419844018e9625a438a433189f20cc423540cb8202032a1fbc5cd0e650fd62a9822716850fc64b7889b0aee0eec1af80d30d7e0e2423c82308387052403e409185d605440214027804e0c2a033c1e90b89012617283330605007600e809100910076048881d0f0a019c00e81c30fe2206414181ff0a2e0fc21f9c283012a0d04172866105960c0a1f8c5c91041070e04881c2864b0c9401e893887df160c0d88a0887db0a0c2a043e58d560f22048c0910f090f8e0d885be87c301f43d184a30a7d0eb62be8b1e831709fc0c542db875a0b6a047c57b011d0f3e26b8b5c87970c6458b43c98af6207a095c49502550f1e0368816873308d41cc43c3896219321c2c10b11fd0e0e21583ca82a710ac0a9435b8856101a1acc42b08050d56215835a86a710ac213434f88561092021c43b008505460a88042828f051c02141498292010a1a0c41500850cfe1f28042867b0f8c021433b87c2010a19cc3c300850cce1e38042862b10dc02142ff86b2010a17dc43500850bae1aa804285070d4c021421b8866010a10ac431008507ae20d804283d3107402141dd882e010a0d8c419008506661a7804283270fb4021417d87ea010a0b9c3f30085057e1f88042829b0534021414f87ee010a08ec42f0085042e1f7804281fb053c02140958792010a03dc07b029e203c38785a314f2157c132814b08b21484005860c8123007404a80670fe203f4021835d012220642e6882100f20fcc1f18013002200241754095812a010c00e80670fe203f62ea88190a52173c410409581fa025403387f1067a0dec39287a1021608141e383c91012201406980bf0c0e0d7c13c827f144617343dd81391032099c54f410b812a007403387f106ba173440c835303fe0c5207ec7250776064a06cc44d05ca077204ac3ef100a07ac40880670fe20fbc4028821003a0cf41bd85291032) (ReplayFast.packedGroup 6 0x1674062824b003a0b2c2ea86ba803b00143b287a10eee0edc3ae857704162cc43b84005800a1ddc2e980050eee00743b5808d02be0a7439c401d803a0016002876d0eb604b43b581cf0b9e08f40e785cf04161dc424e877503fe12f2105c08d0496082a0e7c08d04961de40e7829506a6082c3b84295839e00143b6812d0ed61d6c11ec14f0dca1ce20f6c5bf0b820a2c1a741cf8ef204b43b582230eb6023412588d5155a073c1f58296839f0234125873906b2093c1ee83d70ebe0a1c39085c2825b1d6c046824b0216173c3bc859711aa0ff4556873907ce093c463850b0ebd00163ad800506660234125812d0e72093c3af85cf0ef2160c143800e825b0404002839d078a1dac3d087770e2e0ccc3938771025a073c1a9878c839f02fc3ae82050f421ddc04685770ec21b5c34784030d561ab40b781671136190c44489cb154a2664530864704c213542ee85cf0ef2160c44682050b8609e43f986e9045e08f403f81d3082104b61ce87a10eee0e341c783ff0f421ddc39387710eba08142bb87610dae0fac46384b7016a123c249849d0e061dd205acafd017e1a3c20186ad02ce22244e58aa5160e10ba002c3270ed6001400ec7a10eed0016046824b000a16cc046824b111a173c14a4005899a0c9c3b581ed0e721c5c1858005087e124c3ae85770d1e1ab447e845d02c2116c16282c1111202e41dd875b02ce0de43ae85770d1e1adc2f886ab113a02e41dd82ed0ec21b5c15480b50302061c3ba88e7003a12d457c4005864e07b439c830b08a20234125844d05ca0d743ad824f0ebe167409684a5039e028c002821708b2013c47a412d8b3a15ac1b783710f7a04b2185c08d04961dc410582bd0fa507b63ae83270eb6081439387710ed615dc38b80bf077612a40f680cd045e18fc44d86110d5603943478041091e0d4c249849d0ef20b943ba85cf061512a60a7878d04f21d743938771064e1d6c3b580bf0776153c046824b0aee160c1a985c316be2d4c211850d0d561adc3c3889d0be20a8409c880f01c61b4411488da83db153c0f680fd101e173c3bc858314f21f4a0f6c717029e1d743938771064e1d6c3b582050a9e023412585770ec2173c3bc835316a6100c355816f113608b40c084a9075a01fc3f9800303da0a82254c35d0951153e2cc859b07fe231a193c72d058f1ce404682c70ebe093c3ad42c78e720c9c2ce82c70eed0c9e39c875b011a092c12e87770b66042c1f38296858f023414ec25d0eb5023619382c7011a1dac14e83bb0e2d0a76193854f0eea239c14e87650b9e12f63ee83ec853b1d6c3ae84bd011a1dac2bb8725093e0a7439c454f8b9a0c9a25ec75d0eb602343b58771097a1adc4628af50e4e1ce225ec771064e1d743ad808d0ed615dc2c3848f0b9e17343938173067a24d439c88c7018a193a193c75d0eb60814046876b064e1db41d1835f097a279c39c44bd811a1dac193876d0f421ddc3ad875d04e612f438b8579146209e42a744bd8eb602343b583270eda0e8c3ae87a10eee1c9c3b882050aee239c24e85870d6e1bdc38b43278ef21d743ad808d0ed615dc1938777044612f43b283b70afa06c4392873915ea21bc35688f30b0e10ec25087748e4b1d6c046876b0e4e1dc44a087168afb17543ae875b011a1dac3ba88e70afa1adc4628a8d0e2d15f64bb88f3091e127c49a851e897b0c9c3bb85830eba1d6c046876b0aee0f7c1d984bd111e1754437877511ce1ab42948a790b0e000c2498935165d12f63ad808d0ed602fc38b43df866606c427c80910fe50c9e3ad808d00e21daa18bc5d512690b2e228875d0aee1d94579849f11d10a5e2ea899a852b05cc2d9833d0b32231a105c725005a16ca046c08d0eb504ce1f38132825f0f7c097834e811b0a543d4808d0ef20a54105829707ce1d1c28c852f11ce15f214bc08d0ef20a5429785970b620a5a14ac08d0ef2082c18b87770ba617443ba82cb06420a543dd828b0f450b2e10587770ba617443ba808d0ef212f418b803b11ce0b2a18bc2cf0ede1ddc2e985d1012a0cec3ba84af12aa12f414188c7064e13bc01d83168edf1dbc3d4c7750f0b17540854353892612742948774841702343bc83530f521dd403a820b0eee174c3dd828b0fe61e8c17f87848f53082c3b443538eba1d943d4849b0aee161c35b88c5111e082c3bb83530f861f4439c435386a6082e3b287a9011a1d742bb83fd0e72082c2c386b7118a223c3e8c0b70e2d082e3bc849f09361dc403c820a82671134099408d8b9202343bb44bd87de1f4225dc4bd09751c9619e87248aaf26442ed855715ce24223eec33d13351f6e14180428fa717543ba446b807a11a4235800d0a0d1ea61de810b0eee043c3d0876b07561db41de839d05da06c42c188c3005e1ea424387d183260cec46347a98b0606c44b685bf0b3e1ea203dc5a904ba01ec39c411380ea111c2e2811303620b9a3e1c7a1166d1eee2e986090aba16843d4c193118d01ee53e807a85e70bcc1e447a180e21d6a03dc07b0ebd1e362e787788f0b111c29f476f895e0b3c1fc83e712aa231a099c36b078a04ca3b4c5d10eed1d3e1338aac88ff11ec3a7847e8ecf176c23d847f0c4a1d3e0eb8188858f17243bb420b87f20f9c4634021843a298c432820904160084163474787f2231a14bc2970b65112e22586948267))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc23b82a683db171443786ad10f21b0419d81930b5a27dc2668487017605fc54287fe802b0dac0d881ed019a1bcc13c801509f1062e00183c1075e1ffc41c801507bd027e00185b50216206a001c7c9016a1d543f28709105a1ebc2bb820d03ee1e4c12780c5043e18b431a889b0c8625bc36388a30a161ccc1dd845709aa027c1d180030b2209fc18f88f115be0604066883903160fec14785b88007215c38488590446175c24186d1112e1b2c41c824500fe000a1d1c20d04f608b40e98999046d027e10680c5049e087c316889b0aee135404f84570c6a228c30d88eb027e269408482f100360204205804b00ee176201fc66d007e13043408839133a28b44c742bf8b66166433641f78a2621642e78793105a144c42c87c9016a1d543d787330776172442b80b903ee09fc2c885770fca1c2412786f308ae083c06880cf02fe18b431a84ff1136190c36388a3000a1ba41ae89cb035211d40d585b90bf619f433d85df042210720fbc7c90f5e144c42c827f0b220834416873306be0e8c2bb81f707e20afc35584710b0d0ba60f182e88a271e4c4168513076602d43aa87c90f5e15dc3f28709049e031431b85d30b0e215c0bf8a1d000a1ccc062824f15ea18d445188eb0aee0ecc31b85870926186c32a860f0c7623cc106813f1292042400d805500b20b241d689b504f9144e2da87af105a1f2405a87550a26088c39983bb0f26115c24d87ff02760f7c41c413b86be02e4106824f146e2b7c45f813d027609ec493840a8a27215c285c82d00e21e4a22bc37b041e21c434741ed867223b205ac51310ae142c28988570f261ccc22b882d0f5e08142cb827307760dec3f28709029e0ffc1f589f7096e2a0c42580b5091e2b040bf84830a3a121c17281ec8a271e4c22b80711059142e371814e88af0dcc285811b037a0fac4cd84568a17215c2e9815e89ff00b456a445784e60ffc2d985990b3627da0d6c1ad00090796102861f03ca1d5a0e3c1c700090d4e1a9871887fb165c5af874d07fa20921fbc36b0672160c0d8839487cb1c54069874c85eb2ab417a4271850612bc2a04015832600520fcc4ff04e207e419b4171896a05c40b084d887430e8438c42f385e60fda1d0c2f30e6605cc0a7810b07ca244438a872904d229b4002825908ae139c260872f07420f3c2e6871d0d26002c39b4457829e1c540b9891107ca09a40028259021629b439482f30e660d1c38e83a1840e0dec10f863510de228c35683d50e560e84391833189420cc21d0c3df12250bce1f284e303fe0fb439183e509c612dc0858729029e1c540b989110d9e1c7c2d9834704d2092c38e80050e3229b41d0810705e6112439743a18a920f92179c71914da092c39187290d9e1c7c08386b90e5d053636785b50b2e142c0b9810b07ca1ca427183ef12d605343958457050608543918a090742156c4dc849b05e61cba285c48f029e1c54085872907ca0fbc39586e50e310f9619e83e489e30edc26bc63711e50cae00684ef06550f960b9892883df13c400241839196001203bc27b03061ba2007c26711aa1674143874f001e07bc2af872107ce01da16dc2db07c9134619d8986897f060426c44bd8ae626320d3c513034e12fa123c4b1048d12a624185970a45125619e886684c707e413182a0889f0cfc1b7444b8b022bec378442b8666010a208c0d3074a03920fbc35f01a6263c1d287ea839b07dc04b829f03990f4e009800900220aba1d8c25914310c2e2d081dd06150e3e22782b2871b2d6c05b8aa882f305e4002436f86de05cc37c436f93fa053c3a4435d841a09fc49f4353877e0eec3c4810b07821e0c1dd8789075e1e2c1df870b0f2e0f7c2cf85a10326261a06ec0dd00090d3e2d182870b810c9e0fc8004863b138c570431184c600120fdc1fb00090c2e048885080930a0c190804885ef133426b85b3059709c4002429d853a0b1e2e88756853b1d4417e86b7118a0a74154c2710e762d5c002429d8ea21cec39e82fd0d6e231435585cd0eb21c542cb86ad1112226c1068577093a1d043698b570e6200140f982a90e96100c0b0829d021e04e43a282a104f21fcc116807f03020eb41ae84d8853b15dc05f82fd0d6e0eec2cb85f1053a1d1407180d30e9a17541ef42a984d20c7214ec2fd0d5a222435b88c50e821b4c08787850e950a561078adc81cf02dc42e408784c609c43e540478d6a180c35b85f1008e0bdc04380e684db0ce4461423d8e520ce4395423b89a2137420e40c389ba1344444849f0576280c061420b87a617120a6c56700ea05320dfc56700ea111c0a6c7870a75041e15d83b706fa19d4338861d112624bc4bf816d02ca13740df80ed020d051e0a3814c839f171c1aa412d82ea112a08dc3fd02360014096882d039e053c41682730fea0af441484930f1205ac1ff83eb0d921e942cc8205160a15bc2928970839f1fd429488310b9e09cc24a412d8baa053a08dc00500f70ff43c482730e520fac1ff86c9150620a403d85cb0f7d01ee0a7826d0bc9007610383110356164c11d823702361772002c01d00f6053c3ad807b003a2ce438b80bf00f6007400287650eba15dc393877108121ab444483b0821f0f04215808d88121ab444483c1017e21ca03dc777011a1d6c3b4877500f6043a00ec75b058e1dac39c80050f421ddc046824f0ebe) (q (ReplayFast.packedGroup 6 0x11404e828307da12d429f84c108de11e441880270af220f2070c04506f6200c3ec81b3081200fc18886b70eb203843e6409d8f2e0dec03b885b00e220c4240815f08f2200c3ec84e1013a21bc35685870176123c06bc48511bd02763ac80b700ee216c0228225010305844eb407780361aa43ac813f00ee20c41dd80b903fe1e5c040884f000a13b413882591006135c378408180ee20c43cb837b0776006c3548759027a04fc09c87ed01022a7c3d98279040a0cf40b98afd0372152424989890759020603b88310f2e006c354875903fe04fc1258941100616c41f6407780361aa43ac813f0215006e3cb801b0496011442d86a9111a1d6412c82ee803707ac55a86a90eb202dc0f5830506f61fb438883f30c5a18d443781331136184430d88a30d5a20c43f08949020626f44758587073e027408c82f100360424040804b081617dc2fa86150bb6182c079807701ad04ce1bd863510de184435685870266213c2768a9b150a152405d880282671aa43ac80b706f6102424988030f6604cc1d4883c83d707ac418830506f611544278941100611ec43786ad0b0e124c01384ad107911ee05f850488ab07ac41880bf0a0a11ec0f58831017e0c141bd863510de184445186ad129211542c3447b83d620c40ff847b100512b656987b288f70fb4276807110b51156178837c85c3128c0c786ec83d70c141bd82e1100611ec42784ad0f9a081c0ff84b109fe13f410f863510de184435680e301760334283833906d6113422a879d05fe07ac1a0807d0372063c31c4507907a28dc3d944ff83322d02256c4fd0a0e13fc23d884f05c2200c1bd81ff0962237c282854110de0bfc3568127017600f42568679090a21ec12285a5143e1b54284c7810491141e23d884f09c211e227fc47b109e0b84401815f0eb202dc282837b10de1ab405d82be88f70b84401837b08121adc462853107e702dc28242e186e60c141bd87ed0e220bb41418481109e12d427f838107e6124c21f85870d561adc356889d118a23f4035802102ce05bc0b585db064e195c17089eb08f513fe41e83050f6613f451b4305877e0eec3ec8831060a12062578480860b13fc3ec83bf077620c41d7883d07e6213c21f849305060e7430387a30a0a18b4319889d112612d41f6853f099a143422d84bd056a0b741824505911e1eca27fc3bf077620c427ec0b70a6110c61028b2d0d1a202a20dc41b086110de05f8436899f02dc26744fb906a28c439744f78aee2cd227ac36301620de2275c59904d1001627f800483f307e40024247848e0012131c263000907360e68004837b06f45a7411b837a046a043c087000911ae0de846a866f0cdc00244e9837a29f207dc0fb000913962f08004895313ec00241f583ea001223acb1300091106220800488e31b74002431386260012134c269000910762ac8004880b1b8400243fb8f5a00121f8c1bd16750f8e202800483cf079c00243c393a600121d1c3c300090da659f800485df23dc00242c392c2001215fc52b00090a9e52e800484ef1a9400242758d860012137c9b7000909ae3db8004848b06f4492405b80b600120d7c1af000901960de8064843306f428341c5838a00120fbc4eb000907ce274800483db06f428441d1837a141202fc05f0009072e13a8004839307cc002415b82b600120e0c1cb00090186030800480bb0174002418b89fa00120aec1c9000904360e88004816b06f413b40ad89ca0012052c4f70009028e27a8004807f09bc00240158b060f8a007c0ad1365000e05288570006173c007400380061e4c0528857014609e41a38733014a215c411882d077600543d78205016a1d5405b8577067a29044cd8b3104b218ac3ff848f007d028e3c9810d0e66029442b8003104620b41dd80150f5e081405a8755016e15dc133866d067a131c30b8a41133608fc2b582171662096405182c30ffe26ac36c8672821b029442b8347000502960528732802b1ccc00a8857014b000c05a87550ba6278c2e485a3050e13e43c9883904ba0ebc05a8755016e000c11a87090f5e223c56f80d300f3065c316889b0d61005603c800f90b2000c05a801504d6003a04fc2790bfa049a03cc7930b9e000c3d78267016a1d5415f84cd067a29044cd825900710056133810d11a9000e3d7879306f601e4052801500061f2405a87550e660efc09f85d3041e02dc2e78a3710ae21bc42c88390d5a165c04f836b0b062d4c2b6817f0892070204fc79306f601e4052801500061f2405a8755077e04fc10780b710de28dc55c86ad107203342c3836b06d212a456040798f2602d43aa87c91026005404f87ff0e66174c42b8003041e173c43788590d5a102405d884b00f20702052c7c9016a1d541278792813f1ccc3d7809f04321e4c3e480b50eaa093c05280a1102615ac00a8003077e04fc10780b7146e21bc41c86ad06d20f142c38a8b02fd027e3d788130ad615a400a80030f9202d43aa815d0f261a541278733077e04fc10780b7157228dc43780cd10721ab41b4817f0b0d00563d78793002a02d43aa80b70e65005639987c9041a02d43aa824f043e18d4308862d113615dc001870909aa027c42c818b002a20e44c780d3146e09e411880e5027a07b413d841a83db20e443786ad0b0e2164316896f00061f2432d86cd0bae163c0f6840d0716) (ReplayFast.packedGroup 6 0x96457a40df84b2046c00540cf8036031e2ea80028167057c00540ab8d5a0f2204ec0b7001502261d980c51395020e0a7800a80ef03f400540278e6a20ec33287ca804b184c3be400b801600942ea8754801700943aa800b0e96042c1634025804a1d6401385c900ed01160a88564804f009c39f80250eb2099c4af4027804e1d4417e86b7118a01143ab82a900ef1d5c005874b00ee16cc2718abe80ef1d5c005874b0b322afa022c0250b921d62012c04500ee08d439e873b004e1d44041807509260bf4355889d0a1a00943a68575087e11f40c084bd15c6148402283a70b6a1ab447e86b70be2231444d87410da608140c3818503fe1c541f2898f0e6205c403e8115084a0a040a0864b01c602ac2ef40838e760114041807780ee1cfa041c08306320114013875105fa1adc46282870b461714304820b0e9e1cf409481e504c5020e02280250e9a0e9c013875101121cfc52d8287069e1714041873d0abe124c09782430e76092c31583108113011403bc5d300161d2c3ab8abf0b2e009c3a882fd0d6e231403b8268804b022401281ff00ea111c19780830e7a15dc0634089804a160c0228573018e10e404480b30b76107c3a4809d0e7e1d3c3ab85d30089031e17e86ab113609e4143873f13fe1cf2059c0450b86165c49640258b06002c3a5836b019a009405985c5072a0e6c38980748167160c0668025087207fc20f8749016601d4223832e8167009c3a8843f092615cc06680250846011417e86b7118a1aac44e889b0e821c54044850d0a4211f403e807f0e7a089c11483ad0e621cea04ec0270ea20bf435b88c500ee08d402281f9125902261c0800b07fa24b2012c1ff0b060bf4355889b00161d2c13c82870fe61cfc03f873d041a15dc1168181004a107c2de8093013a00bc46980890e2902760ff8447065e18e43a44093896a2d62044c2fd0d56226c2bb822d0302009c3a886ad11fa002c3a58741078a169c3a2849f092210fc1d6845f0e7500962c1836b072a0e6c1e2802f004a158421d404585fa1aac44d800b0e961cf42bb804504f20a1c39f820d045e03341fb83e4808b1cf42bb82fd0d5625bc005874b0e2a011420681dd03621d341f283af071602045718112810302541418604808b009c3a882fd0d562274005874b0e1e17142db850d00ea12f4044874d15c602543ed4027810201143ab85d10eaa17243ac85d300161d2c0ff83ed004e1d1404487150e9a0b6c39e4081810201143ab85d10eaa174c005874b09de0cec3a440898bd6070c0174081808a1d5c2e887550b921d642e9800b0e96112427083ef16ee1cf43a682e70e8a149c16d8714808b002c3a5845105fa1adc46285a9005a02043aa89f3068e16cc0228abe8103002c2ea8384808b1cec125873f040e020410e400f808a0e22005c00f0eae17440058755088e003c3ab81ff01121d6403a832f0a7e020c3f985d305fd0226007895e810718242ae85a10e91003e39e80930e760224102826705fa1adc2f888c5046a16a41b987410da61c5420083bb017e08840b0800f0eaa048c0ff82a10ea204e40b580e304c2033c07c400f81261cec10282fd0d6e231438a80bf04420eec1b984010aee1ab444485f1046a16a43a086d3013a1d440b58a97021e098432385f914c2033c00780e30106012a04ec16105fa1ab4444800b08a61bfa044c2050126099c17e86b7118a1aac44d800b04f20a1c09386e90eb207f40c086af044205842e687550246111c3a881a102d60224051810c81271cec39f8207013a092c049409d81be1d5439f809d0eb2038439e873b04fe002c3a086d3049a0bf435586b71136190c462831f06ba06a406380b3034a27640ab40e189d60c9c0518337055616ca06fc73f12b602760058597013a1d542d485d5067a0dbc541829c813b10ec2d98aad07ae2c8a022c11f0df9002e39d800b0eae011412d85d106e60bf435b88c508621002022c0450e7e0bf435b85f100161d5c0e485d30b921d6438a85a3050e13e4135873d077602fc09c83e501c5011617e86b7118a002c1b98399040e1002005c73b008a1cfc0058005049a081c049c37305fa1adc4628400808b002c13385510eaa00b45418aad09721d22005c5730ea2124c0058755008a1cec38a8431080605ac23a404585fa1adc462875100161d5439f8045014601de5ab873a808b1cf417e86ad11121adc462875100161d5438a83bb03fe1cfc02285970e7602fc5468b5706fa0f5412582bb0e9a10743a28b2f012501163a8800b0eaa1c541dd873d05fa1ab44448aa50e7e15cc355889b09aa1adc4628643041a07fc21f84930e821b4c3ac8591063e1afc0c283610e761644106873108062a345ab85dd02c2092c50381a302b9002e3a8829d0e7e167417e86ad11fa0114005816b0e75011617b893a80171cfc39e82fd0d5622742b9800b14e606144ad81c90e7e1cf438a82fd0d6e17c446283bb0b521d04369826b02721cec05f8a8d02de038c13080cf0c91002e17e86ab12de143428887590016248c3a683e5081a250a013c00d0a3d006e00d80771569006e03b885b0f2e0274427801b027207fc0138a9f01c20a0c1f684b50a7e130423c8696804f01dc42d87970f660814022837b013a213c00d8279004e200c20486ab0d6e226c462822f01be1412013c2790f6607fc03b885b0f2e))) (q (ReplayFast.packedGroup 6 0x474065837e87c7083413043df8bc60edc39143cb8fae161a1e0c28b051201f21dcc4b50506237209ac447055e006c1858215026a134a1a8c38f01f20abc1a8429185e60c1a037c2ab0552219a036c06f00da0a4422243a78b921ec21c7c2af0ac20aac154835187a606da19fc36f00ea0abc446801b07ae0dbc03a82af111a0c2c14587a3051201f41a8854900120f4c008838f067d0d4627983510a790e963cf877b0f4a1eac4a0871a80571e4414f802b078d0e7e1fc83e713de0c742d9432989ba016415c83288733011422584ed001a1c1c24281ce870b111c4b1436f8b9e01121b5c32116b10ce61b58339053a06c4138879c85c70c841714143830e050a1aec50d060d0d6e02782eb00b6025a1acc2eb012d0d5e05f801913390ba600d82e9061d0d3e05684e4867f111c0db433785e60c2a0a9c50d00ea10fc12341018202054a195c10106b1072e080835a816b040405a406582020192031c10100c503fe08080fe8017072c005417d82fa002a0a2c1450015016e02d800a80bf017c005414b8296002a132c265001509ce139800a80c30184005431987fe002a07ac0f5001503de07b800a852316d414843158b6a10a200dc5bf00350c3e2e1801a8617170400d43078b8a006a0f4c1e900350c16243801a851b0a3400d428b8516006a144c28900350bf620f801a85ef108c00d42f58912006a143c28700350bce290801a85b7146400d407580ea006a163c5bd00350abe241801a8557168400d42a98b3e006a14ec58300350a062d1801a84e30f14466410f86f6043a075c25501d504ee1d2813a84d7094c219401d861e0072091c37b0245046e1dd811a84d30c6c19b4263898a1232130c3af09ed02361bd808c84a3094428b42478af6188a121c3c10ca100661d28018834f110c0d34227807a0caa05dc5730175080606286888127080404940bd877202f2111c32707c506e622881b8844312bc26f41d383de091a0abc1d302ad08761658ad6802b0f0400a40678216019a109c37b02fe0a541d788a88417011400141f7821616cc55681f700cd07f63c780b70b0e07e643887e2828f051c00541dd83ba006a084c19301830cec4fe40af818202bc21741038206042402b80ec83e302e409f8108806b0c6c1e54033806600d435886de83d70dec2c78207139906c60d8801a80f702dc05f807b001507962e785c9008a21320d5c4170842177c0d582131391073e0e7853883870ccc1a08042837f0d5c50a41b994822a4442b41b387d6002a089c113001506b6022880081030fa400540158102005400d40818dde0efc08585e2802b0f041df8081035a178c2f5802f002a0cec0c98690802b167c2438014835b0efc04081b10b060eec1ce83df03860c2c2b185970b3e0e441e98193159902061d787d7029e0efc19d810b1076020448741a9835a16dc1fd41a58ba21e520b8c33f0015053e1dd84a682831e243d280df111d045641280d30f49041e05c80b70f11011619e80448187111c29c40a3876e222447e80c2809305b433140458216041c2478045003614bc08a8549028213cc4ca85ab0026002400882ad055e028c24f865f00920a0c5228a93060e0bcc020868702d6081405f8221117a10420a0c1150a9207fc083848f02661504378819910ce127c348411583fe041c247852f0936124c52081330a821fec0cc81410d21041e022801b022a12dc271810b029e002c2b88a4d0496099c16582f30a9204cc0a085e3020e22a414a4107821604cc3c4877f0db61df43c1878f0172041a0afc0c5111e21c4479414d8ef61b943d3414189c60c6c22486b8826707fc1f641258172272a091c3bb0d1e02fc092411582e6261c0ff812307da1a4400880090026011400d8571022a0bcc34d80bb0d6e1ab446288890266099c139865d041e002a099c1ff07da1a442d4855106de042c2ff88670172179a04ec24b04e60274447411583fe048c009800900220ab42c0844710ce150434c82ff022a05840b582cb029e269c08641158012004c008869b008a006c17982050ae2045420184410d91048e022801b0ae214bc27980a3132a004c004801105e61a6c549831d02d6081408ac62b0806037a022c115014613cc022852f067a2654009800900220acc157814d0d36048c24784930995048e19e8013001200443e0810b0bfe16a41b78987023702e412c86a6822b053408a811b0b6e0cf42cb810b008a16a40b9836f0bfe004c0048011130e1f1c0ff83ed037e219c3488669120e115c0b5826b0c2504562cb810b008a066417f82830fe6161427c833d0bfe045434887fd0d31019e2d4833d06de17fc0338114823707c43174119892615cc52c40678dca261a022c5970a32138c2d98045062a019c29e40458a3204642e280450fe5046628c84e303d2085431e4115867a05cc52241138202113a07ec37b13c903be1d784db0aea21fa075c58f0c8a1b0411b82390b5a069407780eb0835030e061867e81f3183400d40f390e22172067c4eb02e6125201fc03f0015006e07987970f66081439b801b10b212741bd80f9080605ac07e82cb019e088c13482f481fb1cdc00d865881f31cdc00d88590dce20c4067810a81e7033c39b801b10b21b9c326873707761e5c05f801b10b21b9c4278005019e0cf40b988950372096427384490ccd033e067873681c3) (q (ReplayFast.packedGroup 6 0x125c24e884d007a123c25088010143036441d85d50a5e1c3439a87950f620d5c4178325059e04b443d809508e21a8c1b68a8b07e2028413185cd055d017e10e805b00be049c13b86a3042e03dc22c40a3840a1ec2047c01f008614f41eb8315058d01e628684bc80930114386801f00f220bc0248075090a15c4089808f02662002047c49f076e028c43e4049808a01e441784510fd21c3400f808f0ae20b8c4008189093e0edc15d85870d5a222447e837706fa0d841b1804906e9023e0228079105e007c1718801093e0edc15d8155107603542b182ab055202ac19680c280f301140c9833b13fa121400f844711bd01be29d801f80de011419a801f00da0a444fe406f808a007c036852f0372213415384cd10020624059879504b205ac121873480db1724007401f82e20cec1ec83dd07b60f5c191800f0ae20cd426680450a5e007c20783df0b921c343f4880103121cd43ca81ef015e02e408d8259007a19543078177074e081457a89ab0c5a18d41af8643114620ec1be80bd089a0ad417882e11292039409e80cd00de15b4235817b0f0202d4036406f80fa04dc13c812704d629a200fc33b001e01142078045003e1cd40388718803f0ee400783bb0b9205c405c828307b20f741ed83d70ae201142998795003e078c25181df00de0ccc0e1813900f219d435b837906fa161c2aa82b50926079418681ef008209644d14079918a17c410780e30f960334124855f072901be05c803b10760f54482867509262314426820f05a614243e5401f801e172402287950e1a05c405c82830b6e070c41d83d500321ec2007c01f001a01bc1eb81710676011403a8283099a003c0e18043073a023c41287890dea20bc3d2872904ba29b43a1811515be094403c408f811e1c3441d87b10f2a1cd41af80191255023e2b984cd00e21e2c3bd871901a602e45578a25092619ac3c7889b12de07bc4e7825f08ee14b4118406f803e14dc2608533001a0a0c19a804513fa222c4c3809500e21b2200fc00d0506007c29f82030f460f040f48306803f12d4006400f8b6e0a2410d400d866a003c270806f003e194c009801105660ac40558a45011e0032055c01107a606c414e839b060e04c406d408f801e138419a801f0d2201144fe80ab00de07bc1af811d011e095420681171419007e055806f001e07bc266804507a20f5c1ed817101f20c1c06a801f04be02c43cf811f0d8a231457a8782823f16b42c782870f7102c647986ad0d7a16b42c7828714d1007e2b9870d0fd220043d8883b11e60edc24d890506be055416f86ab003e02c404782b712de227420a89cf048e047c1fa84bb0df902ae00780450a5e02ac0dc833b105d02ae19a800f09c207b403781ef0156194c36483d30026004415980b306fe097c522811d001b00341a8411d80de003c26683c90d5a1af42d6811d0b1e0a1c50640ab866a003c27081ed00de07bc1eb83db067605c407c830701aa1e243ea86f504f20a1c1e088250f7e2cb403f83c911a203aa037c00f09c207bc19a80450a5e14cc29a82f300ea00bc057806f026a02ac0f6c7f506761a4209ac4d10f1102ae24d84e103de0cd4266825b026a194c364801300220acc245837f02c2291445980aa826b15cc1eb833b02e216dc3d28043073a161c35b88c514da0e5a057c80103721e540b88259055901be03a800f03da13840f78335099a01bc038898680df23cc35683b706e605c41008301020e1c62007c335099a01140078189015e1fec41483b700de130403a88670f1e23cc0b882010d5901be19a80af00de003c41487fb05460edc3ef80d5106a15d4482835f02aa161c00f86ab113625bc44e813516160b7c2068389060e047c13c87ab07ea08ac03f83c085470cd42478947054502be19a80af091e251c03a82a3871e04d2057c045099a003c0c480af0fea07b6038878283af0aac1548690815f0114266800f031202bc00a83b70e5102be26681d70b0e1adc35688c511fa1af415282a305760ae43c486f503da11740b5816709520f440b8825d0f4a16b41cb858b015d07b626685530a9622c40f642a38d7a23f4266866108b611843c4854b02d607b62d684a904ba05c20ebc5450a8e0dec514878883132004426882f093e0edc15d86610d5a161c2a28547120505562ba869e81ab06c414e801a801f02cc19d8335099a035405682a710ce0f4c004801300221a441bf82a30d06127c2ba83ab0b0e1aac356896f11fa1af40aa85ad0b12152c2a6858b0b1a116c00780750269055612e898681ab02cc0228335099a07b426284c101aa21343fd825f026a00bc1bf883507921ab435e85ad0a9a163c0478a69081a045e143830681ab011419a81ed0982131425b80b3099a035412f8117026a00bc4a3837f0f1604ae0b585e8822f02cc022833503da12dc26284c101aa04d42ba838104be011419a81ed128e0f2c21f84b7099a1aac356896f11fa1af408b845b054a16b40b5854d0b1a1e0c007c57507560b7c15c800f011d035626680450a5e1c343f48801026a00bc21f857306fe20ec1d5812b07920b7c123811902aa1aac0eb851502da25bc34e86270bbe06241b380d486ff06c414e826c852313041dc421b84360a442db42ad867605c441780c509e1047602284e1066a261c0048013002227f403882b1055a1b242e480b3060e) (ReplayFast.packedGroup 6 0x29140a9869080db06141a9801f00e204cc01787d7002a0dfc39440438fae010a009c1ff046608ac007825f002607fc119800f09b60a040c285730456161c08c86ab02d622740218307061e143414e84bd0f160b7c03687828087136c08c816b0e321dec2b985870d5625bc12f840d03621e2c06983870a9a03ba009c4db02560d4a007c281062206a41fd82410292157c0c080fe8013033c143828b07821e1c0a8800f0012004c26d825f0ba2000c0c2822b05fe15cc021839d0a3629a2009c009001e0f040a8828b0f0e0a2414380cf01ee061411582ff032a15cc02182db073a007c2a0801f026609e40678293004a06742c382690b1e095c0ae86ab034606ec3218237067608341d24009801e0f040a8828b0f0e0a1c067808f0ba2000c11582ff032a010c0b882db073a05f405e80b300121b2432e8013002204cc2c782550cde197a047c3c105161e1c1448287007e016c04780f703aa007c0ad419b80b6025c0be819b021a071c2638500811f1e1c02d815101ee0bfc1e3808f01660f32007c2c707820a2c3c385d100060bfc007853c83130a04132817f061e157c0c4423380ee0994150421785e60ee207fc281062206a4120823f042e03fa084c3bb021220ba118c0cd067220ba115c48f0926055210ec3330121086e1ce80910029086603b803f0541084e15782a9060a0c2a0f1c28103c500c61bd80bf006210da103c28707f508062bb833908ce044a036c06d07d907f600783ec83db1274001418183ba0c3a0bbc37b040a263c0bb80d304f206041838a490921077e03a840483ab0aa416d80d4837b0b6c0f48215069d04ee1d08734819f04ec067413585020a3419b40f986420dac1978114819f07543d580cf109a04d407c806d026503e609a81850f1e033c42680f904ba077c447886f0d5a1fec017815f079206f441441df81f21e3c05b872e83b30edc10041bd86fe20d20ccc0d304c20b7c0ec899e830b07fc223815482ff01dc1438265153d04d60678135109903e607c813b819e174c42640f981f202cc41440f9819e2134038878e81e30c3c15081e904e9033e07885cf019d03c60788829019e03e41f385d5148103c63d5872f0f1e02fc09d817f019e0efc44680f906f61f7c3808205151a13ec2ea862d0c6a21bc14e884b1482226c32188a30d5a0cfc0ff84f305fa2d4c187801b128e09e414383c10a6a1bcc37487c500fe013c0688473030e0eb420c80170536266430a80970d7e08e403280f082ff033c07c878f02fe096418b417f81f205fc29781b3148105fe0cc80ce8277033c18b80f8819f011442585cd01f2033c2d7826704e60b2c125872f027620a43d587c5008a1e3c0bf82ed030a20d406a84c1158906161bd82950c5a226c26a896f016e081c1d7821301a6263c51b82af04f209ec09e8543061d05fe3c7837b158200540fe413b8f56011406782730e5e1e3c13387c508ae05fc560848f06f60a5443786ad10960cc4316889b01f20b2c0de813b02e620d443384c303d9033e022884b0b9a061407c8045019e06f43c787ab0e5e042c4148233151a18d445181de83db0ccc0d8860083bf2234556886707aa13040ef4185819e1e3c12c808282b306140ac41e3850e0c3a07cc78f03c60d1c07c85990b6609cc085837b0e5e0a542ea85cf10de212c16d86ad03fe14ec2478b5283cb0b6c29d41e3905203e42cc832306361e3c1a384eb0b661f1412682730656081c062804510961cbc22b83bb02fe26ac2e6835f060a077e06a883481f3077c41480f907f2219a0efc78f01f2219c18c83470f8a093c062837b02e60cb41d986370baa161c4e2884a83ab079437d40f9867a173c2cd85b30596092c19e81b307ce20a43c780c50f5608142cd837b07660ec431b85d5106a161c425829d05fa123c07c830f037e0f020ccc5d510950656036853c831b0a8417d853c83130a041838241061e1324157412f85020c1c185829d025d03d622c80f500f905de2bb83af01a6161c44f823082ab01d429f832f05fe045209bc40d06b904d62e8884a8263052c03e40f9911a251c07c8ac082230c1c0ee81e90f46044429f832f0506261c3c182a90261044608884b50f05044618381e90f46077409882a9130e06640884131860e06c43c583ab1232103418582af023f0b7c08ec77b0e32034c5a3411b808a1734001411785520c3a08ac2af00ea0f041c780a0822706c41bf830705ba143425e807481f301d400d40f78ba2000a072c34b0651036e21780ed0b2a224206cc27b04fa28fc20340c383d21e1a05ec01f0a0502be0d8830e814f00f415781d504320c1415481b701aa0b9a050c075061501ce4268073007a200425980a080e7213401e8801096602ac0c0818d0f62036441d80db0e6a034c05e882f09560b3c43d80c3032a0c341b6879500e6029c05740db8f620604055873501a602f441785d5012902f639a85770179036642680ab01b2175419940d98f621cd401e818d01b20b942bb81810186129441780cd017b1a3c355889b0d621e52055c48f093a125c250884d007a20042ea8735015606040c687b10f2a02f4057883b089a0ccc17280d9072217340d840d986e2048415840c38956065418440af875e02ba05ec7950e6a175405b80bf016302cc41740af81a61ac431d888910de2004426890902c224344f6882e8157)))) (q (q (ReplayFast.packedGroup 6 0x2e0108009019e002c3ca8735105e0ecc0e485d50006004c03d81df099a0232009c7950f6208144178735017e0dec3f4803f0926161c20186ab0d6e05840b7889b0be20174155809307f604e40a2814b01c601f406982f3002620ea049c2790bfa0f0202ec03f054e04340ae805b00c20f044fe83fb035e051403e4025867e031a005c0090042175400540218012008401288fa8043017401280210012033c12c816b0baa000c2e9807b0146127c1de897080f701d4049880080bb009406780210012031c0b5807b0ba61cd40518023077e01744b8407b80ea123c24f807b00a9024e0ff80f880f70e3c0ff832e80ab01d415780a105161e8c07c886a804b008419f8025000500e60ff84b5012614fc1e083490bda0c1a01bc20d04fa0eb2010c009019e008447d8573092617542e9873516a61adc4628b570f96039c42b802383fe0a1c140826501860a842af87210296090409780f5036a0912010c009018e00240678021006e1c641a9877b0072133401183470ef9008e26e84cd0ae6124c5a986b50d0a1ab444486b70be21aac44d81ff027e1dfc21f84d500f61e241fc8079096a1e0c011805502ca056203dc13f13762d5405c88eb024a03a4162823b009500e60678009004200dc3bd85730e32124c5a986b50d0a1ab447e88890d6e17c409f83530efe1b6c49d816502da00e43be8267073e1e2408389bb16aa13d44e580e916da176c0254039819e00242b98021006e1c642498b530d5a23f449d816d02ca10fc22d877b0d56226c1a9877f0db6135401c8789073e033c0048021006e1b6c3bf83530e3215cc2498b53087e1ab447e845b127605940b686ab11361dec26a80390f120fe435981ff027e01ec3c180e500ab083412986b70c3a1aac321877f0db60f9c4c384b7015203b406d810500aa036203dc4b50b6201e629d83e700f100e612986ad11121adc30e86ab0c86234409f81f101720b040928103133201540d381aa806f15cc2498037077e02dc0798586806f17540018259092607fc38d8a3b00720ef458284cd0e460fe41f384b503ca24a2010c021018e09cc446803680f30b6c4c340378b6606cc18e40218ae6124c21f816b014a2d4c03c86ab0d6e1ab406f889d118a23f4112803700f60082052c5d502d609cc446880b014a093406f871d0766215408c40a5814a00e2061c281050e099409a82a1061e04a409840bd8e461e7c057c0b70fc502b61a689fc814b13342d94085819a09c2025c5f70cf6012c20980850859025e17b830e80f3124c091402b85de000a005c88d001500962ea80088017002c2d981b31335004e14e830a801300240858009111a0094149806d019e09cc1258013074201140018107012d0096009800907420114001888d019e042c015806d00f2020c012810704a6025e00780fd029e161c1e786ad0f161e2444489ec811f1e1c0f4830e80f30024446802b00da042c00983a1008a033c0338107001e03f40a785870d6e231442e8141155e1e2a033c189018608ca015c299050e09e4004888d0216004c1d080450006033c041802504a600ac03380d4805700ac0a783cf0ef60f8c3c540138012033c446807900da0a1c14e833d002501e644682cb039200ac0fb401382e6004a033c5b3155a13040e8404382e6019a009c4eb0051003e0f680ce801300243d880cf0f2a1cd41028013008602dc007816b0fc609645a5862d1002226c44e807907760ebc417883b04020dfc001828505c901e612c8a3b079e124c0c28002801f033c00487b10e6a004c02187950aee072400782950c5a21bc44e86ad0812200401585870d1e0ebc417883b06fe06c416e82e500f20c1a015c49d0055010e02183af021220ec154806d853a02ba021c0270f2a010c0ff8787000607a41e7818900bb13a43e54043804e01dc150824b079e18ac015c22b0005009e0e482188027002439a8795019e15dc13c828707820a6c3e5802700260a54127886f15be1ab441d84090362087440040278f961cd45ab85cb0c5a200444d82eb004e06c4215401385320a6c1e0827900121e541028735019e016c009822b05fe098404b883b033e07540fd817113f9004e14c829305360f0413c80090f2a081439a80cf0aee1fa43868003093a098441d81b10336086c175858710021aac35b86ad11362314444822f021e08c2004c0cf0ba2000c0ff822b030a0024015801300ee16dc1798217060e06c4021401389b6004c0c2857303fe08ac54f806d0496161c08c86ad02d61af43be858f0b5900ae0ff8219005604e42db829f05e6085c183818d0362077405680a50fae29144c38929099e1a62015c1ff0432033c009802504ae163c0c28573045601b42c386ab0d6e1ab444e88c5111200ac1c0829d0362044c18783070ac6143425e82dd07220ccc1d2805d052a041c3c185e70f11017611e871902be1c8a015c1850ae6033c0ff822b0b0e1adc462821900560c1c0fe80bc805706142b980cf03fe08ac2c386b7118a1aac1fd8219004a103401582f3042e017414a8783023e1e2a02ec89d12de1cac38d872306ca0b7c3458229071500ae0f48185007607fc067807d05fe017404780bd012a00aa05ec0cf017a0a543c181530f1502f639581530e45023e272853f038a1d4a02ec2ff03ba07a40c2803b03fe2bbc00f81bd09ca15040cf81cd00ba) (q (ReplayFast.packedGroup 6 0x2afc04081090baa05da00fc71b0e5608141d8401b804a007c01a8083000a0abc016801b007a04c402f812b0b6e00e4037828b07821e1c032811501f20cf4014406582420194027835880df0abc016830f042607740144039805a099c143808f054100d6012811b003d00ae1a3833d0205007e00f80750072006c07e802500de20bc3d880c5006a1f8c43786ad030a000c198802a806b006c417805f055e03ec001802b06621adc4628773006a1f2a039c0d700e5007e01285c900f61734001801f026207fc0b6801b007a045203dc2ed0056022a01ac5b7006901d6385879500df00940c280f68073009401c81850006018403a801b01fa01bc0d285d1105e04ec03d87cb0662093443889e880df0094030805f028e07240b5803f07f601bc1e080e701fe016c0e38171037500e60608075003603f4012870b165a1724417813b0f621f2c1ef80bf04fe16442e68003007209345468031145618b431a886f1076034444d86430d8e228c356831f046e1a3c0ab814b0c522dbc2dc40c1804a099403b85cd00062a7c09382ff003e0e12055c1c9004e0d6c1e04075804a01d4045c013000501d617685d10055009601280748113030406d40758b9e022409882af007a174c2ea807b10ae0bb403a85f280f701ec015800280bf0abc17a805e811304c415785d30baa215c03a81ff065e14ec1c7810f02ed01be00d816b039201bc0b3407381ba01be318810c80bf063c097405583d61ed201ac281050e0c44078401b8036042c2ea805f006a01cc001403582a60f9c0bb401b806a017c39a87b10116081400d8055100201bc0c28857015602240b08b49049a096403087ca80df05ac037405580be0bb40a9833b005605da00dc05f006a01542ea82af007a215c03a844702b60e3c0e7801b036e05dc17e82e681f701d407d405585da054c015885702ee0aac02a4035806a173c08d40d581aa000a044c12902620614044406f807a04c419d806e821f0bf400d406f81ea048c08740358b9205ec2e4803d088e00d42e781ff06760f84037417b8b9a215a004ca3d001101ce1cc8008805700ac03941798442002201ac035001105de0dc800882eb1f1c004416f93ae00220b6c4ff001105ae0bc8008800b00140044167862600220b2c1d30011056e113800882b30b0c004415595160022096c12d0011054e192800882a32a0c004414b851e0022016c02d001103ee07d80088293199c0044145886a0022090c121001104d62f7800882670af4004413187260022097c6ed001100f601e800882571c1c004412989560022092c2230011048e1e18008823f0e8c004411986d2002208ac9b90011044e1848008821f287c0044109950a0022082ca870011040e4e080088203277400440dd81ba002207fc1f3001103e6273800881eb11a400440f382ea0022077c17b001103b6257800881d300ac16440e783160022072c2d70011038e231800881bf119400440db88da002206cc4490011035e0f7800881ab12c400440cf83060022061c4ed00110306166800881730b3c00440a789660022052c2ab0552261a045c05f0f290226004803d08d20b54053405f8ba2017a033c77d00c30a1c033405f8012000c01e8393006a172408a82030ba6055201cc2bf001100ae22880098056002401c808b081e022c01c80b880bb018402f40398012172402e8077007200fc0048571019e022400180a3064e04ec40580bf008a1c341ab80a5107602841998283096a070c445405d80120174045840f0116017405cc009008a1862052c3bb0e09017602e8039014a022400180b18506007c0fa40a986ae1ec2052c13b01720eec0048571019e022438280a08147082c3ca40a1835a1ffa045c0890115017e320805e811b097426789f115bd022e00485c90006004c04584470072064c19d808d054e035a046c0450181022e01c80cf008a1e5439a87b1001215c440084090d6e231404686ab11361fa4045408d84962c7401f408b81660814067873100720c9c05b82951212027c0b081a9003e057201cc03901131734004405d8b92002201cc009005600e4024c793008a1c2a01cc0090b9200e401580030276033c004857101ce21bc3568409008a004c40040398012172401c80090f260dbc3ca4039801217240018039005601240674039800600242b880cf005604ec0108045092605ac1028403016100ae2e7800880431ec4139880a8027007c099400f853a0aac17e830e80170bcc29d40098016174c004400b8016004c01587950042002401c80b7001e1adc46285f100ba0a540b08281050e0c4405b81c905421ec42ea83a9000620ec14e830f02520bf408082a701160432007c039019e002c009879506f600245a98409092601ec007405d918a24243d840398016004c39a402b8042002c0098009019e00ac56381df068a0a9a015cac70f2a00fc0e484930e6a0dec5a987b1040a1aac44d87e90d6e2314398809307f6052c0a2807d02721ad4342896f077e0bcc1838039100200bc0bb883b05fa01741538a9880270084004888d05960f9c14b85b28017002c0098795105e1cd400480cf0f621fa438685d5000600ac249849f00f500ae1da820515fa0d5c09f80c506f6161c47484030d6e1ab435a82bb02ce23142f888890d0a155c0748b6d0112012a009c00900420b2c44685d50055) (ReplayFast.packedGroup 6 0x1e9c38d8a1b05be01ac2ed86250b5a00c423f40258036004406a81ff02da1adc462896502c200a43eb816302d2096c10f817f0d5601544b78643093615cc01282df01361d8c34e8677003a066403880c8804b00a412d80250e5627a405988248053006c017837f00da0754007856115e203d2012c25b0ced005600d81ff0012004c008802f0e461bac3cf8015004a02f4316889b00521fdc1bf80710fe900a612d85a901a6023456f86b1016a08d40cb4025802207fc0b6817f0f720094006c3c105fe00340ba402583ae1bac12d806d0fee10dc05987f48017000c004801301ae0354092816502d60bfc1e0800b03d20c3c2b080de800f006c0018009002615cc008878306a61c6424d80d503fe05b4052877b01761aac35b86b511a217c43018007005200943c582df01a615fc08e899f04f204da012c01b00221e0c36d877f005e0dfc0d8829d00da041c0f18279004a1df410680ea8053006c3bd80110f06126c03380290f160b7c06983e3133e09e42868110805307540b88986800f00240038018802717340094025827a280200fc01507be1ca2009c01f0006004c012801b0012011400885c910021cd43d880b703f202ea012c01f0012000c00980450166172439a882f0043006c0088045100223cc35b88c50d56226c24d87e900ee15cc2188021080625a40b4824b09d22a7c04f87ca803f006c001832700120044017801f002a1f5c39183b701aa05940b5872902da09b40b783411251007e00f80090b92008e00d8003008a15cc0088801093601a4003c01b064e035c06a811f024a05ac29d816d056a0d2417f82f9008206840ed81e1032207040038062802700242e680488013175400485cf000600443e78023003600b406185b3068e004c00880d503fe05d429d8293065a0b6c012879f0e361e64555849b08ae1e92012c01b04960044012872315b2057c39440258036092c00880b7027e027451b886f0d5a02ec348800f0fed008e0018719001200b42e780c30b66004c06a81ff02ea14ec149832d05b601e44c3804b001e1e2a004c01b001200443e78573004623ec435849b0b0e1adc46285d30e6a02bc3d840238036002400887cf0ae6173c47d886b0862126c2c386b7118a000c01285d30e6a25a427480230f95009647d8011001221ac2e785d30f62006c00887cf0936008c3e5824d10c605840b783428013006c00483730022007c2e988010f2a1ec4012815e801300442e7890100060c9c06b80d502d604940ac853b01be0d54179800910e9007e0018019807e035400c801e804b092c00fc011000607fc0b5800301aa01ca00cc01b03fe004401f80d7023e05ac08680e502ba016c0ed80510341004e01682730b6606cc0804011803615cc00880130742020c00c8107000a011408d8003092e00942c386b70d5a23144448141003e053404180050fc627b43c5401f802200b4199801e804b0064008802d073a053c00fc1b100da02441e0401982160042009c0130022173c012800500321ca438c801f0baa00a43994019803600442e780250026041c582802d0baa000c06180ed037e006401483c1049600ec1c189df06560f5c187855b020a058401a804b02920e343d2404b820e1e2445d877a806b20940a2878a80530a74008802d018603b401a40138026031a012c02d04e616cc0d985d5020100660998010802702e400880ed01860fe407183e70051004600d804b0e6a15cc01280190f2a01340098857092e004441783bb0d1e115c35b88c50be21cd43ca80b7007a03843d8403d8f960a04143806d10761cd404382070f6204e4509401180360134012803d00760042026c04b002605ea025c5d10006004e0128012802300940c98095067602e400c80a7025a044c181804f009a08541e0836d060e055406580110982042201ec09503260cec1bf81b1053a02441e983c1022d00d60df83c1012e002a018c43d099a037a012c0250ba61cd441d885f0f2a1c3401880a9105d00c63ca80190f6202dc09f8a3704b2046406340258ba6006439a8795016e04fc1df838105da1ec41028025105e173c2ea80310fc6096431a8ab9134626ac30d88a30d0a03441b081f106fa015c02c804b0c4203a2018c85702d6047c01a82b50c7622244754025878a006439a8795016e04fc1df80a70b9e0a742ea8857023207fc12c802515720f5c0424025967a072a00cc019004a1e5439a80310026215c059882f0f6200e600d8573092e1a3c35b88c5151a09343e585cd00c100c603b80b102f602aa012c019002603da005c7a3001601f200cc039004a006400d83b30ae6029c2e9870d0fd21cd43ca87b10f9602fc59684e913d200c42e785d50c5a18d441d80031136228c0ff84d5139600d407980ef0d4600f40bb853b02ea0b6c0564035800607fc0538179006a003c0bb81e513f900f600d809913d218d4451862d0c86226c00782790782024c374807f030e08442134035814e09e41e084bf0dd1006601280a702d600d42e987350f2a006409189fc80331ec4386816b014e00fc01e8019107617542e78003019e0f04007403d817e0ecc0638453023d00e601c85d50b9e008c001403984ca174c02e801b014e07240b5803504de079c32081910342136402680530d4500960128900806b05ac05380e7011100a62ad85610ad2036428740258ba6))) (q (q (ReplayFast.packedGroup 4 0x4c00f85730142028c24d80b70006008c2c380450d6e1ec446287e28003006c004800702760044009801f005e020c00587950e1a1fa440087b10f96126c05d86ab0d6e226c4628001001a093401c82d100d620bc0b4816306fe177c41d803705be034c023400d803600242b980130022007c003813b01061e5438687e910021ec40058b2d01761aac44d86b70be21f2c26a8027003609e41e08093045a01fc0a18a708003006c00480070276020c008880101761adc46286ab0c86126c3ca801300162cb43e587b10fd21c3400f802f10ae006406a81ff00420934006816d05a201ac007816902c620ec00e80010d420662003c5d1000d002e0048060800f006c00181ff0012004c06a816d0016001c008801f0ae600bc00a849b0b0e1adc35688c5004a0764014837f14da0e5c3d24029803615cc24d85870d56226c01986b7118a227412d80290e361e6c3d3806b016e0b7c10f82250aa608240b487668053006c2b9849b0b0e1ab40ec86b7118a096c431874302c21ca40b7833b1251003e1bf81d5001e1b22012c01b0022007c2b9849b0b0e000c0068024803f006c01787d706fe007a006c0110019009600d84310d6e23144b2816302d20584355889b00661ab435e800302fe015444e849b03fe03540b6825b0b5215cc0088029004a) (ReplayFast.packedGroup 2 0x443c1877f092e14bc00f8573005e02ec355889b001609e4049822f04c2005c066878b067206c414e82d907360ba41b881350561002e00d877b00da1e2c16f80d3023a04dc24c400580360004004800702760044009801f000a1e5440080bb016e1adc46285f1041e00f2001c01b00020024003813b0022)) (q (ReplayFast.packedGroup 1 0xc24b8005001602dc2c386b7118a083c3f187990f620a1c140826700da0544021400b80060024003813b00261e5400d877b00561df41068173005a) (ReplayFast.packedGroup 0 0x360024003813b0022004c00f85730002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2424422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4112,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1227 84),(R u110 Z2376 110),Z3386⟩,⟨(R u7 Z335 7),(R Z1577 u32 32),Z2619,Z3755⟩,⟨Z652,Z1853,Z2800,Z3927⟩,⟨Z917,Z2170,(R u121 Z3036 121),(R Z4021 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1312 u28 28) u58 58),Z2424,Z3477⟩,⟨(R u65 Z421 65),(R (R u96 Z1656 96) u128 128),(R u60 Z2664 60),Z3824⟩,⟨(R u7 Z725 7),(R u101 Z1898 101),Z2841,(R Z3947 u76 76)⟩,⟨(R u84 Z1019 84),Z2225,(R u121 Z3143 121),(R Z4039 u91 91)⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,Z1495,(R u57 Z2493 57),Z3579⟩,⟨Z457,Z1729,(R u101 Z2729 101),Z3876⟩,⟨Z776,(R u101 (R u71 Z1988 71) 101),(R Z2911 u128 128),Z3966⟩,⟨Z1101,(R u60 Z2243 60),(R Z3259 u128 128),Z4057⟩⟩,⟨⟨Z293,(R Z1524 u32 32),(R Z2567 u58 58),Z3663⟩,⟨Z550,Z1787,Z2780,(R Z3906 u91 91)⟩,⟨Z864,(R u57 Z2070 57),(R u121 Z2939 121),Z4003⟩,⟨(R u71 Z1174 71),(R u110 Z2356 110),Z3325,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1244 57),(R u110 Z2380 110),Z3412⟩,⟨(R u71 Z361 71),(R u96 Z1588 96),Z2644,Z3776⟩,⟨(R Z678 u46 46),Z1868,Z2804,Z3931⟩,⟨(R Z938 u20 20),Z2194,Z3105,(R Z4025 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1358,Z2434,Z3505⟩,⟨Z441,(R u37 (R u1 Z1677 1) 37),Z2679,Z3854⟩,⟨(R u71 Z740 71),(R Z1931 u46 46),Z2855,(R Z3951 u76 76)⟩,⟨Z1028,Z2230,Z3158,(R Z4043 u91 91)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4153,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1499,(R u121 Z2519 121),Z3603⟩,⟨Z462,Z1735,(R u101 Z2742 101),Z3881⟩,⟨(R u96 Z794 96),Z2011,(R u57 Z2922 57),Z3970⟩,⟨Z1124,Z2260,(R u64 (R u60 Z3265 60) 64),Z4061⟩⟩,⟨⟨(R u7 Z316 7),Z1534,(R Z2591 u122 122),Z3699⟩,⟨(R Z572 u28 28),Z1814,Z2786,Z3914⟩,⟨Z881,Z2086,(R u121 Z2943 121),Z4007⟩,⟨(R u96 Z1210 96),(R u110 Z2362 110),Z3333,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1253 57),Z2406,Z3437⟩,⟨(R u71 Z367 71),(R Z1605 u91 91),Z2648,Z3783⟩,⟨(R u110 Z691 110),(R u37 Z1885 37),Z2811,Z3937⟩,⟨(R Z969 u91 91),Z2217,(R u57 Z3118 57),(R Z4029 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1365 u28 28),(R u110 Z2463 110),Z3566⟩,⟨Z447,(R u101 (R u65 Z1703 65) 101),(R u84 Z2686 84),Z3861⟩,⟨(R u71 Z748 71),(R u110 (R u101 Z1936 101) 110),Z2862,(R Z3955 u76 76)⟩,⟨Z1054,Z2234,(R u110 Z3204 110),(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4158,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1507,Z2541,Z3632⟩,⟨Z499,Z1753,Z2760,(R Z3896 u76 76)⟩,⟨(R u96 Z804 96),Z2053,(R u57 Z2926 57),Z3974⟩,⟨Z1128,Z2276,(R u64 (R u60 Z3275 60) 64),Z4081⟩⟩,⟨⟨(R u71 Z322 71),(R u96 Z1541 96),Z2597,Z3712⟩,⟨(R Z621 u5 5),Z1834,Z2792,Z3919⟩,⟨(R Z887 u20 20),(R u121 Z2106 121),(R u60 (R u57 Z3000 57) 60),Z4011⟩,⟨(R u96 Z1217 96),(R u110 Z2368 110),Z3339,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1282 u90 90) u91 91),Z2414,Z3446⟩,⟨Z387,(R u96 (R u92 Z1637 92) 96),Z2653,Z3801⟩,⟨(R u7 Z716 7),(R u101 Z1891 101),Z2834,(R (R Z3942 u76 76) u90 90)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2221,(R u121 Z3136 121),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4143,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1470,(R u110 Z2476 110),Z3572⟩,⟨Z453,Z1724,(R u37 Z2703 37),Z3866⟩,⟨Z758,(R u37 (R u7 Z1962 7) 37),(R Z2906 u128 128),Z3961⟩,⟨(R Z1072 u69 69),Z2238,Z3237,Z4053⟩⟩,⟨⟨⟨Z267,Z4164,Z267,Z267⟩,Z1517,Z2560,Z3645⟩,⟨Z532,Z1760,Z2768,Z3902⟩,⟨Z833,Z2057,(R u121 Z2935 121),Z3979⟩,⟨(R u7 Z1149 7),(R u110 (R u101 Z2307 101) 110),Z3317,Z4088⟩⟩,⟨⟨(R u71 Z331 71),Z1553,Z2610,Z3722⟩,⟨Z635,Z1844,Z2796,Z3923⟩,⟨(R u84 Z903 84),(R (R Z2140 u46 46) u58 58),(R u57 Z3012 57),Z4016⟩,⟨(R u96 Z1223 96),(R u110 Z2372 110),Z3353,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4113,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1228 96),(R u110 Z2377 110),Z3388⟩,⟨(R u7 Z339 7),(R u96 Z1581 96),Z2641,Z3756⟩,⟨(R Z675 u46 46),Z1865,Z2801,Z3928⟩,⟨Z928,Z2185,(R u121 Z3037 121),(R Z4022 u90 90)⟩⟩,⟨⟨⟨Z61,Z4131,Z61,Z61⟩,(R Z1313 u58 58),Z2427,Z3495⟩,⟨(R u65 Z424 65),Z1659,Z2674,Z3830⟩,⟨(R u71 Z733 71),(R u101 Z1901 101),Z2843,(R Z3948 u76 76)⟩,⟨Z1023,(R u60 Z2226 60),(R u121 Z3144 121),(R Z4040 u91 91)⟩⟩,⟨⟨⟨Z152,Z4149,Z152,Z152⟩,Z1496,(R u57 Z2499 57),Z3589⟩,⟨Z458,Z1730,(R u101 Z2732 101),Z3877⟩,⟨(R Z782 u32 32),(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57),Z3967⟩,⟨Z1109,Z2250,(R Z3260 u128 128),Z4058⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1528 96),(R Z2588 u122 122),Z3665⟩,⟨(R Z569 u28 28),Z1788,Z2781,Z3907⟩,⟨Z869,(R u57 Z2074 57),(R u121 Z2940 121),Z4004⟩,⟨(R u71 Z1175 71),(R u110 Z2358 110),Z3327,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1245 57),(R u110 Z2381 110),Z3422⟩,⟨(R u71 Z362 71),(R u96 Z1589 96),Z2645,Z3778⟩,⟨Z680,Z1869,Z2805,Z3932⟩,⟨(R Z940 u20 20),Z2195,(R u57 Z3110 57),(R Z4026 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1362 u28 28),Z2435,Z3531⟩,⟨Z443,(R u37 (R u1 Z1678 1) 37),(R u84 Z2680 84),Z3858⟩,⟨(R u71 Z742 71),(R u101 Z1932 101),Z2856,(R Z3952 u76 76)⟩,⟨Z1032,(R u60 Z2231 60),(R u64 Z3162 64),(R Z4044 u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4154,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1500,(R u121 Z2523 121),Z3609⟩,⟨(R (R Z487 u76 76) u90 90),Z1749,Z2748,Z3890⟩,⟨(R u96 Z798 96),Z2022,(R u57 Z2923 57),Z3971⟩,⟨Z1125,(R (R Z2272 u76 76) u124 124),(R u64 Z3267 64),Z4063⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1535,(R Z2592 u122 122),Z3707⟩,⟨Z602,Z1817,Z2788,Z3915⟩,⟨Z882,(R u121 Z2093 121),(R u121 Z2944 121),Z4008⟩,⟨Z1212,(R u110 Z2365 110),Z3335,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4121,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1254 57),Z2408,Z3439⟩,⟨(R u71 Z369 71),(R u96 (R u92 Z1633 92) 96),(R u60 Z2649 60),Z3784⟩,⟨Z699,(R u37 (R Z1888 u5 5) 37),Z2819,Z3938⟩,⟨(R u92 (R u84 Z998 84) 92),Z2218,(R u57 Z3123 57),(R Z4030 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1366 u28 28),(R u110 Z2465 110),Z3568⟩,⟨Z450,(R u101 (R u65 Z1704 65) 101),(R u84 Z2689 84),Z3862⟩,⟨(R u71 Z749 71),(R u101 Z1938 101),Z2886,(R Z3956 u76 76)⟩,⟨Z1058,(R u60 Z2235 60),(R (R Z3206 u122 122) u128 128),(R Z4049 u91 91)⟩⟩,⟨⟨⟨Z247,Z4160,Z247,Z247⟩,Z1508,Z2544,Z3633⟩,⟨Z503,Z1754,Z2762,Z3897⟩,⟨(R Z806 u76 76),Z2054,(R u57 Z2927 57),Z3975⟩,⟨(R u7 Z1141 7),(R u37 Z2291 37),(R u64 (R u60 Z3276 60) 64),Z4083⟩⟩,⟨⟨(R u71 Z327 71),(R u96 Z1542 96),Z2598,Z3713⟩,⟨(R Z625 u5 5),Z1839,Z2793,Z3920⟩,⟨(R u84 Z891 84),Z2117,(R u60 (R u57 Z3001 57) 60),Z4012⟩,⟨(R u96 (R u84 Z1219 84) 96),(R u110 Z2369 110),Z3341,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4125,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1305,Z2415,Z3456⟩,⟨(R u1 Z389 1),(R u96 (R u92 Z1638 92) 96),(R u60 Z2655 60),Z3805⟩,⟨(R u7 Z719 7),(R u101 Z1892 101),Z2836,(R (R Z3943 u76 76) u91 91)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2222,(R u121 Z3137 121),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4145,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1472,(R Z2486 u128 128),Z3574⟩,⟨Z454,Z1726,(R u37 Z2712 37),Z3868⟩,⟨Z759,(R u37 (R u7 Z1971 7) 37),(R Z2907 u128 128),(R Z3962 u90 90)⟩,⟨(R Z1075 u69 69),(R u60 Z2239 60),Z3251,Z4054⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,Z1518,(R Z2562 u58 58),Z3651⟩,⟨(R (R Z540 u76 76) u91 91),Z1763,Z2771,(R Z3903 u90 90)⟩,⟨(R u65 Z843 65),Z2059,(R u121 Z2936 121),(R Z3999 u90 90)⟩,⟨(R u71 Z1167 71),(R u110 (R u101 Z2310 101) 110),Z3319,Z4089⟩⟩,⟨⟨(R u71 Z332 71),Z1564,Z2615,Z3752⟩,⟨Z637,Z1845,Z2797,Z3924⟩,⟨(R u84 Z906 84),(R Z2141 u58 58),(R u57 Z3013 57),(R (R Z4017 u90 90) u91 91)⟩,⟨Z1224,(R u110 Z2373 110),Z3382,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4114,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1239 57),(R u110 Z2378 110),Z3390⟩,⟨(R u7 Z341 7),(R u96 Z1582 96),Z2642,Z3762⟩,⟨(R Z676 u46 46),Z1866,Z2802,Z3929⟩,⟨Z932,Z2191,(R u121 Z3039 121),(R Z4023 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1314 u28 28) u58 58),Z2430,Z3500⟩,⟨(R u65 Z427 65),(R u37 (R u1 Z1666 1) 37),Z2676,Z3833⟩,⟨(R u71 Z736 71),(R u101 (R Z1904 u69 69) 101),Z2847,(R Z3949 u76 76)⟩,⟨Z1025,Z2227,(R u121 Z3149 121),(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z156,Z4151,Z156,Z156⟩,Z1497,(R u57 Z2503 57),Z3593⟩,⟨Z459,Z1732,(R u101 Z2734 101),Z3879⟩,⟨(R u96 Z787 96),(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57),Z3968⟩,⟨Z1122,Z2251,(R Z3261 u128 128),Z4059⟩⟩,⟨⟨(R Z298 u69 69),(R u96 Z1529 96),(R Z2589 u122 122),Z3670⟩,⟨(R Z570 u28 28),Z1799,Z2783,Z3908⟩,⟨Z871,(R u57 Z2076 57),(R u121 Z2941 121),Z4005⟩,⟨Z1177,(R u110 Z2359 110),Z3328,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1248 57),Z2382,Z3432⟩,⟨(R u71 Z364 71),Z1594,Z2646,Z3780⟩,⟨(R u110 Z682 110),Z1870,Z2806,Z3935⟩,⟨(R u84 Z947 84),Z2201,(R u57 Z3111 57),(R Z4027 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1363 u28 28),(R Z2457 u46 46),Z3563⟩,⟨Z444,(R u101 (R u65 Z1692 65) 101),(R u84 Z2683 84),Z3859⟩,⟨(R u71 Z745 71),(R u110 (R u101 Z1933 101) 110),Z2858,(R Z3953 u76 76)⟩,⟨Z1051,Z2232,(R (R Z3183 u46 46) u58 58),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4156,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1505,(R u121 Z2525 121),Z3610⟩,⟨Z493,Z1750,Z2753,Z3892⟩,⟨Z799,Z2049,(R u57 Z2924 57),Z3972⟩,⟨Z1126,(R (R Z2273 u76 76) u124 124),(R u64 (R u60 Z3269 60) 64),Z4064⟩⟩,⟨⟨(R u71 Z320 71),Z1536,(R Z2593 u122 122),Z3708⟩,⟨Z605,Z1818,Z2790,Z3916⟩,⟨Z883,(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122),Z4009⟩,⟨(R u96 (R u84 Z1213 84) 96),(R u110 Z2366 110),Z3337,Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4122,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1279 121),Z2409,Z3443⟩,⟨(R u71 Z370 71),(R u96 Z1634 96),Z2650,Z3786⟩,⟨Z705,(R u101 Z1889 101),Z2830,(R Z3939 u76 76)⟩,⟨(R u84 Z999 84),Z2219,(R u57 Z3124 57),(R Z4032 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4141,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1447,Z2470,Z3569⟩,⟨Z451,Z1712,(R u84 Z2692 84),Z3863⟩,⟨(R u71 Z751 71),(R u110 (R u101 Z1939 101) 110),Z2888,(R Z3958 u76 76)⟩,⟨Z1060,Z2236,Z3211,Z4051⟩⟩,⟨⟨⟨Z261,Z4161,Z261,Z261⟩,Z1509,Z2545,Z3635⟩,⟨Z509,Z1755,Z2765,Z3898⟩,⟨(R u1 Z814 1),Z2055,(R u57 Z2928 57),Z3976⟩,⟨(R u7 Z1146 7),(R u37 Z2294 37),(R u64 (R u60 Z3281 60) 64),Z4085⟩⟩,⟨⟨(R u71 Z328 71),Z1546,Z2601,Z3715⟩,⟨Z628,Z1842,Z2794,Z3921⟩,⟨(R u84 Z894 84),Z2126,(R u60 (R u57 Z3002 57) 60),Z4013⟩,⟨(R u84 Z1221 84),(R u110 Z2370 110),Z3351,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4128,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1310 u28 28) u58 58),Z2418,Z3458⟩,⟨(R u1 Z398 1),(R u96 (R u92 Z1643 92) 96),(R u60 Z2658 60),Z3821⟩,⟨(R u7 Z722 7),(R u101 Z1895 101),Z2837,(R Z3944 u76 76)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2223,(R u121 Z3138 121),(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4146,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1473,Z2488,Z3575⟩,⟨Z455,Z1727,(R u37 Z2714 37),Z3874⟩,⟨Z769,(R u37 (R u7 Z1973 7) 37),(R Z2909 u128 128),(R Z3963 u91 91)⟩,⟨Z1076,(R u60 Z2240 60),Z3257,Z4055⟩⟩,⟨⟨Z289,Z1519,(R Z2563 u58 58),Z3656⟩,⟨(R (R Z543 u76 76) u91 91),Z1765,Z2772,(R Z3904 u90 90)⟩,⟨(R u65 Z845 65),Z2064,(R u121 Z2937 121),(R Z4000 u91 91)⟩,⟨(R u71 Z1169 71),(R u110 (R u101 Z2311 101) 110),Z3321,Z4090⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1565,Z2616,Z3753⟩,⟨Z644,Z1846,Z2798,Z3925⟩,⟨Z909,(R (R Z2143 u46 46) u58 58),(R u57 Z3014 57),(R Z4018 u90 90)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R u110 Z2374 110),Z3384,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1242 57),(R u110 Z2379 110),Z3401⟩,⟨(R u7 Z343 7),(R u96 Z1583 96),Z2643,Z3763⟩,⟨(R Z677 u46 46),Z1867,Z2803,Z3930⟩,⟨Z935,Z2193,(R u60 (R (R Z3076 u28 28) u58 58) 60),(R Z4024 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1355,Z2432,Z3501⟩,⟨Z440,(R u37 (R u1 Z1672 1) 37),(R u84 Z2677 84),Z3841⟩,⟨(R u71 Z739 71),(R u37 Z1911 37),Z2850,(R Z3950 u76 76)⟩,⟨Z1027,(R u60 Z2229 60),(R u121 Z3150 121),(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z159,Z4152,Z159,Z159⟩,Z1498,(R u121 Z2516 121),Z3601⟩,⟨Z460,Z1734,(R u101 Z2736 101),Z3880⟩,⟨Z788,(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),Z3969⟩,⟨Z1123,Z2254,(R Z3262 u128 128),Z4060⟩⟩,⟨⟨(R u7 Z306 7),(R u96 Z1530 96),Z2590,Z3675⟩,⟨(R Z571 u28 28),Z1813,Z2784,Z3913⟩,⟨Z873,(R u57 Z2080 57),(R u121 Z2942 121),Z4006⟩,⟨(R u84 Z1209 84),(R u110 Z2361 110),Z3331,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1251 57),Z2404,Z3433⟩,⟨(R u71 Z365 71),Z1595,Z2647,Z3782⟩,⟨(R u110 Z687 110),(R u37 Z1883 37),Z2807,Z3936⟩,⟨(R u84 Z950 84),Z2202,(R u57 Z3112 57),(R Z4028 u90 90)⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R Z1364 u28 28),(R u110 Z2462 110),Z3564⟩,⟨Z446,(R u101 (R u65 Z1698 65) 101),Z2685,Z3860⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),Z2859,(R Z3954 u76 76)⟩,⟨Z1053,(R u60 Z2233 60),Z3193,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4157,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1506,(R u121 Z2529 121),Z3620⟩,⟨Z496,Z1752,Z2754,(R Z3895 u76 76)⟩,⟨(R u96 Z800 96),Z2051,(R u57 Z2925 57),Z3973⟩,⟨Z1127,(R (R Z2275 u76 76) u124 124),(R u64 (R u60 Z3270 60) 64),Z4080⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1540 96),Z2594,Z3710⟩,⟨Z609,Z1828,Z2791,Z3917⟩,⟨Z884,(R u121 Z2102 121),Z2999,Z4010⟩,⟨(R u84 Z1215 84),(R u110 Z2367 110),Z3338,Z4102⟩⟩⟩,⟨⟨⟨⟨Z35,Z4123,Z35,Z35⟩,(R u121 Z1280 121),Z2411,Z3445⟩,⟨Z386,(R u96 Z1635 96),(R u60 Z2652 60),Z3792⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),Z2833,(R Z3941 u76 76)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2220,(R u121 Z3132 121),(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4142,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1469,(R u110 Z2472 110),Z3570⟩,⟨Z452,Z1723,Z2700,Z3864⟩,⟨Z754,(R u110 (R u101 Z1940 101) 110),Z2889,(R Z3959 u76 76)⟩,⟨(R Z1070 u69 69),(R u60 Z2237 60),(R u64 Z3221 64),Z4052⟩⟩,⟨⟨⟨Z264,Z4163,Z264,Z264⟩,Z1510,Z2553,Z3644⟩,⟨Z519,Z1758,Z2766,Z3901⟩,⟨(R u1 Z823 1),Z2056,(R (R u57 Z2929 57) u58 58),Z3978⟩,⟨(R u7 Z1148 7),(R u110 (R u101 Z2304 101) 110),(R u64 (R Z3288 u32 32) 64),Z4086⟩⟩,⟨⟨(R u71 Z330 71),(R Z1551 u90 90),Z2604,Z3716⟩,⟨Z631,Z1843,Z2795,Z3922⟩,⟨(R u84 Z902 84),(R (R Z2138 u46 46) u58 58),(R u60 (R u57 Z3003 57) 60),Z4015⟩,⟨(R u96 Z1222 96),(R u110 Z2371 110),Z3352,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4129,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1311 u28 28) u58 58),Z2420,Z3469⟩,⟨Z410,(R u96 (R u92 Z1644 92) 96),(R u60 Z2661 60),Z3823⟩,⟨(R u7 Z723 7),(R u101 Z1896 101),Z2839,(R Z3946 u76 76)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2224,(R u121 Z3142 121),(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4147,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1494,(R u57 Z2490 57),Z3578⟩,⟨Z456,Z1728,Z2722,Z3875⟩,⟨Z771,(R u37 (R u7 Z1974 7) 37),(R Z2910 u128 128),Z3964⟩,⟨Z1095,(R u60 Z2242 60),(R Z3258 u128 128),Z4056⟩⟩,⟨⟨Z290,Z1520,(R Z2565 u58 58),Z3658⟩,⟨Z547,Z1773,Z2773,(R Z3905 u91 91)⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u121 Z2938 121),Z4001⟩,⟨(R u71 Z1171 71),(R u101 Z2317 101),Z3322,Z4091⟩⟩,⟨⟨Z334,Z1566,Z2618,Z3754⟩,⟨(R Z647 u69 69),Z1849,Z2799,Z3926⟩,⟨(R Z915 u90 90),(R Z2167 u122 122),(R u57 Z3015 57),(R Z4020 u90 90)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R u110 Z2375 110),Z3385,Z4110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2424422 ok2424422)
