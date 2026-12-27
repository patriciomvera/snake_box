import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125357748158536) (lf 155653) (lf 155653)) (lf 3691405347) (lf 140202833862871) (lf 3359035)) (node (lf 15944596496389) (lf 139100905971869) (lf 62129722712165) (lf 3457393)) (node (lf 12819112095) (lf 7896134315035445444742) (lf 2023603) (lf 98966247473176)) (node (lf 10920940888539839889416) (lf 121510330671253) (lf 3326211) (lf 100067638165556))) (node (node (node (lf 1630343) (lf 125358553464916) (lf 1630343) (lf 1630343)) (lf 103366241173652) (lf 6913040483) (lf 3539273)) (node (lf 30238247673875) (lf 69823350956063) (lf 110016824868412175078228012) (lf 3539325)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 16577781975) (lf 92369446043676)) (node (lf 97318390292621) (lf 5839167561) (lf 3326223) (lf 13087719478))) (node (node (node (lf 24740957888517) (lf 16644833376) (lf 24740957888517) (lf 24740957888517)) (lf 136902151184565) (lf 15839568068) (lf 3211609)) (node (lf 101715094462613) (lf 1441187619047604256) (lf 62129856897071) (lf 12080701492)) (node (lf 2617548835) (lf 909391) (lf 16980599003) (lf 138548935098396)) (node (lf 16040452263) (lf 14832853203) (lf 3522845) (lf 16644522042))) (node (node (lf 5436088337) (lf 9224227824150619963546) (lf 62129454243913) (lf 3359079)) (node (lf 119859250970779) (lf 55531042054213) (lf 132507124990160) (lf 15033171975)) (node (lf 30239321546787) (lf 132506252353681) (lf 69827243663455) (lf 139649252048936)) (node (lf 91882494649641645491191824) (lf 105180088500219139439820828) (lf 3326251) (lf 15033983072)))) (node (node (node (node (lf 2483101701) (lf 138551887888456) (lf 2483101701) (lf 2483101701)) (lf 12550840499) (lf 1843297) (lf 3350935)) (node (lf 46732801155093) (lf 9298023808194401697948) (lf 68727060930661) (lf 3391859)) (node (lf 14966579351) (lf 40136939708425) (lf 137455463973042) (lf 10201096216)) (node (lf 101166882300070) (lf 120960574849172) (lf 3482023) (lf 12080242740))) (node (node (node (lf 22541666230281) (lf 138552693194836) (lf 22541666230281) (lf 22541666230281)) (lf 11437512784544503578662) (lf 6913024035) (lf 3260747)) (node (lf 47832447049751) (lf 69823216705567) (lf 139104396091621) (lf 3441023)) (node (lf 123705863954589) (lf 6241755205) (lf 16712122552) (lf 102265050841116)) (node (lf 1433647) (lf 5839069209) (lf 3211543) (lf 117659958689846))) (node (node (node (lf 9961593105864873607174) (lf 16644866148) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 136902151184537) (lf 108203214782563847118798886) (lf 3277151)) (node (lf 101715631349897) (lf 869299194305052832) (lf 110620845065368920025317422) (lf 12886007872)) (node (lf 55528088969251) (lf 1958095) (lf 2072701) (lf 11274838056)) (node (lf 62125695688745) (lf 68725987057755) (lf 3227943) (lf 117660629778496))) (node (node (lf 14026940553) (lf 103916399665325) (lf 62129454227497) (lf 3539303)) (node (lf 10478164982626875818004) (lf 97926090784102505085681668) (lf 1007735) (lf 15435874311)) (node (lf 56628540153895) (lf 6107603027) (lf 14093884496544902398014) (lf 11543273516)) (node (lf 132503030833321) (lf 139103322218709) (lf 3309873) (lf 15436636262)))) (node (node (node (node (lf 1105927) (lf 14362001487) (lf 1105927) (lf 1105927)) (lf 169328347856916) (lf 53332689952801) (lf 3473729)) (node (lf 83418980732527781374738436) (lf 35738356244535) (lf 68727060930605) (lf 3187075)) (node (lf 35736342749213) (lf 936859236700815496) (lf 8523800631) (lf 116558433779736)) (node (lf 1400875) (lf 52232641470487) (lf 3227913) (lf 125356405981236))) (node (node (node (lf 79791760533807327459983364) (lf 126458199326806) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 105015777091735) (lf 13134568226422340206660) (lf 3342673)) (node (lf 819742003801809030) (lf 106115691372719) (lf 139104396091565) (lf 10201653272)) (node (lf 123705863938201) (lf 14832771277) (lf 8523849851) (lf 10469629980)) (node (lf 7449468971) (lf 6510157849) (lf 3424537) (lf 131953610063926))) (node (node (node (lf 1302663) (lf 138553901154406) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 135255904018598) (lf 3514795)) (node (lf 1269787) (lf 581699) (lf 1974385) (lf 13422362631)) (node (lf 55528357437477) (lf 62127843418129) (lf 1711436586065690716) (lf 116559507521576)) (node (lf 62125695672361) (lf 68725987057749) (lf 3408169) (lf 13423370312))) (node (node (lf 1812127763) (lf 139100906021037) (lf 7449976939) (lf 3211631)) (node (lf 8117414157133615890572) (lf 125908377247941) (lf 1007699) (lf 2031623)) (node (lf 88859811120685952352403462) (lf 14698586323) (lf 3162371) (lf 116559775957036)) (node (lf 132504104607889) (lf 9298154428528259072156) (lf 3473717) (lf 2031811)))) (node (node (node (node (lf 581639) (lf 16107044943) (lf 581639) (lf 581639)) (lf 103916265447573) (lf 123709958095008) (lf 3211591)) (node (lf 117110136348821) (lf 35738356211759) (lf 59930162339885) (lf 3416479)) (node (lf 35736342732825) (lf 745549) (lf 17114800375) (lf 126454038577176)) (node (lf 102816082665643) (lf 1108007568553951382) (lf 3211535) (lf 139650057355316))) (node (node (node (lf 756688309946753158) (lf 139652339056726) (lf 756688309946753158) (lf 756688309946753158)) (lf 136901614297269) (lf 13134568226422339960868) (lf 3375445)) (node (lf 1677910037) (lf 1581121) (lf 9298226494919463764140) (lf 11275395112)) (node (lf 123705863905425) (lf 15906480269) (lf 8523833451) (lf 125354795368476)) (node (lf 16040468655) (lf 6241869851) (lf 3277083) (lf 13087752250))) (node (node (node (lf 3288473613) (lf 16913465468) (lf 3288473613) (lf 3288473613)) (lf 94905178124557991190806554) (lf 1108016365720617126) (lf 3391845)) (node (lf 10404368998033204142098) (lf 1630403) (lf 13577312605488510992432) (lf 14227767303)) (node (lf 55528894341157) (lf 101553901283135817486237712) (lf 139104999932092) (lf 126455112319016)) (node (lf 62126769446953) (lf 68725718556749) (lf 3195179) (lf 14228676692))) (node (node (lf 29138736029715) (lf 106115557073053) (lf 109412288176133265261609002) (lf 3342703)) (node (lf 6375612447) (lf 1630279) (lf 679987) (lf 17046757502)) (node (lf 26940786663461) (lf 6241820693) (lf 3252619) (lf 126455380754476)) (node (lf 3959857203) (lf 69825498701855) (lf 3408183) (lf 13422420040))))) (node (node (node (node (node (lf 286725) (lf 126457259802696) (lf 286725) (lf 286725)) (lf 3691405331) (lf 123710025162911) (lf 3391803)) (node (lf 29139004497941) (lf 139100905906333) (lf 68727060930667) (lf 3482023)) (node (lf 14966595743) (lf 8486430125394151096454) (lf 2056403) (lf 100065759117336)) (node (lf 10920940892388331929608) (lf 120960574963908) (lf 3350935) (lf 102266661453876))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 103366442524820) (lf 7181475939) (lf 3162443)) (node (lf 30238650343447) (lf 34638576148527) (lf 139104396091627) (lf 3359103)) (node (lf 53330676293649) (lf 5436448837) (lf 16577781943) (lf 94568469331996)) (node (lf 846773498580123788) (lf 5839167513) (lf 3457297) (lf 109963377180726))) (node (node (node (lf 9887797121271134789636) (lf 138553498501216) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 136901614280873) (lf 1892455) (lf 3178845)) (node (lf 101715094462601) (lf 175926222913568) (lf 69826572574767) (lf 12214255623)) (node (lf 2886000675) (lf 1712335) (lf 16980598971) (lf 94569274638376)) (node (lf 1450033) (lf 14967070931) (lf 3178785) (lf 138550948364346))) (node (node (lf 82209907429036952849055752) (lf 9224218816401005428890) (lf 62129454243881) (lf 3408231)) (node (lf 1286173) (lf 55530236715013) (lf 1085498367919390896) (lf 15033491552)) (node (lf 56627600613411) (lf 8855378520966094717072) (lf 69826438225983) (lf 98967589650476)) (node (lf 106114751783085) (lf 105181121531399715726917660) (lf 3391789) (lf 15301640259)))) (node (node (node (node (lf 2483134469) (lf 139651399532616) (lf 2483134469) (lf 2483134469)) (lf 12550856883) (lf 6510338141) (lf 3375425)) (node (lf 29139004465157) (lf 9298023808194401632412) (lf 62129722662989) (lf 3539315)) (node (lf 14966841503) (lf 99135754491495030974873608) (lf 2023543) (lf 13087473688)) (node (lf 96768366002312) (lf 1761367) (lf 3514795) (lf 116560312827956))) (node (node (node (lf 40133852274697) (lf 139652204838996) (lf 40133852274697) (lf 40133852274697)) (lf 11437512784544503578646) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 84023517438318590189256710) (lf 106115691405495) (lf 132507057823949) (lf 3473791)) (node (lf 123705863954585) (lf 7315497029) (lf 16712122552) (lf 10469531676)) (node (lf 3288719399) (lf 6510256201) (lf 3227927) (lf 123157516910646))) (node (node (node (lf 1187975) (lf 138553766936676) (lf 1187975) (lf 1187975)) (lf 136901614182553) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 720660063086346376) (lf 869298094524989600) (lf 132507192058031) (lf 1597447)) (node (lf 55528894275619) (lf 1712209) (lf 1711436586065690716) (lf 13087604776)) (node (lf 62126769446959) (lf 68725718605909) (lf 3260711) (lf 126456722931776))) (node (node (lf 11879587985) (lf 103916399665309) (lf 57731139051561) (lf 3359083)) (node (lf 10478164982626875768844) (lf 117111747322053) (lf 974931) (lf 15436144742)) (node (lf 56628540203047) (lf 5704933395) (lf 14093884496544365527102) (lf 13087637548)) (node (lf 106114751766673) (lf 123709890928797) (lf 3375413) (lf 16107044931)))) (node (node (node (node (lf 73735) (lf 15033172047) (lf 73735) (lf 73735)) (lf 1387137825643986964) (lf 12986944728738600452128) (lf 3522881)) (node (lf 99516339658901) (lf 35738356244527) (lf 62129722466349) (lf 3219847)) (node (lf 35736342749209) (lf 110514207752328) (lf 7986798679) (lf 117657945423896)) (node (lf 32438613270563) (lf 122609976533143) (lf 3326217) (lf 126455917625396))) (node (node (node (lf 110511187435657) (lf 131955757547606) (lf 110511187435657) (lf 110511187435657)) (lf 101717107859607) (lf 13134568226422340206628) (lf 3195219)) (node (lf 1253401) (lf 106115691372703) (lf 132507057627309) (lf 10469212167)) (node (lf 106113677893777) (lf 14832738501) (lf 8389615723) (lf 116558702215196)) (node (lf 7449468967) (lf 1549291054145634376) (lf 3490073) (lf 16644489270))) (node (node (node (lf 1433735) (lf 139653412798566) (lf 1433735) (lf 1433735)) (lf 11585104751532957909034) (lf 130857387475110) (lf 3539297)) (node (lf 32437673631771) (lf 680003) (lf 62129856946225) (lf 13422878792)) (node (lf 29139809902597) (lf 62127843385361) (lf 1711436586065690716) (lf 117659019165736)) (node (lf 35737416605713) (lf 53332555767837) (lf 3424553) (lf 1597519))) (node (node (lf 5570256915) (lf 139100906021021) (lf 7315742763) (lf 3244399)) (node (lf 2214846491) (lf 954875284611965122) (lf 1007667) (lf 2031751)) (node (lf 819750800968704134) (lf 1744981) (lf 3187075) (lf 117659287601196)) (node (lf 7084346957107568115856) (lf 1826911) (lf 3506485) (lf 16912449603)))) (node (node (node (node (lf 1122439) (lf 16912449615) (lf 1122439) (lf 1122439)) (lf 103366442524850) (lf 1013431976714698912) (lf 3227975)) (node (lf 98966516727957) (lf 35738356211743) (lf 68726792233005) (lf 3441021)) (node (lf 35736342732817) (lf 876635) (lf 16712130791) (lf 131951596797976)) (node (lf 1417261) (lf 1108003719927611542) (lf 3244303) (lf 102266795671606))) (node (node (node (lf 900812294115631238) (lf 125359358771296) (lf 900812294115631238) (lf 900812294115631238)) (lf 136902151184567) (lf 15839568068) (lf 3424597)) (node (lf 18143619768329) (lf 1441187619047604256) (lf 1957999) (lf 11543085063)) (node (lf 123708011454617) (lf 663631) (lf 8523833435) (lf 126454307012636)) (node (lf 11745452199) (lf 6376087635) (lf 3326235) (lf 13893058618))) (node (node (node (lf 2214731785) (lf 17047683198) (lf 2214731785) (lf 2214731785)) (lf 7010609527555859234970) (lf 62129454243941) (lf 3424613)) (node (lf 10404369013426501148690) (lf 1728707) (lf 13577312605488510795824) (lf 14228185172)) (node (lf 55528894275589) (lf 132506252353737) (lf 1139548160517701820) (lf 131952670539816)) (node (lf 62125695639569) (lf 51132995575837) (lf 3244331) (lf 14362001475))) (node (node (lf 46730922074131) (lf 139101174472877) (lf 16040960235) (lf 3375473)) (node (lf 2080595991) (lf 56630687899719) (lf 13651140118577370775602) (lf 85772107743256)) (node (lf 22542605918217) (lf 5704818709) (lf 3260675) (lf 131952938975276)) (node (lf 3557187619) (lf 69825364451415) (lf 3424567) (lf 116561655005256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131954818023496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959840787) (lf 9371954918371161129118) (lf 3440955)) (node (lf 46731190542357) (lf 7084401006900703232156) (lf 68726792478821) (lf 3539313)) (node (lf 12819095707) (lf 8486466157489704943750) (lf 2056371) (lf 102264782405656)) (node (lf 10920940892388331913224) (lf 120960574963860) (lf 3416479) (lf 13087703092))) (node (node (node (lf 22541666164741) (lf 131955623329876) (lf 22541666164741) (lf 22541666164741)) (lf 1499191) (lf 6778806307) (lf 3195211)) (node (lf 47832447000599) (lf 34638576148511) (lf 139104127639781) (lf 3383707)) (node (lf 87046200935750735069642768) (lf 7315529805) (lf 16577650871) (lf 98966515908636)) (node (lf 1062952877965025450) (lf 6510272585) (lf 3358995) (lf 12214460470))) (node (node (node (lf 95118293082253) (lf 126459138850916) (lf 95118293082253) (lf 95118293082253)) (lf 136901614280857) (lf 61029808365607) (lf 3277149)) (node (lf 88520954912905) (lf 869299194305118384) (lf 69826438324327) (lf 12214919222)) (node (lf 24741763391523) (lf 1695943) (lf 16846250171) (lf 98967321215016)) (node (lf 35737416622125) (lf 14967070875) (lf 3178789) (lf 13087801408))) (node (node (lf 10805715081) (lf 106115557187757) (lf 57731273269289) (lf 3424615)) (node (lf 51129505521685) (lf 55531042086981) (lf 132507124760752) (lf 15301640199)) (node (lf 30239724216359) (lf 1728595) (lf 14093884496544902529118) (lf 100067101294636)) (node (lf 132504104607919) (lf 123709890978005) (lf 3457325) (lf 15302418532)))) (node (node (node (node (lf 2483200005) (lf 14227767375) (lf 2483200005) (lf 2483200005)) (lf 1482805) (lf 53332690051153) (lf 3408193)) (node (lf 46731190509573) (lf 9298023808193998979228) (lf 62129722662957) (lf 3252619)) (node (lf 1318945) (lf 110514274869385) (lf 8523800679) (lf 109961363914776)) (node (lf 101166412513416) (lf 6376054807) (lf 3547567) (lf 117659824472116))) (node (node (node (lf 40134926016521) (lf 123159664394326) (lf 40134926016521) (lf 40134926016521)) (lf 11437512780695877238806) (lf 1876069) (lf 3342667)) (node (lf 84023517546408279781031942) (lf 106115691405487) (lf 132507057823917) (lf 3539327)) (node (lf 123708011454623) (lf 7315628109) (lf 16712122552) (lf 13087506460)) (node (lf 7449485359) (lf 6510256153) (lf 3277079) (lf 125356540198966))) (node (node (node (lf 1302673) (lf 139653278580836) (lf 1302673) (lf 1302673)) (lf 7084382990303170461848) (lf 108203214782563847118569510) (lf 3342687)) (node (lf 828750302635278484) (lf 1597507) (lf 9372026984762365821102) (lf 1105987)) (node (lf 29140078370853) (lf 62128917192781) (lf 208915598884972) (lf 109962437656616)) (node (lf 35737416605737) (lf 51133398294557) (lf 3326247) (lf 138551351017536))) (node (node (lf 14027202705) (lf 139100906021045) (lf 62129453998121) (lf 3195245)) (node (lf 103914654638229) (lf 125907840344261) (lf 974899) (lf 16107044871)) (node (lf 88858040197222780681601030) (lf 102157552558725185994768402) (lf 14093884494345342271550) (lf 109962706092076)) (node (lf 132504104607917) (lf 139103322218653) (lf 3391797) (lf 16107724912)))) (node (node (node (node (lf 188423) (lf 15301640271) (lf 188423) (lf 188423)) (lf 1387137825643986964) (lf 123710025212113) (lf 3547567)) (node (lf 117108525703317) (lf 35738356244511) (lf 68726792429645) (lf 3375485)) (node (lf 53330676293663) (lf 114362699792520) (lf 7986798647) (lf 123155503644696)) (node (lf 10994520702001000833058) (lf 1108007568553951430) (lf 3244301) (lf 131953475846196))) (node (node (node (lf 110512261177481) (lf 16644751446) (lf 110512261177481) (lf 110512261177481)) (lf 9076653869361651925158) (lf 13134550210374361710628) (lf 3277139)) (node (lf 18143619768341) (lf 105015911309487) (lf 139104127590605) (lf 10470088732)) (node (lf 123705863938193) (lf 15906480325) (lf 8389615707) (lf 117658213859356)) (node (lf 7449600047) (lf 6376104027) (lf 3162395) (lf 138550679928886))) (node (node (node (lf 1433759) (lf 16644964464) (lf 1433759) (lf 1433759)) (lf 11585104751532957909018) (lf 135255433986214) (lf 3228003)) (node (lf 32437539397651) (lf 811075) (lf 62129856913457) (lf 1105999)) (node (lf 55528894308389) (lf 62128917192721) (lf 139105000063196) (lf 123156577386536)) (node (lf 62126769446957) (lf 68725987057741) (lf 3457321) (lf 1695939))) (node (node (lf 82814444134824463330082835) (lf 106115557138605) (lf 7449960547) (lf 3285391)) (node (lf 2214846487) (lf 1026932878649893058) (lf 811091) (lf 16912449543)) (node (lf 1035923583082487942) (lf 51132995624981) (lf 3195139) (lf 123156845821996)) (node (lf 1466419) (lf 69825498701915) (lf 3522869) (lf 16913031292)))) (node (node (node (node (lf 1237127) (lf 117661971955796) (lf 1237127) (lf 1237127)) (lf 846777897163571348) (lf 123709957996704) (lf 3260743)) (node (lf 116558702772373) (lf 69823350956087) (lf 110016382146554406048989228) (lf 3473789)) (node (lf 53330676293661) (lf 12175328519692063703106) (lf 16712130775) (lf 16644243480)) (node (lf 59926672416811) (lf 1108007568553853078) (lf 3260687) (lf 105565330604086))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (lf 136901614297257) (lf 1933541) (lf 3490133)) (node (lf 2214797321) (lf 175926223028272) (lf 69826572574827) (lf 11543830572)) (node (lf 123708011454609) (lf 647239) (lf 8523833403) (lf 131951865233436)) (node (lf 12819226795) (lf 6376087579) (lf 3391773) (lf 117660227125306))) (node (node (node (lf 5435957257) (lf 139654889193596) (lf 5435957257) (lf 5435957257)) (lf 9224227824150620029098) (lf 57731273498697) (lf 3457381)) (node (lf 102815008792731) (lf 1613893) (lf 13577312605488242360368) (lf 14362001415)) (node (lf 88255274378863047984037892) (lf 123709085524113) (lf 139104060407996) (lf 16644374568)) (node (lf 62126769446929) (lf 68725718556701) (lf 3260715) (lf 14362894422))) (node (node (lf 29139004465171) (lf 103915996946589) (lf 15906726059) (lf 3408241)) (node (lf 6375596059) (lf 98530627489893313900199942) (lf 2056439) (lf 92369177608216)) (node (lf 57727649128487) (lf 12544200348022960848916) (lf 3285391) (lf 16644407340)) (node (lf 3557187603) (lf 69825364418591) (lf 3473719) (lf 117661166649416))))) (node (node (node (node (node (lf 1589382) (lf 16644636744) (lf 1589382) (lf 1589382)) (lf 12282405043) (lf 9371950412022486253726) (lf 3522875)) (node (lf 29138736029701) (lf 9298023808194401697964) (lf 68726792478765) (lf 3359091)) (node (lf 14966579355) (lf 1646665) (lf 1728691) (lf 105563317338136)) (node (lf 101716705222793) (lf 117112082825364) (lf 3449251) (lf 109963242962996))) (node (node (node (lf 40134925950981) (lf 16644735060) (lf 40134925950981) (lf 40134925950981)) (lf 11437260579116744491030) (lf 7181492323) (lf 3244363)) (node (lf 47832446984211) (lf 69823216705591) (lf 139104127639725) (lf 3408255)) (node (lf 106113677910173) (lf 5436448781) (lf 2040054) (lf 100066027552796)) (node (lf 1062952877965025420) (lf 6510272537) (lf 3178773) (lf 116560447045686))) (node (node (node (lf 112160656195725) (lf 131956697071716) (lf 112160656195725) (lf 112160656195725)) (lf 136902151184553) (lf 108203214782563847118798918) (lf 3211615)) (node (lf 101715631349909) (lf 869299194305118368) (lf 69826438291503) (lf 12483354682)) (node (lf 29139809902627) (lf 1827023) (lf 16846119099) (lf 100066832859176)) (node (lf 35737416622121) (lf 1810525) (lf 3211559) (lf 116561118134336))) (node (node (lf 11879456905) (lf 139101174472891) (lf 62129454227529) (lf 3457383)) (node (lf 10477894764999764770828) (lf 55531042021381) (lf 132506990543024) (lf 15301927012)) (node (lf 56628003282983) (lf 5839167571) (lf 14093884496544902529086) (lf 102266124582956)) (node (lf 106114751766697) (lf 123709890977949) (lf 3178801) (lf 15435874371)))) (node (node (node (node (lf 4630814725) (lf 14228774996) (lf 4630814725) (lf 4630814725)) (lf 169328347856932) (lf 53332690051105) (lf 3440961)) (node (lf 46732801187861) (lf 1564735) (lf 68727060930637) (lf 3449251)) (node (lf 18144022470681) (lf 114362699792580) (lf 8523800663) (lf 10201194520)) (node (lf 101166882300040) (lf 5839052823) (lf 3383707) (lf 123157382692916))) (node (node (node (lf 40134926082057) (lf 125358687682646) (lf 40134926082057) (lf 40134926082057)) (lf 11437512784544503480342) (lf 59930162274341) (lf 3178833)) (node (lf 118209782210711) (lf 106115691405471) (lf 139104396091597) (lf 10200743943)) (node (lf 88521223381137) (lf 14027432133) (lf 2039992) (lf 109961632350236)) (node (lf 3154468903) (lf 5704851481) (lf 3408153) (lf 126456051843126))) (node (node (node (lf 1433745) (lf 131956831289446) (lf 1433745) (lf 1433745)) (lf 9150418326558640242840) (lf 135255904018630) (lf 3490145)) (node (lf 828750302635278472) (lf 565315) (lf 9372022478413690945710) (lf 1597575)) (node (lf 24741763391493) (lf 53331750395921) (lf 208915598884956) (lf 11274936360)) (node (lf 26941055115281) (lf 68725718605853) (lf 3375401) (lf 13422362691))) (node (node (lf 1543675923) (lf 103916399599773) (lf 1925227) (lf 3309933)) (node (lf 8117414157133615939724) (lf 125908377215173) (lf 1007715) (lf 16107233392)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 115457101795695841518534718) (lf 11543371820)) (node (lf 132503030833297) (lf 139103053717661) (lf 3424565) (lf 2031683)))) (node (node (node (node (lf 319495) (lf 15435874383) (lf 319495) (lf 319495)) (lf 169328347742228) (lf 123709958095056) (lf 3178821)) (node (lf 117110136316053) (lf 69823350956091) (lf 68726792429613) (lf 3391869)) (node (lf 18143888220177) (lf 114362699776136) (lf 7986667575) (lf 125354526933016)) (node (lf 10994736874783114616866) (lf 999917328870719638) (lf 3162383) (lf 138550545711156))) (node (node (node (lf 110512261243017) (lf 138552827412566) (lf 110512261243017) (lf 110512261243017)) (lf 9076653868811560468630) (lf 13134568224772871192612) (lf 3342675)) (node (lf 13745439023113) (lf 105015911309471) (lf 139104127590573) (lf 11274616839)) (node (lf 123708011454621) (lf 15906611405) (lf 8389615675) (lf 123155772080156)) (node (lf 12819243183) (lf 6241869907) (lf 3195163) (lf 139650191573046))) (node (node (node (lf 927837191354318982) (lf 138554572243056) (lf 927837191354318982) (lf 927837191354318982)) (lf 11585104749883086422042) (lf 1108016365720617126) (lf 3375461)) (node (lf 50031738724379) (lf 1614019) (lf 13577312605488510992464) (lf 1695879)) (node (lf 55528088969221) (lf 101553310987325458780586000) (lf 139105000063164) (lf 125355600674856)) (node (lf 35737416572945) (lf 68725987057693) (lf 3522857) (lf 14227767363))) (node (node (lf 1220629) (lf 139101174472885) (lf 7449960491) (lf 3309935)) (node (lf 4228128799) (lf 1026937276964839618) (lf 811059) (lf 16912539772)) (node (lf 1384489) (lf 46734814781461) (lf 3227907) (lf 125355869110316)) (node (lf 3691421747) (lf 69825498701911) (lf 3359031) (lf 17047249022)))) (node (node (node (node (lf 1368199) (lf 123159530176596) (lf 1368199) (lf 1368199)) (lf 101167217918100) (lf 123709823778976) (lf 3342663)) (node (lf 1237015) (lf 69823350956079) (lf 110016824881924623630434348) (lf 3506557)) (node (lf 35736342700049) (lf 1794243) (lf 16712130743) (lf 138548666662936)) (node (lf 11068532859376786243596) (lf 6510272597) (lf 3293455) (lf 12214362166))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 136901614297241) (lf 1876164) (lf 3539285)) (node (lf 10330320810210796666888) (lf 175926223028256) (lf 69826572574823) (lf 12080021511)) (node (lf 7084274890716363292816) (lf 778319) (lf 16980599019) (lf 16644276252)) (node (lf 16040452267) (lf 14967087323) (lf 3490077) (lf 131953878499386))) (node (node (lf 3288604689) (lf 9224227824150620029082) (lf 57731273498665) (lf 3539301)) (node (lf 119857371906203) (lf 55530505183301) (lf 13577312604388730732592) (lf 14362402902)) (node (lf 1368103) (lf 132505178546321) (lf 2089087) (lf 138549740404776)) (node (lf 91882494582086001678942224) (lf 68725718491165) (lf 3309867) (lf 15033172035))) (node (node (lf 46732801122323) (lf 139100905971885) (lf 1941613) (lf 3441009)) (node (lf 6375596055) (lf 127008023060679) (lf 2023635) (lf 94568200896536)) (node (lf 10920940892388331929636) (lf 117112149942421) (lf 3293443) (lf 138550008840236)) (node (lf 3959873587) (lf 105784551419033653416149022) (lf 3522871) (lf 123158724870216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaf242fc5010435 0xbbc1c1486183aa 0x5ac260844890c7 0x112427b822882d7) (w 0x90c296486582d2 0x4d4094805690cf 0x165c34885e68253 0x17b209ac04903be)) (q (w 0x160c2c041df8d32 0x161c2f74581800a 0x21a623f843c8bcf 0x189a435c3e90aa9) (w 0x1418e85770d1a 0x21be254843c90db 0x842309c58d0c25 0x1a0c32e487183ee))) (q (q (w 0x10cc43ac5f110e7 0x142bc857690ef 0x15d434985988aef 0x183a2bcc0050092) (w 0x1f4400348798d1e 0x1a942fb47d18da6 0x8a443dc60b0bef 0x14540e681690576)) (q (w 0x21fe352866090fb 0x14aa440c3610835 0x1a6434b4883847e 0x1832442c60d0d2f) (w 0x221415f48878d32 0x222e0fc82109113 0x1a6a31ec58b0c79 0x154c108888d8bce)))) (q (q (q (w 0x554107488f83f2 0x224e28c85289123 0x83a44ac4ad0879 0x160c2d04897829a) (w 0x168630f85838092 0x13ea44cc045034d 0x163c1b286878d0e 0x4e609c80568b1f)) (q (w 0xe5244dc3dd0a9d 0x16342fa489d86de 0x227e352860a8beb 0x17ea450c3710a11) (w 0x228e35485fb8d1e 0xb0a452c3f30ac9 0x81c10d48a78232 0x199434786a89153))) (q (q (w 0x22ae35286a28ccb 0x14b22ffc58d0bfd 0x147c29648ad8a3a 0x227e44f86a2915f) (w 0x9b410d48b18582 0x22d644f85669167 0x19f245bc8ab0cf5 0x11ec22748b98d2e)) (q (w 0x22f61b7839a9177 0x14b245fc60d0585 0x194432748c1848a 0x230e44282c28c9f) (w 0xe12462c51b0a51 0xfbc2ac48c787d2 0x232e1f583849193 0x149a466c4ff0a4d))))) (q (q (q (q (w 0x140410f48cf8a36 0x234e280852891a3 0xc742cc86930c49 0x1a9433d48d58092) (w 0x23660e6876c91af 0x14ba46dc5f70b9d 0xa4443e48dd8482 0x237e122852e90fb)) (q (w 0xaf2470c239115d 0x19d42e548e3916a 0x111622285668b97 0x15643e482770f19) (w 0x33e09d80ce91cb 0x4ee2dc86750bb9 0x1a2eec2ef0875 0x196a3dcc7b90d8e))) (q (q (w 0xd6c20f465b8d1e 0x1b6c407805691cf 0x23a6124852e901f 0xc52475c2430a5d) (w 0x82410d48ed86b6 0x1d2c35c800691df 0x23c644385bc8e97 0x1102479c4b70879)) (q (w 0xbbc21f42ed85da 0x176634985d891eb 0x196247bc1df0c19 0x1fc40034887910e) (w 0x1fb400347f18de6 0x1a642f146ef8dde 0x16de34985b68bc7 0xbfc22a47ed8b52)))) (q (q (q (w 0x1b243e2800691f3 0x23ee1eb80ea8f8b 0xc54189832f05ed 0x23fe258855691fb) (w 0x240616b82d90625 0x19f432cc6990cb1 0x1af43b580069207 0x179634185e48d7b)) (q (w 0x17c22c6c58d0b81 0x146c22845c18b12 0x6dc08080568ed7 0x6de15780568203) (w 0x68c0d28339008d 0xabe43a8434808f 0x1a19cc1f70425 0x1a72358c6b10e16))) (q (q (w 0x13f412f470b8d06 0x146c28e8304920b 0x242629b854e920f 0x242e29884970a99) (w 0xe6a3c2c785000d 0xaea486c2ff0a42 0x19d430e490f8522 0x23c647882c28c3b)) (q (w 0x85c2f68585117d 0xcd419985548b0b 0x107c081813e8bdb 0x11fc2ee413f882e) (w 0x9fc258855c882f 0x22fe28c85268bbb 0x16f2488c8f7042d 0x1b6c00345bd8d32)))))) (q (q (q (q (q (w 0x244e123852e8db7 0x1a330c8d70cc1 0xfb42ac46b58d6a 0x1e16360878491af) (w 0x1b6a35ac72d0d69 0x150419046db8fb2 0x1a3ecc53f0e5b 0x39a3f0c6e30fc2)) (q (w 0x92c29748f191e2 0x245e1398558922b 0x6da48cc3f70ad1 0xdbc1c241b7855a) (w 0x247604a83ef1237 0x1a3d0c7a1000d 0x162c2df47d58faa 0xad615a825c8b17))) (q (q (w 0xdf22dfc6250639 0xad248fc3690796 0xadc12f42b58332 0xad402b82b781ba) (w 0x248e279854e9243 0x249628882a70455 0x83a31dc68f0c75 0x13cc21a887590ea)) (q (w 0x13cc2b4492789de 0x14f4129492989da 0x15b4274856a9257 0x41c1e284048ad7) (w 0x12fc23188648adb 0x1cb2496c511053a 0x15742ac84a3095e 0x12be347869a8947)))) (q (q (q (w 0x10ca396c5310a99 0x7e4107492f8842 0x12fc1fb856a9263 0x15cc311831c9267) (w 0x7c40f280568ae7 0xde01b818e83cb 0x1a520c7c2ff089d 0x1a942f546238bee)) (q (w 0xa7415e46a38d46 0x1296252843c926b 0x2442b886910b4d 0x11f41904091800a) (w 0x22410b447d866e 0x484461854c8b4f 0x155c19987d8926f 0x11940c044a38946))) (q (q (w 0x13b447147d982d2 0x5a40bf48e389e6 0x13bc2a6493988be 0x5c116493b8866) (w 0x221415e493d802a 0x14540b48228927f 0x250e28d88f89283 0x4e247cc52111f1)) (q (w 0x13bc219412b8256 0x162434d865d0aa6 0x4e62f785f10b0e 0x1a2c3c6510b65) (w 0x8a22d9c7f70df2 0x18a2151c1650546 0x19142bec31d0afa 0x53e0a781848c53))))) (q (q (q (q (w 0x14b2328c4fd0a4d 0x119c21c46f98496 0x108421847f785c2 0x251e32c85d0928b) (w 0xc724a4c119057d 0x21e42e946278c4e 0x174e34785d290f3 0x14a243cc8790309)) (q (w 0x1a442cb494b89fa 0x17524a6c0490c5e 0x17ec4a045898b12 0x41c070494f8c1e) (w 0x254604c821c81c3 0x108422349538502 0x1224abc2fb12ab 0x1a3c2d845998b32))) (q (q (w 0x1a3e244854c8b63 0x15a32ec70b0cb9 0x8aa385c1eb03c6 0x60a4acc0a50a2e) (w 0x17042ea495b82be 0x175617089448b83 0x15e24a2c1550671 0x83a4aec0a30142)) (q (w 0x21ec4ac495f83ee 0x258614881ff0576 0x258e213842910d9 0x10ca4b2c26b0435) (w 0x13dc2a989678cba 0x141c1c3455389e6 0x141c110421f843e 0x25ae1f5838892d3)))) (q (q (q (w 0x149a4b6c3ef0709 0x7dc116496f8a3a 0x24e44a3843292e3 0x6124b9c42108be) (w 0x8824bac15508d2 0xafa4bbc20904d2 0x18b418e487b90f6 0x25e61eb854e8c5b)) (q (w 0x1eda4bdc87f0b9d 0x88a4bec8390a2e 0x14543db497f8486 0x31401c47b790a6) (w 0xf0423e40c580ca 0x140c16d85590aae 0x11f634685908783 0x15c634885710009))) (q (q (w 0x3c6022812f01e1 0xe62097c5310ad1 0xc5a2c8c09f07e6 0x12bc2a7431785ba) (w 0x1b1c02b44af8bde 0x1b1e04f83988bdf 0x1a4c0c4af0421 0xd0c27247dd8fba)) (q (w 0xb6418749838692 0x7dc44b498585ae 0x5640a68756930f 0xacc15880569313) (w 0xccc198830e8563 0xcdc23d83208663 0x12ba199c4e509ce 0x1fa400343378a62))))))) (q (q (q (q (q (q (w 0x1e8636287a0895f 0xdde27a83770869 0x170610985c102fd 0xbda18fc31f000d) (w 0x261419942f785ae 0x1fa60fb89408667 0x115a4c2c1550eed 0x141412d498b8976)) (q (w 0x19d42ce425b84c2 0x148417f839c84c3 0x1676298854e8a0b 0xe5e1cb84ff0739) (w 0xe7629883c70a9d 0x170a4c0c08f1301 0x165e02485970d22 0x23524c6c15f08a1))) (q (q (w 0x211a4c7c3fd07f6 0x55438b499182aa 0x1eec2f749938dfa 0x1eee44682168bdf) (w 0xd9c41949958a9e 0x18943498670932f 0x1a1a312c31d0992 0x12cc27346718d4a)) (q (w 0x1ae03581008967 0x181a080c6a50c01 0x5a40c046018c2a 0x15d62ba80048c0f) (w 0x7f40fd81530aed 0x26061ee89808d0f 0x1a130c2610091 0x108422447e58fca)))) (q (q (q (w 0x15b24cdc4bf1333 0x6c062456d868e 0xc0e16c8302818b 0xc02267c349099d) (w 0xb64182430185b2 0x101e1a38406860b 0xbd21a4c3490999 0xd1c20242f585ae)) (q (w 0x5ce00f8172868f 0x2c20bac01f02e9 0xd0c1b140b1803a 0xe600d80388687) (w 0xbca01dc01b0075 0xb6448342f385ae 0x2ae00a80aa86c7 0xd5a056c0150159))) (q (q (w 0x6417e43578676 0xc6009803085fb 0xffa174c2cf05d1 0xd0426443ff867e) (w 0xd6619d8358880b 0xdb2215c2d50855 0x5c0b7436d85a6 0x5b600b816c82df)) (q (w 0x33a0b8c01702e1 0x7fc49240cf8492 0xad610582b48993 0x22ba0b5c51502d5) (w 0x240447e44cd847a 0x128e16b84a291fb 0x1892480c2d512c5 0x82c49046258682))))) (q (q (q (q (w 0x248600a895c920f 0x12199c9830665 0x15fc002457b8af6 0x15fe2cd8048800b) (w 0x18a024c59f0091 0x169403a40638b46 0xc76315831c80eb 0xdb22cdc63306d9)) (q (w 0x18dc1b6459f8c6a 0x10ae32a842a86db 0x13ea23cc66b08f1 0x1a2c27d45a38d12) (w 0x1d6352807489f7 0x199a23cc6a508f1 0x1a0c34045a58d06 0x18e34180628c57))) (q (q (w 0x168a301c6990c05 0x18542eb45a38d32 0x16d634885b48baf 0x15d230ac6930cd9) (w 0x1a4c2df45758d26 0x166e349859a8b7f 0x16aa30dc68d0c35 0x1a342e445ab8d1a)) (q (w 0x10ae346842a8b93 0x122bdc6750af5 0x192c02440058c96 0xc76325831c8093) (w 0x16ea2c9c6090b25 0x18242e645bb8c12 0x178630485e08b9b 0x1a16bc2d7000d)))) (q (q (q (w 0xb3400342db85b6 0xb6616c8006859b 0x1a304c6cb000d 0x1fd400346338fa6) (w 0xc863678320800f 0xbf619e82d105f9 0xc0a19ec6d70fa9 0xd141804303868a)) (q (w 0xc161a283048603 0xb321a2c34506c5 0x8416c42cd8d9a 0x46008860885b3) (w 0xc821b1c6d50c65 0x1b9c3f243218dae 0x12be37584ae8c13 0x1a319c6df0fb9))) (q (q (w 0x7fc43e40078dee 0x18de13789068c6b 0x1714313849502b9 0x15a0aec5710aee) (w 0x7dc1144571867a 0x192e0fb822a8b8b 0x195639081550e71 0x6dc02b80dd04b5)) (q (w 0x1d5c244875a8ccf 0x160421286708cd7 0xfdc316857d0b3e 0x1404482459f87ea) (w 0x78c0f586668cdb 0x7f42bb466784ca 0x1484181467583f6 0x17e2340c3970732)))))) (q (q (q (q (q (w 0x192c108868383be 0xd8c2bc468983ee 0x160c32642cd859a 0x1a3613788988d17) (w 0x1a460e5848311a9 0x8a2349c5030709 0x5440c246998a22 0x1b2e0af89428d4b)) (q (w 0x9dc120894b0ab1 0x10f419a82f284ef 0x147441842f3887e 0x1b3e29386cd8a36) (w 0x14f42b446d58746 0xfcc200885b0a22 0x1b5441a88410832 0xeb41d182910c6a))) (q (q (w 0x464161860b1156 0x25bc3de4401839a 0x10061d184010f82 0x250436ac8cf0e31) (w 0xa4415e860b0bee 0x1004382871d03fe 0x25bc3b94401839a 0x10043be86ff0746)) (q (w 0xe8c4b787528803 0x100620086fd0eba 0x1bec1d1896f0e69 0x1ea2200c4010e7e) (w 0x1c0c36bc3a312de 0x100636d84010f66 0x149c27e851d11c9 0x1bf627e85588dd7)))) (q (q (q (w 0x149a382c15112e5 0x9dc38e46fd8dfa 0x1c1e38f87010e0e 0x1e5c41b82411159) (w 0xe8c3f886eb0f9a 0x100636d84010e0e 0x1b3a375c98b0acd 0x1c1e2fb89591282)) (q (w 0xa440ff89490c16 0x1fc435887b90d6a 0x100611284008e7f 0x1bf23aec1cd0579) (w 0x17dc4a0477d8502 0xaf428d860b0f26 0x7340ff82910a56 0x1df43b18783049a))) (q (q (w 0x2aa3bec2b9044a 0x11423dec0d90fda 0x10023e0c5670976 0x177c0cb44018efa) (w 0x1f82002c0050efb 0xd3446a47cd8836 0x1bf614186fc869b 0x1012200c4010e7e)) (q (w 0x1fda33bc0490cee 0x1004003473f891a 0x36409d81968803 0x2524467873a8277) (w 0x77c2fb860d1282 0x8423e9c2910bd6 0x231441147d58112 0x1f7630585f71282))))) (q (q (q (q (w 0x1f4c3ea87331292 0x9340fb86b10dfa 0xa4411282b9041a 0x18340ef88968dfb) (w 0x1f9637f87d38eba 0x1d743f6c8cf0ef1 0x77c2fb860d1282 0x1d723fac2910bd6)) (q (w 0x1fd43ea87710fba 0x7dc14886fd0fca 0x89415c820d049a 0x1c1c2f546fd8f72) (w 0x224148888b0e0f 0x1bf4414871f0f86 0x10063f8840103ee 0x159c2e284bb1319))) (q (q (w 0x1f0e45185668dfb 0x14440b284c30452 0x1f1413b87848fbb 0x7fc38387d484ef) (w 0x73c01f819e8e0f 0x1c1e38386da839f 0x1d61b580a100e9 0x149c28c851d1071)) (q (w 0x940c047e58746 0x1b6c15387e48feb 0x100435882770e0e 0xbc236818484ef) (w 0x65c06c82588803 0x12413085df0b72 0x986341821284b3 0x9de3dc82770fe1)))) (q (q (q (w 0x5a4383c4210895 0x5a422f87068fcb 0x9dc00347078a2a 0x143425f856684ef) (w 0x210628789188fef 0x1fda20dc34b0835 0xa5c42dc2bd113e 0x8ec294487d8a7a)) (q (w 0x113c0e081729133 0x239617f88f902e7 0xd22482c2dd0869 0x70622784550382) (w 0x1f821a4c2391151 0x14f43fb48a98242 0x246629e8840920f 0x22c614b88b1120d))) (q (q (w 0x249605783470729 0x1cda481c90309b1 0x10ca4a5c1210232 0xa5c420495d82a2) (w 0x23843c249638a7a 0x260e13b87a112e7 0x262e210845f0865 0x267614f82a10afd)) (q (w 0x17c24cfc14d0b09 0x84c22389a18b4a 0x268e30d867505fa 0xafa492c9250735) (w 0xe8c3fe49a591ee 0x147c29349a7875e 0x26ae126852e9353 0x26be10689ad9352)))))))) (q (q (q (q (q (q (q (w 0x5344c249b18572 0x26ce25886ee930b 0x269644582971349 0x22623cec9a90f39) (w 0x26d63d088998a3e 0x27c11b479d8f3a 0xc5a4dcc15f136f 0x137c21c80230696)) (q (w 0x1e764d8879c862f 0xb2c16382b30e15 0x1e744c149b18476 0xa042ac427784ee) (w 0x252614b89488f3b 0x5fa4c1c8b709b1 0xaa42b4498d931a 0x12f424084d89377))) (q (q (w 0x1374208856a937b 0x120421184328823 0x12fc2868564937f 0x9de13b87f09383) (w 0x241a4e1c5c902e1 0x2244d249c5852e 0x5bc2e585b8938f 0x6cc0a183bd01b2)) (q (w 0x15a42b380a10146 0x8a44958255138a 0x17dc08088ab0992 0xa440ff82bf0c16) (w 0xe22e5c53d0a22 0x2726189830f00d2 0x16fa13bc2770e95 0x272e4df843905ca)))) (q (q (q (w 0x26ee29e83f91375 0x273616982d50ce1 0x273e1a0833f0ac9 0x3de07b80f90ad1) (w 0xaf24e8c64707fd 0xafa149c1c70526 0x23924e9c113052a 0x15d42e348e58a42)) (q (w 0x275e25b884693ab 0x276619d834109b9 0xafa4edc2970eb9 0x15dc4ce49dd823a) (w 0x52421949df82a6 0x278e33a862693c3 0x1ce24f2c1f90fa9 0x1dda4f3c73d0952))) (q (q (w 0x275a4f4c77b0952 0x12a437749d78962 0x1556254855493d7 0xaf24c6c4bb1319) (w 0x27be14b89ed83b2 0x15a24f8c121057d 0x27ce455841907e6 0xd5a1f1c64307c5)) (q (w 0x8142bb4643929a 0x272c24585be929b 0xa9411549bf937e 0x26e64dc8182854b) (w 0xafa4e5c477032d 0x22543bf49f58226 0x940ab818493ef 0x27ee08f857e93f3))))) (q (q (q (q (w 0x27f60a2816102fd 0x15dc0a7c025029d 0x7543a149fd93fa 0x278621289e093ff) (w 0x1b0a317c62f06ad 0x123c2a54a01927a 0x3ec12a454b87b2 0x18a631483e09407)) (q (w 0x281639e827d0ef5 0x281e0eb811f0585 0x282637087df11a9 0x282e37687eb11a9) (w 0x127624e831d0cdd 0x159a0f0c5e903c1 0x7fc4a045e9854e 0x25364a68252941b))) (q (q (w 0x2352507c1470ae9 0x17642cc4a1183ae 0x71c14f82bc9427 0x7fc05182a4838f) (w 0xa8e0ff82a2854b 0x95250ac1ad0c49 0xdac2d140f381e6 0x3cc15f4205840a)) (q (w 0x73449b40f3852a 0x28264098a08852b 0x2562483c8a3120d 0xa9c0ff89191146) (w 0x34c08780e89233 0x229e0ec88a6821f 0x11cc06c85bb0c59 0x1c450bc25304aa)))) (q (q (q (w 0x5cc22a4a1984aa 0x125c4ae41738a36 0x1534446820e9437 0x135a50ec48902aa) (w 0x153250fc54d1172 0x125c510c8730d3a 0x9e41644a1b9436 0x16243ec4a2383da)) (q (w 0x289644b814d0be2 0x289e39688b909b1 0x28a610082030ae9 0x17f2515c4f30acd) (w 0x2541c24a2d8b4a 0x168417e4a2f87d6 0x59e224844702ce 0x168617e861b0c4d))) (q (q (w 0xfcc518c10d0831 0x824134821a9467 0x7dc14e822a946b 0x28e614e8688946f) (w 0xbf251dc15b0425 0x112c30cc5750c32 0x13ae275836706d6 0x227251ec2431469)) (q (w 0x18ac308489d8a3a 0x290608a82be947f 0x22e426d429b8536 0x141c1c245518aa2) (w 0x290e30989f09173 0x1a0243cc8790585 0x87a522c09f07e6 0x22ec21e421f85ae)))))) (q (q (q (q (q (w 0x291e2f682f49177 0x1562524c1d90801 0x128c21d4a4b87d2 0x253c49a443b8952) (w 0x17aa251c1d9053a 0x22434444a98ce2 0x293e47b87d4949b 0x111a528c5030aad)) (q (w 0x48416046618cc2 0x22460fb889094a7 0x84252ac48d09b1 0x23c1618a5791ee) (w 0x198426e4a59823a 0x294e44f8a528cc3 0x10da4c5c1551315 0xd541a64a5b89ea))) (q (q (w 0xe5e04f8396869b 0xe0a52ec53b11a9 0x72c1604a5f86de 0x14e452e4a61853e) (w 0x298e43484da94bb 0x702532c2810439 0x13bc22344a5894a 0x4240584a678fee)) (q (w 0x42652b89f08163 0x2c61cd80b10729 0x295e396829d1111 0xafa534c51f1105) (w 0x47c1ab4a6b933a 0x255a536c2c309be 0x87a4abc50f097e 0x116c4cd421f812e)))) (q (q (q (w 0x143425f89549337 0x1994226495588b6 0x1a5c3964a6f8fee 0x29ce455812e94e3) (w 0x29d610b86870421 0x29de26184bd11a9 0x235453cc5330a99 0x29e253dc1cb0d22)) (q (w 0xa8446a4a798906 0x5540bf4a7d853e 0x249c5104a7f88d2 0x2312510c1550872) (w 0x5544974a81847a 0x1e4108492f8912 0x16642bf85750cea 0x2a1604386749507))) (q (q (w 0xe12543c217041e 0x2a0a544c077078e 0x7644714a8b8542 0x2a3614e84a3097e) (w 0xb0a537c4bf14dd 0x4ba547c1d70246 0x1aa4207c54f081e 0x14c42fc85fb0d2e)) (q (w 0x22ac34d840e9523 0x5e410785eb0bce 0x14c40fb8a910452 0x5e4107440f8a22) (w 0xf243134a918452 0x2a4e2a7854d065a 0xe2229ac5350a9d 0x1f0c2e24a95812a))))) (q (q (q (q (w 0x1154227815f0976 0x2a4415e47c38a22 0x7dc30985f50bfe 0x13141da849c9523) (w 0x4bc4488897065a 0x77c2a6854f0ace 0x2a442fc86a10d5a 0x14c40fb85c50946)) (q (w 0x128e0b4829d0a22 0x2a5e54886a10a9d 0x2a663fb84bf1305 0x25a604c89691195) (w 0x10c254dc3cb11a9 0x159a54ec6a70cb2 0x26446549839306 0x1a0604f86809197))) (q (q (w 0xdbc058c51d0161 0x10741df8332953f 0xe4032806711ce 0xe6a032c35b062a) (w 0x8b4225809f05f2 0x153a550c5f710fe 0x15e2544c2111512 0x1a422bcc16502c2)) (q (w 0x27c2348c1dd091e 0x11c43144aa3913e 0x4bc2b383b5065a 0x1a5c354872d0a9e) (w 0x1a242fc85fb0106 0x144429880a512b2 0x19743964aa583ee 0x2a6622d8a98954f)))) (q (q (q (w 0x1532554c1210585 0x2a0a555c533090e 0x49c02b4aad8bea 0x55421c40578266) (w 0x83c27b8434955f 0x1f603e82109563 0x52c0ad86750aea 0x6b40d584489567)) (q (w 0xb741578216835b 0x2ad61c2838300ee 0x112229ac3cf0a69 0x12142a64ab7897e) (w 0x1e410945338a66 0x70255cc15503fa 0x22ee28d81c19176 0x1c4255dc53112f1))) (q (q (w 0x153a55ec08f0106 0x188e0ff89410c46 0x1c4438a839f0e25 0xeb41d1882c8e23) (w 0x207c1d3881c8e2b 0x133a388c7110e2a 0x9f435e471588f6 0x2b0613e8222957f)) (q (w 0x10da561c50d1335 0x116c2194ac58646 0x2b262448ac78842 0x2b22565c2d70705) (w 0x1de2553c489154e 0x1dc23e5c7cb03aa 0x25fa564c7c703aa 0x1224513497f84fa))))))) (q (q (q (q (q (q (w 0x16ca567c45b159b 0x28d43dc48939126 0x14c42448a9895a3 0xbdc19a84e69533) (w 0xa7c263856695a7 0x124439644c78a1a 0x139c38a84e495ab 0x2b5e434872c8e2b)) (q (w 0x1ee256cc5331525 0xdcc1794adb8412 0x5642468ac695bb 0xc06010830095bf) (w 0x1682570ca811089 0x8d22d0c3f707ea 0xd1a11ac2ab0416 0xc42571c10b0786))) (q (q (w 0x117421943938726 0x12245104ae58842 0x28be27f8a2e95cf 0x10d228cc5190b65) (w 0x188a574c2e302b6 0x1712148c5370522 0x22c507462390f6 0x33243dc211041e)) (q (w 0x13ea507c09f021a 0x2bb64ac8aeb8bfe 0x7dc04482610459 0x118c0ec817e84c3) (w 0x2bc6091857e95df 0xc12181c0210605 0x841a243058042 0x275e4eb89e8868b)))) (q (q (q (w 0xbb24f4c9b30d79 0x146c22b42ed8956 0xde125803688af 0x1d2255c45d0ba9) (w 0x116c4ab40758406 0x249629289248bab 0x282a13bc17704ed 0x1b3429549579032)) (q (w 0x24be231892e9417 0xb322d0c33f0b41 0x144451c40118022 0x263e19f898e859b) (w 0x15e2432c51510c9 0xcec1a64579802e 0x28e61a08a76869b 0x13aa512c1f71449))) (q (q (w 0x77453d44eb89ea 0x167e19f859e94ef 0x114e00f802108a5 0x1d253dc36f118d) (w 0xd14293407580f6 0xd1616885a080f7 0x167a275c2d309d5 0x1464293459f939a)) (q (w 0x25144d0844a8a33 0x1686210851502d2 0x16824d0c511146d 0x11ac35245a188be) (w 0x28de49489408d4b 0x15da2cbc5970249 0x2b62579c153028e 0x1a5c10b820f150a))))) (q (q (q (q (w 0xf2446a4a8583be 0x14cc396854f092a 0x151c4504ad98a62 0x82c292836f124a) (w 0x27c4539860a9143 0x213414e87ac94e7 0x2b62d680ac909b 0x1922d6c29d0f41)) (q (w 0x88257ac52f0492 0x6d42b24af78412 0x1dc48d41b58ad2 0x2bee25f890295f3) (w 0x32a12dc2ad04b5 0x22c33a42ad8076 0x2bf6104821c8117 0x77c34b89230421))) (q (q (w 0x2c06153869895ff 0x2242581c2431189 0x1612582c2bd11ee 0x2b62583c0830232) (w 0x11ac4024b09838e 0x11b44004b0b908e 0x1d62585cb0b08d2 0x2c363ab875b08b6)) (q (w 0x2c3e22f8469109d 0x2c3c4228463108d 0x2a9c41c4b0d961a 0x20dc419882f1062) (w 0x2c460fb8958961f 0x1d12420c5311081 0x1ec2589c79503b2 0x1e543f5884f0946)))) (q (q (q (w 0x1d845538758962b 0x1d863ab875f0eb6 0x1e52464c5431191 0x18ba4c8c75b1322) (w 0x270c4ce462f8ae6 0x19fc20882c09387 0x16442b444118c1e 0x17dc45589a10cff)) (q (w 0x11a457d898a962f 0x147c11d82349633 0x2c6e3538566846b 0x22d629888b513d9) (w 0x179c439869b1275 0x13b41134b1d8be2 0x5543c94227845e 0x236c49c422f908a))) (q (q (w 0x2c7e47b887089db 0x1224563cafb158d 0x1e663c887930f32 0x2bee15e88851215) (w 0x123456f845b1205 0x21d44c5490383aa 0x90410d487582aa 0x2c86442872c8437)) (q (w 0x4644b04b23926a 0x7dc14e8698964b 0x2c9e0aa81808d33 0x2c8a594c2410589) (w 0x7fc5804b2b839a 0x2cb60b482269603 0x872091c1230b05 0x20c10b4b2f84da)))))) (q (q (q (q (q (w 0x1a1e34385a69663 0x153a599c29d14e5 0x22ac34b8565076a 0x2cd6298867b0cfa) (w 0x189a208c6a90821 0x27840b84b3795e6 0x22c10b4b3994fe 0x2cee0b4899a8117)) (q (w 0x289a59ec35109bd 0x293259fc1d50922 0x7741614b41814a 0x2d162e4899c9687) (w 0x1be2133c2670aad 0xa5c15f46f98a36 0x128625084d8968f 0x20a440482ff1139))) (q (q (w 0x215a5a4c83710a2 0x12b64eb877f095a 0x22863d082d91141 0x249649283bf1595) (w 0x10d25a5c8cf1045 0x142c2934947928e 0x2d3e17f88ba969b 0x297a5a8c3af0db5)) (q (w 0x11a42194b5385ae 0x2d560a687788867 0xbfc45e823308a9 0xcde19b820e8467) (w 0xe0a22ac5110f41 0x9cc4644a47948e 0x2d5e24a86289193 0x2d6625782d902e5)))) (q (q (q (w 0x83a5adc3ad0fc1 0xcf4094487790ee 0x6de19e81b68253 0x4aa31bc33d0c6d) (w 0xcf40f2412b867a 0xf0619e83c083cb 0xac2035c33d00d5 0xcf433342b1867a)) (q (w 0x1c2e19e870a8ccf 0x26c221dc33d0875 0xcf402b49b1867a 0xcf6274897880af) (w 0x13a64c489850e85 0x25e6235845f1005 0x25e43a6845d0eb1 0x200c1d48830930b))) (q (q (w 0x2d76239849c9313 0x20e2523c3e9148d 0x1db2289c8530a26 0x1cca41cc80911fe) (w 0xe6a40fc81f07da 0x1fc2429c01d0042 0x2c741074b4d969a 0x2d8619082d696bf)) (q (w 0x2d8e21f82f185e2 0x2bca5b2c3e50665 0x8fc3584b6780fe 0x1434287883096d3) (w 0x55441745138a26 0x18dc0f7868c96d7 0x1a3634b859c83df 0xbc25b6c2970f71))))) (q (q (q (q (w 0x28525b7c53f0a82 0x143c3d44a1588e2 0x1eba4bec97d0a22 0x1ede3db850d0a22) (w 0xdbc42982d7070d 0x2a561f78a9496e3 0x155a061c0c311f9 0x230c19e48fd84e2)) (q (w 0x72c15e433d823a 0x143c41b48c38532 0x14443da4b7390ba 0x259c2a6485d90ba) (w 0x202c28787fc96eb 0x20ac287881c9017 0x280e5018a189057 0x2bc250cc60b13b9))) (q (q (w 0x71c15f89bb15e6 0x179c30586a7041e 0x95430281010c06 0x181629e81f9052e) (w 0x267a4ddc26f0f71 0x13dc5af499f839a 0x11ac578ca1b092e 0x227c4b14b77829a)) (q (w 0x23dc4984b7993ba 0x2ac25bec9ef16f7 0x1ab435385f50cb2 0x6d431285649563) (w 0x1dcc4b18766836b 0x1cd44b187288ecf 0x22e045820e8e53 0x22a520c2a11481)))) (q (q (q (w 0x46c2bf4b7f95e6 0x75c4ce4b818222 0x2e1603780909707 0x20da509ca13032d) (w 0x159c2b5853107ee 0x73408e8722970f 0x9a45c4c2bd057e 0x2e360e682c29717)) (q (w 0x8dc12e81bb02e9 0x6ee2a1891682eb 0xaf415f81d70b2d 0x5d61058174846f) (w 0x22ac0ef8929112d 0x73415e860b0c1a 0x23f62a188fc922f 0x2c6a254c4a91261))) (q (q (w 0x2c6e21384c50b46 0x11225c7c26b0445 0x242224c4ef0ac2 0x7142cb4091801a) (w 0x158615f82bd00be 0x6925c8cb7b168d 0x232436d41a58506 0xa0c349855a9193)) (q (w 0x276c3b94b9387de 0xafc5c182c2972b 0x1f25c1c1c71702 0x2e0c03ecb7f03fa) (w 0x97e571825e96ff 0x1ba43f3881716fd 0x2aea571c5f50c26 0x9a43bf4b978d42))))))))) (q (q (q (q (q (q (q (q (w 0x2db65b685689733 0x1e0e3c189630f19 0x2b8e4288ae3172d 0x2e5e0a689110eb9) (w 0x2dfe30985f516fd 0x2e7655d8b9b8d42 0x17d41c38077042d 0x2e860ec887c973f)) (q (w 0xc525d1ca690fe1 0x2545c94ba586be 0x77c494820e9727 0xafc305860d1156) (w 0x20c45d08832974f 0x2eae13887629753 0x1ce24d9c9b31725 0x205437287e3173a))) (q (q (w 0x25ec2264b939096 0x13cc2778876889b 0x12a60fc84a889df 0x240a43bc09512d9) (w 0x14dc2544903897e 0xa7414b879a92db 0x17dc4558a368f37 0x28de0b2862492f7)) (q (w 0x1f025d6c2e70869 0x29c2bc47c182be 0x23f25d7c2290456 0x1f045804bb1896e) (w 0x2ed619684389767 0x2ede14e85310f85 0x28e25dcc5430f71 0x2a5a51cc5310a96)))) (q (q (q (w 0x88a54bc53107a2 0x8245974bbb8502 0x2eee0498bba965f 0x2ef635086130eb9) (w 0x88c13e854f0ee6 0x207441b853107a2 0x2ede28d8bb6977f 0x89a5e0cba30f41)) (q (w 0x16725e1c015002e 0x45409148899112 0x48e0478870822b 0x22ca597c245165d) (w 0x22ca5e2c209048a 0x141c12f4bc78412 0x97e282890d0ada 0x8ac0af84f30dd5))) (q (q (w 0x10d22b6c521044e 0x77c32c894506f6 0x117c3f484210bf2 0x1bae17f87c286f7) (w 0x14142b6c09f0ad9 0x1b1c1154bc985fe 0x2f220fac1f50a0e 0x2eb2363c8ab0bee)) (q (w 0x2c7c15f4bad82ae 0x8a25e5c08f1793 0x5a44cc4bcd9456 0xe5e17c83969333) (w 0x2e3e0498245171d 0x11a42468adf1671 0x2ce6460878095bf 0x12fc2fd86a90ad5))))) (q (q (q (q (w 0x23942578bcf8fd2 0x10ec1d586ef0fa2 0x97a5e8c29d04e6 0xb6425788c50186) (w 0x1ddc1bd87ec8187 0xeac3e8425f89d2 0x2f3c2a182730186 0x97c47f86ef053a)) (q (w 0x245c2a1827317a2 0xe7c31940c3853a 0x30e3f88ba30186 0x24b212fc093165d) (w 0x1ab435585ff0b4a 0xdee14e84bf0ad6 0x30c12fc25f0f09 0x332061cbc10fe2))) (q (q (w 0x1e32066c093048a 0xa0c3b1492d873e 0x233c3c94bcf8502 0x24c122822297a3) (w 0x2a445e78bd117a7 0x184c2ff89db1282 0x7fc29e85690d5a 0x2f0414e80c30f72)) (q (w 0x17ec20840c38fe2 0xa743f484bf08c6 0x2e8c5ac441183b2 0x1bba208c4110fe2) (w 0x1dda21dc2730876 0x20125acc84711fe 0x1f4c2a483ab1072 0x168a5eac29d03ee)))) (q (q (q (w 0x16944a2844906ee 0x17e42fe81df0cb2 0x5a43f4845f0842 0x213a1bbc15503ee) (w 0x5ca5ebc77911fe 0xddc5eb817385fe 0x1f4c21d8b5917aa 0x150c139829d03ee)) (q (w 0x20cc47f877286ef 0x9cc2a1841106ee 0x1f4c1fb87f11746 0x121bbc29d03ee) (w 0x954129841180e2 0x4044e68bc30992 0x182c0a381530bee 0x27bc5be87dd097a))) (q (q (w 0x14f414e81f70fa6 0x51c23b813a8877 0x95412981c700fe 0x180c305888b12be) (w 0x1f4c2fc85f703be 0x4ee29e829d03ee 0x10ac08a81551721 0x11d420286730cf2)) (q (w 0xdac3de8604822b 0x58408a84fb05a6 0x132458082a31282 0x159c21d813b1786) (w 0x1ee429e8a910d5a 0xa7405981f706ee 0xfe41fa833f1782 0x1fda08ac0c307ee)))))) (q (q (q (q (q (w 0x16940b484630892 0x4ee2fd86a90bfa 0x97e08a825f0fe1 0xdde46282450f09) (w 0x87604982450439 0x10ae049824514c9 0x14740fa894117a2 0x2f3c5e9878483eb)) (q (w 0x7d42fb860b13b6 0x8720fac1ff053a 0x1e34122828111a6 0x45412f87b903ea) (w 0x2f0406183f307ee 0x4ba061c6db0fe2 0x45614e8a910d5a 0x23043cb41f5800e))) (q (q (w 0x97e5c78784843b 0x8741e882910f72 0x228c2b444498a3a 0x1a9a23ac53d1602) (w 0xf461e8812f0d1a 0x1fc414e851d043a 0x18165e080c303ea 0x11d43dc8b8f1259)) (q (w 0x872339c29d02d2 0xf4410ec8510a36 0x1fc40fa86050ce6 0x7d60618bc1053a) (w 0xf46003829d152d 0x1fdc09d866510c9 0x1e1a302c4bf08c6 0x23043c983ab02e6)))) (q (q (q (w 0xf44224851d1746 0x24c1228bbe82e7 0xfdc1e881730f1a 0x2f0414e87f103ea) (w 0x91456041738186 0x2a443c5809303eb 0x1ab4309875d0ee2 0x102c2ce4093853a)) (q (w 0xa7454886a10757 0x23043c543d19052 0x207428e83d10817 0x20a4049812f1082) (w 0xa743f880c302e6 0x13cc4a040939782 0x1c92061c13b0c0a 0x24c35a413b9182))) (q (q (w 0x7f44ef89288127 0xd5452c858503f6 0x9c447f87b103b2 0x1ee43b284130a86) (w 0x26944cf86530d5a 0x1b0c08e808f16fe 0x5ce1e987a50f3e 0x5ce0b988df0f01)) (q (w 0x1ea41aac2451159 0x1ed45ce839f0f02 0x1e943cf86c302e6 0x36c07441739746) (w 0x18342bd85bd0b72 0xb0c0fd81fd02a6 0x1ec40ec8a590b0a 0x1d942a1827111fe))))) (q (q (q (q (w 0x23c4d2899f0f72 0xf4c3cf86c3023a 0x37e08280de81b7 0x36e28e80db1671) (w 0x36c3da8b9d1671 0xfe41fb87a90a3a 0x1e943d3817307ea 0x1fc45d186c30f3e)) (q (w 0x5e431140db8126 0x4740fb8a59174e 0x182c15f40e9853a 0x25ec46f8bd0820b) (w 0x3a6074829d1432 0x2d2a0b9c2451189 0x3a44ee860b12f6 0x25bc3c640e9853a))) (q (q (w 0x2f2c07488df07ee 0x2d2a1cfc11d053a 0x182c1e8c5f70fd2 0x1474205829d13ba) (w 0x3a41fb839f103a 0x1d2c3f8809301b6 0x36e36586988127 0x1bf2049c0930f89)) (q (w 0x1292074c5f90d4e 0x247435a439f8a36 0x102e13687b887a7 0x112648682ff0ad9) (w 0x129608e83d71111 0x189433c834f0b05 0xea1a6c34d080a 0x13408180cb061a)))) (q (q (q (w 0x246c1c383bf068e 0x27c03b839b0732 0x17dc0ef89a110e2 0x47415f860b0c1a) (w 0xf4c14e851d06de 0x2e8c04987f10f42 0x13614e8b168077 0x17dc4bd85911659)) (q (w 0xd5401d87848197 0xb6c43b403b8fe2 0x40c25383208207 0x156c19a887706e2) (w 0x2a542a1827307de 0x40c3e986bc8207 0x1fb2081c1f7053a 0x1dcc30583f712f6))) (q (q (w 0x7dc14e87d31712 0x97406f8262861b 0x150c28383710782 0x23d43f140df84e2) (w 0x2a41d2834d0f9e 0x14e429d83410c66 0x9762b4856b0826 0x2ac3ed887b0b51)) (q (w 0xf1c12e83f907ee 0x1bc03b80df070a 0x77c4d088711122 0x5a432986ad0bee) (w 0x182c306801702ca 0x4744ee86231522 0xa74059830d0d6a 0x26ca037c10303ee))))))) (q (q (q (q (q (q (w 0x1ab42b387670876 0x7dc14e87d31522 0x20c206fc7b90a7a 0x4743118169119e) (w 0x2a4435689630e52 0x1bc06f87b9053a 0xec3f880931782 0x1e1404b8b2e80df)) (q (w 0x9145dd872681bf 0x40e3d4878116f2 0x17dc1fb860b1729 0x7fc0b4894108ea) (w 0x141c2158784823b 0x1b34460425d90ee 0x184c4ed42638f1a 0x258c5bc86ad0e46))) (q (q (w 0x88a131c11d04c6 0x88e04b824504fe 0x88c392430d8f1a 0x974131830d16f2) (w 0x37c3dc879b0206 0x1fc40498ba300de 0x2dc201dc74b0076 0x24c3f8851d012a)) (q (w 0xdc423782f080df 0xe141c4849d0f5a 0xf1c1ea83c915b2 0x27b42a7854d03ae) (w 0x1a5c15e8a41038e 0x1ab435389170c26 0x1ea4298884107ee 0x1b0c3cf87a50f6a)))) (q (q (q (w 0xaf420782be81bf 0x36418d81968207 0x97608180068447 0x98e3f985311399) (w 0x83c43881531709 0x584131830d83ee 0x77c5e189a10d32 0x974305860d0bee)) (q (w 0x2e8c05980df03ee 0x254071803b06e6 0x2e8c2d6806f0126 0x1ed45ce872680df) (w 0x37e361879f0f4a 0x40e4ee81030e81 0x98c18688cf15c5 0x268434c81610fd2))) (q (q (w 0x18342fb81df1786 0xdcc05981030c16 0x37c0fb87f10126 0xa745d1803b00de) (w 0xec5d1806f01be 0x37e122821e80df 0x1e12081c6c50f02 0x87e3f8806f06aa)) (q (w 0x2e3c0b484750f71 0x20dc3cb821d07ee 0x1d8c0b9877884bb 0x88a08ec29d023a) (w 0x13241298255014e 0x17642ff860102c2 0x166435684750b6e 0x1afc3c4878307ee))))) (q (q (q (q (w 0x7d40ff829d0f1a 0xaf452081d7023a 0x1d7412f87b90526 0x974298809501c6) (w 0x24c081829d043e 0x1fc401d806f1746 0x7fc4a08a0a823b 0x1e341228b8f0f72)) (q (w 0x182c2fb88ab1082 0xa7410f825d023a 0x24c3f88ba30206 0x2bf208ec06f0076) (w 0x37c39241f59716 0x14741b7885313ba 0x874252813a81bf 0x147406f860b0196))) (q (q (w 0x2e8c081829d06de 0x9140fa87b881bf 0x1e5c3a08b79012e 0x283c15f413b906e) (w 0x1ab43dc85ff0992 0x25c122884103ea 0x4ec4ee87250e6a 0xfdc4bd413b853a)) (q (w 0x20c20fac837043a 0x9144918941118a 0x210439a878d07ae 0x17dc455869703ea) (w 0x37c09d860b0c1a 0x1bc08e8103053a 0xec3f880931746 0x37e34a854e80df)))) (q (q (q (w 0xf1c1aa8745009a 0x1d1c1b7851d1236 0x2543af85311746 0x50405380908207) (w 0x83c4d0869910e2 0x1adc3a4874503ee 0x27c08680cc8123 0x2e3c3dc84c9057e)) (q (w 0x184c2fa85ff0122 0x40c3a988410d5a 0x24c1b980b301c6 0xa7401d875f0fe2) (w 0x24e5d1806f0e8e 0x1d7c04984a50e41 0x1bc3a3829d0076 0x15a201dc7c51746))) (q (q (w 0x19fc325406f948a 0x1daa049c5f71156 0x1f82066c15f0976 0x30c1bd403b8076) (w 0x122459140c3853a 0x15aa08ec1d90207 0x258a09dc341067e 0x1320fac9310d46)) (q (w 0x21f210ec1f70b1e 0x9cc14187b91592 0x2acc045421f8f8e 0x1fc2111c5990afe) (w 0x165a01dc03b122a 0xafc10880f3011e 0x72c30985f50c02 0x271443e86ad03ba)))))) (q (q (q (q (q (w 0x22ac533425d8a7a 0x88a12fc4bf10fe 0x230c02f82638222 0x268202fc2bd057e) (w 0x158407a80f71146 0x167207bc29d057e 0x17ac34a887106f2 0x19c422286988527)) (q (w 0x7dc14e85f71156 0x13ec2ff8698861b 0xf640ae89010282 0x1674006807f0796) (w 0x257c43880f70e5a 0xc342f5860b0d2a 0x7dc4c0829d1636 0x1f0434c40f78a62))) (q (q (w 0xc6e14e85f71156 0x4ba01bc1c3006d 0x22ac186864b0722 0xc86298829d0bee) (w 0x16ca19ac49714ad 0x13b44a0403b8076 0xd360168578868f 0x257a1a7c16915dd)) (q (w 0xca45da42af855e 0xeb401d86b08653 0x183c43043558fc2 0xdee1aa86da86f3) (w 0x16742a58a791535 0x16142f3811f0d36 0xe4629880890b4e 0x2bfc10883cb13c5)))) (q (q (q (w 0x1a6c2ce43ad83be 0x2a0c46a85e70796 0x120c1d6860d140e 0x2a0a1e0c089091e) (w 0x1a8430985f5140e 0x51c0a983c10e5a 0xf2c2df43c98722 0x44c2cc832d08e2)) (q (w 0x71c503872d0b3a 0x183c34d8567057e 0x14c42f585e71156 0xfbe1ee888887a7) (w 0x10c2b2840d00c5 0x2a4c1ea8aab08e2 0x24dc45586970b3a 0xa4305860d0c22))) (q (q (w 0x26740438a0703ae 0x48454382170b2a 0x740ba40438a62 0x5d62c9863080c7) (w 0x1ee410382391165 0xfe644a86bc87ab 0x2bda206cbb90ab1 0x1a2c1ff409d813a)) (q (w 0x10ae51a86bc881f 0xd562af82b906a9 0x962222c20912c9 0x281c0388477077a) (w 0x24ac12a812f0ace 0x184c26482a3054a 0x1a842fb81011156 0x9660ff85310d2a))))) (q (q (q (q (w 0x17dc0808a030991 0x584580446f8c16 0x96634a82590bee 0x12762fb88ab1765) (w 0x1532253c11f0b31 0x180c34b892b033a 0x2f1c3da419d8a62 0x2e62276c29d0f36)) (q (w 0x123456344fb84da 0x12fc567450782a2 0xfcc1e3841a8ab7 0xb54223441b89ba) (w 0x12544c7456185a2 0x15ee46288508adb 0xbda2c7c1d514a9 0x76442d45918bda))) (q (q (w 0x2dfc350889a8b27 0x2d140b645958a62 0xb0c150859682db 0x16a60ec81c713da) (w 0x9760fc829704b9 0xe440a981470781 0x16de23185068783 0x211c2dcc4211435)) (q (w 0x4641f745bd961a 0x1a5c53c83ac87df 0x17d454587f68bdb 0x72c34a86a11156) (w 0x1cb40ad814b03ba 0x19ac3ab8761144e 0x1d2435b855f161a 0x12fc3af85310e9e)))) (q (q (q (w 0x18063a287590eb6 0x2cfc3b28ba115a1 0x12bc0618463097e 0xafc07c82368c0b) (w 0x2ef444d4237838e 0x2e3c51a873d0ef6 0xf7430582368ca7 0x11d458082910bee)) (q (w 0x102438d86530f72 0x2064376853106aa 0x285a11bc169053a 0x182c298872d01e6) (w 0xf641e58603040a 0x7fc12c85f90bee 0x23bc3dc8b010522 0x211c2de8421140a))) (q (q (w 0x1fac40c86ed0a62 0x213c11b83ef02d2 0x2d7439640f3853a 0x182c3ae853104a6) (w 0xf641e586030d2e 0xa440ff85f90bee 0x10b422287b91602 0x8dc1f7873d01e6)) (q (w 0x213c3d8829d02d2 0x3ce30288190fd6 0x54c579807f0bd9 0x175c3138185046f) (w 0x1374342867d166a 0xb0c2d4806100b6 0x120c2ca83550812 0x16e0ec8a27091e)))))))) (q (q (q (q (q (q (q (w 0x18ac4e0841b0a9d 0x183430888ab0d2e 0x1c0c098805b0c16 0x118c0ec853106aa) (w 0x1e7c2ca8727097e 0xf0406187a50d86 0x22d4513829f0542 0x1b0c3d2879f0f02)) (q (w 0x7640618463097e 0x8445b3862684b3 0x153c0ef83cb12be 0x1a8430684bd091e) (w 0x2a444f688b51646 0x1f9c3c9829d03ee 0x9643d786e9102e 0x2c5212cc53103b2))) (q (q (w 0x22bc07982591032 0x30c3da40f38e96 0x3cc3af885710a2 0x30c3d040f3915e) (w 0x21e2148c239095e 0x189c030805d046e 0x153c26e83cb14fa 0x183430886970c56)) (q (w 0x1abc384870f00b6 0x120c29885930e02 0x118c25f8a27091e 0xf043c2405b83b2) (w 0x76423184bf144e 0x14c42c982a1053e 0x5c226818280bb 0x190a030c0190026)))) (q (q (q (w 0x19a430983af140e 0xb4416a85610cc2 0x1841aa840900ba 0x14c42c982a1053e) (w 0x118c25f8a27091e 0x22dc4ec405d83b2 0x17402d4237939e 0x14c40ec8463046e)) (q (w 0x1374014864280b7 0x174433e8401030a 0xa4017864280bb 0x96411f805a85a3) (w 0xf2202dc0f30522 0xf060ec829f0542 0x54c34b854b0759 0x27b42d384bd0c1a))) (q (q (w 0x2241e083d3116a 0x205c3f387930e32 0x96411f805b0dd2 0x1bbc29880f30522) (w 0x7740898a9a80b7 0x230c15f854f14f2 0x14c42a5829d126a 0x21c41ba854e84b3)) (q (w 0x1ab435385f50d2e 0xa4614e80f70fee 0x1f5448f800f0ce9 0x1a8434d85f50c76) (w 0x3e04483cb0a9e 0x1184315835709b5 0x120c53c8a270d3a 0x160c318800f14fa))))) (q (q (q (q (w 0xe4425f8531133a 0x2fa1d6c2a1053e 0xf2c2be83a3015a 0x16c453c80010012) (w 0x183c34b85ed15fe 0xeb408f82c30c1a 0xa8414f83910112 0xd4420789c08003)) (q (w 0x2bfc2a883a30d4e 0x418c83d9091e 0xa7c04484bf0a62 0x3c4ca40018542) (w 0x1f52004c0890796 0x11e42fa819503f6 0x16fc34a86a1084e 0x16642ec81d514ee))) (q (q (w 0x2702007c69103ba 0x1a5445583a307fe 0x193400486910e5a 0x40ee899d0b06) (w 0x6298829f0542 0xf2c0e58113001d 0x16c3a540098a96 0x85c0ef805c801f)) (q (w 0x18ac21384a080b7 0xdac2f585f10ce2 0x185457986751506 0x5540a6899d0b32) (w 0xa8402d814702a6 0x118c25f8089053e 0x16e1aa840903b2 0x16c42e989b9017d)))) (q (q (q (w 0x47c50380290c1e 0x2b634387d480bb 0x13741928a5d00b5 0x2b42f8862b09b2) (w 0xa7c150805d133a 0x12fc23181d9051e 0x238c527405b8112 0x12fc0ec805b057a)) (q (w 0x21f43dc805b8416 0x147c11f871f03b2 0x1e5c37a87f31036 0x214406187b50472) (w 0x3c07988570ebe 0x1f8c2348ae6801f 0x2da4462405d859e 0x2b614e87a1001e))) (q (q (w 0x11fc244843d0c11 0xaf430686970e5a 0x2b605680f383b2 0x130c07c81dd0b2d) (w 0x159c09782bd057e 0x1a5435088ab0c26 0x2b43a541478a62 0x65608a87a4815b)) (q (w 0x2f40c180171385 0xa7c14e846913c2 0x281c34d865b0bae 0x153435086130586) (w 0x8fe24481d90a62 0x12ec05e895b08a1 0x153435085d7144e 0xe8c3c640bd8a62)))))) (q (q (q (q (q (w 0x11b43c38b4f0633 0x1a8430982c3017a 0x8e40ec851b0a9a 0x110c11f8609118a) (w 0x1824434855f0a62 0x1ea2192c443047e 0x1e8c47283518746 0x184c16180bd08da)) (q (w 0x764298854d0d42 0xc943d68869053a 0xa7428d8443047e 0x10c205ec0ad001e) (w 0x3ca192c2cf05aa 0x1b941e040bd817a 0x54c00840f380ba 0x1f542d381fb03fa))) (q (q (w 0xa7c30985f5140e 0x1a8456b40118542 0x8fc079801102a7 0x1b9459b40118886) (w 0x55423f843d00ba 0x152c39683cb03fa 0x1a5c57f87d50b4e 0x27b425e860d03be)) (q (w 0x2f40448011116a 0x3e0568531001e 0x11a43158a631029 0xd044e782370d56) (w 0x14c40ec800f0676 0x94c0a1816e801f 0x1bbc007874a8023 0xebc404400f800e)))) (q (q (q (w 0x5444c6858e815b 0x18ac30785d303b2 0x27ea05ec4690c22 0xe843d440f38226) (w 0xd061d08712847f 0xc1446f80650e1a 0x3c3c2835512de 0xea44174391919e)) (q (w 0x269a1e0c801075b 0xf2e1c883c992de 0x239a1e9c3a90f19 0xafc0e1810d0666) (w 0x10d21ecc35b057a 0x21fc32c844b02f6 0x117c210860b0c1a 0x4341f388e682f7))) (q (q (w 0x1921f3c2bf07b2 0x3c1e5806580f6 0xe461c880b306aa 0x1b3a1e5ca690d61) (w 0x20443d487db0946 0xf2e1e583a10803 0x1e8c2518bb71005 0x1c343fc87cf14d2)) (q (w 0x10d21e5c3010796 0x153c27b869b0cb6 0xf2a207c531066e 0xcfc0ca43cb92de) (w 0x24e04985ea832b 0x15fa1e5c3cb0721 0x4bc50381c707fa 0x1a5435088ab0c26))))) (q (q (q (q (w 0xf261e483ca8837 0x32417b833111cd 0xd6c297830f062a 0x239c0dc812a85ef) (w 0x11fc1e384e709c2 0x4ae1ad872d0b3a 0x9340dcc07b05ed 0x8341b982b91352)) (q (w 0x19b217bc3550a5e 0x41c0f9879b04de 0xccc1ec80550216 0xefc1f884070c26) (w 0x4ac473841d0d42 0xbb400d80c90066 0x19403d851f062a 0x157c15c852712de))) (q (q (w 0xbdc019c35b0a5e 0xd5400783730792 0x184c1f3400f8722 0x1c007874a80ab) (w 0x3264b78836801f 0x1c02083c14d13ed 0x1e4a095ca6911c2 0x9143ca87810186)) (q (w 0xfb40dd41f38a5e 0x1ac41bb81f28377 0x30c38c412b8256 0x2302061c71b0e06) (w 0x200a0f9c24510be 0xb44ba42ed951a 0x184c2eb8b7f0b52 0x23f437f42f783b2)))) (q (q (q (w 0xb84557873f08fe 0xdde0dd86fa8663 0x1ee4198865f16fe 0x1c3438b899316fa) (w 0x1c6c35787090e1e 0x23f43b243319616 0x1ee4557873f08fe 0xb8417b8b7d0cbe)) (q (w 0x1b0c3cf87ad02aa 0x3c415642f78f4a 0x19541f682830262 0x21c404f8077011e) (w 0x17dc0ef89a112be 0x1f4c305860d0eee 0xa740fb8935160a 0x29a420481d905ee))) (q (q (w 0x75c07f867681e3 0xa7458285690ace 0x17ac2fb869902ca 0xf341be40ff9122) (w 0x165c4ab807f0263 0x9c01680f50af2 0x73424c86a50576 0xb843f588190dda)) (q (w 0x17c42c485f30c7a 0x59444885e70c1e 0x16ac1d080aa855b 0x65c07d80710bb6) (w 0x23f43dc825304aa 0x11fc156877b0157 0x268434c8aaf02ca 0x108c2fb810110e6))))))) (q (q (q (q (q (q (w 0x17ac2f884f5084a 0xb8444882af124e 0x211c4c8829d03ee 0x83420480f10f62) (w 0x3c61988a691616 0x764156c29d1609 0x3c440287a31002 0x1072078c33114d2)) (q (w 0x124c1a58a5d114a 0x136426e810d0236 0x23c34286ad0b0a 0xa7c0ec835516fe) (w 0x1d945cb814d0542 0x6ec393808f1762 0x1ebc25f825d0f72 0x10243d286c30f3e))) (q (q (w 0x10ec2b342f786aa 0x1de45d887b90a7a 0x2a3454887d30d5a 0x11b417b829d03ee) (w 0xfb4141855c8663 0x275c3bd873d0723 0x77c4388897011e 0xa740fb87e90bf2)) (q (w 0x1e8a1dfc7b1109e 0x29a41df833105da 0x3c421688cf0d62 0x3c61aa800f0256) (w 0x7340a889471271 0x22b411f412b8842 0x29a43c087a3048a 0x22b41d08772847f)))) (q (q (q (w 0x12176c763048a 0x6c423981490032 0x2eb416987e51332 0x169412984ab086a) (w 0x180c32c85a3040a 0x7fc58085f90bfa 0x12c447e87b90a7a 0xb84210812b05da)) (q (w 0x18242328169053a 0x7fc20585568257 0x544382834708fe 0x9fc3b641b1839a) (w 0x230427e81b11072 0xa7409587871002 0x1b32095c549047e 0x1e4c40188c10742))) (q (q (w 0x21bc00788cf0256 0x4ae078800f0d62 0x24c455e83770f71 0x108436a41b1842e) (w 0x6c42f88873086a 0x1c5c4c9846b05c2 0x1c341aa800f06e6 0x3c078812b10de)) (q (w 0x1ee40dd87268363 0x17d410b8931011e 0xb8421084350cbe 0x81623287ad02aa) (w 0x23c4eb83910e71 0x257c438889709d2 0x1fa42fc81df1122 0x816102829d03ee))))) (q (q (q (q (w 0x165c46a808f0261 0x126415d802d01ea 0x4c617081cd0d4a 0x11fc09880ab0ef1) (w 0x268434c8aaf02ca 0x18f42c488730c1e 0x109421185f70202 0x17cc2f885e709ea)) (q (w 0xa740fb82af0bd6 0x11ac1708891124e 0x1f9c422822f0f5e 0x102410286e9102e) (w 0x1a0c44840ab841a 0x200c14e81318fd2 0x233c05587a31002 0x4ac43781b114d2))) (q (q (w 0xd5400780f109a2 0x1572055c7d1075e 0x2e8439d40f193d2 0x23843d1412b8e7a) (w 0xebc4018805151a 0x16a0d8c86f119e 0x141c5e8405b8a3e 0x1e54589876308d2)) (q (w 0x81613682710f22 0x8fe3c28bc50d61 0xc9c018817506ad 0x67c0c284df0082) (w 0x178c2e9862b039e 0x1d74306860f0c22 0x73414b8469091a 0xd1c427417582a2)))) (q (q (q (w 0x23043d8851b03fe 0x5440ba871b14d2 0x5d60e682970812 0x23045d0851b1089) (w 0x4aa15dc717108e 0xaec0ba86fb02e6 0x1ee415c819b050a 0x2e8428d877882e7)) (q (w 0x9fc37f877b1182 0x1e545d08bd082eb 0xa040b981748577 0x2e843bc41738f72) (w 0x7cc38c41758ef6 0x2e840f9871a85c3 0x172456f41f385c2 0x24d44ec81c71706))) (q (q (w 0x7340a6817f002e 0x29a449c87b085c3 0x734170871b109e 0x2a343d642e1829a) (w 0x1c5c423884514d2 0x18ac30782e085db 0x17c42f3858910e6 0xb860a6808f042e)) (q (w 0xb8439e85070e75 0x10840b842e1839a 0x17240188003175a 0x4c08d8b8108fa) (w 0x29fc2c289d9038e 0x16240ec8975126a 0x183c2f8862b10e6 0x55404782170bce)))))) (q (q (q (q (q (w 0x23f423f898a8007 0x21cc001877b109e 0x55404782170be2 0x76423f8b188007) (w 0x1c8c39e873b11fa 0x8fc17682e10006 0x7ca001cb0d0376 0x233c18382bb02e6)) (q (w 0x25043d840138f72 0x213c2f58a690bee 0x5545be89310e36 0xa5c00981f905da) (w 0x233c18380030f72 0xe00783550156 0xdcc00181b900c9 0x1e4a001c3550156))) (q (q (w 0x4e3c08795151a 0xc617b84630f5d 0x2a343e988f30ef1 0xefc018829d03ee) (w 0xd5406182450026 0x14bc437851f085a 0x3c46780030a4e 0x81404e87848007)) (q (w 0x3f412a40138376 0x137c19384f705a2 0x15a40cf895d030a 0x178c32c85d30c56) (w 0x184426181011156 0x260c305860d0c1e 0x12343ae82370dd2 0x73414b853d1742)))) (q (q (q (w 0x23843d8403182a2 0x1ec204ec1190c6a 0x11fc29487050472 0xa043ce855d09fa) (w 0x213c04e812b07da 0x7341aa84090062 0x21145d088468063 0x26f40a18410813b)) (q (w 0x95458084c913f2 0x174c31587dd1256 0x18440ff85f70202 0x1f9c3d7860b0c1e) (w 0x7645d082bd0dd2 0xe4a061c2970a7a 0xb74011855d082a 0x10d40c0847f072a))) (q (q (w 0x278417c851d0736 0x13ac3f288330292 0x16945d6836506ce 0x17f432c85a30b12) (w 0x7fc0b489410bf2 0x1bb442787b10842 0x5d413f88e10186 0xc1c15d809d0062)) (q (w 0xa5c29e8355119e 0x2c341b980130f72 0x233c00180b300ca 0x4e00783550156) (w 0x5342db8b070e71 0x23f4391403183b2 0x55458c8b0708fe 0x16c3d640c383b2))))) (q (q (q (q (w 0xc406187e3102a 0x152425f8a8d00c2 0xc60ec83550376 0xc41178b070e75) (w 0xd540dd820d03b2 0x23f44cf877a8063 0x17c4439898b08fe 0x264439e85a70232)) (q (w 0x6ec0188847109e 0x233c0598065161a 0xc044820d0156 0xc61aa800f0026) (w 0x16043378193093d 0xdac172862d063a 0x12a45d6843506d2 0x213c43a842108e6))) (q (q (w 0x2df449586ed1032 0x55408089cd10e6 0x279404e85eb0be2 0x1ee429e829703f2) (w 0x152458680130062 0xc0598065119e 0x4e1aa80ab001e 0xc63d08a8d095d)) (q (w 0x1eba02dc55713d6 0x7344b087b11742 0x4ac5d481750232 0x16c13682810f72) (w 0x14bc28f824d11e6 0x4c293896f0ca2 0x233c00180b300ca 0xd5400782b90156)))) (q (q (q (w 0x14741cd40038e96 0x1fdc33285d4801f 0x16e58f88608027 0x1864288b230f5d) (w 0x10aa055c8c51089 0x116c1218007167e 0x40c3d740c3897e 0x231447088510f96)) (q (w 0x28f412182b90186 0x1a3c00340c38c12 0x14f44e286a70d2e 0x2c043d741038f72) (w 0x23140c484cd02be 0x17dc30982bd0386 0x90c34786950d42 0x1ee414b853d0006))) (q (q (w 0xc12181030af6 0x1bbc00180c30c12 0x50414e816c8187 0x22ac4cd8567002e) (w 0x7740e5833b10fe 0x2a9c2ad8a1f0d2a 0x12fc24485310e5a 0x40e0bb801788b6)) (q (w 0x7dc0b6c4cd0f5d 0xa740b641719302 0x1ba43c98171028e 0x273c00183550812) (w 0x122439686951156 0xc08188c50a62 0x7740e5826282db 0x184c2fa82bd057e)))))))))) (q (w 0xb941ed837c82e3 0x7740e5811111aa 0x179c30782bd057e 0x13c429c853b0422) (w 0x18fc35687f709e6 0x88c08f02e2 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95044101707478595036936650367910845509263287744929798),(1,9187235223271662854209),(2,2150098839976533167854894152990724),(3,2064508),(4,156329210795192351315741459357327461256630795608001553863964565510),(7,1121514518809723030),(8,52178162165069621084274032736100220967),(9,314473646385412922965360189502),(11,314474553264290111771061526568),(24,8486321998865147371561),(25,343046002966302535705570689749201470857281),(27,1121506819476496433),(28,92369178460297),(29,1144037463540572278),(33,1888129550448538295785748846166393662984109738498493456390),(35,6936768500368374202512),(36,14942214005766452543494),(38,68626385287536470433849115501398515765),(42,130875112317347563779399742),(43,869290396399935622),(45,34154552760096273451032596),(46,8412278309691880546345),(47,3568538478418340455803203127518134443144617990),(48,623991299749646359090130591792),(49,5071211536932491250450796930990215),(50,9187564039926101377176),(53,105015240040582),(55,63474998036789785775437818688744964119),(58,15237393441090730926099),(61,2040007),(62,119997251088368065889673222),(69,119997251088368065554128902),(72,3457034763559330847562111045152710573552795672),(73,51346421342332564086099623717552709685),(78,594280740503897682873300770857),(85,1121521663889686628),(86,1135017065582338073),(88,9187446938089251324056),(94,794831862682025160520887541801),(97,5111783786803746773608328587812929),(98,92369782481033),(100,138555176222806),(101,8377244297794979300996522988462121),(102,136904700715047),(103,9187491964736656031880),(109,6288163541094981038790426061365301),(111,226507784929372),(112,122610177753243),(116,8438091531438575408700893855932469),(120,1139531664621174828),(121,119686534126683053747281926),(123,778601281644383912208492282911926434490500502788293984262),(127,2341748230270809861281870312537131236761884337360148291590),(128,3383611),(129,418462121285448802704938541121),(130,226503757905952),(131,76171218997757653956239397),(132,29318849481636657039089684),(135,85837127659277656353087508),(136,1416251144852402013247147405245182483965911046),(138,314474553264204522484333453353),(142,38388006967745191277420585),(145,1387155418165714973),(148,1013405584475791494),(149,594280737847566517017269051420),(151,14093884498194169839678),(152,3800484176835083935785),(154,2271823009066154195719340926566406),(156,93394131737694472273362980),(157,210015244378174),(159,68010194857569609359491216),(163,4248464844534060583478001112623636086276685830),(167,89464347790447414392070149),(169,237509880569981),(174,11419197076555677939049360733958707010131013451780),(179,32702415028987189600061777988242621852080230498310),(181,108203030288100962167349295),(182,338951813348305965885162862985603294175256),(183,10847144907794660253730),(189,794793172333376949279894347785),(199,1108016365720756425),(202,450648562306868671158067568681),(206,1032480380770745187785400262701),(210,9335115447577727025309),(214,108203214755541699262816303),(216,42041886253726264708496717078610649113),(218,519972560624373217060128007931353023217730),(219,869299743993495686),(221,139103321940125),(224,9372054006909684719814),(227,1441221704109383721),(231,90673421170501635002310673),(239,3416373),(240,122105640140007374858846224),(242,1085473624947933318),(247,619042866131027395395489865862),(250,38386973832963681618927652),(269,1121502422705283250),(270,68626385287511385038606645815302086709),(271,5131974574335942536392242470117460),(273,51177326554227825285614408649511403526),(275,1396149973036613654),(281,74357461270452779420688567),(282,1121502422638190758),(300,4237577170254507212211156962603733646888345606),(301,7121289991997915218074),(302,172882219830603100732315565182195807223814),(303,1022576860198437436877838008382),(304,292179540974397115527594188822),(307,1139548160517480635),(315,66498742336049359281422377),(328,6378301702225318709431492523801067317394650070230204183412742),(329,15200689142614528024629),(330,309521886043776919736875819033),(333,1441205211435032607),(337,11437512782895236112425),(338,11437512782895235981337),(342,38387121307831581532356649),(343,31435797993673398440861732),(344,869299743725060230),(346,9224218816401341014189),(347,75564800543959785789448349),(349,616566681754696114076448620585),(358,4685765758938131906580),(363,1613958),(364,199),(365,1728646),(372,11953868503918762827780),(376,1053968221517553861),(377,15369666760),(378,125358017413317),(382,179226167279687),(384,14362935495),(385,15436677319),(386,15436792007),(390,8376949639954709765443470399823925),(395,61151708841611082080338183589055463433),(396,963869282008465433),(397,8377244302627620397429052303401013),(398,14942340130748496445506),(399,1794182),(400,8376949640861404130157191059922997),(402,1603340847951945795),(404,13134550210374026240036),(409,8892326058906380476592),(410,38388006913682203868504096),(411,4686035995256739479588),(412,1387138925356941332),(414,4612222000113721409565),(416,963853888845848600),(417,1080978823225868432),(418,38387305919409498479984711),(420,136901815623861),(422,12961453738228705761251635348446978052),(423,89464680079549716725309476),(424,963870381520109593),(426,1008876143438897217),(428,12396716465226405969936),(433,79),(438,15052948535398095282194),(443,9335065914027729453080),(444,1891573970265161773),(445,1144037464883069046),(459,122060219670551),(462,208922041376893),(463,76776124719558513741570246),(469,1711437685778554975),(470,1026938369496129561),(480,1026938376207237145),(488,1022613735903792941442902958121),(489,963869281203159065),(490,1139547607204798522),(497,117270379727546007473979420),(499,96722957913234289593950270),(503,38388006841624610300207129),(508,16175112236),(511,12913153249393756520478),(512,5050849884656890906778108854444073),(514,13503521126143666995246),(515,1144036915530088606),(518,139102986403898),(519,314474552747727228462136991780),(523,125908377215085),(525,4416066160740280918708532627948238704124043270),(537,107598567396306946577735716),(548,63476924917700150610175988407841833015),(553,15973802119),(554,12214853751),(555,1121527164602728614),(567,29322792862347254105501460070180543680139024023580),(570,38387748627738325544263718),(590,8377244302627620397429052102107191),(593,2576175535806301333335538858893353),(594,4686035998006323953693),(595,970568567251504534098876243974),(596,36876591371245432701624356),(597,13134568225872584286281),(598,8744788083430233243692),(599,1884262),(601,1085481873164337325),(611,14093884496543895527471),(612,1396185707433091094),(614,16711606441),(615,1144045712696983726),(628,1026915284315185189),(630,55617303132337132177727551),(631,4538385488073688784932),(637,851283146057941036),(642,1040453574143320214),(649,139653413519479),(652,2039934),(665,208915598762085),(666,208915598630941),(681,37782916828106975730884644),(682,1139548160853319900),(693,1720444884026638398),(694,172884213794315999365151217882030164541446),(696,95668115996806),(697,14352044320389790793794),(698,14499438098204019703812),(699,14647012050793696116740),(701,1135044007644069990),(702,14794766178158820032578),(703,14610172612439680614406),(704,15089733908562725355524),(705,15089787958356128956422),(707,3514649),(708,3481897),(709,3514653),(710,3547421),(711,111225344864159682825560109),(712,1139548159980765381),(715,1947304454500553425822304321011718),(716,14462598659850004201478),(717,14499546213186808733714),(718,208915733127260),(719,309054892253195809515466024032834398810279675540062212),(720,31133566412661804620914708),(721,15385134061506068627506),(722,3481959),(723,1387155418031357977),(726,100064081485887),(728,3449113),(729,2080894),(730,3186971),(731,38387564200851424833544233),(732,37783433336942139713888297),(733,3350811),(734,39881505392307753482104458617035268137),(735,14499618272979467206722),(736,257507548283359593711190442004),(738,11437512784544503603238),(741,2576145813759862172041821817110553),(742,3350823),(745,3449129),(747,3547433),(748,3219755),(750,1139543211641315501),(752,3350827),(754,3481901),(755,3449141),(756,115457101795695841518247991),(759,837765198806908986),(762,3547445),(763,3383607),(765,3449143),(767,3547447),(768,41875550215051059881949171151882485785),(769,3416379),(771,89464348038150891455676424),(772,1867876),(777,3547457),(778,3219821),(780,212947450041573385342862540804),(781,3252551),(782,3285319),(785,35665710034614559919357984),(786,277332120402588647808542720046),(787,14610298737421724516418),(788,2150173130585465956269840052797468),(789,3481969),(790,15053020595190753755202),(791,2150173129678439523142843855552528),(793,1753174),(794,31132238197548901095252000),(795,75564763632451740893315206),(798,3514709),(805,11437512784544503603222),(807,3514721),(810,8412471988114417819676),(812,3416421),(813,3449189),(814,3121509),(819,58337570675921678262050950),(821,8855464068462991482920),(822,1112493574183149722),(824,15237560108916392214578),(826,14647012061241271173124),(832,8191322758109069361175),(833,2548021),(836,4353710854812477866004),(839,1711436586065731685),(841,138003474981012),(843,3416445),(849,3137845),(856,1245208),(858,1277980),(862,1409068),(867,8377207161709605724634184489091127),(870,136905774383190),(874,136899399041048),(875,1121496368478076953),(877,1736788),(885,4990044755783639737406203638505525),(887,1966192),(892,136904701190297),(899,13208332683067693391913),(901,869292046472691846),(904,123159665344664),(906,9372031483412445790382),(918,208915733127276),(933,1376296),(942,1441187619047579689),(958,14905446618409539559458),(962,1474612),(972,42207654384934983037104428061934616612),(973,837769594772398143),(976,1490998),(987,139653413257335),(988,1523770),(989,209460522156052),(993,609136322099972517501237387317),(994,1572928),(997,8486367059600433004593),(998,999920077515260000),(1000,1638472),(1001,2398355981899552628777),(1002,1387155418031472665),(1004,89464311009554755215458312),(1008,1835104),(1012,11437445230550093045801),(1016,248),(1018,89464347758918368374235141),(1019,14093884496544566927422),(1029,1144031966519025736),(1031,954858789118541908),(1039,9335047913369357680668),(1045,1144031967324332116),(1062,9371972910221762240575),(1065,135254360342663),(1070,1144052856032034935),(1071,135802304004277),(1072,1441214007528112173),(1073,1031445275242807497),(1075,136905707921577),(1076,1876077),(1077,1139548160517742805),(1078,2150158270771006118228631549427716),(1079,16980517093),(1080,169328482099220),(1081,3481957),(1084,31434469602905265302405128),(1086,4685981958109330366512),(1087,3383655),(1088,8892344075504718184593),(1089,136905707937945),(1090,3121473),(1091,2924865),(1093,169328750534676),(1094,3121461),(1095,37783433354950488090910740),(1096,1387164214258737193),(1097,16711614590),(1098,16175112365),(1099,1387137825644060713),(1100,16711688375),(1101,1711436586065502237),(1102,1121518367436087494),(1103,3137857),(1104,9371954913972778917942),(1107,11806425149668885504025),(1108,123149664657433),(1109,3383679),(1110,16711868600),(1111,16711614647),(1112,38387564200831634362466336),(1116,120960574709908),(1117,9372067517708566831302),(1118,1108003720128938134),(1119,2089209),(1121,1441214007528054831),(1122,16711999672),(1123,1139534415078768788),(1124,139100771557460),(1125,1013427028241064093),(1126,2040019),(1127,2040039),(1128,135802035544212),(1130,2150158270771006118235229424582662),(1131,1139548159779242141),(1132,7379472288206509449257),(1133,2548009),(1134,16711688373),(1136,16711606453),(1139,1085491220020011168),(1140,16711688345),(1141,16711590057),(1142,1085491218744918152),(1144,19646815600299932945383436),(1145,16980418733),(1146,15369674953),(1147,2629941),(1148,127008023060646),(1149,85838345315523856779345932),(1153,38387564200851425974460461),(1154,13134969046789176180772),(1155,11474446833129336848443),(1156,208915598639163),(1157,1711437685778587693),(1158,1040449725517078678),(1159,11806208973589176516640),(1160,176475173322772),(1161,16711688361),(1162,16711491737),(1163,38386863053418397889306665),(1164,4685909891718796730393),(1165,120960709206164),(1168,1582191373794443236556237485244420),(1169,208915598639155),(1170,5152286703870671640895210871251078),(1172,1720444882952634419),(1173,11585127269531094761514),(1175,107599010140683813456879657),(1176,169328750534692),(1177,115457101755155197662519358),(1178,1441221704109449264),(1180,89464311135655545251635236),(1181,114861087508179586827198500),(1182,1396180759362289671),(1183,209461327675440),(1184,11437445230550093021225),(1185,1121523315238314150),(1186,11363649243207575085076),(1188,11806488200064876650521),(1189,1008892082800304153),(1190,65969308269519315966682973870110064644),(1191,11843273600171703156777),(1192,7859159753297432559773),(1193,9335011869184880951453),(1194,13208440776058035019846),(1196,11437373172956055093273),(1199,169328482099236),(1201,14093884482798926438459),(1203,14056905430107817787428),(1204,1013427026764669085),(1205,1013427027301343380),(1206,37783285735956404582653988),(1207,2040023),(1208,11437512780696078565398),(1209,16711606324),(1211,102816485318804),(1212,1035937872505249833),(1214,139652339515511),(1215,9187293795359009251476),(1216,4612235504314728464413),(1218,1035937876733141093),(1219,1387138925357015081),(1220,1035945575461994521),(1221,13134568225872584024105),(1224,8855464075062946955301),(1227,1080981565829980243),(1228,886400735498763035597401940009),(1230,119688341966159519812812806),(1231,2398315445104255696916),(1232,11437553318590417379350),(1233,297081448611686526674397264017548687512426575315386372),(1234,4685765761137155244052),(1235,117661166641177),(1236,2039991),(1237,9187343339903450939544),(1238,1121501872412491928),(1239,1121501871607054389),(1240,75262753561000464883122310),(1242,16711688246),(1243,9076653868811560468503),(1245,103915459944506),(1247,65305546110558776927524043133746167844),(1248,14093884496544566927454),(1249,172880391634971897449285331096375063085062),(1250,14093884491596093202491),(1251,38386531012023421849829401),(1252,905332389907333272),(1253,10994759392781251469346),(1254,1860053724232704050),(1255,1720444884832141391),(1256,14462679751585358856222),(1257,1441187618846138393),(1258,10883876259756947587076),(1259,1139541005369638956),(1261,11806488200064876781609),(1264,13134568226422339739683),(1266,1387155418434150425),(1267,9335119940178143903772),(1269,139104127590512),(1270,1441214007528112169),(1271,11806488226453558616105),(1272,1441205211435089945),(1273,1022606482644365468157512433726),(1274,1441187619047464985),(1276,89464348029139843910148101),(1278,540417582215828345356596821566431277760518),(1279,6346436628220253446184),(1280,1396215947962236935),(1282,8855288435223476666396),(1283,1441187617638129681),(1284,554629177676250378731163729936),(1286,11437445230550361497641),(1288,144294678971646624732516993322805027389446),(1289,2150128550537476016981492537360390),(1290,277332120513269112250800029745),(1291,28683330126454147512456834814838538996538088325138),(1294,37783433377473433627410473),(1296,37782916828106974120288297),(1297,8892199942721302167709),(1298,31132533327438582426968072),(1299,38388006967750141965828144),(1300,14499438109751106387972),(1301,14093884494345342009395),(1302,2941239),(1303,1112512817314111641),(1304,123709958094881),(1305,123709822853153),(1307,18611443550928946813727391438361403431),(1308,517250301749840558460161341250384785702918),(1309,11363649242107861958661),(1310,1121499123700572329),(1311,3023169),(1312,1441221706257014815),(1313,1950111969327955993),(1315,76473782489606574470480072),(1316,89464679944441726964629529),(1317,1139548159779446972),(1318,35666447904377508301316118),(1320,139104060334268),(1321,14130642845363660521497),(1323,4686036004053637849120),(1325,13134568224771864559652),(1327,120960709206212),(1328,11806488226453558517792),(1332,16711606425),(1333,980545229865414659283519406086),(1334,4103794509202188410445798591619170311634026521),(1335,2576168112700828887851586105622566),(1336,229256698241132),(1337,314474553264218049226805329945),(1338,119997251088368065889599494),(1340,208915598811243),(1341,1139534415213011092),(1342,21103644591356310488466182758950109190),(1343,89464680070535919931039782),(1344,136904701305001),(1345,419240837358325359305714266051415610802180),(1346,567611759686263561220191520715571594469382),(1347,119997251088368065554096134),(1348,940927525004258135419468030002),(1350,4685981958109330333737),(1351,1441205211434917905),(1352,130870573697653067947089961),(1353,980563363679120083354257047618),(1356,38388006967746293205024816),(1358,14130692406402655993924),(1359,9187446939738518765720),(1360,562187348275498763073344709732034985476134),(1361,1724931987959431193),(1362,172884213530597627657624640681799020093465),(1364,1441205211434975257),(1365,208915598762029),(1366,589382020818794591037401569767299716530180),(1367,107598382910851808959569961),(1368,14130674390352664109092),(1370,544758000333562740810340278308),(1371,886403455877045606638934573094),(1372,11363649242107258019859),(1373,1711437685778554909),(1374,954846687443263509),(1375,103915996815404),(1377,13208440776058035019814),(1378,107598382897339361682628644),(1380,7822284272946888998961),(1381,120960574963846),(1382,38388006967750141697368112),(1385,8892357580805237153968),(1386,1711437685778685997),(1387,208922578247805),(1388,517250301749810843667535316035428029693958),(1389,12148170810),(1390,15369568341),(1392,9187505470039053353060),(1394,13134568225872584187940),(1396,107598235323386771469148165),(1397,11474424317879643684914),(1398,2474746155116667824822939088732185),(1400,309521885896220974948639121444),(1401,119988322805682997972582406),(1402,75264524615074624495427752),(1404,120960709206037),(1405,38388006913682204338290733),(1407,1878069770264682516),(1408,1396185707433091110),(1409,136904701288617),(1411,2398315446753187569689),(1412,34714232178724922839074593154772590066843644985350),(1413,1080989268317118505),(1414,1080990369708310633),(1415,628949711139082009940329152548),(1416,11437373172956055117849),(1417,8855247895676850700337),(1422,11400650846886532259876),(1424,176480140107884),(1425,4686036004053637849136),(1426,26296534919090384597655577),(1427,89464348029142592689324040),(1428,9187347847901661798576),(1429,38388006945207401260097577),(1430,11437445230550092947478),(1432,1387137824704405529),(1433,314474553264218049226805272601),(1437,886403455877045606089044189225),(1438,111225344855152481960067089),(1440,35666521794940442994188313),(1441,1441214007527866385),(1443,1441221704109482016),(1444,623997043623015540376983994440),(1445,136903425572948),(1446,119),(1448,14227677209),(1449,120960709206150),(1450,8486276949120951590949),(1451,170159296342097312103119500359980041125916),(1453,15033081881),(1455,37782916828106973113630756),(1456,128657491853509),(1457,128658230165717),(1458,72846082662027206671802544),(1461,8412679115214369923109),(1462,115459278534016736942604353),(1463,1139548709803696325),(1465,1144052858179518583),(1466,37783433354957087979618340),(1467,37783433323414844936134697),(1468,38386973832963681820303389),(1469,176475576115236),(1470,38387564029691549584793636),(1471,8782597818727640525625098340900870),(1473,980545229865414659284123492358),(1475,945862360236444737239870349374),(1478,1441187617906696224),(1480,4685765761137155276832),(1481,5111731767930927968618614777880617),(1483,2398355981899217051668),(1485,7727912519337753663579841274028038),(1486,21104029974469940051260169932947824646),(1487,15975839750014976303140),(1488,4685981958109330366505),(1490,1085478024403624072),(1491,38386863053418397889232928),(1492,594280739987388841112851931177),(1493,9334903784443023360044),(1494,107598235323386772274356229),(1495,3456776133506369915429661558438447164485140484),(1496,139103590375597),(1505,170428463505415),(1508,2398355982999265476628),(1510,945879886451055143739527192614),(1512,136901278089268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51a0b6c16d000d 0xa740fb872d1302 0x1c0438185310912 0x8f438f86af0e1e) (w 0xd54204816d0496 0x40c00141478006 0x2a0c0798b428207 0x1f540ad814b0cea)) (q (w 0x1f9c3c9816d8b4e 0x5ce46281718dd2 0x5ca0bac29f0542 0x4bc15f84c301f2) (w 0x17d44e781750ace 0x1a5435088ab0c26 0x5ce24485310e5a 0x5b20bac1470206))) (q (q (w 0xa843c086c30f3e 0xc620b6c29d053e 0x6263c087870d8e 0x56c0a586c31505) (w 0x62404485a710e2 0x44c19283af02e2 0x130c26a83f303ba 0x159c09782bd057e)) (q (w 0x17d432d89cf02da 0x1a8434d88ab0c26 0x1224298872d0d2a 0x44c25341038206) (w 0x5d411e810282db 0x1ed20b8c1470006 0x5d6001829d099a 0x27c41b82f9001d)))) (q (q (q (w 0x8ac4ac836512aa 0x1aac2ff85a30b4a 0x10843fb86ad0d4e 0xe5c115400f83ee) (w 0x18ba0c4c5f704be 0x136426b82e503ba 0xf8c1be41938862 0x17c245842f0ae6)) (q (w 0x195c33d82130326 0x6242f5860b0c72 0xe8c41b80ad060e 0x1bd41aa840907e6) (w 0x12fc044881b0fe6 0x13c40fb842108b6 0x186202fc53b0a72 0x8ac4aa814b0142))) (q (q (w 0x17fc2d282131476 0x1ab435583af0bea 0x3c02f83a30ad6 0x12fc26687b503ee) (w 0x2243f986f50006 0xe8c41b400f82ea 0x159c02fc4bb031e 0x256406d8836815b)) (q (w 0x202405686ad0bfe 0x2b60fb851b075e 0x20dc282809f1499 0x36a0c4c3f30746) (w 0x15ac41b86ad0bfe 0x202402f81890746 0x146c54087b5075e 0x1e5c0ba800f10a2))))) (q (q (q (q (w 0x3e001814702e2 0xc2af84cd1099 0x268426687ac80bf 0x7740e5859701ea) (w 0x1a5c15e82bf1136 0x1ab435386130bfe 0x2314422805f0fee 0xd5420487170496)) (q (w 0x14c440a86e50006 0x21340008ae080bf 0x1b94204855f053a 0xafa06dc8150fc6) (w 0x1a5c57f82bd0012 0x1fdc35686a70c26 0x260448531097e 0x179c307869b04b1))) (q (q (w 0x211454087ad10e2 0x17c04480db0012 0x1b943f188150f22 0xd54128800f1096) (w 0x1e4a007c0c30006 0x170a02fc7010df2 0x4941de80d90b6a 0x7e403f808f04aa)) (q (w 0x3e40ee805f1116 0x17d409782bd057e 0x1a8408088ab0c26 0x122400b854d0d2a) (w 0xc0bb83550812 0x15ea02fc2970a7a 0x1c7c3cb824b04ba 0x102402f86f51036)))) (q (q (q (w 0x5ca02fc00306aa 0x5dc00b8103047a 0x2b43da407f8006 0x22ac4e288511502) (w 0x1fc3cb89e50bd6 0xa5c29e800300be 0x97412580aa80bf 0x205437284090e2e)) (q (w 0x4bc1de8a3880ff 0x22ac34d82550ace 0x47c2f585e70202 0x1fc4e389e50226) (w 0x1b943f1879103f2 0x14f414b805f1096 0xc1aa800f0f72 0x1334001400f8186))) (q (q (w 0x21c41ba859c80bf 0x147410e85eb0d2a 0x102407b83671066 0x2064376800302ee) (w 0x1fe1aa85310fd6 0x108403f805f0f61 0x1c6c12588c5109e 0x87203fc8470006)) (q (w 0x21c441985eb0a3a 0x17c3d8829d1682 0x2ae04485310842 0xa7443881df01d1) (w 0x213c28d8a810f62 0x14c403f80890156 0x3c42b88470f2a 0x2792007c0030186)))))) (q (q (q (q (q (w 0x14c400487f70d46 0x2414e80008013 0x262fa82168003 0x1c4c1b380f70da9) (w 0x1024266896f0e06 0x1c3c38486af02ee 0xc48a88eb0e02 0x61c569407f86aa)) (q (w 0x2ae1ad830f11da 0x1e3418283a10f0e 0x2b6221835506e6 0x14ba061c8eb0005) (w 0x14740618003015a 0x115a056c00f0a4e 0x89c2b3815f0976 0x2f4206dc5f71156))) (q (q (w 0x2d02056c0ad0186 0x2ac29740c3853a 0xd541b98305134e 0x2ae221807f0006) (w 0x24e14e809310e1 0x1ff2055c96f0155 0x1eba074c7a30186 0x183c1f340f5919e)) (q (w 0x2d0407cc5e70e6a 0x3d414e887107de 0x133404483af01d2 0x25bc1aa800300fe) (w 0x3e00780ad0156 0x3c38f83a30191 0x1e12007c003122a 0x2ae001807f91d6)))) (q (q (q (w 0x1642056c28111ad 0xd6c293830f09fa 0x40e4758bd08193 0xa743dc811106ed) (w 0x1c24387870304ba 0x2454204871b0d5e 0x1cd414e8110824b 0x1ea441988110fb6)) (q (w 0x30c3d041118dba 0x4461aa81bb0222 0x22ac33889c5132d 0x14f40fc89e50bd6) (w 0x49421081110f72 0x25bc1aa800300be 0x1eba02fc00f0156 0x30e46788310186))) (q (q (w 0x44600189150daa 0xc02f84cd12de 0xebc1a0405f8156 0x324074870c824b) (w 0xdcc2218305024a 0x25bc26689150156 0xd54007800300be 0x17e0ac8772801f)) (q (w 0x13344b7800f0221 0x3e30480030156 0x962088c30715ba 0x1ab435386130d2e) (w 0x1ea4298829d0fee 0x1b7441988110fb6 0x24543814125906e 0x1a9c23f8a70828f))))) (q (q (q (q (w 0x5c629887f7087a 0xa7448a871f0e36 0x4920a3c4cd028e 0x3c26681470746) (w 0x22bc3d841258006 0x1fdc4558292828f 0xd9c07b41738a62 0x1b0c3cf800081ef)) (q (w 0x21c2000c7b50f4a 0xa7429887f70d46 0x62645785ac82eb 0x1ab430980370579) (w 0x1e8c3da85310fee 0xde0c488af0e06 0x62401b8173000d 0x20ca01bc0030156))) (q (q (w 0x1fac42b814701ee 0x22b401b86ed1032 0xc0bb83550812 0xa4201bc1110156) (w 0x1c2438787030a62 0x8f438d871f0d5e 0xd5420480370496 0xde055800302ee)) (q (w 0x10240008175000d 0xd5426680ab0112 0xc342f540018006 0x14c4049887106ca) (w 0x133400088570f62 0xdc04481250a3a 0x16a000c0ab0006 0x2ec437d86ff157a)))) (q (q (q (w 0x97414e87b90376 0x1c6c357870f0e06 0x1b5c01bc40906e6 0x405584cd122a) (w 0x16e1aa8003001e 0x179c41983790ee5 0x16c14e88711682 0x245401b808911e6)) (q (w 0xd54000896f099a 0x60558003001e 0x1c3c38980f70e05 0x102438f86af0e12) (w 0x13341a8803786aa 0x5dc055891512de 0x3e4074405b8006 0x2241f788711682))) (q (q (w 0xdc02d83af053a 0xc0bb8915099a 0x2ac1aa800112de 0x3a45a0883681d3) (w 0x5dc01b805b053a 0xc26689150156 0x3c000886f12de 0x3e54084ae8003)) (q (w 0x40a01bc8c5095d 0x245426686d50186 0x6000800312de 0x5a001c69515ad) (w 0x16e25f8acd03b2 0x2b52055c0010fe1 0xaf2061c1d5127e 0x22ac309856709aa))))))) (q (q (q (q (q (q (w 0x2a72074c6950d42 0xb0207bc7f70842 0x8aa07cc11f03ba 0x230c0b680b51452) (w 0x2c33a4103857e 0x1634045821101ce 0x9b45d5400b8bea 0x39e27a837c8117)) (q (w 0x12b2088c54304cd 0xfa43f0411f885a 0x51e5a685c4824b 0x2bd20b9cb4d0c95) (w 0xd45d241899226 0x63e10582b6806b 0x2cea0c9cb4d04c1 0x145c5a041b98a1a))) (q (q (w 0x81622f899883e7 0x1a22109c29716f1 0x143c190421d969a 0x8be15384748457) (w 0x188a11bcb4d1521 0x2d34254423f969a 0x9660ac8af08497 0xc3212ec50d14dd)) (q (w 0x145c576425f969a 0x98e28b8bae84c3 0x132133cb4d0635 0x144406d404d969a) (w 0xa465548a6c81b7 0x268a149c1f31549 0x145410242b7969a 0x8be288822e840b)))) (q (q (q (w 0x452168cb4d12d9 0x7442db41158a22 0x8ce291823285c3 0xb9613982710e45) (w 0x17dc26181651799 0x4458042ed9156 0x12ba008c1ff0a7a 0x2d3405542f788b2)) (q (w 0xc664418780861b 0x9da007c00f0eb1 0xa5c1ea4277821a 0xc8622a80008637) (w 0x17dc4558a2b12b1 0x27fc16143258a22 0x1eca193c119114e 0x276a198c50b0a5a))) (q (q (w 0x19e219dc1ff129e 0x11dc00884050b9a 0x2c0449585670366 0x7fc2fb81011156) (w 0x144447083308367 0x8e438143318156 0x2ac2888331048a 0xcc418c87008663)) (q (w 0x1fc405585110a16 0xc6622f85b88157 0x5a198c32d142d 0x118412e40178a1a) (w 0x2ac36d425d85f6 0x1eb21a0c20d0157 0xd1e54681d91532 0x25e04b88d10a55))))) (q (q (q (q (w 0xd021a8c1cd15f5 0x25e3f886b1012e 0x2c22122c2450d61 0x184c34b8a8f0536) (w 0x10e214dc6ad0d4e 0x544246875d110e 0x9143f8434188d2 0x1a4c4354097812e)) (q (w 0x13dc4b3872c848b 0x14c42348a1d0912 0x140c03182da86ab 0x2dfc0a9406384de) (w 0x246c03b809286af 0x24e2988b4d06de 0x24c02683c701bd 0x13628e853106de))) (q (q (w 0x16940b9838f12a9 0x24cc35686ab0bfe 0x5541aa4093853a 0xdae48a875086cf) (w 0x17dc29980ff02e5 0x8dc2f586a10d5a 0xa745a68891023a 0xf442f540ff8a62)) (q (w 0xa745a680011122 0x29a43d3882106d6 0x2d2a1bacb4d0002 0x43eb880d0946) (w 0x1a5c56b4377969a 0x41bb836a86f3 0x2a34412436b969a 0x208c48a875110de)))) (q (q (q (w 0xdd41b58829119e 0x2d340008a690f4e 0x22f2055c6b10156 0x14744568a7b0182) (w 0xdae36282da8183 0xfac2a78b9b0e4d 0x2d340ca8531078e 0x2ad21bac6c30f3e)) (q (w 0xec534837506d6 0x2ac5a6855f0572 0xaba1b5c1550d62 0x117c1b584a3059e) (w 0x29a42108155032a 0x242157c6b1169a 0x2a24072836515d6 0x1a5443882bf0b3a))) (q (q (w 0x1d4c11585eb0c16 0x1d1c14e81f7009a 0xdcc2108a69055e 0x2ac3c28531169a) (w 0x3fa048c0970d62 0x1d643d786e9102e 0x1e1404888cf14d2 0x245430480970d62)) (q (w 0x4c43d040918d62 0xd9455a40e58b5a 0x3943a542af8496 0x25c358878514d2) (w 0x76415680f481cb 0xab6467884e81eb 0x2a40cf804104c5 0x1de40b981cf039a)))))) (q (q (q (q (q (w 0x11fc25885f70bca 0x1cec41885eb0be2 0xa740fb889110d6 0x1ebc2a188c90182) (w 0x233c42888170fce 0xec1b982ad00f6 0x5545a6855f0572 0x9e013834c8083)) (q (w 0x67e0e681d71425 0x43401388e71005 0x108c0cf890f030a 0x16240fc89cd055e) (w 0x205c2f3860f0be2 0x17dc5a682a3119e 0x5840aa89310bd6 0x239c086890e833f))) (q (q (w 0x3ec0cf897902fa 0xfa40a3817300e2 0xab446788510f5e 0x183c500825504a6) (w 0x17ac2f385f70202 0x1e6c29e81f91262 0xae401d80410f72 0x3d40aa8b4d0abe)) (q (w 0x1c647b895e8083 0x2e442f5810d13e5 0x14f414e8b4d12be 0x29a4020874a81f7) (w 0x2ac3c2809101ca 0x1ac448a80970d62 0x275c03b82448083 0x7dc1f4889710e2)))) (q (q (q (w 0x10602086088123 0x39629384fd0aa9 0xe0a0bec8691645 0x15142a3819f85e2) (w 0x2a343d041cf8a06 0x11c41968a7c848b 0x14d40978565005a 0x1ab4185872d0b3a)) (q (w 0x119417d86210d42 0x1b0c39387a316fe 0xfcc1a581150f3e 0x31c16e8419083e) (w 0x14c443183850706 0x28bc27f852f032a 0x157c15c803b0a4e 0x8ac00140c7969a))) (q (q (w 0x1004063837504c7 0xae401d8a6912de 0x1043c28b4d0abe 0x31e04b86b10156) (w 0x1d1c02682630ea5 0x1043c280c714d2 0x31e04b86b10156 0x215c0ef8107041d)) (q (w 0x7dc3f48a8d0bf2 0x1d7c53487b5053a 0x1ac40208785018e 0x13fc43140c7812e) (w 0x242083c3e90a4e 0xa743f485f903be 0x1d2c21682450f62 0x31c1f48a6901ca))))) (q (q (q (q (w 0x2d342af82b90076 0x1ac405580410f0a 0x5f43d44091812e 0xd5c39340c783b2) (w 0x246c3cf86c3012a 0x2d340ca80c7009a 0x153c03e83e0812b 0x15f435081df0c8a)) (q (w 0x8dc1fd860d0c4e 0x45449a8483091e 0x1f9c3d78061053a 0x65429881d90dd2) (w 0xe2c18088bb169a 0xec2048373012a 0x1865a6855f0572 0x1f637b8b53106d))) (q (q (w 0x1f41c583010381 0x157c03088510a36 0x24d4442859c80c3 0x214203ec3c706ea) (w 0xec030807d119e 0x7645a6855f0572 0x1cb2030c78511ea 0x1f0c3508301082e)) (q (w 0x14c414e804d046e 0x213c42b87b10a36 0x1102030c78500c2 0x1de425b886b16de) (w 0x2a40138185029a 0x174c0a38173014e 0x182c30788310bee 0x76449a80c108da)))) (q (q (q (w 0x213c1818803053a 0x233c40b87e70f5e 0x157c01d8061020e 0x9e15c8785169a) (w 0x59423883df0c49 0x51c2b3872d0a9e 0xfec2fb88ab0d42 0x14c408a8003046e)) (q (w 0x392030c29d169a 0x184428807d87d2 0x28bc3f387af0e76 0x25bc29388cf1062) (w 0x157c01d802709a2 0x9e15c8785169a 0x9c01dc8cf0eb1 0x25c358809114d2))) (q (q (w 0x1ac448a80410156 0x14f412540278fe2 0x18614f89c28083 0x2354016811b10f1) (w 0x1a842998a110a6a 0xa845bf83cf07be 0x20aa016c46b053e 0x1eda048c55f061a)) (q (w 0x207204ac8e1119e 0x125c14a40978752 0xb7c24a8a20814f 0xedc31440a988d6) (w 0x13e45af8337090a 0x1cb432e898a8157 0x281c0b68a6a8183 0x15dc4558613098e)))))))) (q (q (q (q (q (q (q (w 0xb8c34a86a10aea 0x103c2ce81fb03fa 0x11ac0aa8531066e 0x45600086da81cb) (w 0x128c07f411b969a 0x295c0e580f281ff 0x246a0a3c4891646 0x20b20b2c3c70136)) (q (w 0x7061d8816d8752 0x1ff211bc3f714e5 0x9160e087ff074e 0x59635081650a9d) (w 0x18ca125c3a90f51 0xa5601382638752 0x281c0e3856d025d 0x1aa42a68533055b))) (q (q (w 0x17dc2fd86970c16 0xa740528b2d0bf2 0x1f3c36887a30ffa 0xc0c4b98a9f052a) (w 0x46c05984430a1a 0x229a14ac0270a62 0x1ad216fc4891642 0x23845e842e38132)) (q (w 0x214c1f58b5285e3 0xa5417842fb86de 0xc2e1d4883285e3 0x1cf21a5c8cf1311) (w 0x2a7a1a6c7951196 0xbc41a5835780f6 0xa54013811b0166 0xbc61d48752852b)))) (q (q (q (w 0xbc4297824307a5 0x1d3447587868697 0xa74252434b8696 0xdd63d4882d06d7) (w 0xcd404c897f0ee5 0x25421bbc7a90e6a 0x1e6c393820904d6 0x8dc3f0438f853a)) (q (w 0xe3c2af897d06ee 0xe9c3c743778486 0x704013438f8f1a 0xd2e1a580268723) (w 0x1d4c3a383f71665 0xe4e2af897d0eaa 0xa564b782950695 0x22021a5c3eb1595))) (q (q (w 0xad431b84070252 0xb6c1a54129831e 0x1b041cbc725072b 0xa5614a86088737) (w 0x1a1d0c1cd10f1 0x1bc2644295852a 0x1be45585f70a7a 0x1f6c36e802d01c9)) (q (w 0x5544c483a91022 0xede2108ab4805b 0x1cd441883eb00c6 0x108425743bf8ee6) (w 0xefa1e4c3eb156a 0x5540bb802d0752 0xa3c235853116ee 0x147c14b87b9119e))))) (q (q (q (q (w 0x244415f402d804e 0x2e9a1dfc1190106 0x63c1da84071462 0x140c1b8862904de) (w 0xb4455a84850f72 0x2ac1f584210182 0x1dcc39a883101ca 0x157c40887db0dba)) (q (w 0x2ddc054840906e6 0x5541df846b0a62 0x233c01383a9004e 0xb608d8295005a) (w 0x75c350853514f9 0xf220c7cb0716fe 0x1ee40c7872f00c6 0x5dc013828f052e))) (q (q (w 0x1b443e787f902aa 0x14c44bc82590eda 0x200c0608485092a 0xdc413781288797) (w 0xb4455a87b90a06 0xefc39780ab07d6 0x3043b684950796 0x25e440182590842)) (q (w 0x1fe43e78805119e 0x157c204802d0da6 0x14c4013811b06e6 0xa540aa83550a3e) (w 0x10c4468ad8805b 0x20443ed86dd0253 0xa7c1508155169a 0x71c520812884b3)))) (q (q (q (w 0x2e743068a73140e 0x1ff43ff8a8507ee 0xe443fc87cf0da2 0x9c5a68155005a) (w 0x1ce2016c2950a62 0xb41e04129872a 0xa74125402d804e 0xdc61d4840086ab)) (q (w 0x1f3c36880ff0f45 0x8da07fcb4d032a 0xa4c3d54391969a 0x3fe1b880fe8783) (w 0x1eb442683910525 0x65407f87e3105e 0x2d34013855f005a 0x13343a9402d852a))) (q (q (w 0x1ae41ca872081ff 0xf3611e852a86e3 0x1d6a1e8c51f0d6e 0x233c00743d3899a) (w 0x147c1e68748801f 0x14d40fe815c879b 0x1a5c108872d0a66 0xafc306815d83be)) (q (w 0x56c0ac81190106 0xe5432a42118296 0x9a1eac4cd0d72 0x1d3207fc0ff0752) (w 0xb407f83d9899a 0x2a1430689f081ff 0x14c436e882d07b7 0x117419480aa87c3)))))) (q (q (q (q (q (w 0x17c4418825f10e6 0x257c46783370bd6 0x1ea440887db03ee 0xea4204853106e6) (w 0x12ca194c355077e 0x13fc1c182f5065e 0x36a17ac1e90a4e 0x20c42bb86950142)) (q (w 0x122400b81470e5a 0x1cd41f582f51066 0x1f6c36e87730422 0x14c43a987a91022) (w 0x56c0a583550602 0x98206dc32902b2 0xb4c16a879f03ee 0x36e1d480da828f))) (q (q (w 0x1e8c130c29d0525 0x36c3fc87cf0ffa 0xa741c840db8812 0x7043fe87a30ffe) (w 0x46c01380ff01b6 0x9a016c02d052a 0xb60168801075a 0x39406dc3c71569)) (q (w 0xf24359873b0842 0x3962358155119e 0x121405f8015031d 0x85c2f98b1d0b0e) (w 0x55407281190106 0x2a6235802f0152 0xb3c16a80db081d 0x17d4598873081b7)))) (q (q (q (w 0x2a44e786ad072a 0x14c45a6846b01b6 0x233c1e540a982aa 0x2282054c0270152) (w 0x2a407fc04d0abe 0xdbc42982970f72 0xefc07240a98a3a 0x9c0aa846b01b6)) (q (w 0x39616e8a5e81b7 0x273c3988ab107d6 0x14c45a6846b01b6 0x9c0aa83bf06de) (w 0x25e41db880281b7 0x36c39788cf07d6 0x9c0aa83bf06de 0x9c1d887e081b7))) (q (q (w 0x1ffa0e0c0a901b6 0x1fe43e786d107b6 0x55405480db0382 0x1a82054c531004e) (w 0x103c2ce82dd173e 0x108422e8ab5078e 0x5640ae40db801e 0x4d20aec14b02b6)) (q (w 0x16bc16180bf0056 0x22f404f815d0c1a 0x110c00b830307a2 0x56414f82a10a3a) (w 0x20c08c836f01b6 0xdbc06d83d5001e 0x3c266874e801f 0x2a1a007c3d9079a))))) (q (q (q (q (w 0x74c350857f0bea 0x3c07f402b9216 0x2a401382970f72 0xafc08c83d4801f) (w 0x3fe01386ad0c26 0xbec390813b0421 0x3fc26686b70e92 0x3c054851d004e)) (q (w 0x3e08d8295005a 0xdbc00780db07b1 0x46c14a802d0152 0x1d341d88754801f) (w 0x9c054800f099a 0xd5c08d802d052a 0x46c01680270166 0x1ce45bf8164801f))) (q (q (w 0x14c410680b3072a 0x1b9428e836f10a6 0x3c01388150fc6 0x2a614a811b005a) (w 0x200405483b11075 0x1d5a054c027001e 0x3c3d680a9099a 0xa5408d802d009a)) (q (w 0xb637b8394801f 0x1d02054c421055d 0x3c003402d805a 0x4640418bc8801f) (w 0x3fe041821c81b7 0x1c614e807113e1 0x1e2c09acb4d0001 0x5960ec817c82bb)))) (q (q (q (w 0x70618687a7104a 0x2a1c579807914e9 0x17d4503899d052b 0xde430642af8c26) (w 0x184c2ff8102859f 0x1fdc0ba86ad010e 0x3a081cb4d0a62 0x2d341bd417585e6)) (q (w 0xb561f9889c85a7 0x32c082c1190209 0x20cc1b7851d069a 0x213c3d8829d0752) (w 0xc63a58031100a 0x182179c26b12d1 0x18ac0c184df06a6 0x183c30881450ba6))) (q (q (w 0x1c9c08c88a710f2 0x1b0c017846d05e6 0x76414e87a30f4a 0x18622184910186) (w 0xdfc1c081cf0a11 0x5161048977087e 0x764030817d0ec9 0x89a030c51b028a)) (q (w 0xc040af836f0d02 0x12ec227845108a6 0x22ac097856707e6 0x73415e860b0bee) (w 0x1ec43bd829d0a22 0x146c0a2853100c2 0x7542488b2280c3 0x1843a1875b0e8e))))))) (q (q (q (q (q (q (w 0xc6018851b028a 0x27f2030c24b0f45 0x1ff43ed862708ca 0x248c052832d076a) (w 0x2cb42628b2b0406 0x174c30686971282 0x4ec2fb8bc30c1e 0x73449a860b1156)) (q (w 0x4bc2b38989053a 0xa7449a860b1156 0x4ee29881cd00c2 0x4ec3b683a90ee5) (w 0x516178874c8277 0x25bc04a88950276 0x26ac2af8031119e 0x9c4b980b30572))) (q (q (w 0x2ea2018c175001e 0x5a41d4822f05aa 0x73e18187b1100a 0x1edc4b788950275) (w 0x2e840e7413b8abe 0x31c36688bc839f 0x17dc2648959013e 0x7fc0ec89350c16)) (q (w 0x4ec0e787af109e 0x1272063c2970606 0x233c063413b8a22 0x17dc0828720818f) (w 0x1d4c27f89591196 0x1d1c0ff896f0a4e 0x26a44d58297018e 0x2cc15c80310f72)))) (q (q (q (w 0xc60ba800f004e 0xa7415f81190735 0x41628e88bc818f 0x26b2018c07f0061) (w 0x83401380b30572 0x1e4198407f8062 0x1cb448480fd077a 0x1a5c12a812f1116)) (q (w 0x183408088ab03be 0xa5c5a685310c16 0x20c4d241cf83f2 0xa7403042d58232) (w 0xa4c4184061804e 0x5c43d788170fce 0x186204802700c2 0x2aac29a849b11a9))) (q (q (w 0x267400586a10e5a 0x23c2005c29f0542 0x34400581d3007e 0xae43b2828d0cda) (w 0x1e7c3d2828f041a 0x20c14e87270d86 0xd2c14e87270232 0x1ec429384ff112a)) (q (w 0x2e266829d0d8a 0xfe08c82cf057d 0x1cac39882930e69 0x13fc1a540d18e4e) (w 0x1334362852702e3 0xffc2cd864683a7 0x284418825f0776 0x5cc4ac812f0146))))) (q (q (q (q (w 0x7dc00185f71156 0x2c01f80d103a6 0x2d3420483730a62 0x1a9c097400b899a) (w 0x10643b283f3033a 0xafc15e810d112a 0x1e943cf87b1039e 0xb540fc84cd169a)) (q (w 0x3642dd836c807f 0x95409780730776 0x6cc115825f054a 0xc2fb81011156) (w 0xb5406883eb007e 0x2c3dc879b03f2 0x2cc1818a9f00c2 0x2d3420483730a62))) (q (q (w 0x13340bb8031004e 0x2e007817500fe 0x14c43d082670005 0x1fc005851b099a) (w 0x2a4a001c00f0062 0x1a5c2b38295098a 0x182c30688ab03be 0xc60b687fe8017)) (q (w 0x17dc3d48a0d1061 0x27c4539860b07ee 0x157c4be82970062 0x15142a38b628063) (w 0x9141b7803f8a12 0xfa030c51f0416 0xc0c462824d0412 0x9141b7851d153e)))) (q (q (q (w 0xfe05982b900c2 0xdbc42989251139 0x27340e740618a3e 0x7e45a685310c16) (w 0x233c181407385aa 0x157c122806100ff 0xe4c467803080c3 0x1fe03f8a9e8063)) (q (w 0xfc3dc80610062 0x5d400780270166 0x11c4549400f8006 0x5042b380790aee) (w 0x22ac34b8109001a 0x7dc0388a57047e 0x1f6c36e860b0c1a 0x14c41c889f10f52))) (q (q (w 0x36090855f12fa 0xd5c12240318b5a 0xc00780b3099a 0x2dca001c02702ea) (w 0x3e2af800112de 0xe3f88003000d 0xa5201fc1510741 0x2a1c079406183be)) (q (w 0xac30985f50586 0xa8448581590d42 0x8441df40d9853e 0xac30989f481e7) (w 0x56457d86a1038a 0x1254237402b9216 0xa5c2988a57057e 0xef45ab414183fe)))))) (q (q (q (q (q (w 0x1cb42ce8949025e 0x182c35482550a66 0x17dc2fd86030d2e 0x5b614b85310bf2) (w 0x125424280790b3d 0x29cc084860b02b6 0x7dc15f807114ae 0x144414e81210a62)) (q (w 0x126c243862c80f3 0x21c34b85810e5a 0x18340fd81fd07f6 0x1d743e98917172e) (w 0xcb41da8a14810f 0x1e82084c72d0b3a 0x25a0bac29d0636 0xfa420640978002))) (q (q (w 0x6763b9882d04e2 0x291a0d9c4cd0f4d 0x7161228543119a 0x73e0ea8159160d) (w 0x4640e9c083133d 0x6ec5d887330ee2 0xae43a8878b06f6 0x26b20fec0010abe)) (q (w 0x9c059800302ea 0x2d340fe41758572 0x5d426687a083fb 0xea43fd4175853a) (w 0x7145a68001103a 0x157c04a8114838b 0x2440008824812b 0x202c00087fa8123)))) (q (q (q (w 0x140c465422b8abe 0x17dc26440ad815a 0x1d1c4a480a50c16 0x1cd211fc7530e42) (w 0x22e4110425f8752 0x99e0ff89588443 0x2b43d18b250e5d 0x294c4b1429391c2)) (q (w 0xa960ec82930ffe 0xfa414985dd11b1 0x8e410389528527 0x246410987a30e5e) (w 0xa9440282930ffe 0x254131874d0ffa 0x207c13b8b90812b 0x1e2c41082d502aa))) (q (q (w 0x2a2103c5490166 0x1e34418815508d6 0x5544984213905e 0x233c1d4821284ef) (w 0x14f40e2820707d2 0x102404a8b4d0002 0x84e2af837a840f 0x9dc41789631075)) (q (w 0x182c30688ab03be 0x81c4548785168e 0x2a8c4b14207812a 0x81e103874a8527) (w 0x233c40189850151 0x5540fa87ff07d2 0x1e1c40087fd0ff6 0x2d3400082070e9a))))) (q (q (q (q (w 0x7143dc853d012a 0x2560ba8003004e 0x91452581b10db5 0x1e4a054c54304da) (w 0x292426c84bf16aa 0x183c30885d30c56 0x71623681d9057a 0x47c0a6c14d077d)) (q (w 0x15240e2879513ce 0x1db208fc47f085a 0x47c3c3872f029a 0x21ac5d888cf0aaa) (w 0x9142a181bb07d2 0x2a63a580a903fa 0x24445d8ba11045 0x536180855f023f))) (q (q (w 0x76408c88b11311 0x20120fac30b04be 0x7d43d18803151a 0x53447080ad073e) (w 0x21bc0d883010abe 0x1eac0e68b24829b 0x6c641687370eea 0x47a0a6c14d0489)) (q (w 0x157c5a680010602 0x14fc2a0819e823f 0x27ac435419f8a06 0x200a0e6c3e9033e) (w 0x12dc0e68ba1038a 0x233c0cf886b08fe 0x534437811f07d2 0x2a43dc8145048a)))) (q (q (q (w 0x5d40018027012a 0x4d43fd409592de 0x8ac28980968153 0x9c2af88ad1606) (w 0xb3204bc0950486 0x20c0d9811f814a 0x2a043e187a6829b 0x14f400988230a36)) (q (w 0x7a425881a48027 0x24ac0ac81910ee2 0x17e40ef86031262 0x4c04881b312b2) (w 0x1ccc0dd87b903f2 0x9c40e8821029a 0x2d3400082130f16 0x21bc04840138572))) (q (q (w 0x1dc42fb860b10c2 0x6cc47981f712b2 0x440e878b0026 0xc0138301169a) (w 0x25c054809502ea 0x23ac04a401392de 0x6740e78734812f 0x2a6128882f0f1a)) (q (w 0x56c0a581131559 0x172c35681dd0396 0xb544e2887d01f6 0x1b74417878d1062) (w 0x2d1a07dc8110fb6 0x182c35485691466 0x44e29e85f70bf6 0x7fc4ac80fb1065))))))))) (q (q (q (q (q (q (q (q (w 0x291a07dcb4d0226 0xc29384ff09fa 0x36c39a41138026 0x44c122414d8f1a) (w 0x6ec04d4113804e 0x149c27f88c70166 0x1ec412e87ae8137 0x14f411787a30f52)) (q (w 0x1a4036818b02be 0x106420f83f30686 0x26c3dc828501da 0x292c43588c7096a) (w 0x1334293819f09fe 0x1f41f488cf11e6 0x5d400180270572 0x25408980970026))) (q (q (w 0x27c444f89c48007 0x912034c82d1062 0xd5a001c0270006 0x4c00188ad047a) (w 0x1fc401380b3012a 0x5645bd88608007 0xa5c1494013852e 0x147c00087a680db)) (q (w 0x256293807d8a16 0x9ac19a81190e65 0x4414878b1042 0x25e01380950a22) (w 0x1fdc3a88b031045 0xa7429888250382 0x23ac032409b8f4e 0x182c455809b0227)))) (q (q (q (w 0x20a43d3829d057e 0x46414688e10642 0x9c05982b901c6 0x25e04b819b0006) (w 0x238413583210e65 0xfba04bc09702ba 0x9a43b88095053a 0x57404b802709f6)) (q (w 0x9ac13487228137 0x1c94137876282eb 0x25c04d818b82ea 0x25c136815c812f) (w 0x3e1f7800e812f 0x183404dc6970d1d 0x25244148821104a 0x3e29e8297001e))) (q (q (w 0x209413e80c30ee1 0x3c18688290e66 0xc01380b30226 0x3e04b87b9052e) (w 0x2074411890712b1 0x1d4412188ad118a 0x23843d381ff02ca 0xc340078829104a)) (q (w 0x44c04b87b9052e 0x9c059800302ba 0x75443e8822801f 0xc343b888cf104a) (w 0x574089800f04fe 0x9c05980970f72 0xc5c01f400f8006 0x1d7c246846902a2))))) (q (q (q (q (w 0x1a5c32c8ad51096 0xb0c308862b0c1a 0x211204bc00303aa 0x14c4485884d0fee) (w 0x12fc192419d8abe 0x13b43da883710a2 0x133445688c5033a 0x22ac34b80970486)) (q (w 0x754161860b0c1a 0x16f44274097804e 0x8e426688c50eb6 0x211c29883350f62) (w 0xc089809710ae 0x1d9204bc0270166 0xb7c52b8743099a 0x13ec3bb877b0912))) (q (q (w 0xc0898119012e 0x25e13480270166 0x75459188e10e4d 0x1ce43a0873d092e) (w 0x44c135809702ea 0x25e01380b30006 0x123423481510871 0x1a5c56a884b0ebe)) (q (w 0x75415e860d0cb2 0x211c1a8875a82eb 0xb74433817510ae 0x264465896b09fe) (w 0x44c15c819b0516 0xa5c01380b30006 0x20ba04cc0970f72 0x2c04592815f1286)))) (q (q (q (w 0x21140ec88e10f5a 0x1a5c4e2868f0eae 0x182c30685f71156 0x14f400180271292) (w 0x1c8413e874282eb 0x1ddc13e8738833f 0xaf430686970d1e 0xa5c0ba819f03b2)) (q (w 0x1a3c42241758a7a 0x18344558697138a 0x1cea0d2c53d0c16 0x6944a48739002e) (w 0x219c46284ff1196 0x9c0ba81770486 0x2c941f98b4882eb 0x21743da81d90ad2))) (q (q (w 0x146c43388e10ebe 0x182c45589c510a2 0x1dfc13e87411292 0xdcc183855f02ea) (w 0x14f414b80270006 0x5d604c80970f72 0x10d40a481971299 0xe341d941b385d2)) (q (w 0x6cc0128081017e 0x143426384210ad2 0xc183884f161a 0x1bb43f5853d052e) (w 0x22ac0808119108e 0x16c430686590c16 0x1d6c01389490c1e 0x238409d87b0804b)))))) (q (q (q (q (q (w 0x20ca040c53d0a36 0x133445687b104ce 0x185c04080250486 0x15cc31386410bc2) (w 0x14d424a85bf0c5a 0x17dc34b85330a9a 0x211c4a4860b0c1a 0x215c3f58819140a)) (q (w 0xa5c29e809902ea 0xdcc20480970f72 0x9c05980030226 0xe5a012c00311ea) (w 0x1b040138745114e 0x1e4434786a10c26 0x31c3c040818a62 0x1a843098081099a))) (q (q (w 0x1e4429880270d1e 0xc9434a40818f2e 0xa7423f84bb0e5a 0x61c3c084e709ca) (w 0x25bc18a84cd0f1a 0xd6c297806500f6 0x9c05980810f2a 0xa040c7970006)) (q (w 0x94040809791ea 0x27fc43e4025801e 0x39441840999742 0x1f2c39d8b250682) (w 0x1de442287590f5e 0x18d2063c2b90132 0x1ec439e877b0232 0x1e6c063884f0eb6)))) (q (q (q (w 0x9b413f81130f72 0x2cc47588e1015a 0x233c1f48107004e 0x2b60078003004a) (w 0x1c942c78a3f064d 0x1ee413882730116 0x134401387450576 0x19ec2c7808a818f)) (q (w 0xa7407d83250f72 0x25bc266878d0f02 0x12fc22d80c702ee 0x1e441f4802709a2) (w 0x233c0568793020e 0x22e0078003004a 0x13fc09f80ed118d 0x1ec29388e7006a))) (q (q (w 0x22c3ca835b00ca 0x3c01283e9015a 0xc01380b30572 0x184c15789ec801f) (w 0x295c05a8870804b 0x2a043d3829d02e6 0x943a880171046 0x1a5435085f70bea)) (q (w 0x203436c868f0912 0x14c45a680010fae 0x183403086268117 0x18653c88a70a6a) (w 0x18a413783b516d9 0x123c3b880610e66 0x1cb456a859d14f2 0x9c01286a10d5a))))) (q (q (q (q (w 0x1f5c40686d9169a 0x1bac41140ad8a62 0x984081881d0d9a 0x1d4426687a7053a) (w 0x9c2048003015a 0x43eb880d0db2 0x2b6298800f169a 0x1ccc05ac495031d)) (q (w 0x1a84137872d0a66 0x1b6406c82af0ee2 0x31e0aa87d7101a 0xefc3b8826f0e65) (w 0x203436c80c70056 0xf9a063c1550fae 0x1ee4144829700e6 0x9c10680030572))) (q (q (w 0x20a40568825101a 0x3960078b4d0002 0xcc3a880c71041 0x2b441280270006) (w 0x3c5a680011052 0x25bc40e403381ca 0xcc11e87a704c2 0x20343eb88290a5e)) (q (w 0x2d340008409004e 0x9bc39c4033801e 0x2b54247877700c2 0x205401286a10e5a) (w 0x2b602e83670dca 0x298415081dd0445 0x184c08c80f30586 0x14c434786a10bea)))) (q (q (q (w 0x1d0c06c80c2818f 0x1d5c063872104de 0x2b43a786b70e92 0x27bc40a8072815b) (w 0x52c4e540e586ce 0x1764081c92b0ace 0x166408088ab16be 0x3e434a80e90396)) (q (w 0x1cc34789d3057a 0x1d3c35b87570cd6 0xa5c0fc819b01ca 0x14c405687b9050e) (w 0x9c5a6820d0572 0x53c0fd8574815b 0x17d42eb8ab9041e 0xc8c14840e582aa))) (q (q (w 0x197c3428aaf09be 0x16642c1863101ca 0x27b450381c70542 0x3d4428851f017a) (w 0x9bc3bf848d05c2 0x2df458387b90e82 0x1d7c0aa846903b2 0x206c3f986f51096)) (q (w 0x1940078307015a 0x1bbc00180270166 0xc01380b300ca 0x2f6001803311ea) (w 0x1d92072c2950835 0x31c06c872704de 0x21343d286c30f3e 0x1dca07ac55f053a))))))) (q (q (q (q (q (q (w 0x1d943b48261009a 0x1c9c02680d0829f 0x1e7c361821081a3 0x34406d83bf0f5a) (w 0x1a9a0bac14f04de 0x14c44e788150136 0x3d406181748137 0x2d7a061cb4d0136)) (q (w 0x3a408088ab0206 0x2d34244868f0d2a 0x982074c1f90a62 0x1eb4026882f0fc6) (w 0x17dc50080488207 0x1a3c07486950bbe 0xaf407c81cb0206 0x7e403989d30336))) (q (q (w 0x30c3dc82870f36 0x83420482b90136 0x5dc013800f169a 0x14c401980bd099a) (w 0x9bc5b2813e81d3 0x1ec0a7803503d2 0x1b0c3cf80d906b6 0xa7442687b10f4a)) (q (w 0x9c059855f0572 0x2f4266800f0812 0x1ee07480030066 0x17d41f3895f0f61) (w 0x56414686a10c26 0x40c0ba819b1216 0x9c10684090572 0xcc05e84cd02ee)))) (q (q (q (w 0x1ec074800f0006 0x184c1f3873081f3 0x1e9440c86ad01b6 0x2d3403d80f9139e) (w 0xc05e84cd004e 0x1ee074800f0a62 0x1ec4130804d1065 0x102403983e70fd6)) (q (w 0x1ab2026c0270006 0x1344e7881900aa 0x1ec3dc82890f36 0x83415c853101d2) (w 0x2f4266800f169a 0x23d400380030066 0x1ee2019c0030066 0x1ccc3b882d504e2))) (q (q (w 0x208c410821f1206 0x2d3400080270572 0x13601988cf001e 0xb9439c89030e75) (w 0x1d2c27481d9160e 0x1de202ac27104e6 0x4e04c88450026 0x2740aa8b070255)) (q (w 0xa0c3a584d103b2 0x3c02a87b90026 0x4e01988cf004e 0x2a202ac0a50439) (w 0x102413987a1023e 0x116c07b407b841a 0x14f407d87ad0f5e 0x11fc03d87b90f36))))) (q (q (q (q (w 0xe0c435807705ba 0x149c27f84fd118e 0x4c0bb896f099a 0x3c106804d07d2) (w 0x134401988cf004e 0x182c56482c08027 0x1ccc19288f30232 0x207410f84bf053a)) (q (w 0x149c4b7882300fa 0x9c15c8013020e 0xcc4678b4d0002 0x20c00440138006) (w 0x9cc4c5873d0cbe 0x10443587b908fe 0x108455a83650a06 0x2094423884f07d2))) (q (q (w 0x19458689910eb6 0x4013820d0166 0xcc467800f169a 0x2092004c0130006) (w 0x233c4b783050192 0xd6c01a813e8083 0x1ec408f8832809b 0x9c05982b9009a)) (q (w 0x154419407b8006 0x3b43cd88e70f62 0x231c03b807b04e6 0xc1427f804107d2) (w 0x24266896f0a4e 0x3c5a68001004e 0x4c0018033119e 0x41c43788248013)))) (q (q (q (w 0x401980130012 0x16a004c003169a 0x2c4c3c98725067a 0x2c343c787970f22) (w 0x16c3d7400f89a2 0x1edc14e884d0f6a 0x14c434740138abe 0x214454687b48067)) (q (w 0xcc3bb40418ebe 0x22ac34b8041033a 0x4c15f860b0c1a 0x252c007826911c2) (w 0x1e62007c4d1161a 0x1e443a28b1302a2 0x38c135818b0f2e 0x1344586855f001e))) (q (q (w 0xafc0d28040801f 0xae4144894b11c2 0xaec3a24033852e 0x20f43e58aa880ab) (w 0x9f40208099034a 0x1ee4019805511c2 0x134401388cf001e 0x1d02007c0090572)) (q (w 0x2c1c3bf87b904de 0x7640aa82e11742 0x2b4425875f10a2 0x134401388cf001e) (w 0x14bc121838e801f 0x9c007800912de 0x30c07a800c8067 0x1ed202acb4d0136)))))) (q (q (q (q (q (w 0x212c42888370126 0x51c1e0407b9086 0x1ee43cd8069001a 0x1ec298809b00aa) (w 0xdec467896f099a 0x3c0bb8033169a 0x157c00482b9004e 0x23840b287a6801f)) (q (w 0xc343c588290ea2 0x26bc001800f11ea 0xce15c80270166 0x13344be88f50425) (w 0xae4007896f0066 0x3e00480030abe 0x157c4148b730001 0x157c15c82d28067))) (q (q (w 0x1322034c00900ab 0x1ee3dc81ff02da 0xa741a8877504d2 0x204c41d87ab014a) (w 0x1f6013882d0fbe 0x29c3b2836b0e45 0x8dc41740938a62 0x24a04cc55f109a)) (q (w 0x502049c26b04d2 0x20443ed87a907ea 0x1e6c0368a73094a 0x48404c80930f72) (w 0x1f6013839300fa 0x20f414e80cb01bd 0x27629887550f56 0x153c3cd8a430d41)))) (q (q (q (w 0x182a049c5310126 0x21143d689f10196 0x24e2af8093109a 0xa7419a84a5033d) (w 0x48404987570e8e 0xbfc1c283c7013a 0x22b454f836f0432 0x2403480b30a3a)) (q (w 0x1f2049c0270006 0xdcc470809312fa 0x1f62af800900d2 0x2b12049c3a7004d) (w 0x112c1ac8179092a 0x158c31882fd0826 0x2e0c0b385830c36 0x196c3278aa9140e))) (q (q (w 0x1a6c34f887f0c26 0x2aec1eb86950d42 0xa8414f87b90316 0x4840018307052e) (w 0x9c29880a70126 0x27622f84210a1a 0x29cc30686970755 0x143404e80a993e2)) (q (w 0x147c29682330f26 0x1e3435f87890006 0x243c780270126 0x27412688ac813b) (w 0x1d143c780930f1a 0x3c059807d0f22 0x2415c802700d2 0x32c224885080fb))))) (q (q (q (q (w 0xe9c41b851d06de 0x27c430585f71156 0x238442e87b5053a 0x1f43cb88430ebe) (w 0x9c001800900d2 0xe9c41b407d8abe 0x14cc05a87368127 0x1dd4350826f0e5a)) (q (w 0xa5c06c82af0f72 0x204c3ef86e1004e 0x1254504409d82aa 0x95439685330772) (w 0x71c4e981010d36 0xcdc2f585e7140e 0x1ee40fc827700e6 0xefc3ba873704de))) (q (q (w 0x20ec0aa809d010e 0x20b437087df1026 0x21e29880270eaa 0x1dcc5ce826f0e69) (w 0x2b640887db0dba 0x1da205ac60d151d 0x2b205ec72b04de 0x5545c887b9074e)) (q (w 0x9c0908531014e 0x10c47b8b8c815b 0x1ee413784e90eee 0x2e4c5ce806d0722) (w 0x1b943f18815105e 0x21c0908b4d015a 0xe9c3a94043804e 0x9c0438043015b)))) (q (q (q (w 0x9bc16887b88087 0x12543ba87370156 0x30422f8319077e 0x20f404e81550842) (w 0x1d543ef88131076 0x1eea043c531004e 0xe7204ecabb0106 0x117c1578ab50d42)) (q (w 0x55439d86b30842 0x1a845038ad88187 0x1aec54282af0c1a 0x27405e80c304de) (w 0xa8429880a702aa 0x9bc39840bd853e 0x2f405440c38ede 0x2e443dc809d0186))) (q (q (w 0x14c45a680a702aa 0x267a053c0270242 0x16743bb83c715f2 0xabc3dc86a104de) (w 0x1f8c3728027052e 0x2c4f840a9902a 0x20545c988450152 0x2d3405386e50fc6)) (q (w 0x9c090836f0a62 0x2aa402c88fa8017 0x184c2fa858d1506 0x274350815b0296) (w 0x9bc3908abb0106 0xa7c06c87b90e86 0x9c09082970542 0x2763a486b70e9e)))))))) (q (q (q (q (q (w 0x1cc39089bb0e85 0x2744f880f30056 0x1d3c35b87490eae 0x10c1b980870016) (w 0x24013806900fa 0x22b4119824c8017 0x2cc15c80430016 0x9c001800900d2)) (q (w 0xc4a005c07d041a 0x8c015c659120a 0x5545c6803f0c1a 0x10e04980268047) (w 0xbe41c382dd02f5 0x2e34011803f00ee 0x117c2108b4d133e 0xcac262849e8047))) (q (q (w 0x262c21a81670c2a 0x197c33481d70b32 0x2dfc58382a1053e 0x1dfc1378741077e) (w 0x2144210845f0046 0x10c1c5836f0466 0x1ed43dc851f0a5a 0x4840aa80711722)) (q (w 0x1bd4421884b0ebe 0x2d34005881b0fe6 0xc1c013806900fa 0x25c00780090006) (w 0xabc072400b8236 0x1d5441686e10fbe 0x22ac4e786a10bea 0x3e5a685310d2a)))) (q (q (q (w 0x9ac3ba894b0669 0x1eac052807b147a 0x20b43ef88131076 0x157c4be80270012) (w 0xddc1d383748047 0x2401181210132 0x157c4be8373004e 0x8e005811b099a)) (q (w 0x1f7c40982610f55 0x1e43d4403f905a 0xfc04c83a70dba 0x9c0048023071e) (w 0x13342af897d06e6 0x46c47a800b0236 0x21c2011c96f0006 0x219c3cb89a10172))) (q (q (w 0x183428e85f703be 0xe9c4f888370c16 0x210c26687b5053a 0x24013800b0046) (w 0x8e09a87508017 0x1cd2021c3a70f19 0x9cc1d3877303a6 0x1d52039c12104e2)) (q (w 0x1b3409d40778362 0x1ea4305833b1062 0x1b44f8823f0ee6 0x1ee43cd853d00ee) (w 0x9c136827f0502 0x20f203bc00b0012 0x149c14e81310a36 0x243aa883b0f56))))) (q (q (q (w 0x20bc0ef827680f3 0x1ee45a3806d0c1a 0x2b4013812100e6 0x26a403b838f00f2) (w 0x23d40058009004e 0x1334034c00300d2 0x1a6475806880db 0x20c3ba82830e6d)) (q (w 0x1ce4af887102b2 0x294039868302e5 0x20b43d5883b053a 0x1c4141805e80e7) (w 0x20bc3d4829d029a 0xe3c47a8073074e 0x9c036806900aa 0x25bc00580090006))) (w 0x5c3490013 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121466134123159617),(1,13422813249),(2,2150098839976533167854894152990724),(3,2064508),(4,136901882273857),(5,1121496924676939841),(6,35560540600268916693563211057197391897),(7,63309027088896952805821344968870371353),(8,52178487109482210287297263533814038568),(9,5111736741453779126657136219136063),(11,38388006967746293205049384),(17,9187433404195859341352),(18,71947041417676260750303806679945519110),(19,8523358232),(21,1032502748591965984301586858020),(22,1135030815450693660),(24,4340886303743764244819727912181785),(25,76171514078157222376865857),(26,1085478024403820689),(27,16711614566),(28,92369178460297),(29,136900472782888),(31,4543789644565599146184925130432537),(32,623991299749831017121690034241),(33,963869282813771801),(35,6936768500368374202512),(36,14942214005766452543494),(38,4888617853996067555035518692720792),(42,123159530430529),(43,869290396399935622),(45,314474553264290112320951853121),(46,8412278309691880546345),(48,4237311747681206522721375339883133252778795014),(49,4990042278694229788910923252301981),(50,9187564039926101377176),(53,105015240040582),(55,68625756520456334782940068844549922871),(58,15237393441090730926099),(63,9187446939738652983448),(64,5111783783176858778444324544192564),(69,5050844916273929904544614076293145),(72,75264487672052923723808833),(73,1135024762163830809),(74,1121512863971156022),(76,37887338766173846142097908634852270105),(77,8412287323491628097615),(85,11602063184463198167064600670985880220897066123292),(86,963862685743906841),(88,9187446938089251324056),(90,1873550775662485521),(96,38388006945228295068098601),(98,92369782481033),(99,1416267480067549195689751123954386858892533766),(102,136904700715047),(103,9187491964736656031880),(104,2776732728036780495171625941675176469106753561),(108,172884213631987387314530038829092002013190),(112,122610177753243),(115,12544231877068844466196),(120,1139531664621174828),(121,1416267478073240676880630041194430784562470918),(127,2287643992258494275606),(128,3383611),(129,2776753150130081577795677842798470337342644249),(130,1121514519011049622),(132,7707630123940677681275092622393393),(135,85837127659277656353087508),(136,139104060186811),(137,9187564039926101483672),(138,1121512863971590209),(142,38388006967745191277420585),(145,1387155418165714973),(146,139103053717600),(148,8412728724634695663644),(151,14093884498194169839678),(152,3800484176835083935785),(156,93394131737694472273362980),(162,963880282694680601),(169,237509880569981),(174,9187433410792929108020),(181,108203030288100962167349295),(183,10847144907794660253730),(184,1112512817314111622),(190,8449180811635489955888),(196,9187564039926101622977),(199,95044101629391955281931988094082271491133219872645126),(201,25691703047370651400871958),(202,450648562306868671158067568681),(214,108203214755541699262816303),(218,519972560624373217060128007931353023217730),(219,869299743993495686),(220,108203546837467422882455593),(240,122105640140007374858846224),(242,1085473624947933318),(247,619042866131027395395489865862),(249,3210116308882340356121),(258,13208364209366676987945),(269,1121502422705283250),(272,990909028627816596),(275,1396149973036613654),(282,1121502422638190758),(293,963870380714803225),(300,19549000666778900157066465338611526573373507444752),(301,7121289991997915218074),(303,963856087063429145),(304,21104029971996780498509910265458761753),(305,14361894937),(315,1387164214527172649),(333,521333690152862105229095811335056286621702),(337,11437512782895236112425),(342,2341892650473401674226012894707791415522591234704250445830),(344,869299743725060230),(346,9224218816401341014189),(347,36264736058833528279646934576625990238353223630852),(360,4612127416274806808612),(363,1613958),(364,199),(365,1728646),(368,4685981958111746170921),(369,117110136283164),(374,1022576860198437413784872411177),(379,1108016363505762406),(382,179226167279687),(384,14362935495),(386,15436792007),(398,14942340130748496445506),(399,1794182),(402,124826276843648976442286105),(409,8892326058906380476592),(412,1387138925356941332),(418,38387305919409498479984711),(419,4624840038194887702826327363534889),(420,136901815623861),(421,1013427028240867462),(423,89464680079549716725309476),(424,38388006913682204338266153),(433,79),(435,4686036006804832821289),(440,1013427025421336604),(455,1008923976355184665),(456,38388006895679900658155545),(457,4543789644567111788222111486902297),(458,123709353599110),(479,2398355981898612973593),(489,1121528260892426280),(496,20463409275253097263534929961856101907537120755737),(508,16175112236),(511,12913153249393756520478),(515,1144036915530088606),(537,107598567396306946577735716),(597,13134568225872584286281),(599,1884262),(612,1396185707433091094),(614,16711606441),(615,1144045712696983726),(631,4538385488073688784932),(649,139653413519479),(652,2039934),(665,208915598762085),(666,208915598630941),(681,37782916828106975730884644),(696,95668115996806),(699,14647012050793696116740),(703,14610172612439680614406),(705,15089787958356128956422),(707,3514649),(708,3481897),(709,3514653),(716,14462598659850004201478),(718,208915733127260),(720,31133566412661804620914708),(722,3481959),(729,2080894),(735,14499618272979467206722),(736,257507548283359593711190442004),(745,3449129),(747,3547433),(748,3219755),(755,3449141),(756,115457101795695841518247991),(759,837765198806908986),(763,3383607),(765,3449143),(767,3547447),(768,41875550215051059881949171151882485785),(771,89464348038150891455676424),(772,1867876),(781,3252551),(782,3285319),(787,14610298737421724516418),(788,2150173130585465956269840052797468),(789,3481969),(793,1753174),(798,3514709),(812,3416421),(819,58337570675921678262050950),(824,15237560108916392214578),(833,2548021),(843,3416445),(856,1245208),(858,1277980),(862,1409068),(877,1736788),(887,1966192),(899,13208332683067693391913),(901,869292046472691846),(904,123159665344664),(906,9372031483412445790382),(918,208915733127276),(933,1376296),(958,14905446618409539559458),(962,1474612),(976,1490998),(988,1523770),(994,1572928),(998,999920077515260000),(1000,1638472),(1004,89464311009554755215458312),(1008,1835104),(1016,248),(1018,89464347758918368374235141),(1031,954858789118541908),(1071,135802304004277),(1075,136905707921577),(1078,2150158270771006118228631549427716),(1081,3481957),(1087,3383655),(1095,37783433354950488090910740),(1096,1387164214258737193),(1097,16711614590),(1100,16711688375),(1109,3383679),(1118,1108003720128938134),(1119,2089209),(1122,16711999672),(1127,2040039),(1133,2548009),(1134,16711688373),(1136,16711606453),(1140,16711688345),(1142,1085491218744918152),(1146,15369674953),(1148,127008023060646),(1158,1040449725517078678),(1161,16711688361),(1168,1582191373794443236556237485244420),(1172,1720444882952634419),(1173,11585127269531094761514),(1175,107599010140683813456879657),(1176,169328750534692),(1178,1441221704109449264),(1180,89464311135655545251635236),(1181,114861087508179586827198500),(1182,1396180759362289671),(1184,11437445230550093021225),(1186,11363649243207575085076),(1194,13208440776058035019846),(1196,11437373172956055093273),(1204,1013427026764669085),(1207,2040023),(1208,11437512780696078565398),(1214,139652339515511),(1218,1035937876733141093),(1219,1387138925357015081),(1221,13134568225872584024105),(1240,75262753561000464883122310),(1242,16711688246),(1243,9076653868811560468503),(1247,65305546110558776927524043133746167844),(1248,14093884496544566927454),(1252,905332389907333272),(1254,1860053724232704050),(1255,1720444884832141391),(1256,14462679751585358856222),(1258,10883876259756947587076),(1264,13134568226422339739683),(1266,1387155418434150425),(1272,1441205211435089945),(1276,89464348029139843910148101),(1297,8892199942721302167709),(1298,31132533327438582426968072),(1299,38388006967750141965828144),(1300,14499438109751106387972),(1302,2941239),(1307,18611443550928946813727391438361403431),(1317,1139548159779446972),(1320,139104060334268),(1323,4686036004053637849120),(1325,13134568224771864559652),(1337,314474553264218049226805329945),(1340,208915598811243),(1343,89464680070535919931039782),(1346,567611759686263561220191520715571594469382),(1350,4685981958109330333737),(1360,562187348275498763073344709732034985476134),(1370,544758000333562740810340278308),(1371,886403455877045606638934573094),(1375,103915996815404),(1377,13208440776058035019814),(1389,12148170810),(1394,13134568225872584187940),(1396,107598235323386771469148165),(1408,1396185707433091110),(1411,2398315446753187569689),(1413,1080989268317118505),(1414,1080990369708310633),(1415,628949711139082009940329152548),(1416,11437373172956055117849),(1427,89464348029142592689324040),(1428,9187347847901661798576),(1430,11437445230550092947478),(1438,111225344855152481960067089),(1446,119),(1448,14227677209),(1453,15033081881),(1455,37782916828106973113630756),(1456,128657491853509),(1461,8412679115214369923109),(1466,37783433354957087979618340),(1475,945862360236444737239870349374),(1486,21104029974469940051260169932947824646),(1494,107598235323386772274356229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x43a8811d1041 0x44c04881d902fa 0x1d4401380030166 0x157c4be80010f4e) (w 0x2cc019800b0e22 0x474422400b804e 0x1bbc00983470f5e 0x10602088568027)) (q (w 0x1d5c3ac80170eb5 0x4e58680410026 0x4c02fc2ef1391 0xd24089800b060a) (w 0x9c05980030012 0xc9406682268027 0x20bc30580a50bee 0x1e8414e811d126a))) (q (q (w 0x28da034c1d9004e 0xc9434b82270a6a 0x183424a84850bee 0x46415f8a570c16) (w 0x1cf2036c29d014a 0x1ec4423806d12d2 0x2403488330fd6 0x9c05980030226)) (q (w 0x122c59e40698886 0xfec1fe857f0c4e 0x80449482030aee 0x18ac4ac84bd13f2) (w 0x22ac19282ed0ba6 0x182c30786110bee 0x764234829d126a 0x20dc42b884b0f6a)))) (q (q (q (w 0x1a440d87f30dea 0x9c05980030226 0x2c01d855f12fa 0x4c22180090692) (w 0x4e001800b11ea 0xee3d583a70f51 0xd143834069804e 0x182c262849510fe)) (q (w 0x29cc4f88b8714ae 0x20b4418829b0242 0x9c40887db0dba 0x1b614e8003060e) (w 0x1aa429982ad0e59 0x17dc2fd86970c16 0x1f7c41e8b2d0bf2 0x1b405283a70dc2))) (q (q (w 0x25f40138069053a 0x26441d40698abe 0x25f4013839300d2 0x24c42140698abe) (w 0xc1402f802700d2 0x4c47080270166 0x2e46780030016 0x22c01281531041)) (q (w 0xc05980650122 0x20343eb86d90ea2 0x5740198001004e 0x2c3a009c00b169a) (w 0x184314403396d6 0x29e42ce848f07f6 0x1a843568a270aca 0x1b944228025097e))))) (q (q (q (q (w 0x1741b3809b03b2 0xcc37780698a62 0x40408b0d0c02 0x10242af800b169a) (w 0x9c059801300ca 0xd9c41740338006 0x184094406d9066 0x94350872d091e)) (q (w 0xd9c04d86e50dce 0x186377802700ba 0x1d5c1e980c706e1 0x1843a786b70e92) (w 0x1940058b4d0102 0xc01380b30026 0x186001801311ea 0x9c0aa8b070059))) (q (q (w 0x23d4425402d83b2 0x215c0058797005a 0x9c059801300ca 0xb6030875f0006) (w 0xc14020805f0065 0x194016824d118a 0xc05982b90026 0x1e42009c0270016)) (q (w 0xb63ca879300b6 0xfdc01286ad1381 0x17403486e5108a 0x9629883670136) (w 0x1b401283a7107d 0x965a68b0d005a 0x962016c38f004d 0x20b45ce8a85016a)))) (q (q (q (w 0x14c440887db0dba 0x18c39b403382aa 0x12541e3818f156a 0x1084299859d0eea) (w 0x3c06c80c108be 0x1b843ef8813107a 0xcc1d3828f02aa 0xce01382970f72)) (q (w 0x2ad43dc850303dd 0x125405583c705a2 0x117c210859d08fe 0x3c3ba87370182) (w 0x1f7c40986e3107a 0xf82007c155004e 0x3c1c888110fb6 0x5540198351077e))) (q (q (w 0xe9c417400f804e 0x94016800f1076 0x1545a68001004e 0x3e28f800b0026) (w 0x9c00780ad0ea9 0xc2007c8cf0026 0xe3c1c9803f032a 0x4c5a68027001e)) (q (w 0x4c02a88f50016 0x2e4b780070006 0x252007c05901d5 0x8c0488823151a) (w 0x401380b300ca 0xc467855f0a26 0xe0c1758b608003 0x292c281853f0a82)))))) (q (q (q (q (q (w 0x25bc000401387d2 0x2c00480030026 0xe9c319400180aa 0x13f42ac81250047) (w 0x400580090a4e 0x1334000c96f004e 0x90c42f88668017 0x2c4be8114804b)) (q (w 0x24012402d8abe 0x5dc00b40258002 0x1e42003c001000e 0x5e40a884b0206) (w 0x2c2048025000e 0x9843c94007804e 0x214441887e70f5e 0xb40128007102e))) (q (q (w 0x1e013800b0812 0xe5418f83330099 0xd6c29788ed030e 0xae414e86c50f62) (w 0xc00080270166 0x149c0b880d08063 0x1e94361879f01e6 0x9c3da86c50f02)) (q (w 0x94204800102ee 0x1fac40c82608067 0x10642b88330f2a 0x12e40df834b008d) (w 0x139c272847b099e 0x13fc00d818705d6 0x149c4768035061e 0xcc020835b0a5e)))) (q (q (q (w 0x157c00b80070062 0xc140008009004e 0xb401284090006 0xc01688f50016) (w 0x210c01f878e8003 0x3419f8a72800f 0x24c2af897d0086 0x94003803b053a)) (q (w 0x600580270002 0xc00480130fc1 0x9a000c02d0002 0x25bc46780010046) (w 0xbe418840018fe2 0x16fc4e881b48007 0x296c1be4007939e 0x2e45f87f08013))) (q (q (w 0x4e000800d8b66 0x5e234815102fd 0x8e4a08a2d0e0d 0x101a012c96f0c65) (w 0x5540c240278786 0x5e0e88016805b 0xc610284d31271 0x9bc02b819904b5)) (q (w 0x95407e85688067 0xc2421a40358552 0x55421085a10fb2 0x17c4439858908d6) (w 0xd7c38a403b928a 0x17a201fc067009e 0xa9c03740418a7a 0x11e0ed81828087))))) (q (q (q (q (w 0x2d7c27784f716e9 0x7e429e8670809b 0xf14070404f969a 0x9bc01980ee80ab) (w 0x4bc08485668067 0x140410d40578a62 0x16e06a807480b3 0x6da02ec1f904ad)) (q (w 0x18616382cb03e2 0xb2c16381eb036d 0x19628f86f280c7 0x1f12033c0010f89) (w 0x428c40138026 0x1bca036c6f300d3 0x1bca037c6c50476 0x1b4364806f0a56))) (q (q (w 0x1be28c86f280db 0x196362806500d9 0x181a036c2790d79 0x2b6c10d4071805e) (w 0x99437b892f0d82 0x2c0435e85ef0222 0x14c028804b002e 0x19a42eb85ff0de6)) (q (w 0x5a456186630cb2 0x22f45a8407380ca 0x1b7c28e8021003a 0x63203ac6f30752) (w 0x7c00d86f3048e 0x1de2218304803f 0x12ba03cc51b095d 0x132c257407b8a42)))) (q (q (q (w 0x20617f84ae80fb 0x12ba043c8cf095d 0x23e4257408b921a 0x24e2218b0c8123) (w 0xfa04ac4431309 0x82410d403f8886 0x1af43c28269012f 0x2c0400b898b0f72)) (q (w 0x198c2ff85d70cb2 0x1cc0dc847f0cd2 0x1ce03281690de6 0x17c31983a3101d) (w 0x144025802112de 0x4c06786b100a6 0x266379801d0036 0x2643048073010d))) (q (q (w 0x4c3a5800b0b66 0x1d43e8400b8de6 0x4c06786b10016 0x2e379801d0036) (w 0x33c358896f04c5 0x6243e8801d0036 0x2c37780210de6 0x2e009801f0026)) (q (w 0x14c028880f16b6 0x14bc379404b8096 0x14e000889280a3 0x924039c0690f89) (w 0x1bcc02586b100a2 0xe9408286328097 0x1f843798021003a 0x74082400b8016))))))) (q (q (q (q (q (q (w 0x12a00ec6f30042 0xac2fc400b8016 0x8b4210845f02aa 0x1ac402f80a50c12) (w 0x18cc28b80210036 0x12c00587d1003a 0x1940fb874b02d2 0x43e286f311d2)) (q (w 0x23743c2400b80de 0x43e286f30016 0x2e379808700de 0x2e005801f0025) (w 0x2c0db40138ae2 0x7600581e48037 0xac200fc00b00d5 0x2c33340218016))) (q (q (w 0x12e00582da8057 0x1c2a028c00b05ad 0x2c4d8405f8016 0x10e005804280cb) (w 0x182019c00b0065 0x2c03140618016 0xdbc03d85088017 0x2c9c014858280c7)) (q (w 0x21fc2c4861f035a 0x28c2f585f105fa 0xce42d085c1014a 0x7dc5a680890326) (w 0xda035c1690842 0x57c0484037848e 0x5bc05089d480df 0xb0203acb010992)))) (q (q (q (w 0x85203dc1cb0532 0x37401940918272 0xae015805f0342 0x132019c5530121) (w 0x136244846902aa 0x1f82048c1370fc1 0x100c3f0409987d6 0x2761ad87e08137)) (q (w 0x1f82050c35d0fc1 0xf943f040a786c2 0x2ae09687e08153 0x1f82056c13d0fc1) (w 0x10643f040b3883e 0x1062888040816b 0xd2038c46500e1 0xa9c00840358a7a))) (q (q (w 0x1ae22f806a8023 0x4c00e807d09c9 0x204028830e80fb 0xacc02f4081813a) (w 0x8205cc2c70596 0xd8c49040bd815a 0x30e1b1857e8183 0x122063c3630c4d)) (q (w 0xd8c2cc404986c6 0x32e1b1831c8193 0x21b2066c363137d 0xd8c03540cf86c6) (w 0x34630e864880d7 0x27405680ab00f9 0xb14056801a80fb 0x223a06cc2650016))))) (q (q (q (q (w 0x236c11440db8a6e 0x3760b481ff00e2 0x27418a803f0071 0x2ac05680128073) (w 0x35406b80ce8027 0xa60148046807f 0x1fd2023cb4d12e1 0x39c5d640cf82ae)) (q (w 0x1efa046c08d05ce 0xae39e877b0056 0x11a06ac09d0165 0x2ac00e40df82d2) (w 0x35200ec2c7058a 0xdbc021407d80fa 0x38613d86bc8087 0x1af2071c2650d79))) (q (q (w 0x58c55b40e583da 0xa9c49540e78852 0x16429540e983fe 0x2a8202cc24104ea) (w 0x2b0c28c40ed8a2a 0x1362079c16910fe 0x278406081c90982 0x11a406780290912)) (q (w 0x1ec3e440f582d2 0x9fc15187b9012e 0x19a43c680bb0bfe 0x7240b58a7f0306) (w 0x182c210851508d2 0x20dc0b480170d7a 0x173c32b867b01ea 0x1ee05287db01e6)))) (q (q (q (w 0x8c3c6828f1651 0x2dc17e827b128a 0x60403881c30f92 0x186c0a48939069e) (w 0x32406180c11452 0x1af407a883700f6 0x19ec0148017019e 0x3cc2e785eb0cae)) (q (w 0x1f6c051801502d2 0xb2200ac469014a 0x20d200bc1ed04ca 0x13f4280807900c6) (w 0xa60ff86708047 0x782031c0210589 0x68c35e40498092 0x17ac2fb804680e3))) (q (q (w 0x1e60d386bc808f 0x1af203dc1e70d79 0x11435e409783c6 0x28e15a86bc808b) (w 0x1af202fc05f0d79 0x19435e40bb9446 0x2e00586bc80cb 0x1af205cc0b90d79)) (q (w 0x16435e40c181b2 0x5e00b86bc80b3 0x30e03482410f89 0x30c02980590f89) (w 0x1cbc12f86fa80a7 0x30e02987f080b3 0x168400c815500d5 0xea438b40198112)))))) (q (q (q (q (q (w 0x226400806b905e 0x2940b480471121 0x3263d188010ffa 0x1f12067c0530f09) (w 0x36628c800111d2 0x2b403040f38d62 0x28944da40618036 0xe2056c0f3005e)) (q (w 0x11a01cc0d9117e 0x1e8c052898702d2 0x14bc11d80ad0ffa 0x1dc0bb803901e6) (w 0xe40a2404792de 0x25bc0798077008e 0x14bc03487c5048e 0x1f1404382410f0a))) (q (q (w 0x1ca023c52f00d2 0x1da034c52f048e 0x9a01cc03912de 0x24405a80bb0216) (w 0x20c01d824a804f 0x2ad4013805980b2 0x1cc11d80d9117e 0x21c21080f30a5e)) (q (w 0x11c029878502aa 0x9c04c8058804f 0x14c3c280f300d6 0x8ec043804700fe) (w 0x32406c852f00e6 0x1fc029878501e6 0x1cc11d8087008e 0x1a43a580d90a5e)))) (q (q (q (w 0x9c04a8088804f 0x1a406c808700fe 0x9e29780730476 0xebc3d18019010d) (w 0x9c36d852f0476 0x11c029878500e6 0xebc400405981e6 0x3cc01386db00b2)) (q (w 0x1b6c1d780f280b3 0x1a402c874d004e 0x9c02383f8804f 0x9c0348038804f) (w 0xa9c0984027810e 0x1ac41d380268073 0x1d32012c0d9004a 0x943f8402788ce))) (q (q (w 0x16603d80c0808f 0x72034c36f0115 0x4c00b401d80c2 0x1ae13b87b880c3) (w 0xca039c0910d69 0x1ad2019c3dd011e 0x91c02c40778132 0x1b603686b480b3)) (q (w 0xb2a03fc0250ddd 0x12044c07b01c2 0x32c2ef400588e6 0x25607685ce8123) (w 0x9540cb80d70121 0x11ac424409184a6 0x2665858025100e 0x2b658086830245))))) (q (q (q (q (w 0x2d63f780250fd5 0x2ee38e80250e35 0x1494057809b0731 0x2be02388548137) (w 0x32637880250dd9 0x36640380251009 0x2a076c0470ddd 0x394015400b81c6)) (q (w 0x39e28680e68057 0x37200cc3af0031 0x144402140dd8a2a 0x3ce09986b48087) (w 0x1ad2022c0450d69 0x2afc35a40f5824e 0x11407786b481ef 0x3be0618784808b))) (q (q (w 0xb8c07b80770441 0xb1c04b801281ef 0x17c0314097858a 0x18e05c80f501e6) (w 0x2e605c80bd012d 0x18e036823b00c5 0x1bba054c0a90665 0x9e3048099004e)) (q (w 0x24c234808710a9 0x22643da40938c12 0x11a42448032817b 0x244c3f8403382aa) (w 0x11602a804481e7 0x15641a83a3104d 0x3d63d980250f61 0x215a07cc8e90fe1)))) (q (q (q (w 0x31a07dc859004a 0x134c21940c7856e 0x17c443f8873040a 0x5544a285c10bd6) (w 0x5a421081f708d2 0x1694018843281fb 0x17e42fe86590b12 0xdbc04a40318842)) (q (w 0x37c05b8015164e 0x10840b480fd0062 0x2560fb846902aa 0x1d1a05bc23b0fe1) (w 0xe430440fd848e 0x14f40144039801a 0x1cc03b80d48053 0x2de05b80fc8207))) (q (q (w 0x244c3a582e1010d 0x1f1407686090fe2 0x2b207ec00d0002 0x3441ff406f80de) (w 0x15bc1b480d305fa 0x22ac014825512aa 0x14f4288810110fe 0x108400684bf03fe)) (q (w 0xdc01340298c12 0x201c268860908b6 0x340798066804f 0x3f407b40378e96) (w 0x34e09280f081a3 0xc0425d802305ed 0x10c0208b1102be 0x22ac2fb82a71602)))))))) (q (q (q (q (q (q (w 0x215c07080d28083 0x25428e80148087 0x554043803101be 0x1e8435880370c12) (w 0x1fc401280431132 0x3f43f880cf01fa 0x182401b804d002b 0x93c00e8854804b)) (q (w 0x3f40718527003b 0x8e011803702ee 0xea401180410f71 0x83400680f50076) (w 0x20c0aa82170bd6 0x182401280bb01b2 0x13f44db4023806e 0x18408680a3017e))) (q (q (w 0x82c11a8855002e 0x1a00bc0e30556 0x14cc29a8035092a 0x3429886091276) (w 0x12408b800e800f 0x2d34003400f821e 0x1e0fc860902aa 0xfc065877d00b9)) (q (w 0x2b940b18ae9090a 0xf7c1e780070842 0x5c3dc83a9001e 0x6040af81ab0046) (w 0x1624439869b005a 0x40445585870b16 0x17ac2f985f10bce 0x364041802f042e)))) (q (q (q (w 0x9405a80c90176 0x5429882b901fa 0xdc0aa8099001a 0x1fc00e40078c12) (w 0x83401b8177001f 0x9400380fd00da 0x1a6c02b802c802f 0x17c42f388ab0b12)) (q (w 0x24c415380dd0bd6 0x5407a80170f72 0x5545a68099001a 0x36401780b50c12) (w 0x5601b80250176 0x8405380450f99 0x215407282c90556 0x1cc012801500c6))) (q (q (w 0x3f4003807700da 0x5607e80c2800f 0x1e07e800701dd 0x5e07e802501dd) (w 0x5c0bb820d001d 0x3e07e80e3006e 0x3c3c28053015d 0x20d2007c01701fa)) (q (w 0x21c04f80a500d2 0x34153803901fe 0x3d400787b901de 0xdc07e80170176) (w 0xc223400f800e 0x138c1c484bb018a 0x262c21a847f05ba 0x1f406a842108be))))) (q (q (q (q (w 0x2740aa8b4d02ee 0x21fc072809d0152 0x85c2f888730bd6 0x2ec30481550106) (w 0x30c3c28025006e 0x2152001c0fd000e 0x1e1401280031132 0xe07e800f0186)) (q (w 0x94400d802b0591 0xe43dc400f80da 0x21c05080f5001e 0x5c42a80b300ca) (w 0x1b403980d10f0a 0x1c001810300ee 0x242001c03701fa 0x3e400140078286))) (q (q (w 0x1e82001c00d00ce 0x244c42c400f8172 0x12ac01440178ebe 0x6e00682a70c12) (w 0x1d42e3815b0199 0x50c06b801b0022 0x3a40f9893d04aa 0x4042fb82a7015a)) (q (w 0x14f430485eb139a 0x21cc5a681f9001a 0x3a00ec9e50be2 0x3e07087f1016e) (w 0x9c043806f00a9 0x7cc00e801b08ce 0x157423f800f054e 0x27942f888730bd6)))) (q (q (q (w 0x11c37780e10352 0x1f1407e80ef002e 0x182400680030002 0x25c05b87f0803b) (w 0x3840c881bd01d2 0x3400087c501fa 0xf1c075803d00e2 0x17c00b80e1003a)) (q (w 0x21408680ab0026 0x17cc2c585eb0202 0x43e280ef13ca 0x65a009c0fd001a) (w 0xb9c2ec84370846 0x4403a85c702b6 0x24f400d81af0286 0xa9c05680e903e6))) (q (q (w 0x17dc2ae800f08fe 0x18242f589cd0202 0x21cc5a681f90a7a 0x1f1407089e50be2) (w 0x1bbc07e800d0002 0x6bc003400f808e 0x3f415380ad01d2 0x1e0fc800d0a7a)) (q (w 0x2dc03280890e8d 0x1a008c0e10fe2 0x1e304848b0902 0x1d40ad82e70011) (w 0x6bc0a180070036 0x4405680e9127a 0x1bbc00783c70746 0x21cc0098017008e)))))) (q (q (q (q (q (w 0x17dc08089cd0c7a 0x27942f585f30be2 0x2140778b4d03f2 0x43e280fd0d62) (w 0x26006853d0c12 0x23c06d848901d9 0x241ee80150f0a 0x1c05e40098c12)) (q (w 0x1f1407780fb10b2 0x1e07e800d0002 0xa8c07481610009 0x3f4056893d00b6) (w 0x14f44e681010bee 0x165a681f9001a 0x3ac02f803d00f1 0x1f1407e810d0156))) (q (q (w 0xfa007c00d0002 0x8c412a808b01ce 0x26c02f82c9051e 0x201c41a87b30172) (w 0x43e280fd0de2 0x1e82008c00d0a7a 0x42009c0e100ca 0x4c42a848b0902)) (q (w 0x2341d18005001e 0x15745288093078e 0x11fc00380e1008e 0x4041d7808502ee) (w 0x14f430489cd10fe 0x1f140778b4d03f2 0x1607e800d0002 0x144c580870fe1)))) (q (q (q (w 0x17c42c5863d10e6 0x3bc03585eb0be6 0x2430480fd0d62 0x58404840058f72) (w 0x17dc08082a31602 0xa9c288853d01fa 0x31a003c1ff001a 0x2eb402784bb06d2)) (q (w 0x274210845f09c6 0x215441a80e50102 0x2d4304815501fa 0x3400087c50192) (w 0xe8c07a889901b2 0x12541d78873000e 0x17ac2f8847f090a 0x1ac06d80b50176))) (q (q (w 0x543c2808f0066 0x1ee4004800507ba 0x182400680010f8a 0x1fc402c874a800b) (w 0x3400087c501fa 0x25c00f800a800f 0x834071824f0182 0x89400c808701de)) (q (w 0x3bc002800702ee 0x3f400680010f8a 0x2e2003c6090d62 0x1c3f887a10476) (w 0x1f1407e800501c6 0xb2a002c00d0002 0x21a003c07b048e 0x1fc4003874b0032))))) (q (q (w 0x14039806d0c12 0x3400087c501de 0x1e82003c6b101fa 0x1400387f100c6) (w 0x3f400680010f8a 0x3400087c501f2 0x61d380030db6 0x402580b10c65)) (q (w 0x19c47486b105b2 0x1fc2000c7f1001a 0x400680671132 0x51087e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h60 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4108,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 Z1250 57),Z2414,Z3589⟩,⟨Z451,Z1545,Z2754,Z3829⟩,⟨(R u71 Z739 71),Z1813,(R u121 Z2938 121),Z3942⟩,⟨(R Z994 u28 28),Z2161,Z3327,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4134,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1339 u82 82) u122 122),(R u57 Z2490 57),Z3660⟩,⟨Z496,Z1563,Z2778,Z3879⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121),Z3960⟩,⟨Z1105,(R u44 Z2225 44),Z3390,Z4037⟩⟩,⟨⟨⟨Z264,(R Z4150 u60 60),Z264,Z264⟩,Z1433,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3726⟩,⟨Z575,(R (R Z1631 u28 28) u64 64),Z2813,Z3904⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1974 7) 37),(R u121 Z3137 121),Z3978⟩,⟨(R u71 Z1174 71),(R u101 Z2307 101),Z3458,(R Z4062 u60 60)⟩⟩,⟨⟨(R u7 Z343 7),Z1497,Z2653,Z3784⟩,⟨(R (R Z651 u69 69) u73 73),Z1726,(R (R Z2906 u116 116) u128 128),Z3925⟩,⟨Z919,Z2057,Z3225,Z3998⟩,⟨Z1206,Z2351,Z3525,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4112,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1268 121),Z2435,Z3613⟩,⟨Z456,Z1549,Z2764,Z3835⟩,⟨(R u71 Z749 71),Z1822,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3946⟩,⟨(R (R Z1018 u82 82) u116 116),(R (R Z2169 u108 108) u122 122),Z3335,Z4023⟩⟩,⟨⟨⟨Z158,Z4138,Z158,Z158⟩,(R Z1363 u28 28),(R u57 Z2503 57),Z3666⟩,⟨Z512,Z1569,Z2790,Z3883⟩,⟨Z788,(R u37 Z1910 37),(R (R (R Z3100 u116 116) u122 122) u128 128),Z3964⟩,⟨Z1129,(R u44 Z2232 44),Z3424,Z4042⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4155 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1439,Z2616,Z3754⟩,⟨Z589,(R Z1656 u128 128),Z2829,Z3910⟩,⟨Z868,(R u101 (R u71 Z2000 71) 101),Z3158,Z3985⟩,⟨Z1189,Z2332,Z3501,Z4071⟩⟩,⟨⟨(R u71 Z367 71),Z1531,Z2660,Z3792⟩,⟨(R Z675 u30 30),Z1734,(R u57 Z2919 57),Z3929⟩,⟨Z926,(R u57 Z2070 57),(R Z3234 u64 64),Z4003⟩,⟨Z1221,Z2367,Z3550,Z4094⟩⟩⟩,⟨⟨⟨⟨Z88,Z4116,Z88,Z88⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2444,Z3617⟩,⟨Z462,Z1554,Z2768,Z3866⟩,⟨Z761,(R Z1866 u108 108),(R u57 Z3012 57),Z3951⟩,⟨Z1023,Z2183,Z3353,Z4028⟩⟩,⟨⟨⟨Z163,Z4142,Z163,Z163⟩,Z1373,(R Z2562 u58 58),Z3696⟩,⟨(R Z540 u73 73),Z1584,Z2794,Z3896⟩,⟨Z797,(R u101 Z1933 101),(R u57 Z3106 57),Z3969⟩,⟨(R u7 Z1145 7),(R u44 Z2241 44),Z3434,Z4046⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4160,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1447,(R (R Z2642 u113 113) u116 116),Z3763⟩,⟨Z599,(R u37 (R u1 Z1672 1) 37),Z2859,Z3915⟩,⟨Z877,Z2027,(R (R Z3182 u30 30) u64 64),Z3990⟩,⟨Z1195,Z2341,Z3509,Z4080⟩⟩,⟨⟨(R u1 Z398 1),Z1535,(R u37 Z2703 37),Z3820⟩,⟨Z704,Z1755,(R u57 Z2924 57),(R Z3933 u60 60)⟩,⟨Z943,(R u121 Z2096 121),Z3317,Z4008⟩,⟨Z1228,Z2380,Z3568,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4124,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1326,(R (R Z2484 u108 108) u128 128),Z3644⟩,⟨Z485,Z1558,Z2772,Z3875⟩,⟨Z770,(R u37 Z1875 37),(R u121 Z3026 121),Z3955⟩,⟨Z1051,(R Z2219 u108 108),Z3384,Z4033⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4146,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1424,(R Z2567 u58 58),Z3707⟩,⟨(R u44 Z550 44),Z1606,Z2804,Z3900⟩,⟨Z802,(R u101 Z1941 101),(R u57 Z3116 57),Z3974⟩,⟨(R u71 Z1165 71),(R u37 Z2285 37),Z3446,Z4052⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4165 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1473,(R Z2646 u113 113),Z3776⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1698 65) 101),(R Z2881 u64 64),Z3921⟩,⟨Z882,Z2034,(R (R Z3207 u122 122) u128 128),Z3994⟩,⟨Z1200,Z2346,Z3519,Z4086⟩⟩,⟨⟨Z443,Z1540,Z2722,Z3825⟩,⟨(R u7 Z714 7),Z1765,(R u57 Z2928 57),Z3938⟩,⟨Z971,(R u44 Z2130 44),Z3322,Z4012⟩,⟨(R u57 Z1242 57),Z2392,Z3574,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4109,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u57 Z1251 57),Z2415,Z3591⟩,⟨Z452,Z1546,Z2755,Z3830⟩,⟨(R u71 Z740 71),Z1814,(R u121 Z2940 121),Z3943⟩,⟨(R Z995 u28 28),(R (R Z2164 u108 108) u122 122),Z3328,Z4018⟩⟩,⟨⟨⟨Z141,Z4135,Z141,Z141⟩,(R (R Z1340 u82 82) u122 122),(R u57 Z2493 57),Z3661⟩,⟨Z499,Z1564,Z2781,Z3880⟩,⟨Z778,(R u37 Z1906 37),(R u121 Z3040 121),Z3961⟩,⟨(R Z1123 u82 82),(R u44 Z2227 44),Z3395,Z4038⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4151,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1435,Z2594,Z3742⟩,⟨Z580,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2815,Z3905⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1988 71) 101),(R u121 Z3138 121),Z3980⟩,⟨Z1182,(R u101 Z2313 101),Z3469,Z4063⟩⟩,⟨⟨Z360,Z1498,Z2654,Z3786⟩,⟨Z652,Z1728,(R Z2909 u128 128),Z3926⟩,⟨Z921,Z2060,Z3231,Z3999⟩,⟨Z1210,Z2353,Z3528,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4113,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 Z1274 121),(R u44 Z2436 44),Z3614⟩,⟨Z457,Z1550,Z2765,Z3841⟩,⟨(R u71 Z751 71),Z1841,Z2999,Z3947⟩,⟨(R (R Z1019 u82 82) u116 116),Z2170,Z3337,Z4025⟩⟩,⟨⟨⟨Z159,Z4139,Z159,Z159⟩,(R Z1364 u28 28),Z2511,Z3668⟩,⟨Z515,Z1580,Z2791,Z3884⟩,⟨Z791,(R u37 Z1911 37),(R (R (R Z3101 u108 108) u122 122) u128 128),Z3966⟩,⟨(R u7 Z1135 7),(R u44 Z2234 44),Z3425,Z4043⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4156,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1440,Z2618,Z3756⟩,⟨(R Z594 u108 108),(R Z1658 u128 128),Z2839,Z3912⟩,⟨Z873,Z2011,(R (R Z3179 u58 58) u64 64),Z3986⟩,⟨Z1191,Z2335,Z3503,Z4074⟩⟩,⟨⟨(R u71 Z368 71),Z1532,Z2663,Z3801⟩,⟨(R Z678 u30 30),Z1749,(R u57 Z2921 57),Z3930⟩,⟨Z935,(R u57 Z2074 57),(R Z3235 u64 64),Z4004⟩,⟨Z1222,Z2368,Z3563,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4118,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1312 u28 28) u58 58),(R Z2459 u64 64),Z3619⟩,⟨Z478,Z1555,Z2769,Z3868⟩,⟨Z764,(R (R Z1868 u108 108) u116 116),(R u57 Z3013 57),Z3952⟩,⟨Z1028,Z2214,Z3359,Z4029⟩⟩,⟨⟨⟨Z185,Z4143,Z185,Z185⟩,Z1375,(R Z2563 u58 58),Z3699⟩,⟨Z546,Z1585,Z2795,Z3897⟩,⟨Z798,(R u101 Z1936 101),(R u57 Z3110 57),Z3971⟩,⟨(R u7 Z1148 7),(R (R u44 Z2244 44) u60 60),Z3437,(R Z4047 u60 60)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4161,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1469 u30 30),(R (R Z2643 u113 113) u116 116),Z3764⟩,⟨Z602,(R u37 (R u1 Z1677 1) 37),Z2863,Z3916⟩,⟨Z878,Z2030,(R (R Z3183 u30 30) u58 58),Z3991⟩,⟨Z1196,Z2342,Z3510,Z4083⟩⟩,⟨⟨(R u1 Z405 1),Z1536,(R u37 Z2710 37),Z3821⟩,⟨(R u7 Z707 7),(R Z1760 u66 66),(R u57 Z2925 57),(R Z3934 u60 60)⟩,⟨(R Z964 u81 81),Z2117,Z3318,Z4009⟩,⟨Z1229,Z2382,Z3569,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4128,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1336 u82 82) u122 122),(R Z2485 u128 128),Z3645⟩,⟨(R (R Z487 u66 66) u73 73),Z1559,Z2773,Z3876⟩,⟨Z772,(R u37 Z1885 37),(R u121 Z3027 121),Z3956⟩,⟨Z1076,(R Z2220 u108 108),Z3385,Z4034⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4147,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1427,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3710⟩,⟨Z551,(R (R Z1627 u28 28) u30 30),Z2806,Z3901⟩,⟨Z803,(R u37 (R u7 Z1962 7) 37),(R u57 Z3117 57),Z3975⟩,⟨(R u71 Z1167 71),(R u37 Z2287 37),Z3449,Z4055⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4166 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1494,Z2648,Z3778⟩,⟨(R Z625 u5 5),(R u101 (R u65 Z1703 65) 101),(R Z2883 u64 64),Z3922⟩,⟨Z884,Z2054,(R Z3209 u122 122),Z3995⟩,⟨Z1201,Z2347,Z3521,Z4087⟩⟩,⟨⟨Z444,Z1541,(R u101 Z2729 101),Z3826⟩,⟨(R u7 Z716 7),Z1773,(R (R u57 Z2929 57) u58 58),Z3939⟩,⟨Z973,(R u44 Z2132 44),Z3323,Z4013⟩,⟨(R u57 Z1244 57),Z2394,Z3575,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4110,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1254 57),Z2432,Z3593⟩,⟨Z453,Z1547,Z2758,Z3832⟩,⟨(R u71 Z745 71),Z1817,(R u121 Z2941 121),Z3944⟩,⟨(R Z996 u28 28),(R (R Z2166 u108 108) u122 122),Z3331,Z4021⟩⟩,⟨⟨⟨Z155,Z4136,Z155,Z155⟩,Z1341,(R u57 Z2497 57),Z3663⟩,⟨Z503,Z1565,Z2784,Z3881⟩,⟨Z780,(R u37 Z1908 37),(R u121 Z3041 121),Z3962⟩,⟨(R Z1124 u82 82),(R u44 Z2228 44),Z3401,Z4039⟩⟩,⟨⟨⟨Z287,Z4153,Z287,Z287⟩,Z1436,Z2607,Z3746⟩,⟨Z583,(R Z1654 u128 128),Z2817,Z3906⟩,⟨Z865,(R u101 (R u71 Z1997 71) 101),(R u121 Z3149 121),Z3981⟩,⟨Z1184,(R u101 Z2317 101),Z3488,Z4066⟩⟩,⟨⟨(R u71 Z365 71),Z1528,Z2657,Z3787⟩,⟨Z665,Z1729,(R (R Z2910 u116 116) u128 128),Z3927⟩,⟨Z922,Z2064,(R Z3232 u64 64),Z4000⟩,⟨Z1217,Z2356,Z3531,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1288,Z2437,Z3615⟩,⟨Z458,Z1552,Z2766,Z3854⟩,⟨Z758,Z1848,(R u57 Z3010 57),Z3948⟩,⟨(R (R Z1020 u82 82) u116 116),(R u44 Z2177 44),Z3339,Z4026⟩⟩,⟨⟨⟨Z160,Z4140,Z160,Z160⟩,(R Z1365 u28 28),Z2541,Z3670⟩,⟨Z519,Z1581,Z2792,Z3886⟩,⟨Z794,(R u37 Z1913 37),(R (R (R Z3102 u108 108) u116 116) u122 122),Z3967⟩,⟨(R u7 Z1139 7),(R u44 Z2236 44),Z3427,Z4044⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4157,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1441,Z2619,Z3757⟩,⟨(R Z595 u108 108),Z1659,Z2856,Z3913⟩,⟨Z875,Z2025,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3987⟩,⟨Z1193,Z2336,Z3506,Z4077⟩⟩,⟨⟨(R u71 Z370 71),Z1533,Z2666,Z3811⟩,⟨Z690,Z1750,(R u57 Z2922 57),Z3931⟩,⟨Z938,Z2086,(R Z3236 u64 64),Z4005⟩,⟨Z1223,Z2371,Z3564,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4120,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1313 u30 30) u58 58),Z2463,Z3620⟩,⟨Z479,Z1556,Z2770,Z3873⟩,⟨Z768,(R (R Z1869 u108 108) u116 116),(R u57 Z3014 57),Z3953⟩,⟨(R Z1044 u5 5),(R Z2217 u108 108),Z3375,Z4030⟩⟩,⟨⟨⟨Z186,(R Z4144 u60 60),Z186,Z186⟩,Z1389,(R Z2565 u58 58),Z3703⟩,⟨Z547,Z1590,Z2796,Z3898⟩,⟨Z799,(R u101 Z1937 101),(R u57 Z3111 57),Z3972⟩,⟨(R u7 Z1149 7),(R u37 Z2278 37),Z3441,Z4048⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4162 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1470 u30 30),(R (R Z2644 u113 113) u116 116),Z3769⟩,⟨Z605,(R u37 (R u1 Z1678 1) 37),Z2866,Z3919⟩,⟨Z879,Z2031,(R (R Z3205 u122 122) u128 128),Z3992⟩,⟨Z1197,Z2343,Z3512,Z4084⟩⟩,⟨⟨Z410,Z1537,(R u37 Z2712 37),Z3823⟩,⟨(R u7 Z710 7),(R Z1761 u66 66),(R u57 Z2926 57),Z3935⟩,⟨(R Z966 u81 81),Z2124,Z3319,Z4010⟩,⟨Z1235,Z2385,Z3570,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4132,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1337 u122 122),(R (R Z2486 u108 108) u128 128),Z3647⟩,⟨(R (R Z488 u66 66) u73 73),Z1560,Z2776,Z3877⟩,⟨Z774,(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),(R Z3957 u60 60)⟩,⟨Z1080,(R Z2221 u108 108),Z3386,Z4035⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,Z1429,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3713⟩,⟨(R u44 Z564 44),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2808,Z3902⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),(R u57 Z3118 57),Z3976⟩,⟨(R u71 Z1169 71),(R u37 Z2291 37),Z3452,Z4057⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4167,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1495,Z2650,Z3780⟩,⟨Z628,Z1712,(R Z2884 u64 64),Z3923⟩,⟨Z887,Z2055,(R (R Z3210 u122 122) u128 128),(R Z3996 u60 60)⟩,⟨Z1202,Z2348,Z3522,Z4088⟩⟩,⟨⟨Z446,Z1543,(R u101 Z2736 101),Z3827⟩,⟨(R u7 Z720 7),Z1787,(R u121 Z2935 121),Z3940⟩,⟨Z977,(R Z2142 u58 58),Z3324,(R Z4014 u60 60)⟩,⟨(R u57 Z1245 57),Z2401,Z3577,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R Z4111 u60 60),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R u121 Z1265 121),Z2434,Z3596⟩,⟨Z454,Z1548,Z2762,Z3833⟩,⟨(R u71 Z746 71),Z1818,(R u121 Z2944 121),Z3945⟩,⟨Z1013,(R (R Z2167 u108 108) u122 122),Z3333,Z4022⟩⟩,⟨⟨⟨Z157,(R Z4137 u60 60),Z157,Z157⟩,(R Z1362 u28 28),(R u57 Z2499 57),Z3665⟩,⟨Z509,Z1566,Z2788,Z3882⟩,⟨Z787,(R u37 Z1909 37),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128),Z3963⟩,⟨(R Z1128 u82 82),(R u44 Z2230 44),Z3412,Z4041⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4154,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1438,Z2615,Z3752⟩,⟨Z584,(R Z1655 u128 128),Z2824,Z3908⟩,⟨Z866,(R u101 (R u71 Z1999 71) 101),(R u121 Z3150 121),Z3982⟩,⟨Z1187,Z2329,Z3500,Z4070⟩⟩,⟨⟨(R u71 Z366 71),Z1530,Z2659,Z3789⟩,⟨(R Z673 u30 30),Z1732,(R (R Z2911 u116 116) u128 128),Z3928⟩,⟨Z924,(R u57 Z2067 57),(R Z3233 u64 64),Z4001⟩,⟨Z1219,Z2359,Z3545,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2439,Z3616⟩,⟨Z459,Z1553,Z2767,Z3861⟩,⟨Z759,(R (R Z1865 u108 108) u116 116),(R u57 Z3011 57),Z3949⟩,⟨(R (R Z1022 u82 82) u116 116),(R u44 Z2179 44),Z3341,Z4027⟩⟩,⟨⟨⟨Z161,Z4141,Z161,Z161⟩,(R Z1366 u28 28),Z2560,Z3689⟩,⟨Z538,Z1582,Z2793,Z3895⟩,⟨Z795,(R u101 Z1932 101),(R (R (R (R Z3104 u108 108) u116 116) u122 122) u128 128),Z3968⟩,⟨(R u7 Z1141 7),(R u44 Z2238 44),Z3433,Z4045⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4158,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1444,(R (R Z2641 u113 113) u116 116),Z3762⟩,⟨(R Z597 u108 108),(R u37 (R u1 Z1666 1) 37),Z2858,Z3914⟩,⟨Z876,Z2026,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3988⟩,⟨Z1194,Z2339,Z3508,Z4079⟩⟩,⟨⟨(R u1 Z389 1),Z1534,Z2700,Z3816⟩,⟨Z702,Z1752,(R u57 Z2923 57),Z3932⟩,⟨Z940,(R u121 Z2093 121),Z3237,Z4006⟩,⟨Z1224,Z2374,Z3566,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4122,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2482 u108 108) u128 128),Z3632⟩,⟨Z482,Z1557,Z2771,Z3874⟩,⟨Z769,(R (R Z1870 u108 108) u116 116),(R u57 Z3015 57),Z3954⟩,⟨(R Z1046 u5 5),(R Z2218 u108 108),Z3382,Z4032⟩⟩,⟨⟨⟨Z187,Z4145,Z187,Z187⟩,Z1393,(R Z2566 u58 58),Z3706⟩,⟨Z548,Z1591,Z2797,Z3899⟩,⟨Z800,(R u101 Z1939 101),(R u57 Z3112 57),Z3973⟩,⟨(R u71 Z1163 71),(R u37 Z2281 37),Z3443,Z4049⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4163,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1472 u30 30),(R Z2645 u116 116),Z3775⟩,⟨Z609,(R u101 (R u65 Z1692 65) 101),(R Z2880 u64 64),Z3920⟩,⟨Z880,Z2033,(R (R Z3206 u122 122) u128 128),Z3993⟩,⟨Z1199,Z2345,Z3515,Z4085⟩⟩,⟨⟨Z440,Z1539,(R u37 Z2716 37),Z3824⟩,⟨(R u7 Z713 7),(R Z1763 u66 66),(R u57 Z2927 57),Z3936⟩,⟨Z970,Z2126,Z3321,Z4011⟩,⟨(R u57 Z1239 57),Z2388,Z3572,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4133,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1338 u82 82) u122 122),(R (R Z2487 u108 108) u128 128),Z3651⟩,⟨Z493,Z1562,Z2777,Z3878⟩,⟨Z775,(R u101 Z1898 101),(R u121 Z3029 121),Z3958⟩,⟨(R Z1102 u30 30),(R u44 Z2224 44),Z3388,Z4036⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,Z1430,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3715⟩,⟨(R Z567 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2811,Z3903⟩,⟨Z805,(R u37 (R u7 Z1973 7) 37),(R u121 Z3136 121),(R Z3977 u60 60)⟩,⟨(R u71 Z1171 71),(R u101 Z2304 101),Z3456,Z4061⟩⟩,⟨⟨(R u7 Z342 7),Z1496,Z2651,Z3783⟩,⟨(R (R Z647 u69 69) u73 73),Z1724,(R Z2885 u64 64),Z3924⟩,⟨Z917,Z2056,Z3211,Z3997⟩,⟨Z1205,Z2349,Z3524,Z4089⟩⟩,⟨⟨Z450,Z1544,Z2753,Z3828⟩,⟨(R u7 Z723 7),Z1799,(R u121 Z2937 121),Z3941⟩,⟨(R Z992 u28 28),Z2152,Z3325,Z4015⟩,⟨(R u57 Z1248 57),Z2404,Z3579,Z4107⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
