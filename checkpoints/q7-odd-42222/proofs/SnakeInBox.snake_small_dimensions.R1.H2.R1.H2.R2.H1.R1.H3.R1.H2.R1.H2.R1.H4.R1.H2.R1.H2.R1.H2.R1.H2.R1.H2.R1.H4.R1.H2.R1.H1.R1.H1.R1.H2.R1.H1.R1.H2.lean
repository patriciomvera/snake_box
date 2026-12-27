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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 13893009460) (lf 26940786663461) (lf 26940786663461)) (lf 1630403) (lf 108203214755541699262988326)) (node (node (lf 2214731785) (lf 3244363) (lf 2214731785) (lf 2214731785)) (node (lf 62125695688749) (lf 16107724912) (lf 62125695688749) (lf 62125695688749)) (lf 14832738501) (lf 132507057823917)) (node (node (lf 88520954929289) (lf 3391869) (lf 88520954929289) (lf 88520954929289)) (lf 11437512780695877238806) (lf 1108007568553951430) (lf 2023603)) (node (node (lf 53330676293663) (lf 123155503644696) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 9298167940976811278492) (lf 140204310257855))) (node (node (node (lf 78582687194285503361908741) (lf 3309867) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 828759099802173576) (lf 116560447045686) (lf 828759099802173576) (lf 828759099802173576)) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 5570207763) (lf 3277149) (lf 5570207763) (lf 5570207763)) (node (lf 97318524526761) (lf 14362001487) (lf 97318524526761) (lf 97318524526761)) (lf 62128917192721) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 11275395112) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719513) (lf 794649) (lf 17114783975)) (node (node (lf 123705863938201) (lf 116558702215196) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405487) (lf 122610245099679) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 3522869) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068262641749675245580) (lf 123157785346106) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 114912455614601) (lf 16040960235)) (node (node (lf 99516339658901) (lf 3539301) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855234388183685070992) (lf 123159664394326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5839151123) (lf 1974385)) (node (node (lf 103914654638229) (lf 13422878792) (lf 103914654638229) (lf 103914654638229)) (lf 138001528610971) (lf 1810525) (lf 17114833147)) (node (node (lf 29139809902627) (lf 11274936360) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588751483038) (lf 123709958095008) (lf 3244303))) (node (node (node (lf 112161730035853) (lf 3506497) (lf 112161730035853) (lf 112161730035853)) (node (lf 7449468967) (lf 138551351017536) (lf 7449468967) (lf 7449468967)) (lf 1925325) (lf 68727060930605)) (node (node (lf 84023517438318590189256710) (lf 3457393) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 138553901154406) (lf 169328347856932) (lf 169328347856932)) (lf 121510330671253) (lf 132507124990128)) (node (node (lf 4228112407) (lf 16912539772) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 123709890978005) (lf 139105067180221)) (node (node (lf 30239321546787) (lf 109962706092076) (lf 30239321546787) (lf 30239321546787)) (lf 106115557171377) (lf 13134568226422340206660) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 10920688686960707141640) (lf 125356405981236) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042054213) (lf 130857387475110)) (node (node (lf 5436088337) (lf 3211601) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 13422420040) (lf 35737416605737) (lf 35737416605737)) (lf 14832738445) (lf 139104127590573)) (node (node (lf 720660063086346376) (lf 3539325) (lf 720660063086346376) (lf 720660063086346376)) (lf 135802102669463) (lf 1108007568553853078) (lf 137455463973042)) (node (node (lf 53330676293657) (lf 138548666662936) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956087) (lf 69825498701915) (lf 1148555360443547838))) (node (node (node (lf 319495) (lf 3457325) (lf 319495) (lf 319495)) (node (lf 32438613270563) (lf 126456051843126) (lf 32438613270563) (lf 32438613270563)) (lf 7896134315035445444742) (lf 7047258185)) (node (node (lf 1220629) (lf 3293535) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 15301640271) (lf 132503030849705) (lf 132503030849705)) (lf 132505178579145) (lf 110621361574202983892762670)) (node (node (lf 119859250970779) (lf 12080701492) (lf 119859250970779) (lf 119859250970779)) (lf 101716973658265) (lf 6241869907) (lf 16577781943)) (node (node (lf 106113677861009) (lf 126454307012636) (lf 106113677861009) (lf 106113677861009)) (lf 106115691372703) (lf 1843297) (lf 3457285))) (node (node (node (lf 110511187435657) (lf 3473719) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884109) (lf 138550948364346) (lf 130304812884109) (lf 130304812884109)) (lf 110514207752328) (lf 1126030764565946538)) (node (node (lf 98966516727957) (lf 3457383) (lf 98966516727957) (lf 98966516727957)) (node (lf 3557187619) (lf 138552827412566) (lf 3557187619) (lf 3557187619)) (lf 14698602707) (lf 62129856716849)) (node (node (lf 121508719730829) (lf 14228185172) (lf 121508719730829) (lf 121508719730829)) (lf 9224227824150619963546) (lf 51133398294557) (lf 17114816747)) (node (node (lf 24741763391493) (lf 123156577386536) (lf 24741763391493) (lf 24741763391493)) (lf 1441187619047604256) (lf 6913040483) (lf 3490065))) (node (node (node (lf 385031) (lf 3195205) (lf 385031) (lf 385031)) (node (lf 12819243183) (lf 1597519) (lf 12819243183) (lf 12819243183)) (lf 1925339) (lf 59930162339885)) (node (node (lf 118209782161559) (lf 3424627) (lf 118209782161559) (lf 118209782161559)) (lf 103366442524850) (lf 990909030104334484) (lf 132506990543024)) (node (node (lf 10805829783) (lf 94568200896536) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 121510733455517) (lf 1139548160517701820)) (node (node (lf 56628540137507) (lf 117659287601196) (lf 56628540137507) (lf 56628540137507)) (lf 7121298999747529801888) (lf 13134568224772871192612) (lf 3326235)))) (node (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929608) (lf 139650057355316) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 97926090784102505085681668) (lf 62129454243941)) (node (node (lf 11879456905) (lf 3195219) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 123158724870216) (lf 62126769446957) (lf 62126769446957)) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 828750302635262088) (lf 3441023) (lf 828750302635262088) (lf 828750302635262088)) (lf 9076653869361651925142) (lf 794711) (lf 974935)) (node (node (lf 88521357631641) (lf 98966515908636) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148511) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 1368199) (lf 3260721) (lf 1368199) (lf 1368199)) (node (lf 10994736881380318601250) (lf 105565599039546) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 40136939708425) (lf 62129453998121)) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030833321) (lf 16107823216) (lf 132503030833321) (lf 132503030833321)) (lf 123709085524113) (lf 140203907735783)) (node (node (lf 15944730714125) (lf 12483354682) (lf 15944730714125) (lf 15944730714125)) (lf 864792845495894168) (lf 104576584825608357357961242) (lf 2056315)) (node (node (lf 7084274890716363292816) (lf 94569274638376) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309487) (lf 6510321745) (lf 3547567))) (node (node (node (lf 900812294115631238) (lf 3440955) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (lf 745549) (lf 62129722712109)) (node (node (lf 1237015) (lf 3309933) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 131956428636256) (lf 3691405331) (lf 3691405331)) (lf 5704933397) (lf 111225344864161882050265136)) (node (node (lf 8117414157133615890572) (lf 15033491552) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187741) (lf 53332555702301) (lf 16846119099)) (node (node (lf 55528088969221) (lf 138549740404776) (lf 55528088969221) (lf 55528088969221)) (lf 1441187619047604256) (lf 6913024035) (lf 3162391))) (node (node (node (lf 1302673) (lf 3211591) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 14362001475) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 110016824881924623630434348)) (node (node (lf 963870386017198214) (lf 3424633) (lf 963870386017198214) (lf 963870386017198214)) (lf 103366442524820) (lf 5839151127) (lf 1007715)) (node (node (lf 12819095707) (lf 105563317338136) (lf 12819095707) (lf 12819095707)) (lf 139100905971869) (lf 139103322218701) (lf 69826438225983)) (node (node (lf 88859811120685952352403462) (lf 138550008840236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 869299194036617376) (lf 1876164) (lf 3490077)))) (node (node (node (node (lf 4630618117) (lf 3457321) (lf 4630618117) (lf 4630618117)) (node (lf 828759099802173576) (lf 13087719478) (lf 828759099802173576) (lf 828759099802173576)) (lf 954875284611965122) (lf 7584161895)) (node (node (lf 14027202705) (lf 3490133) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 138551887888456) (lf 62126769446929) (lf 62126769446929)) (lf 1958095) (lf 69826572574827)) (node (node (lf 50031738724379) (lf 10201653272) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719541) (lf 6510256153) (lf 8523800631)) (node (node (lf 123705863954585) (lf 10469531676) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672815) (lf 140202833862871) (lf 3252619))) (node (node (node (lf 22541129293829) (lf 3391797) (lf 22541129293829) (lf 22541129293829)) (node (lf 128655344107691) (lf 12482895930) (lf 128655344107691) (lf 128655344107691)) (lf 4899512329) (lf 7315742819)) (node (node (lf 46731190509573) (lf 3375461) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751733905) (lf 125358553464916) (lf 106114751733905) (lf 106114751733905)) (lf 8855378520966094717072) (lf 131407411994799)) (node (node (lf 10478164982626875817996) (lf 1597447) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 11585104751532957909034) (lf 14832853147) (lf 8389615675)) (node (node (lf 6644080675) (lf 105564391079976) (lf 6644080675) (lf 6644080675)) (lf 140200551866527) (lf 123710025212065) (lf 3326217))) (node (node (node (lf 42334217805837) (lf 3375425) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 123158187999296) (lf 7449485359) (lf 7449485359)) (lf 12175328519692063703106) (lf 68727060930661)) (node (node (lf 30238650327059) (lf 3342703) (lf 30238650327059) (lf 30238650327059)) (node (lf 12550856883) (lf 131956697071716) (lf 12550856883) (lf 12550856883)) (lf 5704818709) (lf 132507192107185)) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 68725718556701) (lf 208915598884972)) (node (node (lf 55528894275589) (lf 102266124582956) (lf 55528894275589) (lf 55528894275589)) (lf 106115691421857) (lf 59930162520101) (lf 3293463))) (node (node (node (lf 1433759) (lf 3342663) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 15302418532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315496973) (lf 132507057873069)) (node (node (lf 2214797321) (lf 3539321) (lf 2214797321) (lf 2214797321)) (lf 65424633159703) (lf 47834326425623) (lf 679987)) (node (node (lf 14966841503) (lf 10201194520) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 139103053652125) (lf 14093884496544365527102)) (node (node (lf 127005875364007) (lf 12080144436) (lf 127005875364007) (lf 127005875364007)) (lf 581699) (lf 61029942616103) (lf 3277089))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 116560312827956) (lf 57727112241189) (lf 57727112241189)) (lf 1728707) (lf 108203214782563847118569510)) (node (node (lf 3288473609) (lf 3260747) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622121) (lf 16912449603) (lf 35737416622121) (lf 35737416622121)) (lf 15906480325) (lf 139104396091597)) (node (node (lf 88520954912905) (lf 3416479) (lf 88520954912905) (lf 88520954912905)) (lf 11437512784544503480342) (lf 999917328870719638) (lf 2056403)) (node (node (lf 35736342732825) (lf 125354526933016) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956091) (lf 9298154428528259072156) (lf 140203773386943))) (node (node (node (lf 1105927) (lf 3375405) (lf 1105927) (lf 1105927)) (node (lf 101166882300040) (lf 117659958689846) (lf 101166882300040) (lf 101166882300040)) (lf 98530627489893313900199942) (lf 7584161893)) (node (node (lf 1812127763) (lf 3211615) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 14362992726) (lf 106114751783085) (lf 106114751783085)) (lf 101553901350691461298487368) (lf 69826438291503)) (node (node (lf 120409073885339) (lf 11543085063) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 598041) (lf 17114783959)) (node (node (lf 106113677893777) (lf 117658213859356) (lf 106113677893777) (lf 106113677893777)) (lf 106115691405471) (lf 8265145767599913156766) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786243596) (lf 125356808634426) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 114912455598217) (lf 15906726059)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466419) (lf 125358687682646) (lf 1466419) (lf 1466419)) (lf 102157552558725185994768402) (lf 62129856946281)) (node (node (lf 121508719763613) (lf 1105999) (lf 121508719763613) (lf 121508719763613)) (lf 7010609527555859234970) (lf 68725987057755) (lf 16980599019)) (node (node (lf 55528088969251) (lf 13892911144) (lf 55528088969251) (lf 55528088969251)) (lf 9371806279240076607646) (lf 1013431976714698912) (lf 3260687))) (node (node (node (lf 253969) (lf 3522881) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 139650862661696) (lf 7449600047) (lf 7449600047)) (lf 1794255) (lf 62129722466349)) (node (node (lf 84023517546408279781031942) (lf 3482023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 138554572243056) (lf 169328347856916) (lf 169328347856916)) (lf 120960574963908) (lf 1085498367919390896)) (node (node (lf 6375596055) (lf 17046757502) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 139103322218715) (lf 139105000063196)) (node (node (lf 30239724216359) (lf 11543371820) (lf 30239724216359) (lf 30239724216359)) (lf 106115557171361) (lf 13134568226422340206628) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3227943) (lf 548883) (lf 548883)) (node (lf 10920940892388331929636) (lf 126455917625396) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 55530236715013) (lf 135255433986214)) (node (node (lf 5436219409) (lf 3244369) (lf 5436219409) (lf 5436219409)) (node (lf 26941055115281) (lf 13893173320) (lf 26941055115281) (lf 26941055115281)) (lf 663631) (lf 139104127393965)) (node (node (lf 828750302635278484) (lf 3359103) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015642742935) (lf 9076798001593970114710) (lf 2023543)) (node (node (lf 53330676293649) (lf 139648178307096) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956079) (lf 69825498701911) (lf 1148555359906676926))) (node (node (node (lf 581639) (lf 3522861) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (lf 8486430125394151096454) (lf 7047258153)) (node (node (lf 29139004465171) (lf 3318163) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 15435874383) (lf 132504104607919) (lf 132504104607919)) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 1286173) (lf 12214255623) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 6241869851) (lf 16577650871)) (node (node (lf 123705863905425) (lf 131951865233436) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117047) (lf 6510338141) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 3522871) (lf 110512261177481) (lf 110512261177481)) (node (lf 846773498580123788) (lf 139650460008506) (lf 846773498580123788) (lf 846773498580123788)) (lf 114362699792520) (lf 1941613)) (node (node (lf 116558702772373) (lf 3539303) (lf 116558702772373) (lf 116558702772373)) (node (lf 3557187603) (lf 139652339056726) (lf 3557187603) (lf 3557187603)) (lf 1744981) (lf 62129722695729)) (node (node (lf 6936696433977169445004) (lf 14362001415) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9224227823600260169882) (lf 68725718605853) (lf 17114816731)) (node (node (lf 55528357437477) (lf 125355600674856) (lf 55528357437477) (lf 55528357437477)) (lf 175926223028272) (lf 7181475939) (lf 3424531))) (node (node (node (lf 385055) (lf 3227973) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1695939) (lf 16040468655) (lf 16040468655)) (lf 1053962173398220994) (lf 68726792233005)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 120960574849172) (lf 1007735)) (node (node (lf 12819112095) (lf 98966247473176) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 123709890928845) (lf 139104060407996)) (node (node (lf 56628540203047) (lf 125355869110316) (lf 56628540203047) (lf 56628540203047)) (lf 869299194305118384) (lf 13134568226422339960868) (lf 3391773)))) (node (node (node (node (lf 1409359877) (lf 3375401) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331913224) (lf 102266795671606) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 117111747322053) (lf 7047274597)) (node (node (lf 14026940553) (lf 3227987) (lf 14026940553) (lf 14026940553)) (node (lf 35737416572945) (lf 125357748158536) (lf 35737416572945) (lf 35737416572945)) (lf 1712335) (lf 9298240007367613317292)) (node (node (lf 1269787) (lf 3473791) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 712777) (lf 974903)) (node (node (lf 106113677910173) (lf 100066027552796) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705591) (lf 105784551419033653416149022) (lf 3195139))) (node (node (node (lf 1630343) (lf 3309873) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 12482797626) (lf 102816082665643) (lf 102816082665643)) (lf 44535120453641) (lf 7047028777)) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 16912449615) (lf 106114751766673) (lf 106114751766673)) (lf 132505178546321) (lf 132507192058031)) (node (node (lf 51129237069837) (lf 12885426183) (lf 51129237069837) (lf 51129237069837)) (lf 1531963) (lf 14967087323) (lf 8523849851)) (node (node (lf 8265006124671624773776) (lf 98967321215016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309471) (lf 6510321697) (lf 3383707))) (node (node (node (lf 1155085) (lf 3522875) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 13893107776) (lf 3288719403) (lf 3288719403)) (lf 745539) (lf 68726792478821)) (node (node (lf 30238247673875) (lf 3211631) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840803) (lf 138553498501216) (lf 3959840803) (lf 3959840803)) (lf 51132995624981) (lf 13577312605488242360368)) (node (node (lf 1302559) (lf 15301640199) (lf 1302559) (lf 1302559)) (lf 139101174472891) (lf 68725987057693) (lf 2072701)) (node (node (lf 29140078338053) (lf 139649252048936) (lf 29140078338053) (lf 29140078338053)) (lf 175926222913568) (lf 106993846205060452603936802) (lf 3211543))) (node (node (node (lf 1433745) (lf 3227975) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 14362894422) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 110016824868412175078228012)) (node (node (lf 963870386419851398) (lf 3449251) (lf 963870386419851398) (lf 963870386419851398)) (lf 1499191) (lf 6376054807) (lf 1007667)) (node (node (lf 14966579355) (lf 10201096216) (lf 14966579355) (lf 14966579355)) (lf 139100905906333) (lf 123709890863261) (lf 14093884496544902529118)) (node (node (lf 100617059377319) (lf 100067638165556) (lf 100617059377319) (lf 100617059377319)) (lf 869298094524989600) (lf 15839568068) (lf 3522845)))) (node (node (node (node (lf 2483200005) (lf 3522857) (lf 2483200005) (lf 2483200005)) (node (lf 101166882300070) (lf 109963377180726) (lf 101166882300070) (lf 101166882300070)) (lf 1026932878649893058) (lf 62129454243881)) (node (node (lf 7674638256168252833928) (lf 3359063) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 91880723694654925561987088) (lf 139651399532616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1712209) (lf 69826572574823)) (node (node (lf 10404224882845128286226) (lf 10469212167) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 696393) (lf 7986798679)) (node (node (lf 123708011454623) (lf 13087506460) (lf 123708011454623) (lf 123708011454623)) (lf 69823216672799) (lf 123710025162911) (lf 3260675))) (node (node (node (lf 40133315338245) (lf 3424565) (lf 40133315338245) (lf 40133315338245)) (node (lf 1417261) (lf 13893058618) (lf 1417261) (lf 1417261)) (lf 99135754491495030974873608) (lf 7315742763)) (node (node (lf 46732801187861) (lf 3391845) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607913) (lf 126458065109076) (lf 132504104607913) (lf 132504104607913)) (lf 1728595) (lf 140203773452463)) (node (node (lf 10478164980977407000588) (lf 1105987) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 11585104751532957909018) (lf 14967070931) (lf 8523833451)) (node (node (lf 2886000675) (lf 11274838056) (lf 2886000675) (lf 2886000675)) (lf 140200551833775) (lf 123709890896033) (lf 3326221))) (node (node (node (lf 9887797121270329483268) (lf 3408193) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3154468903) (lf 125357211287616) (lf 3154468903) (lf 3154468903)) (lf 1695949) (lf 62129722662989)) (node (node (lf 47832446984211) (lf 3375473) (lf 47832446984211) (lf 47832446984211)) (node (lf 102266796671155) (lf 138553766936676) (lf 102266796671155) (lf 102266796671155)) (lf 51132995510293) (lf 132507191877809)) (node (node (lf 6375612447) (lf 16107044871) (lf 6375612447) (lf 6375612447)) (lf 103916399599773) (lf 68725718491165) (lf 208915598884956)) (node (node (lf 88255274378863047984037892) (lf 105564659515436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691389105) (lf 59930430971941) (lf 3326231))) (node (node (node (lf 927837191354318982) (lf 3490121) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1450033) (lf 15435874371) (lf 1450033) (lf 1450033)) (lf 14027432133) (lf 139104127639781)) (node (node (lf 10330320810210796666888) (lf 3187075) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579116744491030) (lf 52232641372183) (lf 13651140118577370775602)) (node (node (lf 8191210140627843104918) (lf 13892780056) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 9298167940976811344076) (lf 14093884494345342271550)) (node (node (lf 819750800968704134) (lf 13087703092) (lf 819750800968704134) (lf 819750800968704134)) (lf 680003) (lf 61029808365607) (lf 3293473))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 286725) (lf 286725)) (node (lf 57727649128487) (lf 117659824472116) (lf 57727649128487) (lf 57727649128487)) (lf 1613893) (lf 135255904018630)) (node (node (lf 5435957257) (lf 3293515) (lf 5435957257) (lf 5435957257)) (node (lf 62125695688745) (lf 16913031292) (lf 62125695688745) (lf 62125695688745)) (lf 13758931085) (lf 139104396091565)) (node (node (lf 101715631349909) (lf 3441021) (lf 101715631349909) (lf 101715631349909)) (lf 135802505339063) (lf 1108007568553951382) (lf 2056371)) (node (node (lf 35736342732817) (lf 126454038577176) (lf 35736342732817) (lf 35736342732817)) (lf 35738356211759) (lf 9298167940976408625308) (lf 1148555360443678942))) (node (node (node (lf 73735) (lf 3391789) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (lf 98531217821735768159698950) (lf 62129454227529)) (node (node (lf 5570224147) (lf 3244383) (lf 5570224147) (lf 5570224147)) (node (lf 132503030849709) (lf 15033172047) (lf 132503030849709) (lf 132503030849709)) (lf 101553310987325458780586000) (lf 110620845065368920025317422)) (node (node (lf 102265185861787) (lf 11543830572) (lf 102265185861787) (lf 102265185861787)) (lf 106115288703145) (lf 1794139) (lf 17114783927)) (node (node (lf 123705863938193) (lf 123155772080156) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117051) (lf 9371954918371161129118) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 126456320278586) (lf 97318390292621) (lf 97318390292621)) (lf 114362699792580) (lf 16846282987)) (node (node (lf 117110136316053) (lf 3408231) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 126458199326806) (lf 3691421747) (lf 3691421747)) (lf 14430150867) (lf 62129856946225)) (node (node (lf 121506572181645) (lf 1695879) (lf 121506572181645) (lf 121506572181645)) (lf 9224227824150620029098) (lf 53332555816989) (lf 16980599003)) (node (node (lf 55528894275619) (lf 116559507521576) (lf 55528894275619) (lf 55528894275619)) (lf 1581121) (lf 123709957996704) (lf 3293455))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 13422362691) (lf 11879702699) (lf 11879702699)) (lf 1794243) (lf 68726792429645)) (node (node (lf 100615985504407) (lf 3359091) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 139654083887216) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 120960574963860) (lf 1085498367919390896)) (node (node (lf 6375858207) (lf 85772107743256) (lf 6375858207) (lf 6375858207)) (lf 139101174472885) (lf 123709890977949) (lf 139105000063164)) (node (node (lf 56628003282983) (lf 13892943916) (lf 56628003282983) (lf 56628003282983)) (lf 106115557105825) (lf 107598382910851810972958756) (lf 3277083)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260711) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347790445215167578120) (lf 131953475846196) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55531042086981) (lf 1108016365720617126)) (node (node (lf 82209907429036952849055752) (lf 3260753) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 62125695672361) (lf 116561655005256) (lf 62125695672361) (lf 62125695672361)) (lf 647239) (lf 9298240007368016167084)) (node (node (lf 828746454143238280) (lf 3383707) (lf 828746454143238280) (lf 828746454143238280)) (lf 7010591510958326464662) (lf 5839167561) (lf 1040503)) (node (node (lf 87046200935750735069642768) (lf 92369446043676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956063) (lf 69825498701855) (lf 1148553160883421374))) (node (node (node (lf 1122439) (lf 3178801) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 138550679928886) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466157489704943750) (lf 7584161865)) (node (node (lf 46731190509587) (lf 3342687) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751766697) (lf 15436734566) (lf 106114751766697) (lf 106114751766697)) (lf 123709085556881) (lf 140203907735787)) (node (node (lf 18143888236565) (lf 12214919222) (lf 18143888236565) (lf 18143888236565)) (lf 864792845495992488) (lf 6376087579) (lf 974953)) (node (node (lf 123708011454617) (lf 138548935098396) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117039) (lf 53332690051105) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877965025450) (lf 12885450816) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 114362699776136) (lf 62129722712165)) (node (node (lf 116560313385109) (lf 3178861) (lf 116560313385109) (lf 116560313385109)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (lf 6241820755) (lf 13577312605488510992464)) (node (node (lf 8117414157133615939732) (lf 14362402902) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 53332555767837) (lf 17114816699)) (node (node (lf 29139809902597) (lf 126455112319016) (lf 29139809902597) (lf 29139809902597)) (lf 175926223028256) (lf 6778806307) (lf 3178773))) (node (node (node (lf 9961593105864873607174) (lf 3293509) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11745452199) (lf 14227767363) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 110016824881924623630630988)) (node (node (lf 819742003801809030) (lf 3375481) (lf 819742003801809030) (lf 819742003801809030)) (lf 101167217918100) (lf 1761367) (lf 974947)) (node (node (lf 14966595743) (lf 100065759117336) (lf 14966595743) (lf 14966595743)) (lf 103915996946589) (lf 139103322218709) (lf 2089087)) (node (node (lf 88858040197222780681601030) (lf 126455380754476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 869299194305118368) (lf 15839568068) (lf 3440925)))) (node (node (node (node (lf 2483101701) (lf 3408169) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 105565330604086) (lf 97318121824393) (lf 97318121824393)) (lf 125908377215173) (lf 57731273498697)) (node (node (lf 11879587985) (lf 3391829) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446953) (lf 126457259802696) (lf 62126769446953) (lf 62126769446953)) (lf 1695943) (lf 1957999)) (node (node (lf 32437673631771) (lf 3539327) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651826838) (lf 712729) (lf 8523800679)) (node (node (lf 123705863954589) (lf 102265050841116) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705583) (lf 123710025195735) (lf 3219847))) (node (node (node (lf 1122313) (lf 3326257) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 13087752250) (lf 129205167038635) (lf 129205167038635)) (lf 4899528713) (lf 1925227)) (node (node (lf 46732801155093) (lf 3228003) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607917) (lf 117661971955796) (lf 132504104607917) (lf 132504104607917)) (lf 132506252353681) (lf 140203907735727)) (node (node (lf 10477894764999764770828) (lf 12886007872) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 34638576050203) (lf 14832853203) (lf 8389615723)) (node (node (lf 2617548835) (lf 100066832859176) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 12986944728738600452128) (lf 3211529))) (node (node (node (lf 24740957921293) (lf 3277119) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 116561118134336) (lf 3288719399) (lf 3288719399)) (lf 876611) (lf 59930565189677)) (node (node (lf 30238650343447) (lf 3285391) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282405043) (lf 139653010145376) (lf 12282405043) (lf 12282405043)) (lf 6241820741) (lf 13577312604388730732592)) (node (node (lf 2214846491) (lf 15301927012) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 68725718556749) (lf 68727732019293)) (node (node (lf 55528894341157) (lf 98967589650476) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421881) (lf 1876069) (lf 3227927))) (node (node (node (lf 1302663) (lf 3260743) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 15033983072) (lf 16040452263) (lf 16040452263)) (lf 5167947789) (lf 132507057873125)) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 5839052823) (lf 811091)) (node (node (lf 12819095703) (lf 13087473688) (lf 12819095703) (lf 12819095703)) (lf 7084401006900703232156) (lf 139103322218653) (lf 14093884496544902529086)) (node (node (lf 127005338443943) (lf 102266661453876) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 1892455) (lf 3178785)))) (node (node (node (node (lf 4630683653) (lf 3162411) (lf 4630683653) (lf 4630683653)) (node (lf 96768366002312) (lf 12214460470) (lf 96768366002312) (lf 96768366002312)) (lf 1026937276964839618) (lf 7047274569)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 14227767375) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 10404368998033204142098) (lf 10470088732) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 696345) (lf 7986798647)) (node (node (lf 88521223381137) (lf 109961632350236) (lf 88521223381137) (lf 88521223381137)) (lf 96114251527134608856825886) (lf 140202833862815) (lf 3285391))) (node (node (node (lf 22541666164741) (lf 3473717) (lf 22541666164741) (lf 22541666164741)) (node (lf 59926672416811) (lf 116560715481146) (lf 59926672416811) (lf 59926672416811)) (lf 114912455614661) (lf 7449960547)) (node (node (lf 46732801122309) (lf 3424613) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030800529) (lf 131955623329876) (lf 132503030800529) (lf 132503030800529)) (lf 5839167571) (lf 8855513644349823500462)) (node (node (lf 10478164982626875768844) (lf 1597575) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105016045559979) (lf 14967070875) (lf 8523833435)) (node (node (lf 87650737709102135901454371) (lf 13087604776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551833759) (lf 123709958095056) (lf 3162383))) (node (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 126456722931776) (lf 7449468971) (lf 7449468971)) (lf 1679555) (lf 62129722662957)) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 139653278580836) (lf 1482805) (lf 1482805)) (lf 12544200348022960848916) (lf 132507057660081)) (node (node (lf 2080595991) (lf 16107233392) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 105181121531399715726983244) (lf 1711436586065690716)) (node (node (lf 88255274414894044026257412) (lf 11543273516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691389089) (lf 57731139018789) (lf 3408153))) (node (node (node (lf 1187857) (lf 3162443) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 15436636262) (lf 26941189365801) (lf 26941189365801)) (lf 14832771277) (lf 139104127639725)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (lf 11437512784544503578662) (lf 103367511432038389123694614) (lf 2056439)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 8265136760400524181660) (lf 115457101795695841518534718)) (node (node (lf 1035923583082487942) (lf 109963242962996) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 811075) (lf 108203214782563847118798918) (lf 3391779))))) (node (node (node (node (node (lf 548869) (lf 3326245) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 123157382692916) (lf 26940786647049) (lf 26940786647049)) (lf 55530505183301) (lf 135255904018598)) (node (node (lf 3288604689) (lf 3342667) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 17047249022) (lf 62126769446959) (lf 62126769446959)) (lf 15906611405) (lf 132507057627309)) (node (node (lf 6789122479188201341064) (lf 3473789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 1108003719927611542) (lf 1728691)) (node (node (lf 53330676293661) (lf 131951596797976) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 1826911) (lf 1148555360443678910))) (node (node (node (lf 188423) (lf 3440941) (lf 188423) (lf 188423)) (node (lf 32438747504683) (lf 125356540198966) (lf 32438747504683) (lf 32438747504683)) (lf 127008023060679) (lf 62129454227497)) (node (node (lf 82814444134824463330082835) (lf 3277151) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 106114751783081) (lf 15034081376) (lf 106114751783081) (lf 106114751783081)) (lf 123709085556937) (lf 110621361578709332567638062)) (node (node (lf 119857371906203) (lf 12080021511) (lf 119857371906203) (lf 119857371906203)) (lf 106115288703129) (lf 6376104027) (lf 16577781975)) (node (node (lf 123708011454621) (lf 125354795368476) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372719) (lf 9371950412022486253726) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 3424567) (lf 92919001391241) (lf 92919001391241)) (node (lf 130304007577741) (lf 131953878499386) (lf 130304007577741) (lf 130304007577741)) (lf 936859236700815496) (lf 16040943787)) (node (node (lf 117110136348821) (lf 3424615) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (lf 14698586323) (lf 62129856913457)) (node (node (lf 121508719730837) (lf 14227767303) (lf 121508719730837) (lf 121508719730837)) (lf 9224227824150620029082) (lf 68725718605909) (lf 16980598971)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (lf 35738356162593) (lf 123709823778976) (lf 3326223))) (node (node (node (lf 647185) (lf 3178821) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 13423370312) (lf 11879702695) (lf 11879702695)) (lf 1925315) (lf 68726792429613)) (node (node (lf 118208171548823) (lf 3391859) (lf 118208171548823) (lf 118208171548823)) (lf 169328347742228) (lf 117112082825364) (lf 132507124760752)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 106115557073053) (lf 139103053766869) (lf 139104999932092)) (node (node (lf 56628540153895) (lf 116559775957036) (lf 56628540153895) (lf 56628540153895)) (lf 106115288670369) (lf 13134550210374361710628) (lf 3293467)))) (node (node (node (node (lf 1589382) (lf 3309863) (lf 1589382) (lf 1589382)) (node (lf 10920940888539839889416) (lf 138550545711156) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 55531042021381) (lf 1108016365720617126)) (node (node (lf 10805715081) (lf 3342673) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 117661166649416) (lf 35737416605713) (lf 35737416605713)) (lf 778319) (lf 8855504637150434525356)) (node (node (lf 828750302635278472) (lf 3408255) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651925158) (lf 712789) (lf 974951)) (node (node (lf 87046201075363972919787536) (lf 94568469331996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 34638576148527) (lf 69825364451415) (lf 3162371))) (node (node (node (lf 1237127) (lf 3244337) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 139650191573046) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1646665) (lf 7584161833)) (node (node (lf 46732801122323) (lf 3440993) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390276241) (lf 16107044943) (lf 97318390276241) (lf 97318390276241)) (lf 132506252353737) (lf 132507192090799)) (node (node (lf 51129505521691) (lf 12482723847) (lf 51129505521691) (lf 51129505521691)) (lf 833265998702641304) (lf 6107586587) (lf 25233899624)) (node (node (lf 123708011454609) (lf 139648446742556) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117023) (lf 6510338081) (lf 3522821))) (node (node (node (lf 756688309946753158) (lf 3391803) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1062952877965025420) (lf 13087801408) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 630851) (lf 68727060930667)) (node (node (lf 116560313417877) (lf 3195245) (lf 116560313417877) (lf 116560313417877)) (node (lf 3691405347) (lf 126458870415456) (lf 3691405347) (lf 3691405347)) (lf 5704933445) (lf 13577312605488510992432)) (node (node (lf 8117414157133615939724) (lf 15033171975) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115557187757) (lf 68725987057741) (lf 16846250171)) (node (node (lf 55528894308389) (lf 131952670539816) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047604256) (lf 7181492323) (lf 3326229))) (node (node (node (lf 1187975) (lf 3342661) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 14228676692) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 110016382146554406048989228)) (node (node (lf 963857191877664902) (lf 3408249) (lf 963857191877664902) (lf 963857191877664902)) (lf 103366241173652) (lf 6376054867) (lf 974899)) (node (node (lf 10671579287) (lf 102264782405656) (lf 10671579287) (lf 10671579287)) (lf 139100905971885) (lf 123709890928797) (lf 69827243663455)) (node (node (lf 88859811084653856798556166) (lf 131952938975276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 869299194305052832) (lf 1933541) (lf 3473693)))) (node (node (node (node (lf 4630585349) (lf 3424553) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 12214362166) (lf 101716168335497) (lf 101716168335497)) (lf 125908377247941) (lf 57731273498665)) (node (node (lf 14027071633) (lf 3424597) (lf 14027071633) (lf 14027071633)) (node (lf 62125695639569) (lf 131954818023496) (lf 62125695639569) (lf 62125695639569)) (lf 1827023) (lf 62129856929895)) (node (node (lf 32437539397651) (lf 10200743943) (lf 32437539397651) (lf 32437539397651)) (lf 9076653868811560468630) (lf 794709) (lf 8523800663)) (node (node (lf 106113677910169) (lf 105563585773596) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705567) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 13745036271621) (lf 3375413) (lf 13745036271621) (lf 13745036271621)) (node (lf 128654538801323) (lf 109963645616186) (lf 128654538801323) (lf 128654538801323)) (lf 44535120437257) (lf 7449976939)) (node (node (lf 29139004465157) (lf 3309923) (lf 29139004465157) (lf 29139004465157)) (node (lf 132503030833297) (lf 123159530176596) (lf 132503030833297) (lf 132503030833297)) (lf 8265082710607389065360) (lf 140203773485287)) (node (node (lf 10478164982626875818004) (lf 548871) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 67623924883483) (lf 16846135515) (lf 8389615707)) (node (node (lf 2885984291) (lf 102265856147496) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 123710025212113) (lf 3227913))) (node (node (node (lf 24740957888517) (lf 3350935) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228259887) (lf 117660629778496) (lf 4228259887) (lf 4228259887)) (lf 876635) (lf 68726792478765)) (node (node (lf 47832447000599) (lf 3309935) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550840499) (lf 126459138850916) (lf 12550840499) (lf 12550840499)) (lf 6241820693) (lf 132507192107217)) (node (node (lf 2214846487) (lf 15435874311) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 51132995575837) (lf 1711436586065690716)) (node (node (lf 55528357404677) (lf 100067101294636) (lf 55528357404677) (lf 55528357404677)) (lf 106115691421873) (lf 59930430972003) (lf 3277079))) (node (node (node (lf 1433735) (lf 3293511) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 15301640259) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 139104396091627)) (node (node (lf 2214797335) (lf 3506553) (lf 2214797335) (lf 2214797335)) (lf 34638307581975) (lf 52232641470487) (lf 811059)) (node (node (lf 14966579351) (lf 109961363914776) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 139103053717661) (lf 14093884496544902398014)) (node (node (lf 127005875314855) (lf 105565196386356) (lf 127005875314855) (lf 127005875314855)) (lf 565315) (lf 57731273482279) (lf 3211553)))) (node (node (node (node (lf 4630814725) (lf 3195179) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 13893025846) (lf 101166412513416) (lf 101166412513416)) (lf 1630279) (lf 7047274537)) (node (node (lf 1812111379) (lf 3178845) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 14228774996) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 10404369013426501148690) (lf 11274616839) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288719529) (lf 794697) (lf 7986667575)) (node (node (lf 106113677893785) (lf 10469629980) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405495) (lf 140202699612375) (lf 3293443))) (node (node (node (lf 22541666230281) (lf 3506485) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926672416805) (lf 117660227125306) (lf 59926672416805) (lf 59926672416805)) (lf 110514274869385) (lf 7449960491)) (node (node (lf 83418980732527781374738436) (lf 3457381) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607889) (lf 138552693194836) (lf 132504104607889) (lf 132504104607889)) (lf 6107619411) (lf 9372026984762365821102)) (node (node (lf 121506572230805) (lf 13422362631) (lf 121506572230805) (lf 121506572230805)) (lf 105015911211163) (lf 9224371956933029675162) (lf 8523833403)) (node (node (lf 24741763391523) (lf 109962437656616) (lf 24741763391523) (lf 24741763391523)) (lf 7084410014100092207262) (lf 1013431976714698912) (lf 3211535))) (node (node (node (lf 112161729937549) (lf 3473729) (lf 112161729937549) (lf 112161729937549)) (node (lf 4228243495) (lf 131954281152576) (lf 4228243495) (lf 4228243495)) (lf 1794253) (lf 68727060930637)) (node (node (lf 84022336846697872777953286) (lf 3441009) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 131956831289446) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 121510330785941) (lf 132507124990160)) (node (node (lf 6375596059) (lf 16912449543) (lf 6375596059) (lf 6375596059)) (lf 139100906021021) (lf 105180088500219139439820828) (lf 208915598770268)) (node (node (lf 1368103) (lf 13087637548) (lf 1368103) (lf 1368103)) (lf 106115691323553) (lf 59930162274341) (lf 3522841))) (node (node (node (lf 3288473613) (lf 3195211) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 16107044931) (lf 35737416622125) (lf 35737416622125)) (lf 15906513101) (lf 139104396091621)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 11437512784544503578646) (lf 122609976533143) (lf 2023635)) (node (node (lf 35736342749213) (lf 117657945423896) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244527) (lf 9298167940976811344028) (lf 140204578693311)) (node (node (lf 1384489) (lf 12080242740) (lf 1384489) (lf 1384489)) (lf 1614019) (lf 108203214782563847118798886) (lf 3178789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b7a573c2910795 0x2b62574c6230c26 0x2ba65748ad70c32 0x28aa575c41509c5) (w 0x2ada576ca290c32 0x25fa577cab50a22 0x2a42578c5110a42 0x2a3a579cac10a26)) (q (w 0x2bcc2888af58a3e 0x7ac34e85fe95e7 0x1a7619482e883d7 0x79c2ff86f705f9) (w 0xd9c0d383ee95ef 0x6940ca807a95f3 0x1d243a5846a95f7 0x1ef447d882c95fb))) (q (q (w 0x20e2416c06d053a 0x2c064778aff9206 0x2404581c90311dd 0x1d64583c72f160b) (w 0x2c2e06e82fe9613 0x2c3625a82bd0dcd 0x20ea587c7390eb1 0x192c2f74b118f4e)) (q (w 0x2c5623485829627 0x1d8a58bc3650ec9 0x23ac4404b198ada 0x2c6e00684590f2e) (w 0x2c760388073077d 0x225258fc67f0bdd 0x34417f48959206 0x2c8e3d888629643)))) (q (q (q (w 0x22fa592c2c505c5 0x2ca641e8b2791c6 0x1e643cb4b2b8bc6 0x23f43df4b2d801a) (w 0x2cbe006806d0f26 0x23c4598c8f310b9 0xbb259ac3cd1667 0x299c0074b37863a)) (q (w 0x210a59dc9411673 0x2cfe42c8b3d921a 0x24344614b4185fa 0x17fc45cc8b91687) (w 0x17240e581e70bc6 0x11c1114b458e3a 0xfaa5a4c977168f 0x2cf44764b4b864a))) (q (q (w 0x2d3e06282ec969b 0xbb25a8c2d5063a 0x240c4804b538182 0xf345abc85b16ab) (w 0x2d6e16382e296b3 0x1bea5aecb111209 0x73c1704b5f897a 0x2d8e023822096c3)) (q (w 0x1ea5b2c6810bdd 0xcac1d782bb168e 0x2d9e3d888f8968f 0xb1417e81df0435) (w 0x66c0d7807a96d3 0x2db60ea82e096d7 0xb825b7c05d0135 0x1e8c3e34b71838e))))) (q (q (q (q (w 0x2dce43c87a380da 0xc025bac32905e1 0x2dde38e85ff0dee 0x2de615d819707e1) (w 0x1ea5bdc8e50df5 0x15643ad4b7d8356 0x2e062878a8e96ff 0x23945c1c90d11fd)) (q (w 0x1f725c2c6fb0eb6 0x14023eec8391206 0x1ec44204b87898a 0x2e2e28a8a8e9713) (w 0x2e362b9856508d5 0x17fa5c7c90d10b1 0x192c3b24b9183ce 0x2e560fb860a9727))) (q (q (w 0x2444423c8f3108d 0x2e662628504972f 0x1dca5cdc7b11229 0x60c1e94b9d8b0e) (w 0x2e8647988f0973f 0xba25d1c7470e11 0x23cc4884ba585aa 0x243448548c7918e)) (q (w 0x212e3d8884a974f 0x13945d4c70705d9 0x3141b282f09757 0x218c5cd8776975b) (w 0x2e3e5c7890a9737 0xb545d7c35905d1 0x236e5d388da9763 0x141a5d9cb5511b9)))) (q (q (q (w 0x216c1e94bb5898a 0x22c645988b0976f 0x13925dccb5707a5 0x15dc3b34bbb8ada) (w 0x2efe2b784e4977b 0x11643df88fd10fd 0xe4c3bb4bc180da 0x2f160b981269787)) (q (w 0x20323e8c8fb0fa1 0x37c0f687d711aa 0x2f1e00280030002 0x11dc295863b08b1) (w 0x1fb4413813d0486 0x2f2616f883b0f4e 0xc08f822b08b1 0x1f840338063000e))) (q (q (w 0x4641184bcb90fe 0x17ec3ba423188ae 0x1bec2fb872e979b 0x2f4615d86e6979f) (w 0x27f45e9c329043d 0x25ac192821e97ab 0x4325ebc97112ce 0x13c42614bd9818a)) (q (w 0x1e9447288ef179e 0x90c41188250f66 0x1c00184770aae 0xbe404180150022) (w 0xdc01c8bc705ea 0x26e2411c06300ca 0x27125e7c3270652 0x2f3c5edcbd917a6)))))) (q (q (q (q (q (w 0xcac15d822097bb 0x27dc4d98a0d17bf 0x26e40d689c897c3 0x2f3c087821f17c7) (w 0x2f9e5eb8be117cb 0x2f9a5f0cbdd17c1 0x2f845eb4be781a2 0x2f9e0ef8be697c3)) (q (w 0x198c5f3851717c1 0x216c41483c90486 0x1fac3f787a50f56 0x4401a8823027a) (w 0x20c04080150026 0x2f1c17b81df01a2 0x18c03280370072 0x8c408f8bcb066e))) (q (q (w 0x224440681ef1792 0x1e743f0881f10fe 0x43e987d70f2a 0x4400380050006) (w 0x20403380150026 0xe45e382f50106 0x208e0318065006e 0x2f9e331850f17c1)) (q (w 0xcac5f4c1ad021d 0x2fae4fb89b3140e 0x15442ab8bd717ba 0x20a43d587ef027a) (w 0x90a5f3cbe70486 0x20945f6c13d08ee 0x209c5f64bef8fd6 0xb7c41d87a70fda)))) (q (q (q (w 0x1e9442d83c917ce 0x4c008803517de 0x20401c8037002a 0x6b45664be78106) (w 0x12f426e4bed94b6 0x2fc620a85ec97df 0x2f744fe8a091406 0x2f825f9c64b17ae)) (q (w 0x90c5f78bf30cba 0x1e9c3d588971052 0x1fbe09e87ed0fde 0x2faa5f7cbed021d) (w 0x3a5f2cbd717ca 0x22f25f5ca351262 0x2fce41388bd91e6 0x20c3f7854d17c9))) (q (q (w 0x4c00a803b0102 0x38401a8011002e 0x18c01b80031046 0xe400080d103be) (w 0x2fd620a844897cb 0x28245018bf7885a 0x27ec500892913fa 0x17925eecbd717ba)) (q (w 0x1974308824317e6 0x2f945ee8be10b92 0x1e5440481ef0bea 0x143f7852b1796) (w 0x4c00b8011006a 0x20c040803b002a 0x208c0708be709da 0xbdc17a80010006))))) (q (q (q (q (w 0x19401b8039178e 0x179606881df00c6 0x1bec2fd85f70da5 0x17de2ac84bd0cda) (w 0x17ee257842d0895 0x29645278a53126a 0x1fbe10f832b14be 0x1fbc5288bdf152d)) (q (w 0x2f7625785c68fdf 0x26fc4e489cf17c6 0x150433685530fde 0x252454f807a8cdb) (w 0x2a7e30c872e8fdf 0x2fda336c5f50cda 0x260c4ba891912f6 0x17dc336897712fa))) (q (q (w 0x17de2fa84ed03be 0x17dc2e484f10df5 0x8c431d811f066e 0x208409e824303de) (w 0x209c46688090fca 0x239446e88ef0fda 0x1e443ca879d0f42 0x22143d987a50f4e)) (q (w 0x20ec43e887f1106 0xb7c5e488371072 0xd400380050bca 0x19c00a80130022) (w 0x21404180810076 0x208c0708be705f2 0xbdc17a80010006 0x19401b8039178e)))) (q (q (q (w 0x13c606881df00c6 0x112a2aec5110ab9 0x17ec50645e5895e 0x280449489fd140e) (w 0x273a2fbcbd313f6 0x24844df89c90bf6 0x19842fb89bd1386 0x17d4276855d0aa6)) (q (w 0x25f45f889828abb 0x192c287855d12ee 0x17de309872e8abb 0x1e440f7889f0aba) (w 0x11643ca887d1012 0xb7c295863b1796 0x20e4478813d0486 0x1e943d387eb104a))) (q (q (w 0x13c41e4885b10ba 0x4401a8007000a 0xec03380150026 0x2f9c17c80830102) (w 0x4001882301c2 0xe45e382f705ea 0x77c0318065006e 0xb5c17444f181a2)) (q (w 0x207c1188bca8abb 0x27da2fdc065000a 0x87c336c3290656 0x3a43ecbd71047) (w 0x21f444fc9bd1242 0x18641588a0c940f 0x87c10e832913aa 0x1a243a087689793))))))) (q (q (q (q (q (q (w 0x26244c58bcb86de 0x2f5e4b4898312d6 0x26cc4e88bcb13a5 0x2f5c5e489b11396) (w 0x15642a685930efa 0x1fac2fe813d0a82 0x1ecc3d288c31216 0x281c1e4885910b6)) (q (w 0x108c19b85cf0c7e 0x8b4117823103de 0x207c452880d10ea 0x1f5c3ca87990f3a) (w 0x407087d30faa 0xd400380050006 0xec03380130022 0xbdc0ef80830102))) (q (q (w 0xdc01c8bc705f2 0x8b6278806300ca 0x2754118c6890bdd 0x8b6287822c866f) (w 0x2f6a2a6c2ad0431 0x10542f848758652 0x21d45048a03140f 0x281c4c1487597aa)) (q (w 0x227c43a897712fa 0xec01a822d10eb 0xdc01c81df01a2 0x2f2e195854c845b) (w 0x29825eaca5b13d6 0x207a5ebc5590462 0x2f5c09e4bdb91fa 0x2f5410f832b13b6)))) (q (q (q (w 0x2040098011006a 0x29445e589e093b7 0x1fb41e489da9797 0x20ec3d287a710b6) (w 0x5400982e51072 0xbdc0ef80830102 0xdc01c8bc705ea 0x8b4278806300ca)) (q (w 0xcac5038a5493b7 0x2f2e5e58bd5043e 0xb7c5eacaff10b5 0x276c5e54bd78792) (w 0x13c40ef803b006a 0xbdc17a822d17ae 0x19401b8039178e 0x54040808300c6))) (q (q (w 0xab410e49db8026 0x276c5e5c96912e2 0x2f5c27881df006a 0x2f1c17b82f5045a) (w 0x18c03280370072 0x4c00a80810106 0x2022116c039113e 0x172c0f7822f17b6)) (q (w 0x276e00280010b92 0x13743aa85570ce1 0x7bc25e8b5f0c22 0x23343e9880901c2) (w 0x207440f87910f2a 0x179c2f4863b045e 0x1eb447288bf1132 0x20f441f87b30f56))))) (q (q (q (q (w 0x140018001106e 0xbe400a8013002e 0x18c01b8bc705ea 0x155e032803913b6) (w 0x22ec3d2885b0791 0xbdc04180810eab 0x19401b8039178e 0x2f240f7479180c6)) (q (w 0x8bc40f87951012 0x1e442f385e90c76 0x42ab82e51046 0x4c00b8035000a) (w 0x2f1c17a81df002a 0x8b44ed8063006e 0x155e032803909e2 0x1e464ea8bd913cd))) (q (q (w 0x15344fb8bd914a9 0x7ba2a6c66d0f22 0x207c3ca88090c26 0x179c2f4863b045e) (w 0xb9441e87ab117e 0x14000854d0f23 0x540098017006a 0x19401c89db03be)) (q (w 0x188c3aa85e68a9b 0x2076158821c8eab 0x27543aa881f941a 0x15345eb821f0652) (w 0x4c00b80350aae 0x3440418081002a 0x2f1c17a82f703be 0x8b44ed8063006e)))) (q (q (q (w 0x1536032803909e2 0x155e15683250431 0x42ab879112d5 0x4c00b8035000a) (w 0xe44ed81df002a 0x155e01b896900ca 0x25c43aa881d130d 0xd42a689690aae)) (q (w 0x20c0408015002e 0x2f1c17a82f703be 0x8b44ed8063006e 0x8b6032803909e2) (w 0x8b4278c039113d 0x15364798826845b 0x155e4ae8a81001d 0x153441d47558576))) (q (q (w 0x209216fc2df0482 0x90442d854d9206 0xb7e16f887d0792 0x3a1e4c4270c15) (w 0xcac3c8c935149e 0x2f2c01a81df043e 0xbdc17a822d05be 0x77c0318065178e)) (q (w 0xdc01c80810106 0xd40088013002a 0x3842878874903b 0x7bc406879d0fae) (w 0x1e9c478872f1792 0xc00083d110ba 0xbe4068803b000a 0x2f1c17b82f517ae)))))) (q (q (q (q (q (w 0x18c03280370072 0x4c00a80810106 0x1cba002c03503be 0xf42406c86316ce) (w 0x208e311872f1666 0x112a412c7230a09 0x208c40f4863884e 0x1410f832913aa)) (q (w 0x2f5c17c81df006a 0xe45e382f705ea 0x20c0318065006e 0x1600980150102) (w 0x1d7a40fc68917e1 0x262443a887d8ab2 0x24042f7864b0d12 0x260c1e8885b0f4a))) (q (q (w 0x208c4c3487592d2 0x25a443a821d0562 0xb7c40e8bd7000a 0x540098011006a) (w 0x34404180810076 0xbd417c82f703be 0x19401b8039178e 0x1ba2002c22d00c6)) (q (w 0x8b634082b5095e 0x107216fc0cf0211 0xbd6225844908f6 0x1d9217bc7a10fb1) (w 0x1427842f98d0a 0x2fbc28b8ab8800b 0xba23d0c32917b2 0xc400747d986ca)))) (q (q (q (w 0xffc2f8481d97a6 0xbf240ec81d10eb 0x1b5219ac2cd066a 0x17ac45d87a511ba) (w 0x8843aa865d0c46 0xca40078031126a 0x11223aac81d0f42 0x1d543d0c3ff0802)) (q (w 0x47c38f83348eab 0x1f4c3f280df01c2 0x17ec44187950f3a 0x14ac23b863b08b2) (w 0x209c09e82430482 0x1ecc3d388430fda 0x417388371076 0x4c00880070006))) (q (q (w 0xdc0338063002a 0x1600280830102 0x99c03d8197021d 0x24a4500821f0446) (w 0x90648188ba80cf 0x19c4fb433591ba 0xd43aa80050cda 0x20c03e8015002e)) (q (w 0x3a002c0d1010a 0x1ea033c92513be 0x2c0c45d45fb854e 0x2cec00280668eab) (w 0x238c41440058076 0x1ec43f9481d920e 0x209e3d5883c8fe7 0xc32414c0cf020d))))) (q (q (q (q (w 0x5ac03d48bb874e 0x276e01d8b3a919b 0xe9c18ac7010629 0x88a45dc1f31176) (w 0xd41958005055a 0xe8e1d1807a800b 0x28061728b290bcd 0x1e1a581c7a1001d)) (q (w 0x179a5afc3ab0e4a 0xb925b3c5c90c26 0x2e241724bc7858a 0x143c84bc99182) (w 0x24644ba800e800b 0x2f5e47189069797 0x2076121881d0eb1 0x1601b80051795))) (q (q (w 0x2f6e18886fd068d 0x2f7e0188bd31251 0x3a5f0c7390eb5 0x20341e9487590ea) (w 0x1ccc333875897cb 0x27ee4fd800e97cf 0x2fbe21387270a0d 0x2c0a5f9c74d0695)) (q (w 0xca45a74bf7806a 0xec5fb8b38969f 0x23d259cc03517be 0x2f7e45f872f0f56) (w 0x1d8a5fcc7210f11 0x1ac43c34bfb8e82 0x20e43d28bb697fb 0x4c00a87a585ce)))) (q (q (q (w 0x140418b390102 0xba2002c0371796 0xdc5e54b3986de 0x2ffe0fb821e976f) (w 0x300624184810ec5 0xef639283bd0621 0x1ba2601c2b10445 0x1daa602c2b10d0a)) (q (w 0x2f541734c078d0a 0x1fae48187ea9813 0x2f1a002c00509e1 0x1cba278c72f1602) (w 0x1c4c2784c0b9602 0x30362cc850889e3 0x303e26287230a0d 0x3a608c1a1021d))) (q (q (w 0x304e3d087a51252 0x3a60ac2a90441 0xd460949499292 0x20c04080150026) (w 0x67c52a49db93b6 0x305e1cf83109827 0x30661d683af00f5 0x3a60dcba711fd)) (q (w 0x24740074c1d92a2 0x30865ef8b66983f 0x474297852b09b9 0x3843e987950fc2) (w 0x5c00180010a1e 0x1401b80630026 0x15d40d08bdc8a5f 0x1f8649489fa8f2b)))))))) (q (q (q (q (q (q (q (w 0x1f5408d87990fc5 0x2f1c17280df058e 0x5400980030002 0x6002803700c6) (w 0x304a031c99b183d 0x18c086810f0186 0x295c2628bee8237 0x29645b3851114ba)) (q (w 0x42450381a114b6 0xcac4cb8a550186 0x30c083411b8236 0x2674546832b033e) (w 0x2264297811b14a2 0x20fc3d587ad117e 0x5c01a8001107a 0x14068803b002a))) (q (q (w 0x46e53789488003 0x19b4297c19f021d 0x276c00089f71322 0x2edc00280d1006a) (w 0x14b429585b48003 0x1f5625385c68f33 0x432002c00500c5 0x419480050182)) (q (w 0x3a000c0d1006a 0xf3a002c95114ea 0x68400247e386f6 0xdc0008bca9133) (w 0x13aa000c039113e 0x30c0844949882a 0x1fb658887ec9337 0x1ece3d9890b0eed)))) (q (q (q (w 0x1d9a4fdc3b50621 0x1fb41734a5986be 0x4d603187e1026a 0xe8a3f6c58b0eed) (w 0x409a43a18742 0x4400980150102 0x4651a800e8003 0x139209ac1a10211)) (q (w 0x29be2bb83a3898a 0x28640074a758186 0x304e1188a08976f 0x1e22531c39314c5) (w 0x3a60fc5990e46 0xee403d4a6b94d6 0xcac2974c23876e 0x34401a8bf7126a))) (q (q (w 0xec59d800113b6 0x2fdc0188bd28003 0xec59d80350002 0xee3d687f08003) (w 0xd1a297c3b10689 0x45e547ad86aa 0x21fc22c4001806e 0x1fc6213850a806f)) (q (w 0x227a4edc69b0d99 0x14ba000c0390002 0xecc1a340398466 0xe403d852f8242) (w 0x30962cd807a97ef 0x26d2613c6f30eb5 0xe4c17f4c29858a 0x23cc44b4c2b8e32))))) (q (q (q (q (w 0x1ad415486e6985b 0x2ca659482e0985f 0x1bcc3bb4c318bce 0x1cfc19c4c338dde) (w 0x1dec3758778986b 0x5cc29e85a48ef3 0x18dc31e85e08ef7 0x1a6c30d8af6986f)) (q (w 0xd1261cc7190712 0x190435f827704e2 0x30f647989049877 0x178a61fc7330eb1) (w 0xb1c1704c418b92 0x3a421385069887 0x254135807a988b 0x3126386872e988f))) (q (q (w 0x312e15f82ab00f5 0x88a5fec74117f9 0x313e1958c4d809a 0x109c3024c518576) (w 0x31560fb860698a7 0x1ea62bc4271729 0x243441b4c598552 0x131c2714c5b9216)) (q (w 0x2e0e5c1884c98bb 0x1ea62fc3890795 0x13242804c6181ca 0x19dc36f4c638b2a) (w 0x1e32633c6ad18cb 0x1b9c62583af0b3a 0x5ea634c6b10e42 0x1e2429c872501e2)))) (q (q (q (w 0x165c0cd83af0b86 0x1e142cc842881e3 0x1ac43908afd0c0a 0x31ae1b2876682f7) (w 0x2fc3c788fb0f99 0x25403d47cd801a 0x2c143ac4c6d82da 0x1f0c46a885498df)) (q (w 0x15761a6855c90ab 0x6a415c832b07e1 0x31ce29c812698e3 0x31d6243864308d5) (w 0x31de16c839f068d 0xb9a44dc90d1135 0x2c041704c79816a 0x79c310820e98f7))) (q (q (w 0x31fe0f3820a98fb 0x1bc43ac4c818c2e 0x2b12642c5e31907 0x1ca43958abb0a1e) (w 0x9c0148300990f 0x1d645ab83ca9913 0xb8a645c73906fa 0x79c17e4c8d9602)) (q (w 0x1c9c1e44c8f8e3a 0x324607483128793 0x2dc25bec19916f9 0x1bc42f14c93858e) (w 0x241445f8c958eba 0x20ec41e87a70f56 0x2a1c4b1800e8f4f 0x78c1c782fc992f)))))) (q (q (q (q (q (w 0x11643ce88829933 0x84a441c8a10f3b 0xaec37448a18392 0x40608082189937) (w 0xc4264ec741192d 0xc4264fc0e90646 0xa541e94ca181d2 0x102431285ea9947)) (q (w 0x329e0748506994b 0x93a654c7030dfa 0x17242f04cab8912 0x32be1208814995b) (w 0x1162658c1830799 0x1c4c5174cb39102 0x205e5988816996b 0x84a598c0c105dd))) (q (q (w 0x7dc1874817902e 0x1eae3d58818996f 0x138a65cc1730251 0x3141754cbb8e06) (w 0x32fe2e485fc997b 0x1efc0364cc18842 0x1ec63d887de9987 0x1d620a0c1410191)) (q (w 0x2f5c45f47df8cb2 0xacc151807a917f 0x1086210860097af 0x2062662cbb30da9) (w 0x10246564819904e 0x32b60e78bc6904f 0x331e06a80d3165d 0x1122664c2c505c1)))) (q (q (q (w 0xd5c1744ccb809a 0x333e45f85e2999b 0x334637986f70eba 0x86a669c6fd061d) (w 0xd8c1784cd583e6 0xbb438384e699af 0x336e21f84e699b3 0xc4c18882731199)) (q (w 0x33762b3853e919b 0x138a66fc57709c9 0xb141804ce18dfe 0x3396325876899c7) (w 0x185c6408caf0bc5 0x8dc1a54ce78b92 0x33ae0ef831699d3 0x33b60e786270425))) (q (q (w 0x33be16b835505dd 0x3ea59fcb3f0799 0x11623eec2e30fba 0xc941784887910e) (w 0x33ce2a9875a99e3 0x2d0c4094cf58e72 0x33e615683ea99ef 0x141c28484c90b49)) (q (w 0x22ee18f88ba99f7 0x33f637e86830ec5 0x33fe39086b10c09 0x8823dbc8eb0f6d) (w 0xbf2680c1f7009a 0x23ac4354d0384aa 0x23ec3c7800c90d7 0x1740ce81508f1f))))) (q (q (q (q (w 0x341e39987769a0b 0x882684c30b0441 0x181a685c2bd0096 0x161c2824d0d8d66) (w 0x30f43ad4d0f81a2 0x24c403d4c3d9076 0x344e61e82e29a23 0x15fa68ac1f70791)) (q (w 0x1cba2bfc58508be 0x29cc00745858c5e 0x346601780e91a2f 0x346e22e84650af5) (w 0x1268acd1512ed 0x124c3734d1d8a2e 0xeb45a34d1f8932 0xaec68f832b07e2))) (q (q (w 0xbc0168106968f 0xfcc0a38b47020f 0x2c525a3c32b0576 0x2df42e24b1588c2) (w 0x143c52b8599185e 0x2942690c93514a6 0x34842578d238a36 0x348668e851d12e2)) (q (w 0xde403d8147020d 0xfcc1d283ad075e 0x25da083c32b07e2 0x16ec0838d258a36) (w 0xb7424984b5095e 0x11aa693c2bb0ea6 0x1c8c374848701e2 0xde2078c2bb0f12)))) (q (q (q (w 0x34a63a68afd0ae6 0x2dac03d83ef01e2 0x3c615d86b50d5a 0x1e2e3c686fd0f15) (w 0x30bc03d40f181e2 0x11aa078c0f10b3a 0x1ba437384870d5a 0x25ec4ba878d8a66)) (q (w 0x1c046748378985f 0x11ac3c485650a72 0x1ab4374848715fa 0x1cc0d783ef0f16) (w 0xaec11d82dd01e2 0x3c64bd891912ea 0x3c41d68b6b0b89 0x1d4c48c897b185e))) (q (q (w 0x3c611d8d270576 0xde2617c0470135 0xfc41f983a5168e 0xaec07881ad0656) (w 0x8ec3a982dd1a42 0x2f82078cd1d0a3a 0x125c2e24b47960a 0x524617810719d3)) (q (w 0xfc41f983a506f2 0x1d4c16e81ad0656 0x297402688629a43 0x143c30c8a5114ae) (w 0x240c477872f0a36 0x1984389875f1202 0x1ea431ca5f142a 0x125c2cc859d129a))))))) (q (q (q (q (q (q (w 0x43a693c50f0b8a 0x167403d802f005a 0x1af2695c5c5092e 0x2c543a68bf997f2) (w 0x349a696c78b06f2 0x6b469082b9054e 0x347411d854110c6 0x69c031486381e2)) (q (w 0x166417185c50176 0x143c432897f1082 0x1984162875f1212 0x218c4b8898712da) (w 0x3c468e851d0a82 0x348660c878890c7 0x25fc57e84b10e46 0x25d44b8891912ee))) (q (q (w 0x39c03d4d2f8926 0x1345f4802f1a63 0x124c08384b9054e 0x34ce195847d0b76) (w 0x4441d2814706f1 0xae40238c7107e6 0x34ce2dd832b1a66 0x42469ac0a905c5)) (q (w 0x1ec43280e71082 0x1e143af82771212 0xb1402684b10f12 0x28545288afd0cc2) (w 0x34cc527893514be 0x15043a982dd0e46 0x16dc2dd84930476 0x51c6964d3388fa)))) (q (q (q (w 0x41c60c82a707da 0xcac02684b10222 0x34cc52b894d151e 0xb7428d850f1a5e) (w 0x147411d84cb0ea6 0x16dc2dd849301e2 0x3c6431847d1a3a 0x1af2083c0e9021d)) (q (w 0x1c14322830f03ee 0x1c943c587890932 0x19142db8d2a8c8b 0x31c41f882bb054e) (w 0xc8c3c881ad0756 0x218e15c85fa8c8b 0x34b62dc859d07e2 0x7cc1bc8b6b07d9))) (q (q (w 0x1d3457e830f0ae6 0xc7c69687890e0a 0x25c448c897b0756 0x3c4392864512ea) (w 0x147411d875305ba 0x143c4bf40f19a3a 0x17b44c146458b32 0x23cc482875d0cce)) (q (w 0x12042438c931076 0x1cc43a68afd12de 0x25ec1d586450f12 0x15044ba897112ce) (w 0x1c940788d1d0a3a 0x4440a380ce8c8b 0x16dc1358d2b0122 0xfc439287890f0e))))) (q (q (q (q (w 0xeac19081ad07da 0x34a42878a729a57 0x34a611d875305ba 0x34a424c84970f15) (w 0x34ac382831101d2 0x6b419083ab07da 0x34a639284cb05ba 0x1d7433385ed14b5)) (q (w 0x324c41d88f3120a 0x2bf45188481090e 0x293c2a087310e9a 0x293e07889b914a6) (w 0x1664695c50f14ad 0x34a452787250f12 0x1d6a696cd1d0c8a 0x30f46494d2f920a))) (q (q (w 0x34b41da8a310e72 0x191469489b90a82 0x2dc2322c0f11a3a 0x23bc420872f0dde) (w 0x2404484890310ca 0x28c6330862f0ebe 0x17143c2827716f9 0x12bc39185990f12)) (q (w 0x146c2878a5114ae 0x161452f893514a6 0x332441c890311de 0x285452781c70e26) (w 0x347428e89711372 0x112a527c64501e2 0x1674625802d0066 0x2502529c1ad0b8a)))) (q (q (q (w 0x1e2a52fc9210c66 0x297c6258c190b3a 0x33a437382bf14a6 0x30643c54ce9835a) (w 0x12bc2db8a5f1a53 0x33a66748493096a 0x34b64df861f1529 0x34ce1ff84010889)) (q (w 0x1ba4299848708d6 0x34b42578a530b8a 0x126435686b10a36 0x31a2674c1ad19d2) (w 0x187c4bb8985095e 0x259c48c897b0c66 0xd4439c8a349a6f 0x160c23583ef0eba))) (q (q (w 0x14cc3c1864b090e 0x12bc52985c50dd2 0x12640d685410ea6 0x18744e64d398d5a) (w 0x34da696cd2d0c66 0x2e344c64ce999d2 0x15cc2354d37937a 0x1d341a883470246)) (q (w 0xb0c50c8993074a 0x324c5b88cc91426 0x30a2091cd37038e 0x2ec17382e3038e) (w 0x146c4df41238246 0x2a3c3918c0c9853 0x10ac180850f01a2 0x299c38982c503ce)))))) (q (q (q (q (q (w 0x146c4a08a1b152a 0x20dc48688431852 0x48e24c86ad0246 0x166428087030f09) (w 0x10ac2878a8f0e46 0x146c545894114ce 0x30361628b7094cf 0x34a269dc9bf1436)) (q (w 0x34ea694c4b50b6e 0x48c5334d3b8a36 0x31a4255817a8247 0x33fc0188401092a) (w 0x5ee35887210c0e 0x299e3588d2918d1 0x31a601880330c19 0x34a60ea81c71395))) (q (q (w 0x34f666887a705c1 0x33fa091c17b0245 0x1ac46348a67092a 0xdec647417b8e42) (w 0x270c556878b14cf 0x31a624c8497143e 0x259c4b68c7f1309 0x31fe257827b14a6)) (q (w 0x26145b58a6707e1 0x259c48c832f12da 0x31fc37386b51a72 0x2dca533cc69095e) (w 0x108c0b0808304fa 0x82c10783f9091a 0x79c64786030602 0x31a6389850f1912)))) (q (q (q (w 0x210c40a890514cd 0x20ec486890311e6 0xb7417088371072 0x48c0bd8ce90996) (w 0x293c28e80f10c8a 0x1e342e2417b9a3a 0x259c4de8be314a6 0x12bc2d481c71386)) (q (w 0x294e2878a228f1b 0x25b40d685c50b32 0x12bc3c6817b058a 0x1914078851d0246) (w 0x28aa091cd1d149e 0x2b1a0bdc9b51462 0x1e362e285990a1e 0x1c8456f861f18d1))) (q (q (w 0x16dc3c587890d2a 0x210c0e3842f0f1a 0x205441b890d1186 0xb145b888391206) (w 0x12c457e8d209463 0x1c8c2cc85c508fa 0x2bf460c8a3094cf 0x2a5c3c6847d0962)) (q (w 0x2a044ae81ad0a36 0x23bc2c289871562 0x1c4c5b888391206 0x299c4e3478d858a) (w 0x2f8c28d850f137e 0x270c4b389bd1242 0x293c091817b0f1a 0x34742d480f10c8a))))) (q (q (q (q (w 0x1ea078c51d0a82 0x314a091c3a9074e 0x12ec26e417b8e4e 0x109c2248501080a) (w 0x1e3602687a08c8b 0x1c343c685851379 0x1614490478d950e 0x258c5f4870d0656)) (q (w 0x3a41cc02f005a 0x240c47788390f1a 0x1504330875f1202 0x5d42fd478d81e2) (w 0x2e722fdc3ed07e6 0x26f628488398d2a 0x28c639384270c0a 0x1112527c7070a09))) (q (q (w 0x25b2543c48108fa 0x182c0ef81f719c6 0x12925cec727084e 0x22b4447859308a2) (w 0xa0403687c710ae 0x1b3436781650116 0x1a6c30c87730eea 0x26f462942818e1a)) (q (w 0x1c9c2138b9d01a2 0x143c4bf8281130a 0x1ccc386858512ce 0x210c4c5891712f2) (w 0x237447f890d1216 0x1d7c480890311de 0x16a421785410cc2 0x1ae4698850888a3)))) (q (q (q (w 0x314c23585b70962 0x109c6318a870896 0x1e343c846b98e4e 0x114628e80f108a2) (w 0xa023c6c04d021d 0x2a9456a8acf0e66 0x143c28b8661129e 0x237447f890d1216)) (q (w 0x19843af89011206 0x14cc2804281885e 0x2a1c2bd85358a6a 0x2b042bdc727084e) (w 0x1d4c26582810a2e 0x143c2a080f108a2 0x11463868c968503 0xa043e3c51b1675))) (q (q (w 0x2a45928aec8503 0x134087811101d2 0x1cbc30f89cf0656 0x143c5688ac7035a) (w 0x155a4a7cadf0a2e 0x6b42bf42818502 0x30944e349bd833e 0xaec15582bf1242)) (q (w 0x346c60e4aa5892e 0x121c320846a973b 0x312a5f1c6e70dd2 0x2b144ac8c1d8b36) (w 0x1ccc61e4c53892e 0x2ec56582e7187b 0x15cc5438063084e 0x2b0a565c50f0a82))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c33a8955183a 0x314c565846b0d56 0x125c257850f17c6 0x71c315861f0a66) (w 0x14cc6998be3154a 0x143c25785c5092e 0x26f43978517173a 0xc3a552c4cb0ea6)) (q (w 0x2a945e54acb83e6 0x2dc462889d2954b 0x309c3ad87331316 0x23cc43289051082) (w 0x2a942a088f111f2 0x12d46174aa588a2 0xea41bc807b0292 0xaec0d6839f074e))) (q (q (w 0x29f653e800e8293 0x2eda5cecd1b001d 0x2da450d4bb7925a 0xfcc1f8814906f6) (w 0x250454889bd0656 0x146c28b8a8b12ee 0x132c3a982dd0576 0x2434421870d0476)) (q (w 0x1504399875b11fe 0xb9c054810a8293 0x26f419081c701d2 0x143c4bb89bf151e) (w 0x34ec26587530a36 0x242443288410292 0x2a9464b87330eb6 0x147414087910a82)))) (q (q (q (w 0x3a451840f181e2 0xa0635c857a8293 0x2c822bdc8190415 0x26f453346b986f6) (w 0x143c28e8ac7130e 0x25745408ab10996 0x2a2e19583f29503 0x2dac60c86b50f15)) (q (w 0x347a552c5b9035e 0x14cc5f14b69856a 0xad42578aa50b8a 0x24644de8d26983b) (w 0x1474265806f00ee 0x17142cc8a7298a7 0x30762578aa5183a 0x3072631c12b0b05))) (q (q (w 0x1b9a60ec50f18a6 0x4d448c4c538d62 0x4d6017802d123a 0x24761a783a507dd) (w 0x12bc3a98b691839 0x299c28789e8983b 0x277c49289e5154a 0x312c5f14aa5983a)) (q (w 0x26f42e285330b36 0x143c28e89e912d2 0x1d4c4ef892513ca 0x3a4efc4af0996) (w 0x1074226446588ca 0xffc20e49e59a66 0x2ec05a8964883b 0x121c26589e4983b))))) (q (q (q (q (w 0xad411684af0dd2 0xb1442082e2845b 0x1474484896d10ca 0x1ba432585410ebe) (w 0x2e344b249e5895e 0x279405d80b512ea 0x1ba433c822d009a 0x8b65b482b5095e)) (q (w 0x26c244805d0b05 0x19e66998be28913 0x341c4b183a11495 0x14cc33c49e586f6) (w 0x12bc3a989bd0b8a 0x1a1c3724be3856a 0x14cc1e1858304ee 0x17140bc8367069e))) (q (q (w 0x1a1e15a83f107e6 0x25b439982c51a25 0x3074634c51d1316 0xb741978687034e) (w 0x2f8c2a084cb0ea6 0x2a944ef8b69045a 0x2dba116c4cb095e 0x162c51f46878966)) (q (w 0x288a4efca411496 0xd1a552c7110e26 0x2e7229bc5370a72 0x2b0229cc7530996) (w 0x323a5b4c5170a1e 0x26dc5228b6f858a 0x210c4828be11426 0x23b4478890d11e6)))) (q (q (q (w 0x14e428b8950973b 0x27aa116c22d0a73 0x14744c04be3839e 0x1c3465a4c1d8a2e) (w 0x32d634a860c98ff 0x1c141a14ce983be 0x77c1e443438692 0x346e27d86008693)) (q (w 0x1f0a5a3cb470b09 0x215403647c391aa 0xd4084439d873a 0x3486067811090ab) (w 0x12424485330b89 0x1712698c9bd0962 0x160a699c4970926 0xe8222dc45b08c6))) (q (q (w 0x1d4c69889bd1a66 0x1c9c213850888c7 0x253c06885871a73 0x23bc42082ff0eee) (w 0x240c43288431216 0x23fc4808909121a 0x2b1c39c8be115ca 0x15043a98a471502)) (q (w 0x424a7c2c50a1e 0x134140401197c2 0x28d451f89b7148a 0x23f440042819476) (w 0x7bc0ed88091003 0xb840db825b017a 0xa0439c833916b6 0x1cbc2c286230c32)))))) (q (q (q (q (q (w 0x23bc42082fd1912 0x240c4328843109a 0x23fc4808909121a 0x1d4c162894f0022) (w 0xdec11685410996 0x5ec57640118a1e 0x23bc3ba872f0d2a 0x240448689031216)) (q (w 0x1ce45f08a2f11fe 0x287c5118a131832 0xdec2a084630022 0x143c3a984cb1a62) (w 0x190c1254011845a 0x4d42358145049e 0xd9c008893d128a 0x3d409585730aca))) (q (q (w 0x516399875a8023 0xa062a08be11496 0xb8c5ad82c51425 0x219442080630176) (w 0x30641d082811212 0x118e3a984cb08b6 0x118c017802d05bd 0x26f416e8d310022)) (q (w 0x1422008c7530996 0x2be216fc5030dfe 0x143c51f45038022 0x253c1c98ae48a13) (w 0x3445184d3b948e 0x274c4e687391856 0x161430c89c7136e 0x210c48588ef0e5e)))) (q (q (q (w 0x23fc480890d1206 0x284c5a389b49a7f 0x8d41a14b479456 0x4d609a8b8d027e) (w 0x35060f3869b0c05 0x2b9405d87331a25 0x32342c24d439356 0x274e4d789d30176)) (q (w 0x1ccc646c5410eb5 0x1614582875a9a8b 0x28ac51789b50e66 0x132c4de83ee9a8f) (w 0x1346904d498ea6 0x1d4c4de82dd0656 0xa0469f8d3a9a97 0x28fa6a6c2c50a1e))) (q (q (w 0x2d6a6a7ca3514ce 0x21040318d518176 0x354e5f0890910ca 0x354c6aac9311a9d) (w 0x143c6a58b471a9a 0x140c22d8d49069e 0x26f411685410022 0x2fa2008c7530996)) (q (w 0x1822281c02f005a 0x1ccc3ba81df0d2a 0x2f845ce8a4b05fa 0x23cc421890b120a) (w 0x150447688f1121a 0x18bc4e34b9d858a 0xb7c397850f129e 0x17145f48441173a))))) (q (q (q (q (w 0x30645a3817902ea 0x140c69983a100f6 0x26f42a0837b07b6 0x4d2220c7530996) (w 0xb7a09ac12b127a 0x29cc4a7c0e70b36 0x1ec00784010a1e 0x11041b380f5026a)) (q (w 0x4415682a30566 0xf245564135845a 0x34418081df03ce 0x29ce24a849705be) (w 0x29cc556c50f1545 0x1614476890d1086 0x2ac450f89c3058a 0x230c6a08a449387))) (q (q (w 0xb7c486841f084e 0x1ec073859b11da 0x28fc52585850c5e 0x34fc5f089b71262) (w 0x143c16285411a76 0x34dc35b89cc9187 0x23bc36985850c32 0x3552539c69511ba)) (q (w 0x29cc481890117c2 0x349c24d85b70f16 0x2d1c28788c31502 0x9ec0958441026a) (w 0xab44e182b30546 0x1d4c26589bd0022 0x118a09ac541045a 0x344a220c3db0a06)))) (q (q (q (w 0x1ccc03184638176 0x230e1628d4313a6 0x349c2db8bf90f15 0x230c6a34a738e9a) (w 0xab44e182a314e6 0x2c542a0822d137a 0x4d422087530996 0x3532220c0110566)) (q (w 0x2d1c498850f1a9e 0x270c09a8d530882 0x8b42a08011055a 0x463a984cb137a) (w 0x28644968a1f14cd 0x4d63898aa518fe 0x1d4c26589bd0022 0x110635b87868023))) (q (q (w 0x1222008c01100cd 0x2be2244c4b10096 0x15940d384890742 0x270e28e897a9187) (w 0x1a5434d817b1309 0x23fc486890b0eea 0x25fc4b7873317c2 0x143c28e89871316)) (q (w 0x2be450cc37b1832 0x1d4c24489c31186 0x69c2b285410996 0xcfe19f824a8913) (w 0xb74244832f07e5 0x2462244c367034e 0x122624488c38a3a 0xd0c12280cd0295))))))) (q (q (q (q (q (q (w 0x69c03d83a10242 0x33615982a306ce 0xb740668a1907d9 0xacc1b381a70996) (w 0xcbc46185411386 0x33616e8489055a 0x31a439883a5183d 0x25fc4b280bb08c6)) (q (w 0x25bc122c50f0a3a 0x354c28e896d058a 0x264a066c541019a 0x1c4c09a8463034e) (w 0x4d62a086ef0dd6 0x4d4066851d12d1 0x1e4411685390022 0x1a54370401181e2))) (q (q (w 0x1ef447d87f4819b 0x146c28b8a90826b 0x4d609a806c845b 0x181a244c1df0441) (w 0x192c37247bd83be 0x4600887c69187 0x91247dc0471a41 0x146c51b4245858a)) (q (w 0x89442683389433 0xe9464b4225921a 0x896112824c874b 0x1832126c04d1805) (w 0x2c143ab460d8d62 0xd1250fc7331892 0x8d616c874f046a 0x442533c72918a9)))) (q (q (q (w 0x31d41254a73809a 0x28d4091805d049e 0xd9c2b28a3b1262 0x2ab4091424f873e) (w 0x444085802d01d2 0x246409145658642 0x52c02e856512f6 0x2d6c08980a9016a)) (q (w 0x219442688410676 0x2f8447f8909121a 0x150412782c70e72 0x93e1bd8367034e) (w 0x25bc4ba82351719 0x18bc62442358a3a 0x93e1278af88acb 0x2462498ca3b1a21))) (q (q (w 0xbc016851d021e 0x25ec699812292f7 0xc4186497b87b6 0x24c403d82d9005e) (w 0x2a0628e896e946b 0x93c159897b07d9 0x8d2556c367034e 0xacc4bd8aad0642)) (q (w 0x8d61b381a7049e 0x2a8c556c0e905bd 0x270c24a84970a1e 0xfb211ac2351387) (w 0x261a551c1a70642 0x2bf460f4ab18a3a 0x3124388898b12fe 0x25d44b3862f0b0a))))) (q (q (q (q (w 0x23bc4208b5b016a 0x2404484890310ca 0x15045518ab117c2 0x25ec11a89c30ae6) (w 0x93c15a82ad0566 0x14e43c881a706ce 0x121c65540b58022 0x93e6a98a18846b)) (q (w 0x14e6017802d1051 0xe7c0918d31049d 0x14e422d857f0a82 0x132c3a989bd0642) (w 0x354c525424f85ba 0x291c31789b68ae7 0xfc2414cd530e5e 0x132c4de8321049e))) (q (q (w 0x354c498424f8ea6 0x270e1d483a7073e 0x2ec34d86451309 0x25944c3804b0e56) (w 0x143c28e897712fe 0x161c4e18b0d0a36 0x1c343ba8d070d2a 0x242c44b85730e66)) (q (w 0x23fc482890d11e6 0x132c2bf85410502 0xe7c1d5837b0ea6 0x20a425a86e68c8b) (w 0x242c47787750d2a 0x1ccc386890d1206 0x270c32288ff1202 0xeac1cf82810ae6)))) (q (q (q (w 0x132c2bf854106f6 0x14744c546458ea6 0x270e6a98a809317 0xb6429b82350b05) (w 0x19143a984cb069e 0x93c2a089c3049e 0xc3439481fc846b 0xc8429c82d90622)) (q (w 0x1c143c4424f81ca 0x1916392859d077a 0x1c3448188ef1051 0x150414085731202) (w 0x1ec12780e50c8a 0x25ec22d83210a72 0xa8c4de82b50566 0x1d4c2bf8235055a))) (q (q (w 0x25ea127c2dd0996 0x2464612428187be 0x143c28e85c512fe 0xb6429b858308fa) (w 0xacc127834f0502 0x15fc22d82350546 0xc421efc7530996 0x25fa075c72b01d6)) (q (w 0x28d229bc50f0a3a 0xccc1ef819b07ce 0xa8c159828108b6 0x8d43a984cb0afe) (w 0x2d43c8824f1386 0x3c403380110a82 0x20c446a87f88023 0xd6c19f814e816b)))))) (q (q (q (q (q (w 0x2e9c47640f180ba 0x93e25785be846b 0x1a9443f88fd11a5 0x12c42df428188b2) (w 0xf7e0248686867f 0xa9615b82a500f5 0x1eca1f3c90d16f5 0x1bdc2f1445b8b0e)) (q (w 0x3c607883a08ae7 0x4a22bfc90d1099 0x191602e814f08ca 0x1a1e078836700e2) (w 0x5c41e1826f0495 0xd9c54547b3829e 0x2d6c11288369063 0x290451282c5044b))) (q (q (w 0x214e4328852909b 0x2f8408989090676 0x25ee05484d7029a 0x192c47989050eb1) (w 0x25ec5ad884d1076 0x2b5452082c50e66 0xdec1b38517144a 0x1e443438c1901e2)) (q (w 0x25ec5ad483b8022 0x1d6448488651082 0x2862420c2c70e72 0x734010484d97ba) (w 0x2142e980bd081e 0x36c36a86fb001a 0x1b42c98297097a 0x1e5c45a87bf1146)))) (q (q (q (w 0x220443f88eb11fa 0x7840b1869908b2 0x323c4f2877503c6 0x237c3d782fd05fe) (w 0x219442188e51216 0x151c2aa890d11e6 0x287c47688f111f2 0x291c029862f0b0a)) (q (w 0xb14399884d0f66 0x28cc4978a39136e 0x192c4208a131496 0x31fc078837b06ce) (w 0x16a441886871832 0x170422d8a9a8f2f 0x1ce45ad851b106e 0x2134163873912f6))) (q (q (w 0x1ebe63f837b17ba 0x242c4f285870b81 0x291c2c288ed121a 0x20c43d78c7f136e) (w 0xd9c07886871832 0x1ce4163822481e3 0x3c4163873912f6 0x441bd883b0f2e)) (q (w 0x2b62078c79106ce 0x83a112c62b0c5e 0x2e245ad468783ce 0x3c41f7479791f2) (w 0x48a078c79106ce 0xfa41cf83a90c8a 0xd9c00880f10642 0x16fc55340f18f22))))) (q (q (q (q (w 0x29ac07845bf8a2e 0x1916054814c81e3 0x1ebe4278903121d 0x25d23c9c7930019) (w 0x3c6078800f0a3a 0x145c54d8bdd15a9 0xe823d9c91d0a36 0x1efe19583e911f6)) (q (w 0x28bc57282c513a5 0xb743d987bf123a 0xd3c07880110996 0x156423147b38f22) (w 0x1bac389899308c7 0x1f0c03647bf8dde 0xb1423180628f87 0x109c66548318e66))) (q (q (w 0x137457689b5080a 0x23bc44b872f0b0a 0x2404482890311e6 0x2f743ad86f91456) (w 0x28942ac80bb08c6 0x20c44c98a231436 0x1ccc28d85170a1e 0x3c400887bf0f66)) (q (w 0xc841cf83e88f67 0x1ece3c8834f0f66 0x25944b685590489 0x3c43c8851d183a) (w 0xe7c1f742458f66 0x9163c8834f048a 0x91424b84930b7d 0x16642e042458022)))) (q (q (q (w 0x20a402381228b7f 0x3a44778311021e 0x284c481872b0642 0x1d6c16182c51202) (w 0x292c399870d08c6 0x290451f8bdd0b7e 0x354c4e18a3b146e 0x145c28780630ab2)) (q (w 0x29e400747b38a36 0x20a62e485fe8f7f 0x1eca418c4b100f5 0x1e4400880f1048a) (w 0x91624b877a81e3 0x10aa09fc13f18e5 0x1004214442b8802 0x10b6200842c8853))) (q (q (w 0x169a2d1c4970b45 0x126435f45a7892e 0x106e1ff841a8d7f 0x2bba2d2c4970b49) (w 0xc40fd477b96d2 0x1af624c86bc83f7 0x3b20fec03103f9 0xbc07940ed805e)) (q (w 0x3be01780ee81e7 0x12e225bc493096d 0xb402744938926 0x1460168050809f) (w 0x31b220cc3ff0831 0x12646234497892e 0x38601380e08973 0x128a071c02701c5)))))))) (q (q (q (q (q (q (q (w 0x122c25244a38916 0x108e0158422894b 0x112212c02b0849 0xfdc2084045804a) (w 0x164e24785928823 0x1a92354c4910d51 0x124435346a58922 0x174e1fe85d28d4f)) (q (w 0x7ba261c3fb0985 0x9c06f41ef8052 0x7b601481ec81bf 0x2f4a0f8c02903e1) (w 0xb3461547b3809a 0xe616c80389077 0x3372420c6131881 0x6b45ee4843898e))) (q (q (w 0x21fe1958b78909b 0x17da0f5c71d03d5 0xb645ed45f78e1e 0x225e30b8b449103) (w 0x30ea17ac7a105e9 0x124414044998932 0x1e8616c8bf68503 0x19e245ac027198d)) (q (w 0xbc2fd46799a3e 0x1e6e3cd800c8bf7 0x82006c79f0019 0x1f0403640218f52) (w 0x1b63e2806c8f3f 0x29a046c7c90119 0x1ff40de40a78f96 0x11664428458837b)))) (q (q (q (w 0x130a3d4c8910985 0x227429844c39126 0x174e45b85d28a63 0x1bea3e0c8e70df5) (w 0x243429846fb91d2 0x1f1647188c88a63 0x823e4c8e311c1 0x22cc43d402191c6)) (q (w 0x236459808c8f97 0x6f23fec903109d 0x240c3e041bd9206 0x29e47980a68f83) (w 0x20aa37dc8f30df5 0x219440d482b90ca 0x213e47e88689037 0x1e4a432c8fd119d))) (q (q (w 0x23f401b479391fa 0x1ea647e87a8806f 0x200a434c8eb10e5 0x23ac405480391d6) (w 0x130e47584c29017 0x1e6a439c8d51119 0x22ac43b479b91aa 0x21ee45588a890ef)) (q (w 0x1fea3f3c8ab0fcd 0x22ac43647fb9156 0x36455800c90db 0x1162036c8ab00d9) (w 0x215c3dc44599156 0x1eee42b87ba8f73 0x1f6a3e7c8570f9d 0x215c3f447db90ae))))) (q (q (q (q (w 0x201e42b88068fd3 0x20d2408c8571021 0xffc007483590ae 0x117622e800e87ff) (w 0x3a201c403001d 0xfd4007446788ce 0x1006200800e87eb 0x3a42bc939001d)) (q (w 0x2a14007488594d2 0x11ae49e846a801f 0x1092211c3f90845 0x1234211442587f2) (w 0x109624684248847 0x10aa246c94514d5 0x1254214442b892a 0x10b624a842c8853))) (q (q (w 0x10021fac93b07e9 0x8c42b44018066 0x215e4a18884892b 0x210a235c94508d5) (w 0x25543df48438e8a 0x22164ac8a7c8f7f 0x3a446c94d1a2d 0xd6c3d0400f92c2)) (q (w 0x32cc33281da8f43 0x1ffe3c78b2d0ffe 0x13a2448c48d00f5 0xb1417e44e987fe) (w 0x227616282fe9127 0x22a64c681cf134d 0x152c2ad87351965 0x273a455c75f0eb2)))) (q (q (q (w 0x2cb2459c9cb0cb2 0x26a45bc2c90596 0x2fca464c0490966 0x10aa467c2d9076a) (w 0x235616f85050e4e 0x2386290851f12ed 0x23844c085231521 0x144c291897e91c7)) (q (w 0x23945c5897691cb 0x239e57f884491cb 0x23a6162889d05c6 0x2bc456085151301) (w 0x23c62908bca91d7 0x145444648f3800a 0x7f247ecbcb11f7 0xb6418683110e52))) (q (q (w 0xab419583e89203 0x2f5c07289009207 0xc8448183e90546 0x2cba480c39f069e) (w 0x1e8c456490b90ae 0x149c2c98087121b 0xf341e5875b02b6 0x2e9c5918b551a0e)) (q (w 0x1ccc47688f911de 0x42410b810a923b 0xa1c3278bc0842f 0x24f638184e49273) (w 0x2cba4a2c16f01e5 0x27224bac9c11376 0x18124bdcacd0c56 0xbf24c0c7210d6e)))))) (q (q (q (q (q (w 0x1c416049bd8e32 0x17bc24184189387 0x6fc10744198be2 0xa3436a49c983c2) (w 0x27960e58ce693a7 0x1dd2113c227165d 0x2e9c3ba4a2f996a 0x28ee14483ca946b)) (q (w 0x30ca520c6950c0d 0x208411749df93be 0x170c0024a69801a 0x161c20f82de94d7) (w 0x1414019840294f3 0x44c3224a7d85be 0x216c57f8b708227 0x1a543de46459476))) (q (q (w 0x1dd23dec7751126 0x1c141774a81972e 0x2a6e6498066950b 0x90a551c6fd0c0d) (w 0x183a553c28b00aa 0x84a558c727084e 0x2f02318c0430c62 0x301a56ac5890b1a)) (q (w 0x5e429f4aef86d2 0x17243004af982e2 0x2bf638e81e70c2e 0x2c3638a869b0ee9) (w 0x1c223f6c7170fd9 0x17d40fe47098806 0x170e24d85c2962b 0x7ea5a2c26b0d79)))) (q (q (q (w 0x109c1e4860504ea 0x182c13a86be968f 0x1cfc58646bf8c0a 0x2de613981fc96d3) (w 0x269219ac3350d9d 0x1af20c4c1890306 0x72c2f14b7b8c82 0x1cfc1c187ec9717)) (q (w 0x172430b85e2971b 0xe2c1c6879e973b 0x2f6e3e2883c97a7 0x2f8a5f9cbd50799) (w 0x1a142ab4be3838e 0x2d6c1c18bf297ef 0xfb41d48bd697f3 0x2f541704c2587e6))) (q (q (w 0x30ee18c82e89857 0xe5c3bb4c4186ca 0x1a6432686ce988f 0x19342e585e298ab) (w 0x1a6c38a877298d3 0x31d61d48c4a98db 0x30925c7cb8f0799 0xe0c5b44c2586d2)) (q (w 0x31fe32d8cb296d3 0x31a42f5840d006d 0xe5434f87749957 0xff41f34cc78e7e) (w 0x123c3b94ccb87f6 0x56c3bb4cdd8922 0x58c6234d1182b2 0x228c2c94c478e7e))))) (q (q (q (q (w 0x345e34487689a27 0xdfe141837f0795 0x30ea5a3c727168d 0xb546204c3b85aa) (w 0x82c2ef86ce9883 0x177e142825f04c6 0x1b4a68fc68915b1 0x285a690c48b0922)) (q (w 0x28ea693cccb059a 0x541084d318706 0x61c1e64d378416 0x34fe28e8bca9a77) (w 0x178a675c37b19d5 0x22dc6594d418386 0xe6c1cc8cc29a87 0x352638989f29a8f))) (q (q (w 0x27aa54dca9b0fc1 0x347a6a5c9ef0cfe 0x19fc2ab4d1f8d0a 0x353e14582129a9b) (w 0x1cba6a9cd4d0f7d 0xa541e54d558dda 0x356634a817a9aaf 0xda6adcd3f0235)) (q (w 0x31a4655865b8cb6 0x35760f882109957 0x357e10981b50421 0x6fe0df81e10415) (w 0x6fc596803d1141 0xfcc63a83ec9143 0x1c9c3f84c758632 0x358611889b08fe3)))) (q (q (q (w 0x2f026b1cb330795 0x35965548a7712a6 0x35026b3c51d0235 0x32244954d418b9a) (w 0x155432f87569ad3 0x157e441855e9ad7 0x2342441c5231519 0xa7a22cc66f08b2)) (q (w 0xe4c3ba429f9066 0x35b61c18d068cdf 0xf2a6b7c2cd191d 0x3c26b8c2830716) (w 0x17345964d73856a 0xb3464c4d759966 0x35de2e585e09933 0xcea6bcc2590501))) (q (q (w 0x1ce45bf415582aa 0x98412c820a9af7 0xe040aa83cc9afb 0xfcc1598c1882ab) (w 0x172c5c54d7f87da 0x360e35886de9b03 0xe3e1c8838f0f3d 0xbb25cfc295173d)) (q (w 0xd846bf4d8585aa 0x4743f488869aff 0x1fa619c833b0c76 0xfca6c3c6671715) (w 0xb826c4c2b506c2 0x73c3ac8d8b96ba 0x241c3ac4d8d8cb2 0x361c3338d8f964e))))))) (q (q (q (q (q (q (w 0x364e1b383ee9b23 0x79c1084d95856a 0x2ece5d986ce9b2f 0x2ee43af4d99987e) (w 0x366e2cc8b869773 0x3146774d9d8e46 0x104442787b49b3f 0x5c2908517008a)) (q (w 0xb443c944398872 0x19746734da1859e 0x2ed26d1c1cb051a 0x2c6a6d2c72b01d2) (w 0xc4a25fc4bf0982 0x3602260c2d5063a 0x7e46304d818caa 0xc84091830f0622))) (q (q (w 0x369e379877498c3 0x17026d4c0b105c5 0x20c26d5c5610b2e 0x20c62e085c70b3a) (w 0x13926d6c41b09c5 0x1c1c6d7c56f0186 0x302e60582e29b63 0x17f40f28b730845)) (q (w 0x21a46594b738bfe 0xb6460b4db38846 0x36d61aa82e8982f 0xcd42f04db785ae) (w 0xb141c482fe9b73 0xaf615e8c589b77 0x8da62cc1d905c9 0x21c4211423784da)))) (q (q (q (w 0x1f5c0704dbd8f26 0xc0417e879b02c2 0x36fe0c083cc8f37 0x28b26e0c6fb1209) (w 0x17ca6e1ca130e72 0x1c1c27245f387fe 0x205e40b83d29b8b 0x371e068858711a9)) (q (w 0x106a6e4c3ff19b1 0x120420d4dcb9802 0x15b43b34dcd89ca 0x230440d86309b9f) (w 0x37460e785e68c63 0xfca6e9c7430ec9 0x159c3b34dd58572 0xb145b04dd78e8a))) (q (q (w 0x376e32e86ce9bb3 0x2e726eecbd505c5 0x1cf43b94b9d839e 0x37862b384e49bbf) (w 0xb7a6f1c27b0431 0x3041754de581a2 0x37a639e8bc09bcf 0x2c343bc873b15a9)) (q (w 0x13142714deb8d36 0x84401a810e9bdb 0x19363268c7e9bdf 0x31fe1c5828707a1) (w 0x43a6f4c73b1bd1 0x5e40754df181e6 0xb7c2838cfb0e0e 0x2c3437885fc9be7))))) (q (q (q (q (w 0x37de0bb80ec9beb 0x14026fcc4810839 0x18326fbc5071bee 0x10142f0460d8e42) (w 0x37f60628cd89bf7 0x37fe61f838916b1 0x3302700c01d0f99 0x3722660c7170d36)) (q (w 0x1a6c65f4dc9818a 0xf02701c6110e2a 0x1414189827302f2 0x306e60d8c3e9c0b) (w 0x341a703c4c515d5 0x1a645e04e09974e 0x1cd43ac4e0b8d3e 0xa1c49c8bc11c1b))) (q (q (w 0x38363278e0c9273 0x383e1c5838d1781 0x384631381cf0415 0x1d5a709c6531965) (w 0x1d7a70ac5e10de2 0x15cc1704cc5998a 0x386637885e09c2f 0x386e149818b07a5)) (q (w 0x341a70ec18b1781 0x80417045ad8b5a 0x150c6594e1f85fa 0x38863ad875908ee) (w 0x150c711c7370eb5 0x389e06184ea9c4b 0x77c34a8a811125 0x2a0638c860b0c0a)))) (q (q (q (w 0x2e244258e1f0795 0x36e270fc2c51646 0x31c5df4db98cb2 0x1dd45cb8302977f) (w 0x3b40ba8788972f 0x166428082df0e06 0x34420f85069c53 0x2cf45a183010c02)) (q (w 0x78c0f08b2e9c57 0x27643338a429c5b 0x1cd432b87589c5f 0x38c615886e08caf) (w 0x38ce387861f0e5d 0x2a2a71ac4271b49 0x21436a4e37833e 0x19dc6e94e398106))) (q (q (w 0x38ee1e48a3e9ba7 0x182a71ec6ab0c0d 0x73c2f54e3f8e4e 0x390e0e28b2c9c83) (w 0x391617086f70bcd 0x1e4c723c0ab05c5 0x39260e281d9116e 0x18ac0e78c7b0e5d)) (q (w 0x2ff2725c6ed0dee 0x144c2124bfd8e42 0xc8c18744258876 0x391a21dc1f70e52) (w 0x1c8c2804e4d916e 0x202c3cf4e4f8b32 0x178c23984109ca3 0x5a415e4e538bce)))))) (q (q (q (q (q (w 0x7dc1108111021a 0x3940874e558646 0x109c6cd4e578646 0x2ffe1918bfe9cb3) (w 0xb8272dc4270bc9 0x2c1461f4e5d984e 0x1e3c43384109cbf 0x219e3948c608f1f)) (q (w 0x1d642a5855b1c25 0x1bcc1648c27165a 0xb9c17080ab016e 0x152e2a58e2298c3) (w 0x43a709ce3b146d 0x2f9a684c0471a12 0x1a6c2ff4e23999e 0x35d62e58d749c77))) (q (q (w 0x398639a86530eb1 0xb6e23582db0e11 0x398e4eb81c71369 0x1eb2186c3150619) (w 0x10045ca431585ae 0x2e563998cf28f5b 0x2cba732c051021d 0xf1c19c81b704a6)) (q (w 0x12c11143c78316 0x39a65aa8be69ccf 0xbc2735c36d00cd 0x2d546bd4e6d86da) (w 0x172430885e29cdf 0x330c2c687769ce3 0x39c26a3c7191a8e 0xe7c1f54e738cb2)))) (q (q (q (w 0xb401882209ceb 0x39de1ff84e28443 0x39e652e829113d9 0x39ee52b829113d1) (w 0x1dd273ec35705d5 0x39fe38a838b0d46 0x109c0bd88390a01 0x3a060b480ee9073)) (q (w 0x30fa741c2b91ccd 0x191c1a54e858cc2 0x19646c78e729d0f 0xbc01883129d13) (w 0x37366e684e69d17 0x1784746c8bf0ebd 0x139c27284050a82 0x7545e48e709d1f))) (q (q (w 0x1ccc3b94bc98cba 0xc4c0ba830e9d23 0x101c2058b1a9d27 0x39a67348988880f) (w 0x108630a85c90841 0x3a5617482d717d5 0x39c267cc36919f1 0x140274bc1d50cba)) (q (w 0xda44ea4e998e0e 0xdac2bc876a9d37 0x7cc1d8830e8af3 0x3ac03d4e9d85b2) (w 0xcc21440eb8246 0x32d665a86cc8853 0x196432e8e9b141d 0x162c2c48db29d37))))) (q (q (q (w 0xe7c16c830e8b17 0x5e429d85a49b67 0x172430a85e29d3f 0x36be37f8dae9d43) (w 0x102e20581d90bcd 0x3a8e03880471be1 0x138a5aecb5d0ebd 0x22fc3ae4dfb9bf6)) (q (w 0x2cfe59f88929d4b 0x139a753c67d0ec9 0x4c3e64ea9882a 0x3ab604780509d57) (w 0x169a40cc81905c1 0x9dc3244eaf8a66 0x10aa137c6fd04de 0xcc216442b8066))) (q (w 0x347e68f8d4a885b 0x19a6a5c0c11795 0x1cac6534eb197ee 0x185630a8826994f) (w 0x413c2c71b51 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(2,1835104),(6,14942159955973048942596),(7,2064508),(8,995364242830393397),(16,128450877253388956818538501),(27,14499618272979467206722),(28,9224218816401341014189),(29,3514653),(34,9740205143287027277828),(39,92369178460297),(40,109962438246537),(49,1277980),(51,1409068),(54,14942214005766452543494),(70,129660245848911147956273160),(83,127242468005662085500534803),(90,2498849),(102,132506990280815),(111,10256632915856673923090),(112,10256777031044749778962),(113,10256777044239291965458),(117,4361228154418754740303500282036358),(118,100066162573463),(119,117658348617879),(120,435807185773713844138603446325),(121,117659959279767),(128,55617081717386495095152791),(131,7932928714642595979400),(137,8117414157133614899221),(141,1736788),(145,7600927858112060326022),(154,10662569380665836568582),(159,121506639339669),(160,851279296425296021),(162,208915733127260),(164,7748452461880267167281655739007094),(170,96725650673923516201844767),(189,130857387614409),(196,1008892082800304153),(222,126034132481866612198375459),(223,89464347821974261319671843),(245,108203030288100962167349295),(246,10846928735012546469922),(247,10847144907794660253730),(248,10847144912193109418018),(253,100067236446375),(254,126455515512999),(267,6235751686022798426260),(272,101166882300039),(274,131956697014313),(275,106179065807071620372715647736749119029252),(278,15034024021),(280,16980418733),(282,3137913),(283,128654404575399),(288,3416421),(290,139653010940059),(294,8892235968219786322073),(295,8892344075504718520480),(311,1112518866104737967),(320,277332120402588647808542720046),(335,122105640140007374858846224),(338,8892258482369632387206),(350,8892258482369363951750),(365,619044377214654560521313239220),(367,122060220711062),(378,1026937276763521160),(379,3318039),(380,1139548160852983981),(390,855785096552431766),(394,9224227823600461521050),(410,13171484235866900856880),(411,1139536611886137388),(415,8302034753246343725201),(417,855787295844155546),(420,127008023060519),(447,1441187618846269481),(455,119686534117683002794442758),(462,2555776748051376657561661292544006),(464,7600927858112328761478),(465,120960709206164),(466,106115691405438),(478,9408668240540568117398),(483,1924905699427054138844654218362020541764606029068599607300),(484,127008023060646),(495,596747853952022052270171693201),(499,15237560108916392214578),(506,67),(511,1613958),(512,199),(513,1728646),(515,17614319690372887953074616393892249606),(517,107598235323386771469148165),(520,11953868503918762827780),(524,15369666760),(525,125358017413317),(526,125358554316997),(528,108203214751036999385817126),(529,179226167279687),(530,812187197062890231090507186184),(532,14362935495),(533,15436677319),(534,15436792007),(540,436890949927436297),(541,8523251546600273944729),(544,9408965512754416640190),(552,2080887),(556,2271899778577775274351287710793772),(557,15238014977428169867326),(558,1679494),(561,4612235504314728464413),(562,1794182),(563,1925254),(565,128657491853447),(580,828759099801927719),(582,207),(585,1080978823225868432),(586,7),(587,1004400035360940166),(588,628949106676212739968446455986),(593,12396716473473078755400),(594,12396644407632368042000),(603,1008921229187940496),(604,1076457628526428294),(607,2150150844642001512495152994762756),(608,9076622342513851834518),(609,14647120165776485146642),(628,990909030103941254),(632,468404601373360148),(641,1013416031379726471),(644,117660227117114),(663,75564800543959785789448349),(664,124826092304153396034289690),(666,1108007019066613958),(667,14362542165),(668,64079857652130375701569671),(677,208915598630941),(678,3416365),(683,1966192),(686,106115422945461),(687,2150173130585465956269840052797468),(690,206716709773353),(697,13134568226422339821604),(700,1139540461855711389),(701,11400556238304780271652),(703,3383611),(706,206716105793577),(709,2576128492272047002810899038265410),(713,12913153249393756520478),(721,1008928926708973726),(722,1144037465621479582),(723,1144036915530088606),(726,945824578021020791015201030177),(735,1148541614803312800),(737,1013431976714305617),(745,14905446649199623692322),(751,7464659628803063442917434270801961),(754,1085491218744918152),(761,15839568006),(763,25233776741),(765,510089633793177606081817534608),(774,1148550411634393254),(778,13134568225872584286281),(792,107900798693555476030062617),(802,2398355981899552628777),(806,119687825596956837415600194),(811,208915598762029),(813,973055027054580654505458253890),(822,833258850064269364),(823,115457101795695841518247991),(828,8892326058906380476592),(835,89464348038150891455676424),(846,846776247694729369),(850,13503521126143666995246),(851,13503584177088541573166),(852,13503584176538450182190),(860,11437841596249796960306),(862,1080995317913796782),(863,9372054006909886062790),(893,15532708014095745040434),(900,137455463710854),(938,3088741),(956,1720444884026638398),(957,15034138836),(965,140203706269886),(966,7416419872882147139734),(967,1703910595355922394415119149875204),(968,1572928),(969,14499438098204019703812),(970,9335137992515777699993),(971,207261901692948),(972,12986944727088527310875),(973,3456776133339972999802994985281808532812906500),(974,14794766178158820032578),(975,14610172612439680614406),(976,619032286222306828269533659270),(977,15089787958356128956422),(978,2398315446753187594260),(979,93394131737694472273362980),(980,14499546213186808733714),(981,3481897),(982,135255433863337),(983,3137851),(984,3547417),(985,905323042246541465),(987,3252489),(988,3350793),(989,3350797),(990,63476924954843184429500549613606068277),(991,1867876),(992,15385134061506068627506),(993,14794640053176776130566),(994,3481959),(995,1638485),(996,3481969),(997,3514697),(998,1703885825068828578298268649308164),(999,3350805),(1000,3186967),(1002,1013430876196380832),(1004,1139516820946329778),(1005,3350807),(1006,16020111928430140967780360),(1007,1711436586065731685),(1008,1474612),(1009,1441256888481480736),(1011,3318043),(1012,28683330126454147512456834814838538996538088325138),(1013,3416349),(1014,14093884496543493054526),(1015,954858789118541908),(1016,8523395679382683590806),(1017,3547421),(1021,3318049),(1022,3416379),(1023,11419197076555677939049360733958707010131013451780),(1024,3219749),(1025,3252517),(1027,3350821),(1029,3252519),(1030,21542912104),(1032,3350823),(1035,31434469602905265302405128),(1036,163281033904164),(1037,3547433),(1038,37783433354926297895436300),(1039,1139536614101950637),(1041,35667481097691519665963040),(1042,1148539965200285846),(1043,1387141124380139545),(1044,108203214782563847118823462),(1045,3547437),(1046,2271823009066154195719340926566406),(1048,631417430230392507557668454534),(1050,3350833),(1052,7748489604917665637606061497073782),(1053,1396185707433091094),(1056,1603340847884836900),(1057,1139532766214004890),(1059,3449143),(1061,3547447),(1062,8892344074403931758745),(1063,3219781),(1065,3547451),(1066,720660063086346249),(1067,79),(1073,7600927850414539522182),(1074,3219821),(1075,571990564950823309456392192134),(1076,3252551),(1077,3252549),(1078,3318085),(1081,3285329),(1082,1876102),(1083,3318087),(1085,3318111),(1086,1711436585125978141),(1087,8892199942721033724057),(1088,57430913249740898260172950),(1089,116561655005209),(1090,1884262),(1091,15053020595190753755202),(1094,1753174),(1096,95668115996806),(1097,11437512784544503603238),(1098,3416405),(1099,33249445000048514215288873),(1100,88521223381088),(1101,3383639),(1102,11437512784544503603222),(1103,1376296),(1104,540417582215828345356596821566431277760518),(1108,8412471988114417819676),(1109,119697676230353639839383581),(1112,3514721),(1113,8855464068462991482920),(1114,1582191373794443236556237485244420),(1115,14647012061241271173124),(1116,2941285),(1117,869295345141883030),(1118,3449189),(1119,3121509),(1121,1085498366040080493),(1123,3137895),(1124,72845197015620544632070284),(1126,4989982849411836513297456413409414),(1127,1148520721598988442),(1130,8191322758109069492358),(1133,3137905),(1136,13423018081),(1137,15034024088),(1138,14362935448),(1139,2548021),(1140,4353710854812477866004),(1141,15034138776),(1144,1245281),(1145,1835160),(1149,1753113),(1150,1753240),(1152,510089633756279616533794332806),(1153,58337681405925716353351833),(1157,163421989087109479419942584324),(1158,12949965645805820968966),(1166,513166913346801671765374270730758477168646),(1176,837765198806908986),(1180,4237311747681449916591401668566314033388584966),(1182,138003474981012),(1186,117659959255191),(1188,1031445275242733716),(1191,1013428126947205273),(1210,3407558715987607596069618431606788),(1213,1026943871617933408),(1216,140203505017030),(1221,139648178307157),(1229,7859033637662579933320),(1246,11437553316941149913126),(1249,8855234388183685071007),(1252,89464347821972611783745544),(1257,111225344855152482161369129),(1261,111225861386506744800010320),(1263,7748509409842637017749634058502195),(1266,32644797613767974040477737),(1277,77078097640791172657332374),(1280,257522057164172478927826354196),(1283,15369674953),(1292,109963645722682),(1295,572025879401398364),(1303,7748489604917038250108489502212158),(1304,945856013413118532549874761846),(1306,15237582629114894729278),(1309,1441187619047579689),(1312,135255433724015),(1319,1108007568553697430),(1321,117659958681654),(1324,1139548159443689629),(1327,109962438172777),(1329,9371810715761507786807),(1331,130857387352233),(1332,2150098839976533167854894152990724),(1333,999920077515260000),(1335,1139528917520195732),(1337,7416419872882147139732),(1338,1139528917520195737),(1340,118207567093831),(1342,135254830145686),(1344,609136322099972517501237387317),(1346,138001327235220),(1347,121509793833158),(1349,7121289985950198530201),(1357,1387207652819820585),(1359,206716105793639),(1361,138004683088038),(1362,14362787959),(1363,90673421170501635002310673),(1366,999917328065290393),(1368,1071983719337238694),(1381,74355948497810652570968233),(1386,21103644608692609047026881621257224198),(1395,1441214007528112173),(1396,131956832239721),(1397,1031445275242807497),(1398,1080990366620786742),(1399,1139543211641413805),(1400,14362542177),(1401,15034138824),(1402,117661166739542),(1403,7261870196599025378302320429162537),(1404,9224362949183414984863),(1405,8301962670360853979270),(1406,13208332683067693391913),(1407,3416373),(1408,3088693),(1409,13489995910),(1410,3121529),(1411,25569443944),(1412,563017031550337128),(1413,93696104843582412627001375),(1414,14093884496544566927422),(1415,208915598770235),(1416,3449141),(1417,1876077),(1418,95668787273831),(1419,1139548160517480629),(1420,1139548160517742805),(1421,2150158270771006118228631549427716),(1422,864796144299327633),(1423,16980517093),(1424,11437661434119002185778),(1425,3547457),(1426,169328482099220),(1427,3481957),(1428,196266382737444),(1429,11400574283493642354724),(1430,14647012050793696116740),(1431,1582191371073917402547305542893572),(1432,846776247694631065),(1433,3088705),(1434,207262304419872),(1435,824258249557745812),(1436,1139511872942653613),(1437,1638472),(1438,3383607),(1439,35665710034614559919357984),(1440,11843341154166113714214),(1441,3383655),(1442,1080995317913796785),(1443,1040449724912943272),(1444,60453080175277036731432984),(1445,7121298999747328475305),(1446,3088695),(1447,959366238378991769),(1448,117110270763161),(1449,828761849185149081),(1450,3416445),(1451,3121473),(1452,209461327675424),(1453,169328750534676),(1454,169882935984220),(1455,1148555359906439351),(1456,1387164214124494889),(1457,6789194545579406074001),(1458,16175112365),(1459,1603338098971279396),(1460,14093884491596093202491),(1461,8301962680807086891142),(1462,1387164214124494893),(1463,11437445230550093045801),(1464,1387137825644060713),(1465,32702415028987189600061777988242621852080230498310),(1466,846776247090618516),(1467,886458763938104537794700689430),(1468,126456656363687),(1469,1080995318115123374),(1470,8301962670360853946502),(1471,1711436586065502237),(1472,117661166641224),(1473,3121467),(1474,37783433399989785114329138),(1475,1108007568553976006),(1476,3547445),(1477,107598382910851810972770345),(1478,14093884482798926438459),(1479,210560839303200),(1480,886400735498763035597200613417),(1481,139104999669869),(1482,1711437685778554909),(1483,314473646569911867457222787094),(1484,1108007568553975958),(1485,11843381719552337100862),(1486,13134568225872584024105),(1487,11806425149668885504025),(1488,3449209),(1489,1139545959749345458),(1490,103366442541237),(1491,3383679),(1492,116010826244244),(1493,990909028359381140),(1494,9335011874132884627609),(1495,1139513522411446450),(1496,1139513522411462837),(1497,14056927951404959334448),(1498,1108003720128938134),(1499,1490998),(1500,4612172457769041264672),(1501,1139534415078768788),(1502,1139548158973935773),(1503,1013427028241064093),(1504,2150158270771006118235229424582662),(1505,115457101795695840444506167),(1506,122610177507483),(1507,1387138925356941332),(1508,34155954888285161131450388),(1509,1245208),(1510,945824577910340329871881256999),(1511,833265447134036008),(1512,1085498366040219817),(1513,119688341966159519812812806),(1514,2629941),(1515,7600927850414807957638),(1516,7859141737247776358536),(1517,2941237),(1518,1085491220020011168),(1519,23958831208),(1520,208915598639163),(1521,1026915276597567525),(1522,531481934996832288),(1523,1711437685778587693),(1524,8301904129062719373448),(1525,1523770),(1526,8412440461270913384512),(1527,1040449725517078678),(1528,129757741752521),(1529,169878909075488),(1530,1031441426146705544),(1531,139104127131760),(1532,4685765761137155244052),(1533,140204713017564),(1534,1148557009375518910),(1535,1040432130579177608),(1536,139104999809221),(1537,1085468676877262984),(1538,1139543210835943593),(1539,1139543211641372845),(1540,176475173322772),(1541,531481934191542292),(1542,1387138925357015081),(1543,1148536116775272598),(1544,8301863581822666064008),(1545,1139509673381888052),(1546,8892159402078050238600),(1547,9076667381809868628118),(1548,9408767325230800699526),(1549,210565000568940),(1550,15033630805),(1551,1148555359034204350),(1552,4353900032388328095780),(1553,9408767324131020636294),(1554,626459926679384547901702406278),(1555,208915598639155),(1556,109962437763112),(1557,176475173437476),(1558,3449173),(1559,62870636635070971071570060),(1560,31435797993673398306619428),(1561,1720444882952634419),(1562,11585127269531094761514),(1563,13134581738870691110980),(1564,886458764565334368698143006761),(1565,106115490046133),(1566,169883070341212),(1567,208915733127276),(1568,139101174423733),(1569,169328750534692),(1570,74357461270451130153230489),(1571,14093884494341919203351),(1572,25233973352),(1573,8892258491165993844870),(1574,905324691983769753),(1575,905329639786094745),(1576,1085478024068276377),(1577,1148550411634475184),(1578,111225861386506195044180016),(1579,9076838533990012346537),(1580,11363649242107861958661),(1581,3137845),(1582,120960977641668),(1583,1441221704109449264),(1584,63144577091456966753701091441725644806),(1585,9298154428528259072029),(1586,1139543212849717456),(1587,1148557009375551696),(1588,13134590746069945851940),(1589,1139548159443738805),(1590,14093884496544566927454),(1591,207266331443308),(1592,869299193029795985),(1593,121506639347867),(1594,596749365736553435703169777798),(1595,9224241334949502181530),(1596,1387155418031357977),(1597,207261499015204),(1598,89464311009554755215458312),(1599,11806488226453558517792),(1600,89464311135655545251635236),(1601,208915598770275),(1602,114861087508179586827198500),(1603,135803914608742),(1604,1396180759362289671),(1605,4612172442925231693872),(1606,208922041360506),(1607,11437445230550093021225),(1608,74356870835014338048475289),(1609,1387141124380270633),(1610,940942028867007175288410570788),(1611,2080894),(1612,11437512782895236112425),(1613,1085497266528592041),(1614,16980598910),(1615,74356870862035935812722841),(1616,74356870862036485904154777),(1617,1441214007527940128),(1618,107598567396306945705582628),(1619,968389381894627481),(1620,1130521717259034777),(1621,65305546110558776927524043133746167844),(1622,11363649243207575085076),(1623,2924841),(1624,1441187619047448601),(1625,14610298737421724516418),(1626,7464535870465914864165530463174736),(1627,74357461157846844609806505),(1628,122610177753243),(1629,138003474981060),(1630,7859159753297432559769),(1631,108203214782563847118823494),(1632,886403455692537632955302600777),(1633,14462598659850004201478),(1634,37783101313563760603562032),(1635,14093884494345543311407),(1636,169328482099236),(1637,1860053724232704050),(1638,842274297536200861),(1639,14056905430107817787428),(1640,37782916828106975730884644),(1641,9261121310098747441318),(1642,828762948562706601),(1643,869295895300251796),(1644,959374485118951572),(1645,7859258841836291260553),(1646,1720444884832141391),(1647,1139527817807241364),(1648,135804451725508),(1649,11437512780696078565398),(1650,1139548159443697773),(1651,32644797613767974040444964),(1652,1108012515214614567),(1653,9076622340863509913639),(1654,89464680070535919931039752),(1655,102816485318804),(1656,869298094323605652),(1657,1711436586065600541),(1658,1711436584387567645),(1659,2941225),(1660,9334921800491069710505),(1661,628947897159989211547749826710),(1662,1139546511585804493),(1663,140203907670214),(1664,69822882502625414641688729),(1665,93696104730988573316489263),(1666,66497856833785376866992273),(1667,14093884498194169839678),(1668,472948712347018595385086255249),(1669,8892235968219517862033),(1670,1108018014987870374),(1671,1108003719926767639),(1672,14093884496544901898271),(1673,14462679751585358856222),(1674,69823399006948180688961560),(1675,9335178527112722612397),(1676,100615582834774),(1677,7261394823392441142182530987114519),(1678,1835093),(1679,1139541005369638956),(1680,1657386792259280944),(1681,109964048375872),(1682,109961364021272),(1683,15237830327094399754299),(1684,1026913077574344741),(1685,117660629770304),(1686,126457260343401),(1687,230905831440476),(1688,11806488200064876781609),(1689,15101190304),(1690,169334790332466),(1691,10920940892388331929605),(1692,1040453574143320214),(1693,1441205211435089949),(1694,37782916828106975730901028),(1695,1245269),(1696,13134568226422339739683),(1697,2150158270771006118239079124484100),(1698,208922041376893),(1699,65139919988403118505392991128179048454),(1700,100067638698036),(1701,99516339626008),(1702,139104127590512),(1703,89464347776934416151093256),(1704,1387155418434150429),(1705,139104126632036),(1706,25233784931),(1707,1441214007528112169),(1708,127008023060591),(1709,1736856),(1710,49187399129987718660769329979488223240),(1711,10920940892388331905032),(1712,1139536611080765480),(1713,207262304419888),(1714,564532698138107373520033136656),(1715,1736729),(1716,1396215947962236935),(1717,14020088513050473832525),(1718,115457101809206639326666811),(1719,11437445230550361497641),(1720,1441221704109383721),(1721,4888538611627161988944772733599797),(1722,2048768509300306193827614299308036),(1723,13134568228071808999492),(1724,277332120402588647808542720049),(1725,1711436583582261277),(1726,10920972448372451778596),(1727,631411686836526067901787275398),(1728,13134563722822712401961),(1729,1148550411970207952),(1730,101167352160404),(1731,107599010100150317097525289),(1732,8892199939423304261792),(1733,209460522270756),(1734,37783433377473433627410473),(1735,196271215165548),(1736,37783433336941040000933929),(1737,7121298993149721706653),(1738,8892199942721302167709),(1739,89464348038150891925479432),(1740,38388006967750141965828144),(1741,9408947486809692741830),(1742,1148541614467752134),(1743,959369537115234457),(1744,14499438109751106387972),(1745,4169428086949006385193),(1746,968391031162069145),(1747,14093884494345342009395),(1749,1148541614736187552),(1750,8412706206641659936968),(1751,1112512817314111641),(1752,1013427026160492697),(1753,9076667381809868628134),(1754,842274297536200877),(1755,102816686710957),(1756,309519166034501308108228821040),(1757,93696437024588977114882070),(1758,212947450041573385342862540804),(1759,1441205211435089951),(1760,14056968488198980911154),(1761,1135009372893569078),(1762,120960574709908),(1763,7933045817577011142679),(1764,959367887847628934),(1765,1139548159980667077),(1766,1026937827123331220),(1767,1139548159779446972),(1768,107598235323386771133603881),(1769,139104396075196),(1770,7121289990348245041297),(1771,139102919499964),(1772,1387164214258737193),(1773,111225344864159682825420845),(1774,176475173437460),(1775,14093884494345342271579),(1776,1139531116543885460),(1777,828755251309903921),(1778,122060220710935),(1779,6936804533563976556697),(1780,2576170576490284032236265043787782),(1781,4259615215139179625607818890244983145778774022),(1782,120960709206212),(1783,6004048852978029629298393301196838),(1784,64684320570944889677881480),(1785,5152341173534631620999168325509270),(1786,63477898215840277688793395428265082942),(1787,9076766473646994014360),(1788,125359158362309),(1789,881479806750528351035410128994),(1790,959374485118951577),(1791,4686036004053637849120),(1792,1703893262380692226441883934670854),(1793,13208440776058035019846),(1794,345767762913781922678976229590952259764374),(1795,1031445275377049801),(1796,15237582630764162039870),(1797,21103786620220644551435978661649580038),(1798,208915598811243),(1799,21103644591356310488466182758950109190),(1800,89464680070535919931039782),(1801,8523233522849740816442),(1802,940942028867007175288410570820),(1803,107605761626497342771732516),(1804,13134635782615975370820),(1805,1441205211434917905),(1806,144295842289536806560234485344763241545734),(1807,130870573697653067947089961),(1808,980563363679120083354257047618),(1809,314474552895314696800511041572),(1810,208915598680155),(1811,990909029164490905),(1812,77078097811945001934307480),(1813,562187348275498763073344709732034985476134),(1814,12961311734122568021084135179107221508),(1815,8412553061708635938874),(1816,1085498367919104169),(1817,25233776681),(1818,8523364153085176242329),(1819,7121289985950198505625),(1820,13577312604388730216457),(1821,886403455877045606638934573094),(1822,1108018015256764582),(1823,127008023036070),(1824,107598382910851808959569961),(1825,982954919004746136508650536964),(1826,107605761608481292780216356),(1827,1387137825643929619),(1828,8053089726611606117099180201844742),(1829,55531981414441),(1830,983017480915911189170462179332),(1831,1148541614467727558),(1832,10883930309550351187974),(1833,7221340035481249591025551764914180),(1834,4888632705044634397535130746945670),(1835,6752269527286323290248),(1836,77078097838972098397774025),(1837,8892371098751414640776),(1838,14020912673430140526628),(1839,207266465685612),(1840,208915598762085),(1841,6715389554328785559589),(1842,60453080139243292447654032),(1843,905324691983769745),(1844,126039814538455210204176408),(1845,103915996815404),(1846,828761848849604756),(1847,1878069769794969629),(1848,13134590746619634556964),(1849,13134644792563942072356),(1850,7121289991998519304368),(1851,120960574963846),(1852,8486367059600433004593),(1853,7896071249241727221809),(1854,6899911045416557453460),(1855,14093884496543895527471),(1856,117658549944471),(1857,905329640322965649),(1858,1711437685778685997),(1859,75566682328031935172329626),(1860,4612235519711247114276),(1861,1107986675685277831),(1862,196271215050844),(1863,527425930801901020290755633250),(1864,14093884498194169970782),(1865,9076626847213796245663),(1866,103366442524730),(1867,13134590743870720876589),(1868,1108007568553853107),(1869,58337644476375782539436084),(1870,9076640358562769789097),(1871,1144037465621422271),(1872,13134568225872584187940),(1873,64684320570949837614424209),(1874,1607853794636169308),(1875,1139548160450330797),(1876,1031441426750709908),(1877,1703885825068828578298268649332742),(1878,109962438385801),(1879,1144036915731415198),(1880,139104126631980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33026d4c7130e5d 0x3a2c4664cc18c22 0x25d648f8974919b 0x1e3a25fc3fb097d) (w 0x123c2c5478f87ee 0x2b562478ad48b17 0x2bda418cd331061 0xa47164af78e3a)) (q (w 0x382e2488e0a9a67 0x177a203c3f7080d 0x1c9c41c45df8c4e 0x24e614c89389073) (w 0x1a3634684610d25 0x1a4e01880330c11 0x2eea716c7290f59 0x1cac6224bbb898a))) (q (q (w 0x162e1fc858a988b 0xd2a759c2d5176d 0x52a3a7c74f0c86 0x1c646dd414b82e6) (w 0x36ee6198c8e82e7 0xc4209ac1350319 0x1ee443c4eb58642 0x7045964eb7808a)) (q (w 0x30473e4eb9839a 0x2b741c48a269cfb 0x1f0c3eb80e29d77 0x3af61c48bb681c7) (w 0x1dca75fc06d11ad 0x1daa760c77704c6 0x72c40e4ec38cee 0x2c9c4204ec58cce)))) (q (q (q (w 0x36b62628dac9d8f 0x1612764c69b0669 0x22f45d085e30dda 0x1440844ecb8c5e) (w 0x3b3e05b88b69d9b 0xb9c170829317a6 0xbaa768c3d3079a 0x309c1714ed385ae)) (q (w 0x26f276acaff16aa 0x121c3b34ed78726 0x60c3d24ed98eca 0x19642f547a58162) (w 0x273c30889cc9db7 0x189c56f4edd9396 0x186c56c4edf8c2e 0x3b7676e8edf15ae))) (q (q (w 0x3b7e5068b0d1415 0x26ca3f6c7330fd9 0x10b2770ca0d052a 0x1d1c5de4ee38c0e) (w 0x397e72f8c489dcb 0x31ee6d482c518f5 0x1dda773c659143d 0x1bb417e4d0f9a1e)) (q (w 0x18ac55c4ee98dee 0x24146424eeb938a 0x3bb641e8b11164e 0xbee18186ef05f5) (w 0x189c0e8840f1db5 0x3bbe06082f08607 0x26ca738cec91ce1 0x273a764ca090c56))))) (q (q (q (q (w 0x3a7403d4ef1844a 0x184419a407b9d26 0x2ca219ac65d1d2e 0xb14308ce9703aa) (w 0x1c3c5ef8e969d27 0x31bc7194e978c32 0x73c5948b9c98df 0x3b5c5a6872e973b)) (q (w 0x34c1804b4d859a 0x54403140d385a2 0x3a76763883c82a3 0x1fb2763c4150889) (w 0xe244de47ed86f6 0xdc403149bd858a 0x184c5ef88409de7 0x3bd61478bc097bf))) (q (q (w 0x157277bc09d0601 0x73c107455d864a 0x38a63918e289df3 0xbea76bc2cd1dad) (w 0x62c3d14efb83ce 0x3bf600e88b68317 0x1ede02287b70f3d 0x2cc277fc35905d5)) (q (w 0xd7c3b54b3185ae 0x1cac6504f018aea 0xb5418e82ea9943 0xb5418e82e89e07) (w 0x3c16061806285d3 0x1cba783c2d5166d 0x30466b4f099742 0x83a785c06319af)))) (q (q (q (w 0x3047814caf995e 0x3b3e76782e69e1b 0x32f2787c12b024d 0x19843ac4cbd864e) (w 0x3c4e06d87929e23 0x3c5632f855b0ebd 0x3c3278bc40d0bc1 0x197c3af4f1986da)) (q (w 0x2cbe0da8b2e9e37 0x366278ec70f1611 0x36a26ccc2910cc2 0x14ac49c4f1f8c46) (w 0xcec1e581550eb6 0x3c862bf8b2316aa 0x142a791c6cb0795 0x214369450b81da))) (q (q (w 0x3c9e43484229e4b 0x327e39582d9193d 0x3c32794c37d0795 0xd4c3b24f0d86e2) (w 0x3cb616c83129e57 0x394a797c3830799 0x15dc0314e538dda 0x1bac3778d8c9e63)) (q (w 0x1bbc61583d29e67 0x27c43408ae29857 0x37745cf4d1f9a3e 0x84a5cfc6ef0162) (w 0x34e240cc6ef1032 0x11126eec3c9060e 0x281c55a4f35895e 0x2c442a08d2e9e6f)))))) (q (q (q (q (q (w 0x3ce61ff8dec9a5f 0x3cee32e86271715 0x3cea79ec6270bc5 0xc1c3054f3b8dda) (w 0x69c0644307976a 0xc1e21383069e7f 0x280605484051401 0x1bb437783a309c6)) (q (w 0x30f41704f41898a 0x138c50084e4987b 0x1782500c6ed0dde 0x3a2c3844f4399ca) (w 0x372e6e584e29e8b 0x1c22772c35f1dc9 0x1adc4424f4788d6 0x3d2e3a68c969e93))) (q (q (w 0x2fc2595cb2b05c1 0x123457d4f4d8d02 0xe8624683a095f7 0x2daa3d0c48d0f41) (w 0x12345be4b6b891a 0x312e2468c4a96fb 0x233267dc48d19f5 0x123415248cd891a)) (q (w 0x17ee24685fa854b 0x308a60cc48d1831 0x12340914c23891a 0x240624689008247) (w 0x30925ebc48d17ad 0x123463a4c25891a 0xaf624682bc98eb 0x35fa433c48d10cd)))) (q (q (q (w 0x123472a4d7f891a 0x37ce2468df29cab 0x218a075c48d01d5 0x123403d4863891a) (w 0x12362b78e0680f7 0x30aa679c6eb19e5 0xe8a7a7c295039e 0x2f8c4d84f518a82)) (q (w 0xdcc5de4f539a52 0x354c2f64f558e82 0xb846978f408bdb 0x15042754d2f839e) (w 0x71c14488189e83 0x3d062028f409033 0x3d3e4df8f4f1525 0x3d5e55b85751341))) (q (q (w 0x11aa5decc9d1779 0xc41864f598c82 0x2bec4184f5b805e 0xbc019850695f7) (w 0x3d7e0a985a49ebb 0x322475c0f511d5 0x105457584e70aee 0xc2c3044f61898a)) (q (w 0x8945138bfd0d62 0xa2402d4f638c56 0x21bc23c87bb0f4a 0x2c9c729813d0bc6) (w 0x20f401f803d0076 0x2c417287dd107e 0x15042bb8189134a 0x148456681cf1402))))) (q (q (q (q (w 0x3447b08f630f22 0x1bb4377842717de 0x10bc26580f505ba 0x1c4c22888eb098a) (w 0xf42908ace807b 0x12a436f403d8e1e 0xf444f405b8d06 0x18cc3178a96807b)) (q (w 0xf407a88e28313 0x3d450388e2807b 0x148c0bd8a9088f3 0x2b046c68ad10d62) (w 0x14845698acd159e 0xf422886eb0dde 0x227c23c87110e1e 0x11e61bd8bfc807b))) (q (q (w 0xf4290851d156d 0x12a606484e6807b 0x2bea246c48d1351 0xbc1dd89a11eae) (w 0x109c69c8b871c52 0x1d0460f85990b52 0x1eee2b68e068f4b 0x2eec3b381410b81)) (q (w 0x5063a085990ada 0x50455d86b11579 0x1a4c24b47dd8f0a 0x2f741dd8c530b7a) (w 0x15b45fe84af0d62 0x2ad45528ac5158e 0x1f721ddc7110e1e 0x1c2c3a083bb0b32)))) (q (q (q (w 0x396456443bb8e1e 0xeec24bcabf15c2 0xeee388870f0e16 0x2b1c55e8e5915bd) (w 0x1f7677682e08d27 0x2b0c32581cf0c56 0x1bbc5628f371b06 0x1c3c3888693095e)) (q (w 0x1c44446486f8e16 0x23ae16c89fa91c7 0x71c40c80f91855 0x2ad44d18f5513d2) (w 0x1e940a08aba81f3 0xa545cf849701f2 0x3d416e870b0776 0x1cb428e87110e1e))) (q (q (w 0x2a640a08a8e81f3 0x3d416e80f9151a 0x3e6291851d0e22 0x21bc5038f331585) (w 0x46a1ddc711156a 0x125e2cc8427170e 0x125c55d848d15ad 0x12363858f33173e)) (q (w 0x314c031856f1575 0xf4c171827b0162 0x1d6c4848b231712 0x16f42e2854102fa) (w 0x16642468693095e 0x1bac377870b0776 0x3e428e87110e1e 0x140207cc451007a))))))) (q (q (q (q (q (q (w 0x1664262870b0802 0x114407c8a8d151e 0x148c28e8711007a 0x295472c8a5081f3) (w 0x148c07c8a5d14ae 0xf4228870b0a3a 0xf644f87110e1e 0x3e615f84b30cf1)) (q (w 0x121ddcd4d17e1 0x11ac1ff448d8a42 0x100a20bc417092f 0x1cb61e486938062) (w 0x34b23d2c4170be1 0x1d040074819940e 0x18cc3158a9290df 0x307c1d58bb6934b))) (q (q (w 0x21bc4fdc71311c6 0x21be01e848d08a2 0x1f52500c1f91121 0xebc0764a5d8ad6) (w 0x16644128c1f0756 0x2a4660f88e281db 0x2a9451084c501d9 0x1c4c07a8a910756)) (q (w 0xf424684510a3a 0x46c20b8dec81db 0x3b43a587490a3a 0x12a2548c45111c6) (w 0x4408d856f082e 0xf1407a82dd1522 0x1c0c437848d007a 0x1144076874b0e92)))) (q (q (q (w 0x16fc79f893c81db 0x3d416e88e3183e 0x2b065b585be9523 0x12342288a911ab5) (w 0x2b02548c0f5007a 0xeb43898aa5125a 0x12342288a910756 0x10045c34a91807a)) (q (w 0x1ac46c68abc9583 0x1e2c5608ab91576 0x1bbc38588e30b32 0xf14008870f0dd6) (w 0x28842cc8ac0959f 0x4456783ab154a 0x3b42288a910e26 0xf14385848d10de))) (q (q (w 0x2faa01ec89f007a 0x1eb45db40ed904e 0x18b43118a92891b 0xed416c8316904f) (w 0xf4385848c90df 0x1c2c3d6403d8e26 0x2b643148a96891b 0x1c4c5db4827904e)) (q (w 0x2b3e38788849523 0x183a53cc0d114f1 0x147444146b78d6e 0x27ee3a089fa9107) (w 0xf6387803d1109 0x2d540a24ad19796 0x2dae1c18bea95f7 0x8225cfc6371af1))))) (q (q (q (q (w 0x30aa629c3cb19d6 0x2ecc3ac4c2b830e 0x33ae0ce81109767 0xf1a696c0491121) (w 0x12467543c78302 0x1bb43778c3099d7 0x360e2008da49863 0xf7e15b819d07bd)) (q (w 0x1c0c188877f0a09 0x2c64002477f8e0a 0x38a61ae87649b1b 0xf2a729cf5d07fd) (w 0x224272cc385050e 0x42c08880e7008e 0x12de04c84b69ddb 0x224279fc0e9182d))) (q (q (w 0x1d627aac1a9032e 0x109c17a4ccf999e 0x11063a4844085eb 0x37ca1dec0e50779) (w 0x10045da4f578802 0x2ad45038af29ec3 0x281c50d4f638e22 0x360c51287130a3e)) (q (w 0x147c50d4f658e26 0x3d967b28ad09ecf 0x46a7b4c72d1889 0x4227b1cf631eca) (w 0x3da4116419d833a 0x2edc7b188e315a2 0x147c5284f638e26 0x2a3453a899c9ecb)))) (q (q (q (w 0x369408d4f6b8a3e 0x4ac7b54f6d884e 0x7fc28f8f4e9ed7 0xb841bd8bf29e9f) (w 0x2a4c54b81cf17fa 0x3d3c28f84510dde 0x3db47b58063030e 0x11e45154bf3800a)) (q (w 0x61c14a885d079a 0xb840318c2b1622 0x288451281cf14ea 0x1c4c3778bf3144e) (w 0x238c7b18ad108a2 0x3ccc67f8abc88f3 0x109c6d28ab9157e 0x32342754bf388a2))) (q (q (w 0x30c45888405120a 0x2a4c54c81cf05c2 0x147c4d286eb0dde 0x147c5464bfd8186) (w 0x73c6c58cf29857 0x147c3778a931532 0x2fcc6158bfd00c6 0x2b346978ab697e7)) (q (w 0x1bbc5f9897b15a6 0x389a4bdc1ff0dd6 0x33cc3ad80630a82 0x30c45888405120a) (w 0x28b431581cf05c2 0x25ec5138a21144a 0x1c4c37586ef08f2 0x34744718f6315a2)))))) (q (q (q (q (q (w 0x166453e44798f22 0x1bbc0748bb68ddf 0x1144389870b11c6 0x260223cc47915a2) (w 0x8b408d46ef8802 0x3ad43838d83188a 0x1c2c1d588e301d2 0x2a44568847908a2)) (q (w 0x8b44fd8450845b 0x1dfc60f497b88f2 0x2f2c19088e301d2 0x8b401e870b0756) (w 0x28823bfc47908a2 0x6b42df80111582 0x2a944b68a2d0b32 0xf14389803d0e16))) (q (q (w 0x25ec23c8451045a 0x27c1e3403d8efe 0xf1e0268bfe845b 0x2edc246803d113d) (w 0xc5a01ecacf0e26 0x114639481f90762 0x71c6218bd51a61 0x12363a3870888f3)) (q (w 0x22441a081f9061d 0x1ca416c8e8b0f42 0xa043b943418242 0x1b04758477f9d82) (w 0x25ee061811a91c7 0xcec1e581cd0459 0xe0c7978c4316b6 0x251c51e82c70e7e)))) (q (q (q (w 0x178a4c0ca9d14da 0x121420d49fb9c96 0x27a45c689d8944b 0x22343f683169523) (w 0x1fb6017803112c2 0x2ade3d0870309d1 0x30c16c8d050fda 0x26064c089c48fdb)) (q (w 0x2b065648b8d1491 0x16b61c185ad1e5d 0x36fa566cecf05c1 0xd7468b4acf871a) (w 0x2b4e043813495a3 0x1e7a5eaceb91599 0x2f4a5f9c17f030a 0xdcc5de4bfd8526))) (q (q (w 0x307e28b89a0977b 0x7f2618c28907a5 0x323618b834504da 0x3b42679c5170235) (w 0x2de41884d1d839e 0x34b60168d2c96f3 0x2962697c28f07a5 0x145c55a4a598e8e)) (q (w 0x27a40c38c309b17 0x2f545fe4dbf9346 0x3b0604081349c4f 0x30c46b8838d0426) (w 0x3b3e1448a3b038e 0x387632b8e1d1861 0xf2c1e682930269 0x323616c8c8c9e67))))) (q (q (q (q (w 0x3cb2714c7471c51 0x2ec25bcc2d916f2 0x3c340314bb1863a 0x3d8e1ab82f09e9f) (w 0x1dbe378876f0bfd 0x13a2244c27b0911 0x2dac69d44e98806 0x3cbc11683ca9ed7)) (q (w 0x23e42bf8b230676 0xb1c1c1873f11da 0x2ec45f5422d8036 0x21c13f81349edb) (w 0x1a9a7b7c3cd0796 0x6447664f7191a6 0x1cac2158cfb00e2 0x293c18b419181d2))) (q (q (w 0x2c343b9837b0b0e 0x17f430186f103be 0x1a6c3958b43174e 0x3b362008cfa949f) (w 0x1c1c7b9c401194d 0x3dde37d88509eeb 0xec44488d2d0339 0x16bc1e6419d8766)) (q (w 0x2e9c59187771ef3 0x14127bdc8ed11f2 0x1c0c3a880790b4a 0xd7464641fd83fa) (w 0x3b9408d47518e8e 0x21560be88549efb 0xa240e38c3118a6 0x30c442a82129eff)))) (q (q (q (w 0x33ea42ac289038e 0x1cac1d9819d0066 0xc5c0fe8c8c833b 0xb643958191033a) (w 0x17244f541fd86b6 0x150420f8aeb0c02 0x5145da84c503be 0x6744f889e7062e)) (q (w 0x17d4395819103fa 0x3df4288888d05b2 0x2d544768b430a2e 0x2c8c40d885511de) (w 0x64630f8e3311f2 0x10ac27384151ea5 0x61c5da84c51da2 0x279c49189e313ba))) (q (q (w 0x5f41e6419d931e 0x33ec2158d2d0212 0xe43a8837b0766 0x17d4395819d06ba) (w 0x3cc44d0419d8e8e 0x73c5038ac283fb 0x252c53881871da2 0x1dec57989a31542)) (q (w 0x2e2428b819d0a22 0x23e4591881b10aa 0x6760c8861f1c66 0x3a444d5827b0199) (w 0x16cc2d58a4f07a6 0x31bc0a2841f0c96 0x26844d68bb50e66 0x2c8c4768ba70c3e)))))))) (q (q (q (q (q (q (q (w 0x38cc4778b5511f2 0x39345ea4a4f8e56 0x257c7688bd3039a 0xa4c5ca8ab31506) (w 0x33ee0c383cd07a6 0x2e244778b55149e 0x293e71988f91646 0x293c726c5111345)) (q (w 0x145c0c8819d19f6 0x2d5447c8b891646 0x22320c8ce3311de 0x94755419d8a22) (w 0x84c17382c90596 0x293e14481c716e2 0x1fb64f4835b0fd9 0x29c40a28a4f0a82))) (q (q (w 0x3df4288877b1592 0x2e9c30f80f50256 0x23e440d8b8911da 0x3a4671988ef16aa) (w 0x123601782d90919 0x3a442468cfb1c99 0x145c0c880e90612 0x2d5447c8b891646)) (q (w 0x1da20c8ce3311de 0x263c344835d1e62 0xc263a389a11152 0x389a246ceb917a5) (w 0xf4c4ee89230596 0xdec3a882e313c6 0x71c1848187079a 0xc26054872b05ce)))) (q (q (q (w 0xa4c4a58a710919 0x61c1e683d30a22 0x1bcc1658cdd00c6 0x2e9c18482e305ce) (w 0x25ec0548b2311da 0x17d471988f91712 0x1e4c70d8cc28613 0x267c16482cb039a)) (q (w 0xb8c17389991236 0xc246b88acf19f6 0x64405480ff12f6 0x23bc5918b8916aa) (w 0x227c28b8e3311f2 0x26020c8c31d0fc2 0x2e2459188ed0afe 0xdcc3b3430991f2))) (q (q (w 0x29d42bb8a91127a 0x16940b68108891b 0x13942738533087e 0x2ed4262842b0a0a) (w 0x144451f45778e56 0x18c0c38f2f0ea3 0xc2424685771153 0x2e9c591881b10aa)) (q (w 0x187c71988ed11f2 0x21560c885170bea 0x15dc49ec511138d 0x145c2fa8855138a) (w 0x11e45198a4e90ab 0x22a407a812b091a 0x2e9c5918b891036 0x38cc47688f90612))))) (q (q (q (q (w 0x3a4454c93d0c3e 0x21560c8851710aa 0x1d424bdc5f50aed 0x16b656081450b5a) (w 0x23e459188ed174e 0x25ea4c0c8ef16aa 0x38cc184898101d2 0x15de074857692f7)) (q (w 0x25ec4e28511138e 0x64428b85f510aa 0x14442bb8a0490ab 0xc742fa88551406) (w 0x2d6c5f548558a2e 0x38cc47c8b891303 0x61c4c64a918152 0x26dc4e28bf90186))) (q (q (w 0x1412548c0a91522 0x1cac262885908b6 0x14444c88a051a76 0x27d4061873f0706) (w 0x215407f8a911406 0x3fe28b831d0322 0x1e420c8c4730f1d 0x23c46640ff81fe)) (q (w 0x1cac074810d0216 0x116e2888d8a811f 0x1cac239c0e91ead 0x2de242ac0ff0ef6) (w 0x2b0a548c72b01d2 0x268c40f81871a3a 0x2c8c5c48ee51b7e 0x29c45028e3311f2)))) (q (q (q (w 0x14445798aa11296 0xb6477f808f10aa 0x2ada40fc89f01fe 0xdec4f485411eb6) (w 0x1ccc7bd8a4f028a 0x2b245388a0519d6 0x3d4095851115e6 0x187c16c808f0996)) (q (w 0x2d5447c881b1712 0x268a527ce3311de 0x293c2888a0519f6 0x23bc5918b8916aa) (w 0xb640478e3311f2 0x2b245ca89a2949f 0x24245918c30956f 0x27a455b81871583))) (q (q (w 0x39f41aa85111346 0xb640478a4f05d6 0x23c42a881f127a 0x361a40fc0ff05b2) (w 0x3d12527c5c90c2e 0x6743a382d90e56 0x2c147194b7981fe 0x1444675c9c7156e)) (q (w 0x3fc2fa8b791522 0x207e42a881f0186 0x22a4548c5111409 0x3fc2fa85771b0a) (w 0x22a640f88550996 0x25ee548897b1279 0xdb45918d3113d1 0x28fc3978ceb11f2)))))) (q (q (q (q (q (w 0xbac49e85110c3e 0x22a42bb897b05aa 0x215426580ff0bea 0x381418848a9903e) (w 0x1cac07484c51eea 0x28fc5fc8a04927b 0x24f403181870a22 0x22a405480c50186)) (q (w 0x1e4440f885501fe 0xf345fe83d281ff 0x391a40fcd7117e6 0x207c42acbd50596) (w 0x3fe07f8004903f 0x14bc39580e91d99 0x22341af82d90e8e 0x206c5918f7e9153))) (q (q (w 0x15041d1811a927b 0x2d540078517028a 0x38743f6497b91de 0x35c42a0854308ee) (w 0x2ad461f8145159e 0x29c428b8ac90e52 0x25ec5628aa11296 0x23e459188ed174e)) (q (w 0x3fc45488ef16aa 0x91474f83468fdb 0x3a416c8c451a72 0x13140fe84e4848b) (w 0x5120fecc1f0996 0x145c4d689a11ea2 0x2d543f689a303fa 0x2aea0fec51111de)))) (q (q (q (w 0x15de56285170aee 0x24f439989151461 0x1ca44f38abf151a 0x351427247ed81d2) (w 0x2a644f0893d1212 0x1ca43f684c5060e 0x1fb604780e90c66 0x2cec2138ca90489)) (q (w 0x18cc16c87ed06b6 0x1cbc28b88a9111a 0x3fc0fe857700c6 0x207a0fec5110fc2) (w 0x2c8c4ab8a7b1556 0x29b440f42459712 0x2e245918a9d128e 0x24f62628ba29153))) (q (q (w 0x207a4bdc72905b2 0x25ec550894b14e2 0x2c8c28b82451152 0x147c4fe42459712) (w 0x145c5018bb5084e 0x282c502872901d2 0x33ea4bdc8f9048a 0x2d5447c8b891646)) (q (w 0x2e545074acf91de 0x2b3e4778b55159e 0x25ee567851112f5 0x24f45bccf691519) (w 0x2234394863305b2 0x22a44848b94927b 0x2d944d24ba3957e 0x23c3f683070312))))) (q (q (q (q (w 0x2c8c6df43078e52 0x2b0c56389091e9a 0x2e8c1838ab715e6 0x15dc315862f127a) (w 0xb6428b85110e5e 0x38d454847ed8256 0x145c501851f13fa 0x7f44bd87ed1416)) (q (w 0x2b044f441fd81fe 0x2cdc0fe47ed956e 0xc2450141fd85b2 0x24f60fe85170613) (w 0x8b65ad822d1885 0x26544cc891b133e 0x25ee47c8b891322 0x291249eca751279))) (q (q (w 0x8b24cfcae11ada 0x28dc49f8a8914ca 0x38d447c8b890a3e 0x13142828587133e) (w 0x23b45d3872b01d2 0x27d46b68a0e845b 0x13142828587045a 0x3a449e85170612)) (q (w 0x2e9c0fe80ff0e56 0x2e34502422d91da 0x11e43a8430993ea 0x8b4184877b091a) (w 0x16b40fe88ed174e 0x2e9c0fe897b045a 0x2d5447c8b2311da 0x2c8c0fe8f6b11de)))) (q (q (q (w 0xf32116cf0711f2 0x161c39f83831736 0x18c2828a37030e 0x2de453784c51c6a) (w 0x3a4395851f0a2e 0x2a343968bee891b 0x27f47ba83068b5b 0x123439785ad1c6a)) (q (w 0x3fc27680e90aee 0x8b428f851703fa 0x2b1c7a689e8860f 0x18ac31784791586) (w 0x1cbc51f8a05151e 0x7f4183877b0a22 0x227c783822d0a3e 0x8b65bc8aba83fb))) (q (q (w 0xc1e07f85170a3e 0xc1a23cc8f90e5d 0xc1e39580e91ec2 0x9144d1448d8ef6) (w 0x12343f080c30a22 0xc1c0fe80ff11f2 0x18bc1dd8ac2848b 0x14443978a8f0c56)) (q (w 0x9141ddc77b0a3e 0x207c0314245860e 0x28e44978a330186 0x2e241848b5b0ef6) (w 0x23b447c8ba71646 0x91418381fd0152 0x33ca122c3070776 0x1dea183cacf1e0a))))))) (q (q (q (q (q (q (w 0x3d34563422d845a 0x360c3f68a8f1586 0x30c03181870186 0x1cbc315862f045a) (w 0xc1c28b851f0a22 0x8b60fe80ff048a 0x11ca122c5171575 0x314122877b0e52)) (q (w 0x7f407f822d063a 0x302451d40ff913e 0x2e2440f41fd838e 0x2e54484822d9646) (w 0x1407f8790848b 0xc1e2018c4481ff 0x180a184c0e91be5 0x1bc459543bb99ee))) (q (q (w 0x3cb41e044738de6 0xc403a80771eb6 0x134581448d805e 0x10ac184819c8aef) (w 0xc42184c0ff0646 0x16b619180e91eea 0xc8c24685770611 0x30c66f430981fe)) (q (w 0x1d46395888c8e5b 0x2fd23bdc02d0219 0x1d4418447ed809a 0x1407f8e2d0a22) (w 0x17fc3788c6c81ff 0x325a184cb43174e 0x75417340ff81fe 0xb241658e008bff)))) (q (q (q (w 0xb2416587cc8ea3 0x34da49ec2e70816 0x36844bdc7c30526 0x163407087d30fae) (w 0x9c24886a307f2 0x3ba430082d11866 0x79c6478efb15ee 0x23b45d38b43167a)) (q (w 0x2d9a2c6c8f91036 0xe0c509499f8812 0xe242c64a6f8712 0x2e9c6dd458d8c3e) (w 0x103c2f34a89967a 0xbfc06d8d32956f 0x25ec3c94ac185fa 0x1a8c07087d30fae))) (q (q (w 0x2bdc16782d102c6 0x79c6478a891df6 0x25ee5a18b3d0712 0x2a2477d8ee91a35) (w 0x2d0c59e81e70c3e 0x2260448134959f 0x3d8a595c74717d5 0xb5c77f4b378182)) (q (w 0x2de607f8bb696cf 0x2e6e013802905f5 0x62a5accb590289 0x2ec59241818302) (w 0x2e8e16b8bae8317 0x2f56149818507a1 0x28ba5fac7011d31 0xbec17f81df0de6))))) (q (q (q (q (w 0x16347194a2f8e4e 0x2a062138a808b1b 0x1de25fec26105f9 0xf42604c89319d2) (w 0x28ba60fc17d0526 0x109c69c8a2f81a2 0x33a669b804499bf 0x337e5d38b3d19bd)) (q (w 0x3b5a0e8c1d1156d 0x369c17e43498692 0x33ae12a8259156f 0x20a267bc1e71dad) (w 0x107c6f2482983ce 0x79c30f860316ee 0x346e1188a2699f7 0x244c42587c51871))) (q (q (w 0xe2434d8779122a 0x186c3b78b0c9227 0x244442487c503ce 0x24546834c39908e) (w 0xb7a68ec3891c3e 0x231c57b4d6d81ce 0x1a6c30d8b0d1872 0x24242d58144918f)) (q (w 0x1bcc6474d839c3e 0x301a463cc39118e 0x1cf47054c0786e6 0x1ef261cc7790eee) (w 0xc223dec845121e 0x2d1c50d43098d36 0x23e4719851f1452 0x285c50e8993045a)))) (q (q (q (w 0x29d40314d859256 0x1cba6c5ccf31b0f 0x216c57f8cc90406 0x2cfc70f83cd11f2) (w 0x36141c48d8b030e 0x80e07f8cf314ea 0x281c4e685f71395 0x2e840b980d117de)) (q (w 0x216442e89bf167a 0xe240c383cd0a3e 0x29d410189b5131a 0x80e67984c501fe) (w 0x361627384151ecd 0xb841738efd0bcd 0x2e241208b551c42 0x2c2447c88ef0ca6))) (q (q (w 0x18ac0e78e4b0e5e 0x264c0618d85144e 0x28745168733048a 0x2a62122c92b142e) (w 0x360c68e4d858a3e 0x18ac3974d838712 0x9146c1800e9b17 0x147c4df4245898a)) (q (w 0x2e526c1c4e7082a 0x2c944c68b11120a 0x3dea6d3c0a90186 0x26fa6ddc7330712) (w 0x273428f87271502 0x360c4e58dbb0bee 0x27441c487331b4e 0x13141018245136a)))))) (q (q (q (q (q (w 0x23b2101c0ff19e6 0xe242c68e33159e 0x80e101819c848b 0x2cd22c6c5111591) (w 0x35342f74a81830e 0x2a04397862f1a9b 0x360e5db83891b0e 0x39c5c385670b49)) (q (w 0x1c9c5f7842709ca 0x18ac7648ad7018a 0x360c540872f134a 0x2edc1c482451b0e) (w 0x33cc262820301ea 0x3d742334a8181fe 0x2a0444f4d838e4e 0x361e6dd8ae09503))) (q (q (w 0x2cc26d3c0f5048a 0x360c6d34dbb86ae 0x1b7c25b86e09b07 0x2a540c486750d56) (w 0x10546c1851f0e5e 0x120407a8245082e 0x1314272856909ce 0x109c5174189818a)) (q (w 0x361c6e6841797de 0xe244768b3d174e 0x31426280f5048a 0x12de31587be848b) (w 0x18c0c482450e5e 0x154c5ac41898fc2 0x6240078245830e 0x80c07f8bb70712)))) (q (q (q (w 0x67444f8a8119e6 0x80e68b87be8313 0x1dda0c4c1890f21 0x343c44e4a2f9b8e) (w 0x12540cb3d174e 0x206c4bd41898312 0x38cc47688f9159e 0x11624bdc3890c3e)) (q (w 0x1dd42aa86370c56 0x30fc293872f0b0a 0x242448a86450eb6 0x387c1628d1d11f2) (w 0x244a322c7330712 0x1de2463c389118e 0x379a489c491091e 0x3045ba4acf8652))) (q (q (w 0x31621b8c3711a1f 0x184c65f40bd817a 0x3840a981b298b3 0x1e4c10e87d3012a) (w 0x6c0da80a90212 0x332459280d1013a 0x77c59e8aff02e6 0x34ec59f885910b6)) (q (w 0xe2407a812b030e 0x87606080628367 0x3de46834cbf85e2 0x23fc4848ba71646) (w 0x16cc5c78d069b07 0x16ae6c1875b0b56 0x330c3cf8e491599 0x23547af80e0971f))))) (q (q (q (q (w 0x1e4c016804d0fa6 0x13b40c480f50366 0x5cc0688cf3098a 0xe2469d8859167a) (w 0x29ec2fb8a768367 0x6cc5328417140e 0x2ac05b84e50ace 0x332459281b50152)) (q (w 0x2cf45d38aff1742 0x216442d885d0052 0x18c0c38d3b167e 0x13145bc83890a3e) (w 0x1f840ce8cf314ea 0x2d3c3808e528367 0x2cfe06284c509ce 0x6cc679818915e6))) (q (q (w 0xbfc41d89de95e7 0xf3442c8b3d174e 0x2f6408880d102fa 0x2edc1c48af3009a) (w 0xca45b38b3f01fe 0x6cc67980c50312 0x3c39985aa8313 0x3fc0c48bb70712)) (q (w 0x131c6f040ff8f22 0x6ce05d81348313 0x42a07fc0ff0009 0x2e9c6fa45ab819e) (w 0x2e3a4efc69b1686 0x344409a4af382fe 0x2cfe1e6808704b2 0x2c945b3c4d70289)))) (q (q (q (w 0x26f25bcc83711fe 0x2cf45d383e7179a 0x341a5e6c2c50712 0x2e9c5e6889d09ee) (w 0x13de3998389167a 0x325a5e6c6671bfd 0x95459740ff81fe 0xf2c1e68893010e)) (q (w 0x2cbe00d889d013a 0x2d765b6866716b9 0x25f26c1c0c11cd9 0x1dda60ec521183a) (w 0x2f2a6c3c73d0b12 0x1466002851901fe 0x350a6d3c86b0821 0x2bfc76a82e30a8e))) (q (q (w 0x36fe2ac8b589a87 0x350e5aa86571a85 0x223a6e3c6571de9 0xc6c5d747b98f72) (w 0x2d944f44baf85aa 0xfdc2f48a769bc3 0xc6c59c4de587fa 0x2cac3b34de785aa)) (q (w 0x37ce14a889e9657 0xbc26fac1f71109 0x9645cb4e019a96 0x36dc0334b9784aa) (w 0x1db41e285189c0b 0x382e7028bea8a33 0x3332071c02701c5 0x8f43ac4ccd85ae))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc3fe8b55186a 0x386e25888908ffb 0x263265bc729196d 0x39c270ec9b706ae) (w 0x170a70fc1cb0cba 0x151c3ad45c38a82 0xbb46a580ca9c43 0x17f26a5c2d50996)) (q (w 0xbb2713c3f907fa 0x17945634e47843a 0x12342014e49885a 0xa3e14783ce9c9b) (w 0x39363958e4d194d 0xa3a729c50f1591 0x1004726428f830a 0x19646c78eda9cdb))) (q (q (w 0x1940c64d8f8812 0x34141a0814c9ce3 0x241445e86148683 0x43a73ecbe70cce) (w 0x99c15e8b7d01ce 0x10b410fc21f0446 0x13410f4e918bca 0x3a4274cc42d043f)) (q (w 0x10b42f24e91809a 0xf3c0fa8de29d3f 0x1d8a1e7c17d16fa 0x18946c74de38ae2) (w 0xaf473388908c4b 0x107266ac2bd19aa 0x24245bf4d8f9802 0xb9a733c733045a)))) (q (q (q (w 0x186c70f4eab89b6 0xf340ad8f329c3f 0x55c5974ec99ae2 0x3b464638bb69d9b) (w 0x9401483bb0421 0x236c69043bb8056 0x7c45b48db99ba 0x3b960218210916f)) (q (w 0x25d2774c1df0411 0xb9c26e8287003e 0x216c5c48c2d0796 0x2424482818502fe) (w 0x3b5437c82c90596 0x15642318b7f16b2 0x4d25acc7330176 0xf3434f815b0532))) (q (q (w 0x2c8c3ba8d070796 0x1ccc47f8909174e 0x347668e8a1c9deb 0x3bee1fb83fd0bc1) (w 0xce477ec1bb03dd 0x3d1636283ca9dff 0x2e9c5918ec91a0d 0xd027a6c8ff1212)) (q (w 0x360c4f8434186b6 0x35766af8d5c9ea3 0x275a7abc15b0269 0x123c68e4f5f96ca) (w 0x34765b289ec891f 0x1daa52cc57514b1 0x37627b0c57506e6 0x1daa7b1cb6f11ce))))) (q (q (q (q (w 0x2c7c3df4f679d62 0x1143dc84a4963f 0xa641438af29ed3 0x2c8c5c483cb079a) (w 0x39f41ad89e895e7 0x38a273eca8f1346 0x14942c94f6b8d0a 0x32463958c909ef3)) (q (w 0x1d5a7bdcf091221 0xf4a7bec5550cca 0x2dfc369838d0112 0x2d543e48b0d1cfe) (w 0x23bc47a8ba71646 0x236c39788ed11f2 0x16a430d82950776 0xeee34d87330a32))) (q (q (w 0x36d45d38b69136d 0x366439789b111da 0x259c30c82d5063a 0xeee34d83bb1366) (w 0xe246d482351619 0xeec76889b50c32 0x34c44f743bb8e66 0x26ac6668f19148e)) (q (w 0xc745918b5516fe 0x38cc51588f911de 0x29fc506898712f6 0xeec4e7895b155e) (w 0x161c2e243bb8e66 0x5f46b88de918da 0x26b4618817f030a 0x11bc6da8b3713e2)))) (q (q (q (w 0x1b4c3678a490936 0x2e9c59187c916d2 0x23e447a82d5063a 0x38cc34d8a2d11da) (w 0x283c463861b052a 0x2a0c5598ae31312 0x14641dd89d112be 0x3041a043bb8a3a)) (q (w 0x269c4f5831d1486 0x5f45048ad71306 0x196451385410706 0x317c0a283cb07a6) (w 0xd0674287331612 0x170e50f85c30da9 0x2c8c5aa8b7f0681 0x8942c288f911de))) (q (q (w 0x89614a87330776 0x7721a0c0251d81 0x20244008037000e 0x8441098d5f03e2) (w 0x51470685470682 0x3a145bf829507a6 0xe2c1c487331ad6 0x1e2ea85a9071a)) (q (w 0x161c0be8b130b85 0x1f24003877707a2 0x2e9c591881b16aa 0x23e447788f511b6) (w 0x8942c2862f11da 0x1ccc1dd8519052a 0x1dda003c51d113e 0x23e45d38b231d92)))))) (q (q (q (q (q (w 0x1c2ab422591da 0xc440748e52800f 0x28b416b831d0e52 0xdec1c183891492) (w 0x146c54c45c395c2 0x26242e183ca9003 0x2c8c14a8a0f0776 0x2b8c317872f11f2)) (q (w 0x1e28e800713a2 0x29943818c4514e1 0x37c21287a109fa 0x29ec4cc89dd1466) (w 0xfdc49d8973142e 0x21dc1fc83fb0016 0x2024407803705ee 0x1f434d87711aba))) (q (q (w 0xa404481350da6 0x5141a085470422 0x1f2c3e483d316fe 0x226c591881b16aa) (w 0x236c327865f0cc2 0x23e447788f711ea 0x16143178e5f11da 0xe0c39985190b52)) (q (w 0xa541c6838b0712 0x1612005c89f0a3a 0x355c06fc85d1742 0x1dd4361872e8777) (w 0x216442e8ba71742 0x1b2c7bd8d1089fb 0x13f41e583cd1272 0x30fc0a28d6b0a8e)))) (q (q (q (w 0x147477a45c38e66 0x26ec4e08b590b86 0x16a400583bb123e 0x3c00385570a32) (w 0x261468a8536800f 0x7dc562400b8a36 0xc8c64f830f0777 0x132c16c8c870016)) (q (w 0x1ca444245c38a1e 0x259418d8e008d87 0x2e943f0477192d6 0x27ca3b8c7710646) (w 0x2c2243bc9931b76 0x1cbc47c8b231e8a 0x1cbc4768ba70eea 0x231e1948d829137))) (q (q (w 0xf2a44dc7331135 0x2c8c46dc7750d8e 0x264e47f8909174e 0x264c3ac84fd1e45) (w 0xf1c51b44fd9136 0x18b42e1800b148a 0x24145d0872f0c32 0x264e28785929137)) (q (w 0x337463680371146 0x23b45a18ba71c4e 0x16a434d86190e5e 0x38343998d6b0a32) (w 0x2612513c1450a8e 0x10ec53d4b1394ce 0x289c2e14b5992e6 0xe341bd83831136))))) (q (q (q (q (w 0x2e947168a44974b 0xe0c1bd889b144e 0xe240038bb7071a 0x1a5453340078a3a) (w 0x1ccc00384fc9137 0xf2c12c891c800f 0x2c8c28c85a90a1e 0x23b45d3877511f2)) (q (w 0x1c2ab44fd8e66 0xbfc27d8592800f 0x1de44ef86f30e7a 0x39644348bf289f7) (w 0x277c5918423079a 0x186439788ed11f2 0x1e003800e923b 0xa6414381b305c5))) (q (q (w 0xf2c1e686f302b6 0x2c8c5c487750ef2 0x1cbc47688f9174e 0x14642d4869b0c32) (w 0x7d44a78e1a8367 0x1341e484270896 0x2c947668cc893bf 0x2c8c5c48173079a)) (q (w 0x5ce47688f9167a 0x22de56688b705c5 0xcfa513c54115a1 0x49c4488c730a7a) (w 0xe41a38b7d1cae 0x13416c874706ba 0x2b360c283d2867f 0x2ec43f04ad18532)))) (q (q (q (w 0x31ce0038bcb174b 0xb5418e8ca10a11 0x27d41c1837b12de 0x25aa284c38318e6) (w 0xc8c5d14baf975e 0x1b4c23784a498e7 0x143c5024ccd8d9e 0x11e611684789a2b)) (q (w 0x164c1844d318c5e 0x13740f685490016 0x22dc37c82c90a1e 0x23bc5c4889505c6) (w 0x2ec39788ed11f2 0x229c405896712e6 0x152648b89790f86 0x1524005c6190015))) (q (q (w 0xe2428c85a917a6 0x34c44b3838d0716 0x152648b897312f2 0x21745d0800b0e5d) (w 0x152414c818507a6 0x25cc4bc8d3112ce 0x49c7434549922e 0x5ec264859b0d7e)) (q (w 0x32846228ddd084e 0x271c4e68c87137e 0x143c31786190c5a 0x14643b684cb0e5e) (w 0x1afe16c80070e8e 0x27746b28a2709b9 0xfdc227845308aa 0x2ec11681c7039e))))))) (q (q (q (q (q (q (w 0x289c4d844558e8e 0x22dc0e989cb09ba 0x11544dd8975171e 0x1d1c1c6838b17a6) (w 0xb2c16486f905ce 0x115605d8b8905c6 0xa54513c62f0421 0x31160128029123e)) (q (w 0x33746228ad108a9 0x206c44a82e30de6 0x23bc5d38b231712 0x1c35f88ed11f2) (w 0x115605d812b06f6 0x357628786191589 0x38ec5624d658e5e 0x2ec17186f70a1e))) (q (q (w 0x2f4c40581ed1aba 0x2d0c0ff838b0712 0xb8c3798cdd0592 0x2e9c05d88f91712) (w 0xc8c65b8d6511da 0x252a0f6c37b0a92 0x2b440f64bd38a1e 0x359447c8b2317a6)) (q (w 0x11541918c9f196e 0x14242a4837b05b2 0x286a0f6c38317d6 0x18b45768a2313be) (w 0x24b428c872f0a1e 0x7b60f68ebc88ab 0x1f241e980890da9 0x192c47c88f51646)))) (q (q (q (w 0xa5431787690e5e 0x25944b383590aea 0x1d1c2d4896b12f2 0x18bc78689b28a13) (w 0x1526003872f0d7e 0x1d1c0448ce50da9 0x18bc4ff899106be 0x26444d983d30aea)) (q (w 0x2c8c3e48bb11dc2 0x14242a488f911ea 0xdec00385190b52 0x14260f6838d0716) (w 0x152605782cb05c5 0x1e4c432844f0ce5 0x1a640f881cd1012 0x33b410882130d36))) (q (q (w 0xd0436986d51abe 0x34841e98ecf0112 0x1d4c2d4889f052a 0x19ce317889e83e3) (w 0xe24284854903e1 0x2e24591838d0716 0x206c62288f50f92 0x7b4339872f11f2)) (q (w 0x19a0f8c519000e 0x15d403142038406 0xe0c0f88bea8a13 0x26441af877083e3) (w 0x268a35fcbaf18e6 0x21961af87718a1e 0x192c4d485750ed1 0x22436986d50d36))))) (q (q (q (q (w 0x32dc3a38d2107a6 0xb642d48bcb0646 0x277e2878e7a9353 0x330459d49ff878a) (w 0x223425888850f7e 0x1e84023805d0136 0x27fc0d087471a2e 0x26a413d85090ee2)) (q (w 0x327c7ad8cb710ca 0xe2c28c8bcb0646 0x2d0c1bd82d9071a 0x1f2447c8b2311da) (w 0x2f4a3d0c72f11ea 0x1e84432c917193e 0x12642f747a186f6 0x2594589898306be))) (q (q (w 0x22124d4c2d90e8e 0x26a419189ff996e 0xb643d086190c46 0x7b41bd80070eda) (w 0xe245db8b6b03e2 0xa4440683ca83db 0x27744918d3083e3 0x7c44d889d513c6)) (q (w 0x13723d0c35906ba 0x1be4406cd170a82 0x2bcc45b82e31396 0x2fcc5d88ee10176) (w 0xa5414389bb1362 0x244c1e583cd188a 0x2c8c5c4881b112a 0x23b447c88ef174e)))) (q (q (q (w 0x1e843a381f10e5e 0x143c44641f1800e 0x26a65338e788f43 0x2a4a533cefb15e5) (w 0x2b5c45b83c7084a 0x7c406442594ee 0x299c0ed8015084a 0x1e8c5f9880510f2)) (q (w 0xa6414881ff00da 0xf340bf83cb050e 0xb2437c82e71646 0x565c480bb05c6) (w 0xecc0fb8b631121 0xe400a886512ae 0x1b1436489a906ba 0x1bcc58687750d2a))) (q (q (w 0xb7405d853905c6 0xf3413d817d174a 0x9043e589130796 0x2e9c5918b89112a) (w 0x23b447c88ef11ee 0x1d1c26583c50e5e 0x2f2c0f883230256 0x259a00ac00703da)) (q (w 0x1bcc51841db8c5e 0x2bfc4e382e301d2 0x216442d850f174e 0x26cc05d8d6115ce) (w 0x27344e589bf1762 0x18bc30c86230c5a 0x346408741db83b6 0x3a2c4488b7d008e)))))) (q (q (q (q (q (w 0x170c64383b30762 0xb6428c84cb0a1e 0x34044f041f18646 0x109613d83231cf2) (w 0xc8c5748d01104d 0x14e434485f28a73 0xc8c13d8221084a 0x7c2110c62d0c32)) (q (w 0x76c00581f18c32 0x2e00a81ed000e 0x2cb42f0840d1965 0xb8405e86c5038a) (w 0x1cec39e87790a92 0x26cc4e586f30de2 0xd7c68b8d1102b6 0x26c409a85751e1a))) (q (q (w 0xa6414389bb131a 0xf2c1e682950522 0x2e2459187470b52 0x2e9c48988ef0482) (w 0x23e440d8c4511da 0x5628c8bcb0e5e 0x520adcf4f0fc1 0x56005800703da)) (q (w 0x3a0edc26d03f5 0x1d1c795426d8d0a 0x17ce1938cd68b87 0x347a344c36119e1) (w 0x1c8435b46c98baa 0x110639084408d6f 0x21ba3e5c72511d5 0xb6422848058e4a)))) (q (q (q (w 0x20362b6800488a3 0x1612432c5a91839 0xf4449486f807a 0x225601e889c9127) (w 0x1eb244ec3211e7d 0x1c6c21047ad8e02 0x14be16c852e8843 0x2f7a38dc1cf19cd)) (q (w 0x185c41448b78e1e 0x1dbe375876e9053 0x1ea474c03d11d1 0xff46ba407b9d16) (w 0x13de38b84f691d7 0x39b2184c7150611 0x122c0444717863a 0x122e38c8b4c8113))) (q (q (w 0x337a2d6c72b0b59 0x1c7c56049a98e32 0x299e01e8a808e3f 0x22723dec7270f79) (w 0x1c74414489d8e56 0x1ee16c807a9053 0x387a540c6591d95 0x1c7467d4ac1851a)) (q (w 0x2c4e13f8dc695db 0x3d5a3dec7190f79 0x2d361e683cb010e 0x2d8e18e82d51671) (w 0x26c45b18d511dc1 0x1b0414a8291136e 0x1dd4363872e96d7 0x2bfc39f8ba711de))))) (q (q (q (q (w 0xa545b589b7106e 0x27325b5c6c1000e 0x271c39f89bf0292 0x2fac28d862f0c32) (w 0x2e9c5d0872f0a1e 0x2dac1e5885910ba 0x1b045e5800b03da 0x1dd444d8ede8293)) (q (w 0x19c6f389f50e7e 0x2e9c14886c1000e 0x260244dcc4911da 0x23e45c4889b0176) (w 0x8c4212489b9892 0x109630c862d0a72 0xf2c13d82911136 0x1c00581ed078a))) (q (q (w 0x226e5e581490d82 0x221454781f70f65 0x26063b683c50e2e 0x27f45b5c0e91a71) (w 0x35445d2ca051416 0x1cfc3bb85871302 0x143c5f586190c5a 0x2e9c57f8ba11892)) (q (w 0x226c42c885b10ba 0x1b040f6800b0292 0x19cc00a400b9796 0x56c00340158d82) (w 0x5260058bcb0d82 0x1ddc0adc7af02a9 0x4d45a6873f058e 0xa1c4e0891f136e)))) (q (q (q (w 0xf2c1e68d570532 0x16a436081ed0292 0x52600a800b0a32 0x27344df8d59138d) (w 0x2da428d862f0eea 0x2fac2878c490e7e 0x216442e8ba71742 0x1b040f680150292)) (q (w 0x1c00586be802b 0x263a0a4c0150d82 0x1dba339c35f06ba 0x2c340d987790052) (w 0x2e9c4898b430d36 0x1b040f6872f11da 0xc4c07489de8367 0xf144f6872903ee))) (q (q (w 0x341235fc3cb0646 0x2d344488c331a6a 0x1ebe489895712b2 0x226e59d850d1119) (w 0x7dc1e3831301d2 0x1afc01c87af0e52 0x6cc03185750a5e 0x23b447c8ba71712)) (q (w 0xf2c14382210e5e 0xb6419185a9078a 0x14645e580150e8e 0x7b40a48ae70ce6) (w 0xe636080070016 0x21745d081f11891 0xe65e580150072 0x52639f8b4d0eed)))))))) (q (q (q (q (q (q (w 0x19c6f389f5124e 0xf2c14882871226 0x3c3419b853883e3 0x24445d080631892) (w 0xf2c13d829103e2 0x16a436081ed000e 0x540058bcb0a32 0x188c60941f18072)) (q (w 0x276449181488443 0x5244ca43379226 0x2912297c9131236 0x52648989570292) (w 0x44e5ad81130675 0xf1c50c873f058e 0x14bc2ba83730292 0x15fc5d38b89066e))) (q (q (w 0x6cc39788ed11f2 0x2b9c5e58015000e 0xf2c14383cd02fa 0x16a4005803903e2) (w 0x109436081ed0a32 0x1c1e283cb04f6 0x7b45738bcb002a 0x161c5d240158d82)) (q (w 0x1cfc5b4851b0eee 0x18c5f5850f1e1a 0x174a0d9c6c1000e 0x57c296811d0fce) (w 0xcec37d8699036e 0x188c3bb87750672 0x310c5b48b5b09a2 0x2fac397873f058e)))) (q (q (q (w 0x2bfc0d98ba10a92 0x216c42e857f174e 0x2c01c801510b2 0x2e36081ed1796) (w 0x2cf434d84fb1619 0xe61948e04802b 0x244c3d188ad1325 0x6ce28d89fc823b)) (q (w 0x4742c78a051352 0x1e8c45680151416 0x23b44898b3d1736 0x4762c385a91892) (w 0x30e437886c51e2d 0x282408e87770ef2 0x2cf41208b9b0462 0x27e462488ed11de))) (q (q (w 0x2edc01c89d50442 0xa1c14c85191be6 0x47636080070522 0xe40f8c22113a9) (w 0x24445d0872f113e 0xa440bf8bcb023a 0x1c1e583cd052a 0x47600586c103da)) (q (w 0x346a01cc0390fc1 0x275c50b892b15e6 0x312447c8b89164a 0x2c36081ed000e) (w 0x35a448642218176 0x20dc2878b3d0b26 0x1dd4379873d05c6 0x244c11086c70ef2))))) (q (q (q (q (w 0x14642d486c103da 0xa1c14c80bb0016 0x25b422a89b48443 0x2e245d08b25078f) (w 0x5fc11089151222 0x2b9c1e583cd1aae 0x1b040f6811d0176 0x78c55b411d8016)) (q (w 0x8865d38b3d0d3e 0x18bc00586c1078d 0x1a7444f43c78e5e 0x17bc24c817a884b) (w 0x14dc4bb89851306 0x1b0416b8359084a 0x1864317851b0e8e 0x100c20b44258c46))) (q (q (w 0x24a450289fd1416 0xf1c212818b08ab 0x143c397851b0c32 0x2cf45d38aff1742) (w 0x47442c885b10ba 0x1b040f680070eda 0x12660058bb6823b 0xa543178d631891)) (q (w 0x3b5a268c6c103da 0x13ee166873f1dfe 0x244c5f9880b16d2 0x2cf42bf8ba71736) (w 0x203c17b80e08a5b 0x20ec19d84fb0146 0x1dd448a884b10a6 0x143c39786190d8e)))) (q (q (q (w 0xb3439f852d11da 0x134424c86c103da 0xf3472c8beb02fe 0x47436081ed0796) (w 0x1a4c20b452d8932 0x28fc51b8a450f66 0x38220bc96f136e 0x203c17b833b0146)) (q (w 0x20ec66384fb188e 0x302217bc2cd0e7e 0x26a421389f50b0e 0x28dc52284170e4e) (w 0x146c48e82f7147e 0x2e9c5cd89130a1e 0x14b442c8b3d0afe 0x7b408e849909a2))) (q (q (w 0x1bcc17f411d8d82 0x1b5220bc1571a22 0x2cf43e484170112 0x14b662488ed11ea) (w 0x245c0448a410da5 0x14e639e865a8113 0x7bc004850f01c1 0x203c45687d7002a)) (q (w 0x5603687a30f86 0x2e9c3118979122e 0x196e08e80628ba7 0x26ca00acba70029) (w 0x1b3a349c35f1662 0xf44672852d0d3e 0x23d43e48ba70522 0x31244768b3d1736)))))) (q (q (q (q (q (w 0x1a7630788848d33 0x15d43a38ce50a59 0x126459e8b9b06be 0x1c62488ed174e) (w 0x7b428c85a9023a 0x146c25246bf8d82 0x1b4c3fc846f10e6 0x19434f818d0d9e)) (q (w 0x2cf41e884170d7e 0x23b45d388f50f92 0x47424c865b1892 0x1b040f685190b52) (w 0x1a4c16b8ace88df 0x2cea349c35f0fc2 0x178444284091562 0x1bc434a869b0d8a))) (q (q (w 0x3743bb8779111a 0x345c3df801502c6 0x22544de81df00ce 0x11bc14c82870d26) (w 0x9045cd89130d32 0x23b44778b3d174e 0x13443a385a91892 0x2f2c24c81ed023a)) (q (w 0x196c1af85190aea 0x80a06ec6c1000e 0xd7c06e862315ce 0x7b43a3865b0aea) (w 0x37628c86c1000e 0x424196804d1675 0xf1417180a90216 0x115444a80d1058a)))) (q (q (q (w 0x68428d84250c32 0x2e84031850f0e5e 0x217459e8ba715fe 0x2f2c06e885910b6) (w 0x1c28c876d0932 0x47400586c103da 0x4d40ad833681bb 0xa6414382cd0e7e)) (q (w 0x278c4ec892313ae 0x56e1b983cb079a 0x192c3b486fd0111 0x174c14c83d10a5a) (w 0x311c4c282311306 0x20ec6638b6903be 0x2cf45d387c91dae 0x15d462488ed11ea))) (q (q (w 0x2b9c4b4891702b6 0x14642d4811d00c6 0x1b0400381ed09a2 0x3744b7800b12da) (w 0x188c11889828113 0x7b457389690112 0x2732044c6c1000e 0x227a101c9bf168e)) (q (w 0x5cc4ea423189a2 0x244c59e8b9b13ba 0x1da219bc8ed174e 0xf44296864b1546) (w 0x311c34a80150532 0x331c3ba8edf03be 0x27d439f8ed71076 0x244c59e8b9b0aea))))) (q (q (q (q (w 0x343c62488ed174e 0x12640ad80890462 0x2c08e806315ce 0x1c26885190b52) (w 0x5636081ed01ba 0x2e6c3988ccb02e5 0x2cf41628ba71226 0x105c09a435f91da)) (q (w 0xf2c1e682990813 0x2e9c4898b3d1736 0x47462488ed0533 0x1b040f684990b52) (w 0x315429c44258a32 0x290c3ba86cf0fee 0x31fc34f818d1466 0x1940358287198e))) (q (q (w 0x541af8d17084a 0x2e9c3e48913066e 0x15d462488ed11ea 0x2241188d0f0932) (w 0x3740318ae702b6 0x14642d4800b023a 0x56360800703da 0x44a143c73f11b5)) (q (w 0xa6448a883710a6 0x2fac39f82871cb2 0x343c00a81f1058a 0x2240d082310932) (w 0x18c2ba8ae702b6 0x16a436081ed000e 0x37408e800b0a32 0x22610189c6802b)))) (q (q (q (w 0x14dc4bb83491309 0x2912089c51b12de 0x77c17b815b9c26 0x44c1b88455137a) (w 0xf1c28d86190112 0x2e84031850f0e5e 0x217459e857f174e 0x134406e801510b2)) (q (w 0x1c0f6800b023a 0xeec4e3400b8d82 0x5616c8ca1061e 0x32da005c70d0015) (w 0x147400540898636 0x29dc31185e68017 0x349a06ec3f707fa 0x38a089ca330e7e))) (q (q (w 0x2622071c15d0146 0xba208ecac901d2 0x6409d41ed86aa 0x368408f80b909ba) (w 0x164c25e8b8505a2 0x235c35284570c7a 0x1b466188a70fca 0x1ddc62f82590f86)) (q (w 0x2c8c3f98c2d0eea 0x23fc4848905174e 0x15645bf817f030a 0x14642d4800b1b7e) (w 0x204446c40198e66 0x98431f84fb0d4a 0x2e9c76b8c350eea 0x2e61668b3d0afe)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12645524643845),(2,1835104),(3,9298239946887090839617),(5,69826572361793),(6,14942159955973048942596),(7,2064508),(8,995364242830393397),(10,4989943236237310661841375810207784),(12,11602063203519176645015261680364760223356930990086),(16,128450877253388956818538501),(27,14499618272979467206722),(28,842266049318912044),(29,3514653),(30,974901),(34,9740205143287027277828),(39,92369178460297),(40,109962438246537),(45,1139543212849471689),(49,1277980),(51,1409068),(54,14942214005766452543494),(61,74355837817346209709605008),(68,8523251546600475345065),(70,129660245848911147956273160),(71,7932928714643803938964),(83,127242468005662085500534803),(90,2498849),(92,68623971450508982730644373185677942824),(94,11363649259700249575429),(102,132506990280815),(105,11437512780695071825939),(110,1603406819253313572),(111,176479536029737),(112,10256777031044749778962),(113,25994783057009696403808272),(117,532372554352735999789439778950),(118,1387210943368503321),(119,117658348617879),(120,435807185773713844138603446325),(121,117659959279767),(124,8892326058905910648977),(127,1144037463540572278),(128,55617081717386495095152791),(131,7932928714642595979400),(137,15237848374478862467139),(141,1736788),(142,9297983254902872915992),(145,869299743725060230),(154,1947304454500553425822304321011718),(159,121506639339669),(160,77078356066362034874646680),(162,208915733127260),(164,34896920023597756766139211120558494572941641220120),(165,67404551139950653372268684),(168,8117414157133011845148),(170,96725650673923516201844767),(173,6862936449038961672250),(185,62642445459561250032830964955716427782),(189,130857387614409),(192,123616244075262640916799494),(196,139102919499924),(197,1387155418165714973),(200,269896318663066720822047588356),(206,1753185),(217,109963243069492),(222,126034132481866612198375459),(223,89464347821974261319671843),(232,107598235323386772274356229),(237,100067035119783),(245,108203030288100962167349295),(246,842273747780346009),(247,10847144907794660253730),(253,100067236446375),(254,2398355981899217051668),(267,6235751686022798426260),(270,99516071190556),(271,596755108945911891779076169862),(272,1022576860198437413784872411177),(274,4203863353638538796680184242219348277600649222),(275,106179065807071620372715647736749119029252),(278,8782597818727640525625098340900870),(282,3137913),(283,128654404575399),(288,3416421),(290,4686035998006323953693),(294,8892235968219786322073),(295,8892344075504718520480),(310,132507057365116),(311,1112518866104737967),(320,277332120402588647808542720046),(327,11806208975237772714001),(335,122105640140007374858846224),(338,1085464828586475654),(350,1085464828318040198),(365,619044377214654560521313239220),(367,122060220711062),(378,8523422700980582031496),(380,1139548160852983981),(381,1396149973036613654),(385,107599010140682712871411717),(387,8523364146486898270342),(388,124826276857169123925016614),(390,855785096552431766),(394,9224227823600461521050),(410,34156213151735780800331821),(415,344403143938605979856809076542925341663366),(416,237708063293524588113074257929),(417,855787295844155546),(447,1441187618846269481),(455,119686534117683002794442758),(462,2555776748051376657561661292544006),(464,869299743993495686),(465,120960709206164),(466,106115691405438),(478,9408668240540568117401),(484,127008023060646),(487,435599815681177296518088879706159201132606),(495,8892235962171398496401),(499,15237560108916392214578),(506,67),(511,1613958),(512,199),(513,1728646),(515,2150185509078721673959301611405318),(516,285874654246208551934189074047152803022467305767567366),(517,107598235323386771469148165),(520,11953868503918762827780),(523,945879886451055117350778183711),(524,15369666760),(525,125358017413317),(526,125358554316997),(528,13208332683068834390054),(529,179226167279687),(532,14362935495),(533,15436677319),(534,15436792007),(540,436890949927436297),(541,8523251546600273944729),(544,140203505017022),(552,1040434330542137494),(556,2271899778577775274351287710793772),(557,14363033697),(558,1679494),(561,4612235504314728464413),(562,1794182),(563,1925254),(565,128657491853447),(569,4538385488073688784932),(572,21103888014933875039562526150776561670),(580,828755249295925287),(581,572014331240570918),(582,9372053980518251159687),(583,450648562306868671158067568681),(585,1080978823225868432),(586,7),(587,128657491853509),(593,12396716473473078755400),(594,12396644407632368042000),(596,7859258839086237188248),(603,15301681193),(604,1076457628526428294),(607,262469585527588075253608267780),(608,9076622342513851834518),(609,14647120165776485146642),(628,120960574455942),(632,468404601373360148),(635,1022576860456646808565098930229),(637,52178487109482210287297263533814038568),(638,7646782895129943913825348918689798),(641,1013416031379726471),(644,139103322218524),(645,609133602644441523650286567576),(652,1008876143438897217),(663,4259877925256723093636455847405851234663628824),(664,124826092304153396034289690),(666,1108007019066613958),(667,14362542165),(676,169330495365139),(677,208915598630941),(678,3416365),(683,1966192),(686,106115422920873),(687,2150173130585465956269840052797468),(690,206716709773353),(697,13134568226422339821604),(699,110512261243014),(700,1139540461855711389),(701,11400556238304780271652),(703,3383611),(706,206716105793577),(709,38387305919409498479984711),(710,138552827412577),(713,12913153249393756520478),(721,1008928926708973726),(722,1144037465621479582),(723,1144036915530088606),(725,64079857652130375701569686),(726,968378385771602073),(735,1148541614803312800),(737,139104060186811),(751,911213333594110427042786172969),(754,1085491218744918152),(758,1139536612960370788),(761,106115020071065),(763,25233776741),(765,58337607600932823378354320),(767,1387164214124453908),(774,1148550411634393254),(776,4169428086948872208429),(778,13134568225872584286281),(786,37783433377473435775082532),(792,107900798693555476030062617),(802,21104030026465537764156835046432874537),(806,119687825596956837415600194),(811,208915598762029),(822,833258850064269364),(823,115457101795695841518247991),(825,1139514622123278364),(828,8892326058906380476592),(835,89464348038150891455676424),(836,869294245496037524),(838,1135039063399366828),(846,1108016363505762406),(850,13503521126143666995246),(851,13503584177088541573166),(852,13503584176538450182190),(859,1148547113099509926),(860,11437841596249796960306),(862,1080995317913796782),(865,16577388646),(868,1067479014090604588),(887,17114685671),(893,15532708014095745040434),(900,137455463710854),(907,9371914368929735549081),(909,32644797613767974376046633),(911,421964591918609231565097876458729044574212),(918,1139527817807241369),(935,8744815141316914987162),(936,1703893262381393306301675551760390),(938,3088741),(951,108203546882503969046519846),(952,117658213851164),(956,1720444884026638398),(957,828746454143238279),(959,519972560624373217060128007931353023217730),(965,140203706269886),(966,7416419872882147139734),(967,207996898847158477818741964804),(968,1572928),(969,14499438098204019703812),(970,9335137992515777699993),(971,207261901692948),(972,12986944727088527310875),(973,3456776133339972999802994985281808532812906500),(974,14794766178158820032578),(975,14610172612439680614406),(976,1753173),(977,15089787958356128956422),(978,128658230165717),(979,93394131737694472273362980),(980,14499546213186808733714),(981,3481897),(982,127005875396777),(984,3547417),(987,1582206226354241226135316910358532),(988,2760969),(989,9335083949321189236937),(990,1030035936084191109473064378421),(991,1867876),(992,15385134061506068627506),(993,14794640053176776130566),(994,3481959),(995,1638485),(996,3481969),(997,1148520721666203798),(998,1703885825068828578298268649308164),(999,3350805),(1000,3186967),(1002,1013430876196380832),(1004,1139516820946329778),(1005,3350807),(1006,37782916828106973113630756),(1007,1711436586065731685),(1008,1474612),(1009,1441256888481480736),(1012,28683330126454147512456834814838538996538088325138),(1013,3416349),(1014,8449568162993812086937),(1015,954858789118541908),(1016,8523395679382683590806),(1017,3547421),(1021,3318049),(1022,1032480380770745187785400262701),(1023,11419197076555677939049360733958707010131013451780),(1024,138551887888469),(1025,3252517),(1026,1148520721598955670),(1027,3350821),(1029,3252519),(1030,139103053717600),(1035,31434469602905265302405128),(1036,1035953822672158825),(1037,3547433),(1038,37783433354926297895436300),(1039,53175367128014906097874914103143931910),(1041,35667481097691519665963040),(1042,1148539965200285846),(1043,131956697792617),(1044,13208364209366676987945),(1045,3547437),(1046,2271823009066154195719340926566406),(1048,77077323026168209804099718),(1050,3350833),(1052,945856013413159092984067604598),(1053,1396185707433091094),(1056,1603340847884836900),(1057,1139532766214004890),(1059,3449143),(1061,3547447),(1062,8892344074403931758745),(1063,3219781),(1065,3547451),(1066,119997251088368065889673222),(1067,79),(1073,869292046204256390),(1074,14228324449),(1075,69822587350213885338714246),(1076,3252551),(1077,3252549),(1078,3318085),(1079,206715769757737),(1082,1876102),(1083,6899902022815817564188),(1085,3318111),(1086,1711436585125978141),(1087,8892199942721033724057),(1088,57430913249740898260172950),(1089,14228717593),(1090,1884262),(1091,15053020595190753755202),(1094,1753174),(1096,95668115996806),(1097,1396149973036736550),(1098,1396149973036736534),(1099,33249445000048514215288873),(1100,88521223381088),(1101,14362935381),(1102,968380035307593881),(1103,1376296),(1104,540417582215828345356596821566431277760518),(1108,1072120151775430226237511245853),(1109,119697676230353639839383581),(1112,3514721),(1113,8855464068462991482920),(1114,1582191373794443236556237485244420),(1115,59380540940324),(1116,2941285),(1117,869295345141883030),(1118,3449189),(1119,3121509),(1121,1085498366040080493),(1123,815246651652546713),(1124,72845197015620544632070284),(1126,74355727132375418508853392),(1127,1148520721598988442),(1130,8191322758109069492358),(1136,13423018081),(1137,139104396091436),(1138,14362935448),(1139,2548021),(1140,279253417023684628),(1141,250093812170447533423001124868),(1144,1245281),(1145,1835160),(1149,1753113),(1150,1753240),(1152,58337570702943275355152518),(1153,58337681405925716353351833),(1157,163421989087109479419942584324),(1161,210015244378174),(1176,837765198806908986),(1180,517249969199395741771411336494911381028870),(1182,266418961505873197272572776792109831186956507337129990),(1186,117659959255191),(1188,1031445275242733716),(1191,1013428126947205273),(1210,415961757322706005379592093700),(1213,21103888012457994960991766700489900038),(1221,139648178307157),(1225,12913153249393756512286),(1229,7859033637662579933320),(1231,13134545706773861965860),(1234,125357748199465),(1236,1022608296107129605057883390007),(1246,11437553318590417379366),(1249,8855234388183685071007),(1252,89464347821972611783745544),(1257,111225344855152482161369129),(1261,111225861386506744800010320),(1266,32644797613767974040477737),(1277,107598382910851807952838692),(1279,7010591510958326489190),(1280,8523220012605446946950),(1283,15369674953),(1292,109963645722682),(1295,572025879401398364),(1298,125357748953229),(1299,10920981424784978264072),(1303,63474998036789785775437818688744964119),(1304,945856013413118532549874761846),(1306,15237582629114894729278),(1309,1441187619047579689),(1319,13134644787066249257001),(1321,117659958681654),(1324,139103321940125),(1326,1013427027905683616),(1327,109962438172777),(1329,9371810715761507786807),(1331,8377244297794979301006968348926005),(1332,2150098839976533167854894152990724),(1333,999920077515260000),(1335,837769594772398143),(1337,7416419872882147139732),(1338,1139528917520195737),(1340,118203875909655),(1342,135254830145686),(1344,15532721522146049073188),(1346,138001327235220),(1347,121509793833158),(1348,124826276812127627341389865),(1349,7121289985950198530201),(1352,117659824562228),(1357,1387207652819820585),(1359,206716105793639),(1362,14362787959),(1363,90673421170501635002310673),(1366,999917328065290393),(1376,4685981958111746170921),(1381,74355948497810652570968233),(1382,1441187618107924497),(1384,1441214007527841809),(1385,1947304455407727419391091312623622),(1386,2576128492272046993798200480104454),(1395,1441214007528112173),(1396,131956832239721),(1397,1031445275242807497),(1398,886458768070675113715790438441),(1399,1139543211641413805),(1400,14362542177),(1401,71946757434231248684068749769456197638),(1402,117661166739542),(1403,886458763938104537795170590761),(1404,9224362949183414984863),(1405,229256698241116),(1406,13208332683067693391913),(1407,3416373),(1408,3088693),(1409,13489995910),(1410,3121529),(1411,25569443944),(1412,563017031550337128),(1413,93696104843582412627001375),(1414,14093884496544566927422),(1415,208915598770235),(1416,3449141),(1417,517249968732870609721648218416342255255558),(1418,95668787273831),(1419,1139548160517480629),(1420,1139548160517742805),(1421,2150158270771006118228631549427716),(1422,864796144299327633),(1423,16980516964),(1424,11437661434119002185778),(1425,3547457),(1426,169328482099220),(1427,3481957),(1428,196266382737444),(1429,139102986403898),(1430,14647012050793696116740),(1431,29233489522750069109102477161628479718023365828614),(1433,3088705),(1434,207262304419872),(1435,842274297536028825),(1436,1139511872942653613),(1437,1638472),(1438,3383607),(1439,285875567684737331922430078477902516278066720272482310),(1440,11843341154166113714214),(1441,3383655),(1442,1080995317913796785),(1443,1040449724912943272),(1444,60453080175277036731432984),(1445,7121298999747328475305),(1446,53171067177950769392573696896862978054),(1447,959366238378991769),(1448,117110270763161),(1449,828761849185149081),(1450,3416445),(1451,3121473),(1452,57430728741759512744583192),(1453,169328750534676),(1454,4612140932570844381229),(1455,1148555359906439351),(1456,1387164214124494889),(1457,1139511323186798745),(1458,16175112365),(1459,1711437685778456597),(1461,8523395679382079463577),(1462,1387164214124494893),(1463,11437445230550093045801),(1464,1387137825644060713),(1465,32702415028987189600061777988242621852080230498310),(1466,846776247090618516),(1467,886458763938104537794700689430),(1468,15200689142614528024629),(1469,1080995318115123374),(1470,1013405584475758726),(1471,1711436586065502237),(1472,117661166641224),(1473,3121467),(1475,1108007568553976006),(1476,3547445),(1477,107598382910851810972770345),(1478,14093884482798926438459),(1479,51177326554227825285614408649511403526),(1480,886400735498763035597200613417),(1481,139104999669869),(1482,1711437685778554909),(1483,314473646569695690826415726614),(1484,1108007568553975958),(1485,170428463505415),(1486,3984960646211776692265),(1487,277332120513269112250800029745),(1488,3449209),(1489,139100771778741),(1490,549700692440473184699245199412),(1491,3383679),(1492,116010826244244),(1493,990909028359381140),(1494,9335011874132884627609),(1497,37783433377478385121165360),(1498,1108003720128938134),(1499,1490998),(1500,4612172457769041264672),(1501,1139534415213011092),(1502,1139527815324213374),(1503,1013427028241064093),(1504,2150158270771006118235229424582662),(1505,115457101795695840444506167),(1506,122610177507483),(1507,1387138925356941332),(1508,34155954888285161131450388),(1509,1245208),(1510,38388006913682203868504096),(1511,833265447134036008),(1512,1085498366040219817),(1514,11806208975237504278545),(1515,869292046472691846),(1516,7859141737247776358536),(1517,2941237),(1518,1085491220020011168),(1520,208915598639163),(1521,1026915276597567525),(1522,531481934996832288),(1523,1711437685778587693),(1524,8301904129062719373448),(1525,1523770),(1526,8412440461270913384512),(1527,1040449725517078678),(1528,129757741752521),(1529,119686534126683053747314694),(1530,122060220711091),(1531,139104127131760),(1532,4685765761137155244052),(1533,140204713017564),(1534,93696104951668803683893295),(1535,1040432130579177608),(1536,139104999809221),(1537,1085468676877262984),(1538,1139543210835943593),(1539,1139543211641249949),(1541,531481934191542292),(1542,1387138925357015081),(1543,1148536116775272598),(1544,8301863581822666064008),(1546,8892159402078050238600),(1547,9076667381809868628118),(1548,1148524020670529670),(1549,210565000568940),(1551,11806641322452408672273),(1552,4353900032388328095780),(1553,1148522920890466438),(1554,76471679362600695548346502),(1555,208915598639155),(1556,109962437763112),(1557,116561655111764),(1558,3449173),(1559,62870636635070971071570060),(1560,1441187617906696224),(1562,11585127269531094761514),(1563,13134581738870691110980),(1565,106115490046133),(1566,4686035995256739479588),(1567,208915733127276),(1568,139101174423733),(1569,169328750534692),(1570,1333157856262234119),(1572,25233973352),(1573,1085473624947933318),(1574,905324691983769753),(1575,905329639786094745),(1576,1085478024068276377),(1577,435610616084571177475839600679008529055752),(1579,9076838533990012346537),(1580,13208400242012121243718),(1581,3137845),(1582,120960977641668),(1583,1441221704109449264),(1584,63144577091456966753701091441725644806),(1585,9298154428528259072029),(1586,1139543212849717456),(1587,1148557009375551696),(1588,13134590746069945851940),(1589,1139548159443738805),(1590,14093884496544566927454),(1591,563017030879207465),(1592,869299193029795985),(1594,72844901921771207070580870),(1595,9224241334949502181530),(1596,1387155418031357977),(1597,57178296066084),(1598,89464311009554755215458312),(1600,89464311135655545251635236),(1601,208915598770275),(1602,114861087508179586827198500),(1603,135803914608742),(1604,1396180759362289671),(1605,4612172442925231693872),(1606,5071211536932491250450796930990230),(1607,11437445230550093021225),(1608,7932928714643804045465),(1609,1387141124380270633),(1610,940942028867007175288410570788),(1611,2080894),(1612,11437512782895236112425),(1613,1085497266528592041),(1614,16980598910),(1615,7932955738440927092889),(1616,7932955736791659724953),(1617,1441214007527940128),(1618,107598567396306945705582628),(1619,968389381894627481),(1620,1130521717259034777),(1621,65305546110558776927524043133746167844),(1622,11363649243207575085076),(1623,13171443665532405186568),(1624,1441187619047448601),(1625,14610298737421724516418),(1626,7464535870465914864165530463174736),(1627,8523251547150365376681),(1628,122610177753243),(1629,138003474981060),(1630,7859182273494592667801),(1631,846777897163366428),(1633,14462598659850004201478),(1634,37783101313563760603562032),(1636,169328482099236),(1637,1860053724232704050),(1638,7464758664006427647793953608433680),(1639,37783433354957087979618340),(1640,37782916828106975730884644),(1641,9261121310098747441318),(1642,72845197051661987108601990),(1644,959374485118951572),(1645,7859258841836291260553),(1646,1720444884832141391),(1648,135804451725508),(1649,11437512780696078565398),(1651,32644797613767974040444964),(1652,49186790657690541945617043362045624329),(1653,945879886451055117350778314799),(1655,102816485318804),(1656,869298094323605652),(1657,1736801),(1658,1711436584387567645),(1659,11437553339481406758953),(1660,9334921800491069710505),(1662,1139546511585804493),(1663,140203907670214),(1665,93696104730988573316489263),(1667,14093884498194169839678),(1668,472948712347018595385086255249),(1669,8892235968219517862033),(1670,1108018014987870374),(1672,14093884496544901898271),(1673,14462679751585358856222),(1674,117659824463924),(1678,1085493969402249260),(1681,109964048375872),(1682,109961364021272),(1683,15237830327094399754299),(1684,1026913077574344741),(1685,117660629770304),(1686,905319193217540233),(1687,1441187617906622481),(1689,1582191373794258791636246970105860),(1691,10920940892388331929605),(1693,1441205211435089949),(1694,37782916828106975730901028),(1695,1245269),(1696,13134568226422339739683),(1697,567611758935757454295969254151111464501252),(1698,208922041376893),(1699,65139919988403118505392991128179048454),(1700,100067638698036),(1701,6789226077372927352856),(1702,16980418672),(1703,89464347776934416151093256),(1705,139104126632036),(1706,25233784931),(1707,1441214007528112169),(1709,1736856),(1713,207262304419888),(1715,1736729),(1716,1396215947962236935),(1718,999917328065093785),(1719,11437445230550361497641),(1720,1441221704109383721),(1721,4888538611627161988944772733599797),(1723,13134568228071808999492),(1724,277332120402588647808542720049),(1725,1711436583582261277),(1726,10920972448372451778596),(1727,77076142272406910624071814),(1728,13134563722822712401961),(1729,828761848849604761),(1730,138551887888481),(1731,14093884494344469831742),(1732,8892199939423304261792),(1733,206716105695273),(1734,1139548160517644384),(1735,1139548159980765381),(1736,37783433336941040000933929),(1737,7121298993149721706653),(1738,8892199942721302167709),(1739,89464348038150891925479432),(1741,9408947486809692741830),(1742,1148541614467752134),(1743,959369537115234457),(1744,14499438109751106387972),(1745,4169428086949006385193),(1746,968391031162069145),(1747,14647093138680357363716),(1748,25233784887),(1749,1148541614736187552),(1750,8412706207741372891336),(1751,1112512817314111641),(1752,1013427026160492697),(1753,9076667381809868628134),(1755,102816686710957),(1756,309519166034501308108228821040),(1757,102816485187737),(1758,212947450041573385342862540804),(1759,38388006841624610300231709),(1760,14056968488198980911154),(1761,1135009372893569078),(1762,120960574709908),(1764,959367887847628934),(1765,76473782489603825691410632),(1766,1026937827123331220),(1767,1139548159779446972),(1768,107598235323386771133603881),(1769,139104396075196),(1770,7121289990348245041297),(1771,139102919499964),(1772,1387164214258737193),(1773,111225344864159682825420845),(1775,14093884494345342271579),(1776,1085493418639671340),(1777,1139548160517742797),(1778,1603406818917769252),(1780,2576170576490284032236265043787782),(1781,4259615215139179625607818890244983145778774022),(1782,120960709206212),(1783,6004048852978029629298393301196838),(1784,64684320570944889677881480),(1786,100616656707686),(1787,9076766473646994014360),(1788,125359158362309),(1789,881479806750528351035410128994),(1790,959374485118951577),(1791,4686036004053637849120),(1793,13208440776058035019846),(1795,1031445275377049801),(1796,15237582630764162039870),(1797,101167216934956),(1798,208915598811243),(1799,21103644591356310488466182758950109190),(1800,89464680070535919931039782),(1802,940942028867007175288410570820),(1803,107605761626497342771732516),(1804,13134635782615975370820),(1806,6973684503757633945628),(1808,1711436586065551445),(1809,314474552895314696800511041572),(1810,208915598680155),(1811,13208400242012188368963),(1812,139104060137645),(1813,562187348275498763073344709732034985476134),(1815,8412553061708635938874),(1816,1085498367919104169),(1817,25233776681),(1818,8523364153085176242329),(1819,7121289985950198505625),(1820,13577312604388730216457),(1822,1108018015256764582),(1823,127008023036070),(1824,107598382910851808959569961),(1825,982954919004746136508650536964),(1826,107605761608481292780216356),(1827,828761849185116188),(1828,69521536626555177147433046),(1829,55531981414441),(1830,76774722537298939386192025),(1831,1148541614467727558),(1832,10883930309550351187974),(1833,138552827412565),(1834,596756921153905560773511413894),(1836,1441214007528054831),(1837,8892371098751414640776),(1838,14020912673430140526628),(1839,69827377856616),(1840,208915598762085),(1841,6715389554328785559589),(1842,60453080139243292447654032),(1843,21104029944759379108411043335368843270),(1844,126039814538455210204176408),(1845,103915996815404),(1847,1878069769794969629),(1848,87046200998802779254521880),(1849,13134644792563942072356),(1850,7121289991998519304368),(1851,120960574963846),(1854,291314940618056390674336624196139776385052),(1855,14093884496543895527471),(1856,117658549944471),(1857,905329640322965649),(1860,4612235519711247114276),(1862,196271215050844),(1863,527425930801901020290755633250),(1864,596756620472121291539735584902),(1865,4169428086949006450733),(1866,103366442524730),(1867,508963389520125997),(1868,4888630234907617687855755733180550),(1869,58337644476375782539436084),(1870,1391671665398423588),(1871,8892366595151720161416),(1872,13134568225872584187940),(1873,64684320570949837614424209),(1874,1607853794636169308),(1875,1139548160450330797),(1876,1031441426750709908),(1877,11363613230904304377892),(1878,109962438385801),(1879,1144036915731415198),(1880,139104126631980),(1881,12148170806),(1882,74356059205296692592320662),(1883,12064494896574430781444),(1884,119988322805682997972582406),(1885,9371972910221762240575),(1886,100064081485887),(1887,13540261456164526620678),(1889,1139543212648267964),(1890,37783433323401100503883788),(1891,1031441426616492230),(1897,846779546632364180),(1898,1878069770264682516),(1899,1396185707433091110),(1900,139104999809212),(1901,107599010140684363212816420),(1902,1080990369708310633),(1905,1108016364579774630),(1906,89464347903039054343880729),(1907,4686036006805034541148),(1908,10921224619164856254472),(1909,1026937274548166740),(1910,532369833900643925107808567430),(1911,846777897163399321),(1912,1080989266169692265),(1913,139100905971740),(1915,93696104699460626340290579),(1916,89464348029142592689324040),(1917,1603340847951945795),(1918,10847144907794861588519),(1920,1139540463197839517),(1921,846777347407552660),(1922,117108257234972),(1923,100617461899412),(1924,28253798504),(1925,869295895300218908),(1927,119857371897885),(1928,1711436586065731629),(1929,973047167450103448657668915204),(1930,1711436585461456925),(1932,824258249222234265),(1933,1711436585461579853),(1934,563017030879215719),(1935,206715770150967),(1936,324047161981408834964442985315477113953394280393752582),(1938,111225344864159679268397065),(1939,218258830065735),(1940,1441187618846335024),(1942,9076640358562769715350),(1943,1441221704109482016),(1944,139103053717532),(1945,435577381976939552253579224846621923803142),(1946,1085491218744918212),(1947,1031441975901601876),(1948,120960709206150),(1949,13134617770966043172905),(1950,107598567396306946577735716),(1952,117107921231941),(1953,7221164292125854213384987365621828),(1955,9224480051020600803506),(1956,140203773485158),(1957,16845856894),(1958,4248464844534060541382599131103572648217739270),(1960,76169115852778617606996012),(1961,1026915284315185189),(1962,869290396399902854),(1964,1076490617700843655),(1965,104465954168967),(1966,135254360342663),(1967,1085493416491925548),(1968,1139540463197724829),(1969,3800484176835083935785),(1970,109964048474176),(1971,1139531664621174828),(1972,237708971094869580593655521284),(1973,139104395681965),(1974,1139511323186634810),(1975,53171067135856878937199985573459329030),(1976,14462814868921438257198),(1977,118211594346649),(1978,118209782374553),(1979,11621998270469320097842),(1980,12913707192698014449694),(1982,14020088513049668526157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c61a84bd1eed 0x1a9422b863f0c7a 0x13ea08fc7750eee 0x47c48a884b10a6) (w 0x1b445688d9101e 0xf2c0bf827f0f46 0x2e442c828f079a 0xac0148600823f)) (q (w 0x7c659b89a68277 0x1ccc4d68b371491 0x2dfc00742038e7e 0x8c671988ef16aa) (w 0x28ec1bd8ca11ca5 0x1ccc5248db713e2 0x2c8c16a82310e7e 0x1dc2118ce3311f2))) (q (q (w 0x263c51d837b1942 0x98616a8db7166e 0xb541c18b531329 0x3c6451d8922850f) (w 0x98414382250a5e 0x2e9c28c85a919ba 0x23e45918d7111da 0x38cc11882030e1a)) (q (w 0x2a3c0268e488407 0x143c28d8717138e 0x1464005876d078a 0x2632118c5f50e1a) (w 0x9861998e1d1dde 0x8c2143c2d51c8d 0x2a4a101cd4b0406 0x8c656b8ac3060e)))) (q (q (q (w 0x27b4650837b1475 0x28c459d4299958a 0xb5414c888d01d2 0x1cbc315823116ca) (w 0x2e9c5918ba1091a 0x2414287851b190e 0xf145bf88ff1212 0x1ccc386876d0996)) (q (w 0x263c1aa82ea8533 0x23bc5aa8be705aa 0x2cdc386862b0e5e 0x8c2174c299043a) (w 0x7c2118c6330a1e 0xa1a0f8c29905d2 0x2f2c38680070532 0x39344464299801e))) (q (q (w 0xf14287876d0802 0x271c66a8a8e85d3 0x684085808f01ca 0x18c287851b0182) (w 0x11c03d42eb85aa 0x98439481f71caa 0x1db410e8729091a 0x11dc3f4407b878a)) (q (w 0x9863838dcc83ef 0x1346e642ed85da 0x13420085e485ef 0xcde3428f608637) (w 0x3a7a1a4c7430ec5 0xc8c0268c9f196e 0xc8c5ff8e9886bf 0x11621b8c04d0bca))))) (q (q (q (q (w 0x2c4442e8d571476 0x11dc31b8cb310aa 0x30fc3ad854b0eea 0xf41168909122a) (w 0x342444843bb8e66 0xecc1d882bd16fa 0xa4c56643b18646 0xf1e3338e228767)) (q (w 0x10963998aff0f79 0x91222ac0c700c5 0x15bc73b42458712 0x1cfc517883a88df) (w 0x23a224ccba7167a 0x1ea445144d18162 0x173c2fe44fb8b26 0x27a45b28ac68a5b))) (q (q (w 0xf1e0ea83c68a5f 0x51423b8527173d 0x37141774539987e 0x174e0e78c4285df) (w 0x18f6546800b152d 0x277232dc00b0aad 0x39da349c99906b6 0x100c73b4699898e)) (q (w 0x138c20984968d3f 0x1c0c3a18745092f 0x1afe002856d1b9e 0x1162363c80d0ecd) (w 0x1dc62a387178aaa 0x1da23d4c63708b1 0x17a23d7c74706b2 0x39a447747b38dee)))) (q (q (q (w 0x184c101872f063a 0xc7465047bd8e1a 0x18a458447e585aa 0x2a343f3c7330cce) (w 0x28fa3fbc70d157e 0x52407c96f0fca 0x2b1418e81f10e52 0x1c34003897f1592)) (q (w 0x26243f3897683e3 0x7c440748118e1a 0x27420f8c38306f6 0x7c2439cae10112) (w 0x1ef43f288ad8a1e 0x1f9c51647bd86f6 0x1fdc40887bd1436 0x7c23dec3890e1a))) (q (q (w 0x349418e87e50406 0x2244db41f186f6 0x143c0f847e7948a 0x7b60f689e683e3) (w 0xe0c0f8897d147a 0x7c61c48bb70f7a 0xb54101829910e5 0x262455f8a2d063a)) (q (w 0x26fa3dec38906f6 0x18ac3148a950876 0x2f9c40048738c26 0x1c3439788ef16aa) (w 0x21ce16c887291b7 0x236c3148a371436 0xe0c1bd87f71022 0x99c44847f78712)))))) (q (q (q (q (q (w 0xc5c34a80310dc2 0x1cac4a780e90ee6 0xdec3868e7d0b26 0x1ccc16c85a9071a) (w 0x1f428785f50856 0x21cc2e4813b1c1e 0xdc4518b4306f6 0x2e9c3998cdd0d26)) (q (w 0x264c3bf48118e1a 0x1a4c01b88a31022 0x33747be864b0a8e 0x398461f814516fe) (w 0x2c2d4838d0e66 0x23bc5aa88ed174e 0x1c341bd88730e5e 0x1a4e3868007001e))) (q (q (w 0x1ffc4dd8c9f14e1 0x267c20581cf038a 0x32a464648118b92 0x2a3c3958c9f01d2) (w 0x172409d842b1022 0x179a408c8730bea 0x1dfa46dc1cf1c96 0x243666e80371a26)) (q (w 0x2d644dd83f71ba1 0x16a4408890d07fa 0x1ccc66e82d910e6 0x1f842a4850f0e1a) (w 0x30fc0a28f7d0a8e 0x2c1c687331cc2 0x2e244768ba71686 0x23bc5aa824111f2)))) (q (q (q (w 0x1c341bd88730e5e 0x2f2c50c8693001e 0x1a4e0f887f70706 0x207c725893d05c1) (w 0x23e45c48b23039e 0x1c3439788ef0482 0x327c2898ab48fef 0x280c43987f7138a)) (q (w 0x251c5368a3d151a 0xdec349897d153a 0xe245db81f10706 0x13642f441f18f7e) (w 0x22f45b682e70dee 0x75448489051712 0x1cba349c66717ce 0x2e8417384dd0bba))) (q (q (w 0x241437c8b89185a 0x22b226ec4631212 0xdec18e87e50406 0x1fde194824c8bbb) (w 0x17761c485dd176d 0x184c77580891575 0x2c2433381ec9023 0x28f451082d71022)) (q (w 0xe0c1bd870d0bba 0x1ef43998bcb0712 0x156405d84dc83db 0x1376399870d16fe) (w 0x17760e78eab11b5 0x9045aa8145113e 0x1cbc47c88ef1712 0xdec16c835f0e1a))))) (q (q (q (q (w 0x2046315889e8f7b 0xb641af87e10f7a 0x3c1c18beb06f6 0xe245db870d000e) (w 0x3bac1af8abc8f7b 0xb8240fc2d90c46 0x22a446d82e70ea2 0x2af41af89c5039e)) (q (w 0x23bc32c8b890482 0x207c3978b0911f2 0x2afc50182d90e66 0x251c5368a3d1442) (w 0xe0c1bd870d0f7a 0x7b40f88bcb0712 0xc74101829883db 0x1144696844a83e3))) (q (q (w 0xa66074859b084e 0x25f20f6c1ed0f7d 0x1db41e280ff0a32 0x7b60f684518e1a) (w 0x1f9a03dc07b1109 0xb5418e81f10406 0x18f228cc38306f6 0xd7417c47518a36)) (q (w 0x146c17381d513c2 0x1d1c3a887e10176 0x21cc39788f91712 0x3d9a17cc70d06f6) (w 0x136472246738ce6 0x1424339475185ce 0x2c228875103aa 0x23bc12088f91712)))) (q (q (q (w 0x1f8438688730e5e 0x1f8217cc37b05f2 0x2ba2284c3831eda 0xcfa21dcef10876) (w 0x75419189ef1eb6 0x2e2411682e7139e 0x2abc21d872f11f2 0xb643868a7f12b6)) (q (w 0x73c44f433f8256 0x19ce14c8b6a8877 0x18ac28789cd138e 0x2bfc477872f0c26) (w 0x12bc1af843b05ce 0xdec28480bb067e 0xcfe16c870d0016 0x23bc5c482410ea1))) (q (q (w 0x18ac386872f11f2 0xd7c21d8795131a 0xbe419f87e10cb6 0xe0c0f68bcb1eda) (w 0xbe616c845106f6 0x2b0a19fcd531e01 0x38cc2878ad70ce6 0xd7c4e5822d11f2)) (q (w 0x269c28d8a93095e 0x2aa456c8a09067e 0xb6417c895314ee 0x7b45e58f6d0016) (w 0x2fac228837b0706 0x7b608d8ebd0706 0xba217cc70d09f9 0x184c5d242e9863a))))))) (q (q (q (q (q (q (w 0x2e843bb872f0b0e 0x146c47f8905174e 0x1ccc5bf833f8a1e 0x10ee38682e9141e) (w 0x11e6386862b08f1 0x11e44e883b106bd 0x25845598a8312be 0x10ec28d84dd1532)) (q (w 0xd7e386800705b2 0x27d4399833f1af5 0xcfe38682e9141e 0x274421dc3230f19) (w 0x5f42878479023a 0x2acc541895f1532 0x2ec26e851b17f2 0xcfe1af833f17d6))) (q (q (w 0x1b8c26484870b05 0x161c13d824f0a0a 0x1dd43bb83cb0d2a 0x2c8c39580e9095e) (w 0x24245618a93174e 0x5f4287851b11fe 0x2b6c3998dbf16fe 0x7b4228812b067e)) (q (w 0xcfe5e5870d000e 0x1c34003831d00f5 0x2f2c18e820303e2 0xec400a407b867e) (w 0x1ee03d87e0802b 0x109c25782991559 0x80e4e689bf138e 0x80c191848d0029)))) (q (q (q (w 0x18ac314850f190e 0x51200ac72f0c26 0x3c101c62b0bba 0xa7405a818c8533) (w 0x9640438d11016b 0x1a4c3ba83cb079a 0xd7e386800b0e66 0x9045aa8299001e)) (q (w 0x23bc5d38b231712 0x1ec00a88ed11f2 0x11442d4876d078a 0x2f2c386800703da) (w 0xc741754015867e 0x304203dc9b31242 0x281402685e509fe 0x123417589fd174a))) (q (q (w 0x143c643807b0646 0x18c309862b0c52 0x249c17c42998e5e 0x23b45d38913141e) (w 0xbac18e828685d7 0x11443b683c50532 0x2802143c70d000e 0xf7c21383c9129e)) (q (w 0x27344d889bf138e 0x18a459d42999242 0xc8c24683710763 0x2744349829886e3) (w 0x18a42878c8706e2 0x1cbc03186130c56 0x292214cc70d0eda 0x2d32101c5d30406))))) (q (q (q (q (w 0x2cfc3ba43df84b2 0xd7c4af8a490e7e 0x2d5448983cb0406 0x2e9c5918b890482) (w 0xa6447688f911de 0x16a41e28015050e 0x1c3400381ed08a2 0x272a00ac33f1796)) (q (w 0xc1c56b8e330876 0x146c5618a9301d2 0x269c0d082f90a1e 0x254c5548adb12aa) (w 0x11445e5833f002a 0x8fc4cf401583da 0x315c56342038c2a 0x8fe7788ae9104e))) (q (q (w 0x27344df8307138d 0x321c11f83711242 0x184c31586290a1e 0x3ac4372423f8e5e) (w 0xa662b18678850f 0xcfe59d8bdd095e 0xf3413d817d0a36 0xd7e47c8b230796)) (q (w 0x27821b8c0bb05cd 0x196a19bc99d066e 0x1db41e2823f06be 0x1c3400581ed08a2) (w 0x27aa11fcbcb002a 0x8b451d8a0916c6 0x2aa453b89531646 0x1cbc719823086bf)))) (q (q (q (w 0x28ec4f5423192aa 0xd7c4d38575180e 0x1c3411888f91646 0x2a4a118c00b15b2) (w 0x143c28d8ac3043e 0x8c44e5832312aa 0x8fc0058ad903da 0x5622880151796)) (q (w 0x1cbc30980b90031 0x1c345bf84fd11fe 0x2dfa00cc7330016 0x2d5400782318e66) (w 0x1c34315872f11de 0xf3420b8f32847f 0x2e6c489870d1ae2 0x25ec1fc8afc86bf))) (q (q (w 0x39c41e8443b8e1a 0x1e746bc82810ff2 0x2c8c005858f0b22 0x23b45d3891311f2) (w 0x93c60f8cc288f3 0x7443e085411b42 0x194c2e586a10eae 0x90425e859108f2)) (q (w 0x1dd44778b551efa 0x2cec68385870e66 0x244c5cd843b0a36 0x2e9c47c8b231686) (w 0x18ac39788ed167a 0x26a444685a90e1a 0x2cec6838587110a 0x244c5cd843b0a36)))))) (q (q (q (q (q (w 0x23b459e8ba71686 0x11e6386862b0e5e 0x29ec4d4850f14e1 0x161c28d8b3b08f2) (w 0x2cf45cd843b1a0e 0x23b45a18ba71226 0x3c386862b0e5e 0x1c34003823f176e)) (q (w 0x18f44d48ac6847f 0x9ec143447995be 0x12bc2e2817d07a2 0x143c23c42879676) (w 0x2c3bb8587050e 0x23e45918a3b174e 0x18ac39788ed0a36 0x179a143c6950e1a))) (q (q (w 0xf44006820107ee 0x235c3d1817f01b2 0x78c0f086a511b2 0x1cec17f82fd03a2) (w 0x90400586f30de2 0x2f545d3891311de 0x2cf45cd88f91646 0x1c34315872f11da)) (q (w 0x19c477d400d850e 0x23442c9871f089e 0x78c3e1806d114e 0xbfc17e81d102c6) (w 0x1bcc378873b0e7a 0x10ec00687750ef2 0x28ec5ea8bb71736 0x2d0c59e800b0b52)))) (q (q (q (w 0x23bc12088f91646 0x1cbc4768ba71226 0x8fc3a9870d0c56 0xd7c5db400d88a2) (w 0x2cf45d38b23001a 0x18ac39788ed11f2 0x3638684510b52 0x394a06cc015176d)) (q (w 0x25841018a99043e 0x36841f341638652 0x30dc2c9840f097a 0x58c35284570b96) (w 0x2e9c2d4870d0eee 0x19a42f041639506 0x7463788de9081a 0x235c0e881630ee9))) (q (q (w 0x1f0c0368cc3114e 0xf34507827f02fe 0x2c14781730796 0x2e6c12088f91646) (w 0x23b45d38913167a 0x23bc5aa82311506 0x20b20b1c70d0e5e 0xf340c2817f19d6)) (q (w 0x244c5cd870d0796 0x8c44e8816303a3 0x2cf45d38b2316aa 0x1cbc47688f911de) (w 0x164a0b1c00b0e1a 0x1f0c00c88a708a6 0x2e9c5cd89131a0e 0x8c428788ff167a))))) (q (q (q (q (w 0x396c56440198e1a 0x2b8454c850f009a 0x8c410fc9d10403 0x28d211fc85b16aa) (w 0x8c400c88ff04b2 0x5fc10f870d0e66 0x16a41e583cd030a 0x58c3098629047e)) (q (w 0x1dd41ef83ca8033 0x2c8c5cd89131a0e 0x23b447c8b3d174e 0x10220b1c7330e1a) (w 0x2cf45d38b9b1226 0x1c345f3827f11fe 0x87e1e583cd010e 0x1dd468882590169))) (q (q (w 0x55c17d40b5810e 0x202c3fd81ef031a 0x21c14e882f1066 0x3843e887f4847f) (w 0x8fc0358b97031a 0x175c3e082cf05a2 0x2d540a28c3f099a 0x2d448a890f1096)) (q (w 0xf2c1e68087043e 0x1cbc30987330016 0x1ae38681630a1e 0x161c2a0824f1675) (w 0x2e9c5aa8d07028a 0x684035885910b6 0x58c39780630c52 0x3d42035c70d0b52)))) (q (q (q (w 0x283c20b83291ede 0x23b40b98b3d174e 0x26b44af8a831566 0x8020c6c70d079a) (w 0x80639786130c52 0x80447c8b230319 0x1c2d4806b13a2 0x114400380190e1a)) (q (w 0x540068bcb0e1a 0x291a00cc0d903da 0x43c068883b1746 0x80c0be863d009a) (w 0x28341e583cd0652 0x5cc59e8b230482 0x1cbc47688f911de 0x256c53f870d0c26))) (q (q (w 0x2f72035c00b155e 0x9ec0be818d8532 0xcfa100c3cb079a 0xf2c1e6827b02fa) (w 0x184c39788f91646 0xb3408f42038e1a 0x47e005870d0e7e 0xf2c1e7827b0319)) (q (w 0x12bc026844b0066 0x143c5d18a3e831b 0x2e9c5cd8913023e 0x109c0c68859167a) (w 0xcc2d483291d22 0x47e257804d0896 0x28120c6c4af0401 0xdc2100ca0b084e)))))))) (q (q (q (q (q (q (q (w 0x2bfc287820103aa 0x112c08f818d10b6 0x80c59d84af009a 0x2f2c228889f0a36) (w 0x3640f68015001a 0x74208fc65b0032 0x23e459e8ba71646 0x109c4f4418d91da)) (q (w 0x134602844b13da 0x143c44f8b3b095e 0x63439786130c52 0x2c228865b023e) (w 0x540068bcb0e1a 0x47e00c80d903da 0x2c8c1e684171edd 0x23b447c8b3d174e))) (q (q (w 0xbd4563418d8e1a 0x746413850f009a 0x1ac56f818d0e5e 0x16a44ad8aaf139e) (w 0x2f2c386800b08a2 0x3640f68015001a 0x632035c11f0032 0x2cf45d38b9b1226)) (q (w 0x1e5459d418d91da 0x63439780630c52 0x1c3422885a900d6 0x6406c81ed1796) (w 0x744574406b823e 0x231c50681730e5e 0x2abc4d589cf13de 0x2c3868a7f12b6)))) (q (q (q (w 0x1bcc6818134831b 0xf3404380b5082e 0x2c8c5cd89130796 0x23b447c8b3d174e) (w 0xcda05ac70d0016 0x1cbc03186290f2a 0x16a4035818d016a 0x345e5870d08a2)) (q (w 0x6406c81ed002a 0x2f02006c7bf023e 0x35c42a5866502fe 0x1ccc5848e61079a) (w 0x2c8c5ea88ef16aa 0x1c34315872f11f2 0x36006811a802b 0x350a00cc5db187d))) (q (q (w 0x19ac26b82e703a6 0x1ae5aa8c3f028a 0x2d647c88ef1712 0x1aa06cc90f1a21) (w 0x34447b7406b95fe 0x2d045a6411f879a 0x341c3ba8e7f0bf2 0x3de20c6c7330e1a)) (q (w 0x11420e8c583114e 0x1c340038bcb0636 0x22420f6c00d0832 0xbc07281df1a1a) (w 0xd0403e8c530412 0x321c5628c31026a 0x1ac719885b102a 0x16a44a58a71016a))))) (q (q (q (q (w 0xe2c1c68bcb08a2 0x80e0e382890a1e 0x2054618834118a5 0x8260e3828910b6) (w 0x2bfc5aa8b6705cd 0x80c074872b0412 0x16a416c889f038e 0x1c0f68bcb08a2)) (q (w 0x80e1c5838d0e1a 0x28a41a08ee90791 0x216c40a8e331862 0x288c03580b50512) (w 0x398c4958a17136a 0x7b422885a90406 0xe2c1c683890476 0x61469742038a1e))) (q (q (w 0xb9c0e381d312ea 0xb241658b231712 0x8c423180bb1212 0x74e1c5838d0e66) (w 0x24445558ba11c65 0x270450e8aa1060e 0x87e386894319ba 0x143c10f81d30405)) (q (w 0x2f2c0f687330712 0x227c0f887e083a7 0x2f2c43b8bcb03da 0xc1c50542038712) (w 0x24a4502823f9c66 0x2e845db82e91366 0x74c1018231120a 0xe245e581ed0a1e)))) (q (q (q (w 0x3a47ba820883a7 0x1ac7198a3f190e 0x27d473380b50a1e 0x26dc4978a331472) (w 0xe2c0e98a6f0a32 0x7b42d48383071a 0x47a05acbcb08a2 0x26ec035885b121e)) (q (w 0x1ae399870d123e 0x7f442d84d715f5 0x2e8411f411f9476 0x7c442e8a051252) (w 0x1c34003807b1476 0x36ec4d9407b8a1e 0x68412741d3931a 0x51403185870a82))) (q (q (w 0x216c5d38b551a0e 0x74c0feca3b10b2 0x121c0e841d38e1a 0x247c12786e30f86) (w 0x161c34a825904f6 0x341c3ba83cb1476 0x6145d38b231226 0x5fc47f890902fa)) (q (w 0x1c3409582311b7e 0x74625787330b52 0x1ae08f89c100d5 0xf347b787fd01b1) (w 0x366399870d0796 0x21645d3818d0171 0xbe4166872f01b2 0x270448f89b5136e)))))) (q (q (q (q (q (w 0x7f4399870d0016 0x74403581d300f6 0x11442d480b50a1e 0x1c3400381ed1796) (w 0x1dcc2c38a7c80d7 0x187c300407b8c6e 0x11641fc83fd14f6 0x28c418b81df00f6)) (q (w 0x175416c80e90e56 0x22345db870d19ba 0xe241bd87330016 0x221205acb43174e) (w 0x155405a40d99c66 0x2d5461f81450a8e 0x2eda05ac8ed11de 0x3641e48031060e))) (q (q (w 0x2d61c4888d016a 0x2d5403d87710289 0x31bc47688ef174e 0xc41838a451c66) (w 0x3dd4074872b062e 0x2d45378a33147e 0x1754287821f113e 0x1c3439981ed0016)) (q (w 0xdec0358bcb001a 0x26c203dc3890706 0x382441b40b596ca 0x135c1278b5b0b0e) (w 0x30fa08fc70d0a82 0x2d5449b87750f52 0x23b44778225174e 0x342ea84510b52)))) (q (q (q (w 0x151c399870d0016 0x19cc5a3418d8aaa 0x63457d41d181b2 0x7b410f81d111de) (w 0x143c03584af0e66 0x1c345e5800700f6 0x332c32241d188a2 0xbcc1628b79091e)) (q (w 0x22320e9c7330e1a 0x227c0e9850f03a2 0xc418341fd83da 0x28fc509815b148a) (w 0x18c71981a1023e 0x2f2c287842f031a 0xc1c0a4411f88a2 0x1a4495894b1c66))) (q (q (w 0x2e9c5918ba10046 0x23fc48489051e9a 0x87c0fe811f028a 0x7b42d4889f03a6) (w 0x1ec287806b0e66 0x11443868bcb000e 0x58c5a380d880d3 0x16a46f081d105e6)) (q (w 0x2d4228807b0a1e 0x1c3400381ed00d6 0x7c450240d9801a 0xbac11f411f9446) (w 0x47c7af81f11252 0x1c34003800d1796 0x3b5c5a38a44823f 0x2c8c42583cb040a))))) (q (q (q (q (w 0x34720a4c2f3122a 0x5243ba869502f6 0x58c3978e331bc2 0x1a405a80d9023e) (w 0x3439981ed0b52 0x1c03d850f00d6 0x27b2034c4510e1a 0x26c44f48e3302f6)) (q (w 0x1a5413d86e30d02 0x2c8c5d087750796 0x23fc4848905174e 0x1ec28780690462) (w 0x3422884af00d6 0x1ccc0f6870d000e 0x32003c00f0f8e 0x1a6003800b1a9a))) (q (q (w 0x1ae16982291869 0x3c6a03dc7371c41 0x19ac3af40b58aaa 0x47e323823681b3) (w 0x18a06cc55501b1 0x14f45e2414986ae 0xb54044888482b7 0x58e03d8b1a8113)) (q (w 0x1af20c6c50d1675 0x28b20e8c64704e2 0x1c8c44641d386fa 0x7c61628bb683db) (w 0x7f62b8868b17f5 0x173c3ad87170eb1 0x80e03d86f10b92 0x2a4a104ccff1109)))) (q (q (q (w 0x5ac1df421f96ca 0xb141638a12844b 0x8c63418de28453 0x2ee211bc0d71119) (w 0x14ec2d3423f8cb2 0x9c659e8b20849f 0x3322143c1d91c85 0x25c0d8428f83aa)) (q (w 0x33d45ab8d3a8363 0x2fdc714429986fa 0xb4e3878a9e853b 0x16fc2de81690361) (w 0x6c62cc84c5104a 0x9fe1c2827f0795 0x1a9a174ca071531 0x84a175c4911d7e))) (q (q (w 0xc6418742f5839e 0x3d5407f42f985aa 0x8f441642fb8356 0x5541e5823d84a6) (w 0x23e42bf8b230672 0x1ce43978b0911da 0xf2c11e8758860f 0x2c8c5aa833902aa)) (q (w 0x23b447c88ef0afe 0x3c84477423d8e72 0x1ce439788ed11f2 0x1d7c39c8e2e8637) (w 0x184c44243378eb6 0x14544e3433f8f7e 0xd7e1be8d6e86af 0x32121c6c02f0ef5))))))) (q (q (q (q (q (q (w 0x79c5bb43cf8cce 0x2d0c59e869b0c36 0xc2453c860287a3 0x79c30d8b4307a2) (w 0x15b427143098d36 0x1a421efc6ff07a3 0x1cba204c45f08d2 0x189c45e8ba11e76)) (q (w 0x10ee3a38766882f 0x113e22f84690d1d 0xf4228c6230e5d 0xce412e877488a7) (w 0x1ecc1704395872a 0x24244828b89117a 0x308222bc66717ce 0x188c76d44638c26))) (q (q (w 0x123e0c383d288f3 0x24e2248c2c716d9 0x152c1e583cd02fe 0x133634b852c897b) (w 0xe5c19d815f0eed 0x79c2bd82e082bf 0x93a26bc1c7058a 0x12bc5ee85bd02da)) (q (w 0x64170424f8ada 0x23f200cc83711fe 0x14e226ec4e5098a 0x1dd41e58c3f0d8a) (w 0x2e9c5918b551a0e 0x1c3447688f911de 0x12cc37344fd8e66 0x13fe435888a8967)))) (q (q (q (w 0x142639a86530ead 0x2f02286c6610ebd 0x3a3a28cc297050a 0x1884772452d898a) (w 0x14ee39f866e8a73 0x84224cc3930931 0x1bdc667457b852e 0x17aa239c7dd08e6)) (q (w 0x11d6334824308ea 0x62427286ff1e8d 0x165c4b186988b1f 0x175e2b684af0b7a) (w 0x175c235c46b0d3d 0x327458c82310cee 0x1e5c39742318ada 0x2844525803d0c46))) (q (q (w 0x4922ebcadd15ca 0x36ac42180c90332 0xd745de85d70b2e 0x2c643b3868f06de) (w 0x117c0548231193a 0x15b42638aeb08d2 0xdbe1b7806688bf 0x325c63581b111f9)) (q (w 0x15b464e80c5018e 0x5060a088fc818f 0x15b40fe867d08d5 0x110c1ef87868363) (w 0x12c4281810f1832 0x16745af80f30b8e 0x6b42b685bf0b82 0x28246d189b283fb))))) (q (q (q (q (w 0x282c4ea8a0d13e6 0x2c9c2f587be8baf 0x175c7a982e7107a 0x1e1c76e83df080a) (w 0x7f41ea832b0882 0x11ac33d864116be 0x1d9c32581ad14ba 0x7f62b68b190362)) (q (w 0x19043c387010e9d 0x3a4c35b895887bf 0xc44aa89291dc6 0x308c496895d124a) (w 0x56c46783df0f02 0x16fc2e385c10962 0x208a0adc6410c86 0x255449287130522))) (q (q (w 0x308c496893512ba 0x49c3e583df06f6 0x66408281ab01fa 0x49e33d815b02fa) (w 0x1f5425381030899 0xdd4093846b1802 0x6c40a080c303fa 0x2a42b68b190ece)) (q (w 0x8c422f80c7192e 0x1c4450240c7993a 0x7540334103807a 0xf6441841278bd6) (w 0x354c5738a5b075a 0x192c093895513d6 0x2c8c12087e106f6 0x49e39788f911de)))) (q (q (q (w 0x49a0a0c6ef15d1 0x40c0c481b1080a 0x15b427584151776 0x19040a087870ece) (w 0x104c383858f1632 0x139437f84eb082a 0xc7426e41278ada 0x1dc27441419756)) (q (w 0x31ac1ac8141077e 0x1e142ce8767024e 0x163c58c86410f0e 0x1bfc27584130e0e) (w 0x31c64b856d09ca 0x1342063cc9d0462 0x8a4170412781ae 0x2f0449c8acc8283))) (q (q (w 0x56e706854b1e2a 0x3c540ad83870979 0x27c534415b9cb2 0xcec3ba863f036e) (w 0x27e1ca801b186a 0xc0417e816101c1 0x108445c8ea08363 0x7f63338ea4836f)) (q (w 0x30d408a8117044d 0xe8208ac73f0676 0x89e1f983eb0352 0x1f920fec1fd149d) (w 0xa5c3e142318756 0x1eb465b4359850a 0xf7e242841c86eb 0x3b52210c53d1971)))))) (q (q (q (q (q (w 0x1cbc3ff88ef0156 0xf42ed81d9038a 0x199c3ad87350a96 0x1bcc58444418ebe) (w 0x58a22fc66105c2 0x71c22f41638a92 0xf9a22fc62f007a 0x1aac37044858c72)) (q (w 0x1346582875e897b 0x13761208b551929 0x1f020b9c38902e5 0x72c1e745298a52) (w 0xd022c7cb550482 0x82c109815904be 0x56640d8b230796 0xf40b184d30909))) (q (q (w 0x2d543ad847711da 0x2e245ad82c711de 0x1474034434191f2 0x16fe32c8472890b) (w 0x175e19d8b830eb1 0x21c1028e511df9 0xbf419c815504aa 0x212c4298f29079a)) (q (w 0xdf416687131646 0x4d42a58b128bbb 0x3dc0ab85b3105a 0x9543658205010e) (w 0x1d6c23b8f29079a 0xbf417f87390eb2 0x3de1be82cd0e26 0x18cc10284a30119)))) (q (q (q (w 0x222400081ef0b0a 0xa6409781331012 0x1fa458d80371782 0x14ac12d81bb0c76) (w 0xcec19c815d0146 0x3dc42c88610afe 0xdf416682ff05fa 0x24243ac875b08ee)) (q (w 0x1ce4389872f0bba 0x14ac09781f68003 0xf34584875b0146 0x2d5417f833b02aa) (w 0x2cf42bf8b230bba 0x1c4c47688f911de 0x23639c837d059a 0x218a097c6671611))) (q (q (w 0x4ce1f983ed0752 0x1e1a09ac7131611 0x156477341ef8e46 0x1c40488df083ef) (w 0x2e447f8be68123 0x1ce41c9812f0c56 0x12bc76340b98e26 0x96e39f8bc2840b)) (q (w 0x274a110c3990441 0x150c3ab42998cc2 0x2c8c0ad43998e6e 0x56e4778b5511f2) (w 0xf447680190e5d 0x128e1b58e368033 0xe822d9c32b044d 0x18561f683f3057e))))) (q (q (q (q (w 0x186e3a383530ecd 0xfcc1f682b30741 0x18e61438cb28c67 0x3a9a247c295091d) (w 0xb641a2463d86d2 0x19742b9463f873e 0x27a2b9cb6d03aa 0x1ce4788409f8e7e)) (q (w 0x2e2412085728c87 0x2c6a2b9c8f911de 0x2ac22081c50ab6 0x152c5928cc9016e) (w 0x33445b844419cc2 0x115a322c6670f4e 0x1964584445783aa 0x1d640e083408c8f))) (q (q (w 0x23e45c487391886 0xe821a0c8ef16aa 0xd4c11383ed0572 0x734170465b8656) (w 0x21bc47c83411712 0x21bc580845e8683 0x19ae01e8c0a88bf 0x1fba337c37b11d1)) (q (w 0x12338c0110ade 0x1cac4a686738a22 0x1a408d467b925a 0x23e411680631b5e) (w 0x24a4490861f0e5e 0xc8418e83230f22 0x24ec4a180231232 0xbc018880512c6)))) (q (q (q (w 0x3d6c39488850e16 0x1dc498867b0a2a 0x1cac4a6807500de 0x121408d4069925a) (w 0xcfc3f688188cf7 0x2e84289872f1282 0x43c0be83cd10ba 0x1a4e019802d005e)) (q (w 0x1e444a6867b11fa 0xe7c182870b12c6 0x1ca4395806906f6 0x1bc03b8931100a) (w 0x24b4017803100ea 0xc162f2895c80d3 0xb4397856514be 0x1a66490870d0066))) (q (q (w 0x8b403181a11335 0x24a4490869911f2 0x3fc26083230cf6 0xb449d89430046) (w 0xe7c3c8870d1e5a 0x20144b182d9062e 0x1a7e47e802f0062 0x1a86019802f1769)) (q (w 0xe7c34f87910cf6 0x20144b18069062e 0xc4017893105b2 0x24b403b807500de) (w 0x1a7e3508d6680d3 0x24641908f750625 0x24b4018802f0d3e 0x1a9e2cc8aac8d3f))))))))) (q (q (q (q (q (q (q (q (w 0x1c64b851712a2 0x1a7c3c8851d1232 0x24b401986a10236 0x1a7e1918920800f) (w 0x16144ac860d12b9 0xf401980311c66 0x25542a089488c1b 0x2d6c2e9875b0152)) (q (w 0x23e44778b8916aa 0x1ce428989410c1a 0xdec30586928c1b 0x18344908323061a) (w 0x143c3f7803d0066 0x24b401784c11252 0x1c4a680690062 0x1bc03b807512c2))) (q (q (w 0x18c00a83ba8c17 0xc5c1918db11242 0x258c1e0848d0706 0x8c28787ef0c16) (w 0x1d4037893b1286 0x1c4a6833300ee 0x24a44b08069078a 0xc4496802f0982)) (q (w 0x23f4003894d0ce6 0xc8447e4015800e 0x2542260c92d0777 0xbc288810f035a) (w 0x253447e860b805a 0x24d400384c10c1b 0x14444a64007802a 0x24b401988f11b4a)))) (q (q (q (w 0x144c4a6401599e6 0xcc0638d9b1282 0x325c003801512a2 0x143c353894c8983) (w 0x130408d851d1232 0x24b4019801512a2 0x8b447c4015992e 0x1cb434c892100c6)) (q (w 0x2ed447e80ff0646 0x24ec4a18023005e 0x1db4246870d0066 0xb54494867b0f22) (w 0x1db41e083170e0e 0xc40178791002a 0xccc496807700ea 0x34fa003c00700d2))) (q (q (w 0x67c03140158642 0x8b61b58062833f 0x1c1c7ae850f1299 0xbc08d80150626) (w 0x56003892d0062 0x3d4189cbb511f9 0x253218bc033005e 0xc5c48c8da50c16)) (q (w 0xc8418943178066 0xcc0178015062e 0xeea003c007125a 0x5649680070e56) (w 0x24b4003872b0c19 0x143c08d4015802a 0x14540968ad28627 0x2d6c797833b0796))))) (q (q (q (q (w 0x15fc4a18023058e 0x2e3447c8b891646 0x164439488851cfe 0x1cfc4768ba70eee) (w 0x543c883830e16 0x258c395894d00d2 0x4b649680070e4a 0x4b4494831d11f9)) (q (w 0x541e08f5b0e56 0xccc003872500ea 0x4b6496807700d2 0x4b4719869f11f9) (w 0x3d6c39488850e56 0x1c9403a80150782 0x1dc0348333000e 0xca41c64007925a))) (q (q (w 0x18644ae4015818a 0x112c1e484af110a 0x146c4a689511282 0xc4016850f0a2e) (w 0x188c4ae40698066 0x112420a85e512aa 0x2532096c033005a 0x187428989591c7e)) (q (w 0xcc018812d1282 0x1cbc03487ef062f 0x1dc03a80070e26 0x105419f433380de) (w 0x25344a083c90892 0xccc00285110a3e 0xb439780690fde 0x1d403780330062)))) (q (q (q (w 0xcce003871300ee 0xcfc1a985c91e85 0x381c498840512aa 0x3fc2b3825b1bda) (w 0x161c2d2888512c6 0xb7c5f786fd0e46 0x25344a084c5176a 0x1447985110a3e)) (q (w 0x1d40378033005e 0x2e9c003871300ee 0xe0e477824111da 0x1ebc1ddcb251251) (w 0x172449885e10c96 0x2a4202888504b6 0x2eec6f68bef0b0e 0xcc01784c505be))) (q (q (w 0x1c03b807500de 0x1e421e0c0c70ada 0x1ebc1a9892902e6 0x1c49d89430046) (w 0x96c27787c08893 0x2e9c47782cd0e7e 0x11243b4448d91da 0x276c4ae44498e8e)) (q (w 0x138c223824f0936 0x112432585e1080a 0xb42e4848d1262 0x1dc03a806f0066) (w 0x15b447a87c9000e 0xf044a680c70eda 0x23e45c488ef0482 0x32d2127c8ed174e)))))) (q (q (q (q (q (w 0x3cd4223895d0936 0xcc018802d19c2 0x131c7ac860e891b 0x130601980310dfe) (w 0x2a41ddc0c50775 0x104c26084e509df 0x15b4003864b091a 0x96c279883a8827)) (q (w 0x2564209844917d6 0xf044a688fd049e 0x2e9c59e80070e26 0x90447c8b8911da) (w 0x15b447a87c911de 0x31e1998383018e 0x1eec05483bb11f9 0x93e2b680071292))) (q (q (w 0x93c4aa812d018d 0xccc1c188f91712 0x24642778bba818f 0x25042898523129a) (w 0x2e240038383018e 0x33a063c33311f2 0x6b4193810914b2 0x24c433d893517d2)) (q (w 0x161c2cc896304b6 0x25344a8891905be 0x46c28785170a3a 0xccc4768ba7018e) (w 0x1bc019802d005e 0x1c389807700ea 0xf241848884818f 0x33c338884d12ba)))) (q (q (q (w 0xcac08489291242 0x24d428181ad064e 0x2e9c4b18d070712 0xb7c47685870b32) (w 0x25444a089190e5e 0x146c28e8069129a 0xbc08d850f0a2e 0x1bc0198031005a)) (q (w 0x1c389807700ea 0xc12018c0c712c2 0x1a63358a5f0c5e 0x43c054832b1242) (w 0xb401781ad0212 0x93e00382c50066 0xcb41c680a900d1 0xbcc019802d1242))) (q (q (w 0x24a41278007058a 0x25043f6895480d3 0x253403185130882 0x325c0848d9d0342) (w 0x5cc0548b8916aa 0x1cbc33588f911de 0x1e4403481ff062e 0xbc49482c5049e)) (q (w 0xb449d89430046 0x258400387130066 0x24c2011c031018e 0xf34033837d19de) (w 0x1bc47c8b231862 0x2484003807700ea 0xc9c3c8817d002a 0x8c0628109071a))))) (q (q (q (q (w 0x1a6016802f0062 0x297c4ae820512a9 0x1a439785850c56 0xcc01180151242) (w 0x5601880070e26 0x23b45d38c6d0609 0x258c399812d0e5e 0x2fbc3918587110a)) (q (w 0x13145da82df1282 0x545e588fd0a46 0x1c4c019802d005e 0xc40638961000e) (w 0x8e162866a802b 0x2a4062833f1252 0x169429983a31c0e 0x2ed416f8bef0e46))) (q (q (w 0x147c4a68941098a 0x5400288f30a22 0x1d4019802f0062 0xd9c0334007800e) (w 0xb63448066802b 0x1a1a017c6230da5 0xc9c17840318086 0x33bc0334033818a)) (q (w 0x1be0ab83cc80d3 0xfbc1f682ad065d 0x1de33b876280eb 0xb145b681d51d39) (w 0x4b62fa842a818f 0x22120b9c5f50859 0x181444241a18d62 0x93e3038884840b)))) (q (q (q (w 0x1af216fc6091109 0x1c9c44243058bea 0xc5e39088848613 0x2212196c6ab1109) (w 0x1acc44243338d76 0xe0e2138884867f 0x22120fac1f51109 0x2fbc44241f983f2)) (q (w 0xeee4338884871b 0x22121e0ce3d1109 0x20e4442417b82f6 0x104e3f888848793) (w 0x2212213ce351109 0x17d45bd4425884a 0xdd61ba88848857 0x742216c4bd1109))) (q (q (w 0x17d45a241d18bea 0x112634a82de8883 0x147447983d10235 0x1c5e583ff0806) (w 0x100c23784a887a3 0x46a237c00707fe 0x2034235448d88d6 0x23f225ec5a90953)) (q (w 0x100c20088f31c9e 0x11bc47944c1800e 0xb7428e811b01ea 0x2c0c01a80fa88df) (w 0x95c1c4807f01c6 0xf4c1e68137027a 0x242459187b10fe6 0x18c39981830eb6))))))) (q (q (q (q (q (q (w 0x2efc64b85410152 0x130473b84e71676 0xffc291851511e6 0x1f8407a840310ae) (w 0x1c28e811b08de 0x1fc1e8800e80ff 0x17542f6407f81ea 0x12f408d800d0016)) (q (w 0x11741ff846508ce 0x2f2c386876d01fe 0x2e00383c500fe 0xe82071c0071121) (w 0x1c62540fb800e 0xe8600384b881ff 0x1192152c0070549 0x1c60c4465800e))) (q (q (w 0x48e003812288df 0x2402078c00701e1 0x1c46a44b9800e 0x1176003845c897b) (w 0x119a201c0070805 0x1c1ff4467800e 0x13060038bd687ff 0x31d2277c0071849)) (q (w 0x1c38444f3800e 0xaf600382bc8a07 0x35fa1ddc0070775 0x1c6e4456d800e) (w 0x3ae00380ea8b23 0x218a2f2c0071ced 0x1c77645ed800e 0x18160038f548beb)))) (q (q (q (w 0x13a22bbc0070aed 0x1c43a44e9800e 0x89e00382268c0f 0x3ce224cc0070931) (w 0x1c17d4609800e 0x16ce00385b285f7 0x18ca305c0070c29 0x1c32d460d800e)) (q (w 0x4ce00381328c1f 0x1a32003c0071ae5 0xae461746158476 0x89c0cb84c08c67) (w 0x20c3db465b8c1a 0x5846408ef904ae 0xb1401e830116de 0x254071467183ce))) (q (q (w 0x2561f6826702d2 0xa62133c0c50745 0x1bc59746738936 0x8d611a8a9e80df) (w 0x48a343c0e50619 0x1a261f683f3057e 0x48c1f8468d8642 0x16ce1a985b28d27)) (q (w 0x1a341f583a70c09 0x22ec0f981008d33 0x1b1a080c32b0c0a 0x5fc1e6435d86ba) (w 0x19dc21643818702 0x203421d442d8576 0x1d0c19686488877 0x125e40684968d3f))))) (q (q (q (q (w 0xe0c350c3091bed 0x2ccc78f46a7898a 0x1ac60cb80fe8d57 0x18c465246998d32) (w 0x1ace0bc83ec8c63 0x31a35bc0e51cc9 0x48c1ba46bb8cce 0xdd66fa831f1a16)) (q (w 0xf1a35ece4b1b21 0x2d3a1e3c6130b92 0x15646d346cb85ae 0x1d7c78a88ab003e) (w 0x9045aa85e10bc6 0x1cbc58488ef0de2 0x13fc25246e38c46 0x139a236c46d0822))) (q (q (w 0x1ccc58444ff87fe 0x84401f879e8ddf 0x1b0c6d946fd9142 0x1c3c309812e8e13) (w 0x3dc397470b8e66 0x2c8c03782fe81ef 0x19ac47688f9167a 0xb1401e872f18f6)) (q (w 0x5a40b3888080df 0xab41b08b4a82cf 0xabc15080e282d3 0xabe16383408543) (w 0x196431381cf08e5 0x1c5e0e78c608683 0x2bf2064c12b0191 0x1c3c2318c7d0862)))) (q (q (q (w 0x196e1a7865a8863 0x2d5447c8b890e2d 0x18e422c471791de 0x1c8603f87908c73) (w 0x100c2f247279796 0x20a2396c5410e53 0x125a39dcdd917b6 0x1cf638187430e8a)) (q (w 0x27ea3a7c2bb07dd 0xba3a8c7630c96 0x73c3a8402f852a 0x18ac39788ef0482) (w 0xcb46324751807a 0x69e0d380048ed3 0x122bac5750009 0x15bc00241a5834a))) (q (q (w 0x129e25380048adf 0x122b8c5710009 0x12ac002456b8ad6 0x16662cc80048957) (w 0x122cbc5970009 0x166c002459d8b3a 0x16de2db80048b37 0x122dcc5b90009)) (q (w 0x12c400244af895e 0x12d625a80048963 0x12256c4ad0009 0x6b400245bb8b76) (w 0x15862b08004835b 0x122b1c5630009 0x66c00245958b2a 0x6660cc80048337)))))) (q (q (q (q (q (w 0x120cac1950009 0x6ac00241af835e 0x171e2e380048357 0x122dec5bd0009) (w 0x171400245c18b82 0x168e2d485a2800b 0x15f22d2c5a90b49 0x16a42c0457d8b52)) (q (w 0xbee03982fa8b03 0x96a099c31f0265 0x1c6429d425b8e32 0x16a60d486328a77) (w 0x1a620b3c16b02cd 0x1c64110416b8642 0xc631080308443 0xe520afc73f02bd))) (q (q (w 0x1ccc09743958e7e 0x171639c85d6825f 0x1912003c3c5000d 0x196437145d7838e) (w 0x18ce0d685c68c43 0x38c07f833f0dcd 0x171c0b681af0c8b 0x16643c2416d8b7a)) (q (w 0x140e16a85028d33 0x1ba2371c1db05bd 0x1acc2d34771895e 0x1e12359c5630b72) (w 0x19fc36b8dcb0dfe 0x1dee40685bd095e 0x1da3c0c5710ed5 0x16f203bc4970e7a)))) (q (q (q (w 0x140204bc5c1012e 0x3fc33c473d8706 0x42c2e381770ac2 0x12bc0628327035a) (w 0x1e5e024846e8f2b 0xe0c3cec3ff0889 0x167407f47a7895e 0x12bc22247a9800a)) (q (w 0xe0c22247ad8706 0x12c40d780048f5f 0xdc21184cc8f63 0x215c45288a310d2) (w 0xae47418b48899b 0x1ede2cc85008f67 0x30469f47bb8e46 0xfcc1d484c08f7b))) (q (q (w 0x5ac34647c187da 0x1a36005879082d7 0x28823e5c0791385 0x6bc09147d18176) (w 0x1f7625585c68fab 0x1e7a3f3c8571169 0x215c659479f90ae 0x1b642b806c8fdb)) (q (w 0x1f0a3f7c8571985 0x215c3d147c390ae 0x1fc642b88868f47 0x32aa01bc857006d) (w 0x215c2af47f590ae 0x116642b84588abf 0xe3a3fdc8571781 0x215c5b9438f90ae))))) (q (q (q (q (w 0xe7642b839c8ffb 0x12fa3f4c8570fd1 0x215c69944bf90ae 0x201642b8dea8fff) (w 0x3182404c8571a8d 0x215c203480b90ae 0x206642b8bf2880f 0x1c7a0c0c8570301)) (q (w 0x215c475471f90ae 0x208e42b882c903f 0x2e3a412c8571625 0x215c579482d90ae) (w 0x20c642b8b1a905f 0xc6a101c8570405 0x215c11e431b90ae 0xc1e42b8306847b))) (q (q (w 0x146208ac8570229 0x215c326451990ae 0xd6642b83588c9b 0x2320b1c85702c5) (w 0x215c000408d90ae 0x56642b81588003 0x17720adc85702b5 0x215c33845dd90ae)) (q (w 0x188642b86208ce3 0x3da37ec8570df9 0x215c03740f790ae 0xabe42b82ae80df) (w 0x18e238bc8570e2d 0x35542f3463990ae 0x21745d0885b0482 0x20ce3a08c6a8bcf)))) (q (q (q (w 0x20e6208886b0fd9 0x1cf241dc36519e1 0x2b7239ec309098a 0x66c322484d8c0e) (w 0x2a1c20e4645835e 0xe0c32287af0b8e 0x12bc322441d895e 0x215e39c81fc90a7)) (q (w 0x218e06283270215 0x219e02481231941 0xc840d6810f1eea 0x1c435b486f81d2) (w 0x21ce28a8ab48d6f 0xb8a11ac2351619 0x176416583e70142 0x3ea050c03d050e))) (q (q (w 0xd3c30683eb035e 0x241464185e885c7 0x332441e8b11164e 0xaf615e86e68bd3) (w 0xc1a306cb0719e9 0x323c79483cd010e 0x23e40468b3d1646 0x1c4c397837d11da)) (q (w 0x69c1f74307859a 0x9f414587e690eb 0xc429c89c90392 0x12018c1e70086) (w 0x12bc2254043896a 0x1f9e33388b68393 0x16f205cc70b0171 0x56c78f48778b2a)))))))) (q (q (q (q (q (q (q (w 0x11443aa8f3c82b7 0x24143ab86eb0de2 0x38a3aac6591502 0x1b92440c19b035e) (w 0x1c346834885854a 0x222e59a872e910f 0x224618483830a69 0x18ec23b861308b1)) (q (w 0x152c3ad8a9f1b52 0x15fc5aa8ba10672 0x1ce442c885b10ba 0x18ee1be8713059a) (w 0x11b22c1c4810b05 0x1b5471c8017086e 0x72c14682130bd6 0x237c40d82410cba))) (q (q (w 0x10de20b88f911de 0x4d2236c6231892 0x10dc39748a18e72 0x46441844378c46) (w 0x6bc09948a3822e 0x213c40448a58246 0x128400b86f10822 0x2e2c2f5849f093a)) (q (w 0x206c12086d50426 0x23bc46f89110442 0x312420b88ed11f2 0x72c311865d08da) (w 0x21b446b4221851a 0x127400b86a90822 0x35f46c085eb093e 0x90436a86cf0426)))) (q (q (q (w 0x23e447788df1036 0x19746d48417086e 0xa340e587130c46 0x11f4002446d9b46) (w 0xaec33c447d8b82 0xef616a83bc893f 0x20260cd859b0009 0x3fa097c70d025d)) (q (w 0xd342798e7502ce 0x3c4c5bb41678632 0xe1c04082eb0fde 0x84469b81bf0cae) (w 0x206c5aa8a3b04fe 0x23bc59e8b431646 0x38cc5f288ed11f2 0x1c74144861f03ce))) (q (q (w 0x6fe25787688103 0x7e00f801d05cd 0x3052427c0371ee1 0xbec466486d83ea) (w 0x1132083c10701d2 0x2b2c07542fb895e 0x16fa075c72b0246 0x2d5440545bf8c46)) (q (w 0x202e47c88ef1712 0x2ac23884070f1d 0x19ac2f0875f10fa 0x1cd439b824116aa) (w 0x2c2447786f30de2 0x171a203c03d0e5e 0x15ea3c7c4af1132 0xf4671457b807e))))) (q (q (q (q (w 0x229e0ea847290fb 0x6f2454c6050221 0x207c0e182cf03c2 0x1aa436841bd965a) (w 0xc7c6fa87088387 0xb3e33388a683c3 0x22940cd85ed07d5 0x365a368c31f0266)) (q (w 0x17e403742938526 0xe244de877509fa 0x2e9c59e87330e1a 0x6b41f844fd91da) (w 0x11260ef84488bf3 0x20ec384c0c51795 0x20ee1198066903f 0x259a452c4010409))) (q (q (w 0x229e5e78971064a 0x1b7a455c2a70c09 0x12bc2e346df895e 0x22d625a80fa915b) (w 0x171a45cc575001d 0x12c400248c78962 0x19043b248cf8356 0xf9c5aa820291a3)) (q (w 0x38a46ac8ed11de 0x1eea46cc1ab0332 0x11c34947bb898a 0x23ae19182190202) (w 0x4022d1c5330b45 0x31c407141019156 0x1a1a479c0e50616 0xc8c47585ed07ae)))) (q (q (q (w 0x23ca099c1010266 0x1a4a475c13303e6 0x4041918047042a 0x1ac08a41338266) (w 0xc8c099810e822b 0x442080c10111d6 0x10c0914133835a 0x2f2210ac1ad0bf2)) (q (w 0xea43434693858e 0x23ae25a85c68d0f 0x23ce2d385330246 0x32822d6c5ad1119) (w 0x6ac08749019eea 0x2ab2487c047121b 0x38c3c68179025a 0x7cc6fa890f119a))) (q (q (w 0x3a41918f751922 0x16b62d6888d0e56 0x22342008403194d 0x72602681c8919b) (w 0x325a488c56f09d1 0x19ea1dec31d077a 0xef61de8f07018a 0x9cc0718d2d1219)) (q (w 0x10a434e42738616 0x14fe0b7853e8617 0x1bfc2628e810621 0x22041f8467b8e0e) (w 0x15416681148d3b 0x1e0c021411580ae 0x1ad4440869d08de 0x262422f896a8e0f)))))) (q (q (q (q (q (w 0x2436190831912d2 0x2eca489c56718b9 0x21f248ac7350d2e 0x1dbc3bc491983ce) (w 0x1a8c0f2838b1cfe 0xe2e37f850283cb 0xb24165801f0321 0x7e1708e451c2e)) (q (w 0x152c42a8e0d0fd9 0xb260cd80fe8323 0xfaa04ac09507d5 0x2e42164c3ed0592) (w 0x164a281c7130c3e 0x134c46a44cd899a 0x2cf41af808c89a7 0xb4477b459391da))) (q (q (w 0x4c00d820e8d47 0x1cd439b87ec8027 0x1c4c2c9872e8dff 0x1dbe6e28b4e8b27) (w 0x123bcc51d0019 0xca453948d5895e 0x18ac2c9491b818a 0x2c2432f831a8b27)) (q (w 0xdf41668713060e 0x11dc3f443078e72 0x574051863b0a56 0x419d87590eb6) (w 0x216c5aa857f0e72 0x2cf417f885d1742 0x1c4c1be82cd10b2 0x39641c3882c8003)))) (q (q (q (w 0x2e24591882f15a2 0x14ae6748a268637 0x289a31dc38517f9 0x5fc3fd47e99036) (w 0x2c241208e18905b 0x114432c862311de 0x13141848a6690b3 0x176429487ec923b)) (q (w 0x2d5417081450142 0x23bc32986651712 0x1ccc62486ef11f2 0x214c45645298032) (w 0x12d437345d9901a 0x7bc2d1878a8ddf 0x22a20f7c079075a 0x168e19380c50092))) (q (q (w 0xe8a454c3650d7d 0x22ac30749218a6a 0x8660fa82188c1f 0x1fb2455c1f5049d) (w 0x1944331858b1bbe 0x1e8c1cd88048ca3 0x276c367808b093a 0x108c43c88690ca2)) (q (w 0x2334511408b8d36 0x12763a2846a8737 0x432110c22108d9 0x228a086c10b1d5a) (w 0x11b639f833b00d6 0x259c4c68a751389 0x377a328c9d1138e 0x16b44b945898b12))))) (q (q (q (q (w 0x37322d6c9bb142e 0x2c3a331c4c5018a 0xda452448058cce 0x2c42ff4923869e) (w 0x126626284988bff 0x19a492cf310ecd 0x1844033492986d2 0x6b41f6492d86d2)) (q (w 0x1eba498c365064e 0x12bc2f58841080a 0x24d644b80669083 0x2faa49bcf270f3d) (w 0x24ee32589398b86 0x1702125c2a50495 0xd3c033493d8a82 0x9ec14683ef1283))) (q (q (w 0x252615a80669287 0x19a127c1db049d 0x21dc03b44ef89de 0xe4c61a4077895e) (w 0x150470a4877859a 0x253627384e5080a 0x124a7c8ed1b51 0xe1c412495191b2)) (q (w 0x1ea2412c3cd07a6 0x198436747a9895e 0x25562ba80628cc3 0x1c747154957801e) (w 0x256625786328e3b 0x22324aecf37151d 0x181c56149618612 0x25a6299800492c7)))) (q (q (q (w 0xad615a834f07dd 0x23421a7ced317d5 0x1fe40c748d18e86 0x3f4535418f8f86) (w 0x3f66d683a30956 0x31623e1c4af12a1 0x1a0403347f98e1e 0x23924a8c6e90d03)) (q (w 0x171c45684ab1b5a 0x25e62cc878a92eb 0x15fc42388ff01ed 0x208a07bc71310a2) (w 0x3dc19c815504a6 0xf347948087047a 0xb341be87390002 0x3de09183ea8003))) (q (q (w 0x376a0aac65d13a5 0x77c16f423d851a 0x1b3c250829a84a7 0x21a441a864d0d9a) (w 0x1624211808b10f2 0x2e9c3e48e0303d6 0x1c6447688f51686 0x1e6a045c5c90d36)) (q (w 0x1e8c44741eb8d46 0x1a8c3e6429b894a 0x2d0c41487be8b13 0x187c389872f11da) (w 0x14e469b8dbc8c9b 0x1ec3048ab88a73 0x11dc2a089530a32 0x1eec3b98adc8a33))))))) (q (q (w 0x116455c85430a4e 0x11dc2e786f10406 0xc414589368407 0x14e412b85190406) (w 0x107c3ad81351586 0x173c4a980d701aa 0x2ddc30186f10ba2 0x389c281882915ee)) (w 0x2e9c40d8b5501a6 0x23e44778b3d1686 0x187c389872f11da 0x3183ce)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2535578518974933094288564976680966),(2,122059750637664),(3,72844901854204564517593141),(5,16979583041),(6,1026937271796375576),(7,2064508),(8,995364242830393397),(9,10920940888539839766533),(10,106115556941868),(12,15200689142615601750066),(15,7221300421399992395799761864916998),(16,128450877253388956818538501),(17,57178296066068),(22,869294245227429932),(23,111225344864158032148832297),(24,68913383899504877897064473),(25,959372836119945369),(27,1769972933713297474),(28,842266049318912044),(29,3514653),(30,974901),(33,1085489566725578848),(34,9740205143287027277828),(39,92369178460297),(40,109962438246537),(45,1139543212849471689),(49,1277980),(51,1409068),(52,102816485113900),(53,11585127269531094720547),(54,1823983139865886726),(55,31434506572966152534138886),(58,477902286077384006811490975896),(59,626470505776569983970903138400),(61,208915598630997),(63,532505),(64,171523084387472042449706639549779002335238),(68,855784546662424678),(69,282116493973540197222739830083279210787101091624714246),(70,933444572316472748785891991558),(71,7932928714643803938964),(72,64684320570954235660935313),(74,7121298999747529728151),(75,122060555821152),(79,4259869748676089639589028280855962115845038086),(80,68629448161616872110954949991909859334),(83,127242468005662085500534803),(90,1711436585461522509),(92,38388006963241591247396909),(94,11363649259700249575429),(99,3984960646211910934573),(100,98966248267805),(102,132506990280815),(105,11437512780695071825939),(108,1711436583582408749),(110,1603406819253313572),(111,176479536029737),(112,10256777031044749778962),(113,11678236816),(117,64986884076261718724255888),(118,1387210943368503321),(119,117658348617879),(120,53199119357137852752724021),(121,117659959279767),(123,7121289990349184696464),(124,8892326058905910648977),(125,106115691405456),(126,40047618312122099547930822701227368544),(127,132504104607902),(128,106115154387097),(129,14362771575),(131,5152341170813404725139894063661174),(134,7379526384184502435988),(137,15237848374478862467139),(138,52174774864004437486456014873999548422),(141,1736788),(142,9297983254902872915992),(143,131403183644839),(145,106115691372688),(147,3210012722242485723161),(150,13423403111),(151,572025879132938285),(153,7121271958905895845984),(154,563017030879215671),(157,13208400238713586335751),(159,121506639339669),(160,1387210952025743396),(162,208915733127260),(164,103916399665180),(165,67404551139950653372268684),(168,8117414157133011845148),(170,111225344837136434384445481),(172,71946574880161485753076496610791489560),(173,309519165702288758201521512454),(175,115464000900497403604779039),(177,517280375533227853162701372656582060457988),(179,1085473625619226805),(180,869299193835266217),(181,1085473625686335641),(182,8892321549808187523168),(185,14362927207),(189,130856313757798),(192,15089873537195483340806),(196,139102919499924),(197,1387155418165714973),(198,13422485589),(199,237703832053155936910694285318),(200,63144577091460593457372959034747101190),(202,88521357631584),(204,88521357598816),(205,106113677910112),(206,1753185),(207,106113677860892),(208,140203907735654),(210,88521223315552),(211,106113677893728),(213,88520954880096),(214,106113677860960),(215,106113677795424),(216,6288235307460345269194200354848786),(217,109963243069492),(219,32644797613785567904186404),(222,4650245759075634427125903921204969410217951236),(223,9335137998013335388256),(225,500956458844291995273170048441107347800110),(228,8892235975916099149920),(232,131957435752551),(233,9297978736455878959163),(237,100067035119783),(240,869297544702009446),(242,945894393560827465046751043625),(245,3456776133339972999802994985281808533014233092),(246,17114783830),(247,77078245444447684965818465),(248,12214247475),(250,96218610196582),(251,38388006967746842961027101),(252,100617059360870),(253,100067236446375),(254,37783433332437439970910249),(256,7416487432919978786868),(258,135255903748198),(260,140203907399782),(266,596754201439813879821023518816),(267,6235751686022798426260),(268,6789194548878142144614),(270,99516071190556),(271,1085477472969719880),(272,34155881024748771803996166),(274,7084410014100092207265),(275,7121289991998519247001),(276,102266795630643),(278,139101174472732),(280,9408807857626910466201),(282,4686022498755535495230),(283,117651435364375),(286,111225344864159682825396265),(287,37783101282031964330000416),(288,3416421),(290,4686035998006323896349),(293,8892177415377115136140),(294,8892235968219786322073),(295,9076870041043448692838),(297,130855172096039),(301,1720444882952609847),(304,1026937826452070548),(307,990910129817165977),(310,132507057365116),(311,1112518866104737967),(312,15237690713303169818674),(313,497709628789835538729289326688),(319,1441187618577834029),(320,277332120402588647808542720046),(323,119989614136321549866778630),(327,1387164214258737197),(329,732891939128577146498091982856),(332,111225787599528249327460393),(333,237708971094869592689223008262),(334,139100771688560),(335,122105640140007374858846224),(336,97318390276254),(338,132503030833310),(343,309519165111992944544146857990),(346,8892199942722241798304),(350,1085498366040023198),(356,8892199942722308997216),(359,563007134804385837),(361,25233858663),(365,619044377214654560521313239220),(367,130855172620390),(369,7121285486749087539296),(372,1135033014473949256),(373,311994743918519630106273644550),(374,8412674674295697744020),(375,990909028627816596),(378,89464348029142593159110664),(379,68916630976858103976460425),(380,9076667383459068944550),(381,1085478024269332576),(385,107599010140682712871411717),(386,1080995317913337959),(387,37782769082997806790533126),(388,16577650790),(389,9076870058637580877926),(390,855785096552431766),(393,1736791),(394,9224227823600461521050),(395,17114783846),(397,8782563163357863997762619236917254),(406,132507192090726),(409,140203772993638),(410,34156213151735780800331821),(411,14020552419000424833116),(415,132507191599206),(416,563012082606710825),(417,855787295844155546),(420,139104060530908),(423,846777897163325498),(427,117659018788889),(428,14794797680813739851782),(430,9335178518314414874720),(431,11437445232199628939305),(439,139100905971756),(440,1387155418031357981),(442,8892235973168259735654),(447,1441187618846269481),(448,1441187618846138397),(449,118210990497894),(453,137453114941621),(454,968389382095683686),(455,14610105065593773359110),(458,115464000900497403604779055),(460,1711436585126076507),(461,117658012532790),(462,311980235037580650697946431494),(464,131403519107230),(465,120960709206164),(466,106115691405438),(472,13422633061),(473,1441187617638162449),(477,7121267469050499432550),(478,824258248282677313),(480,1108018015256232038),(483,4686036001307274682413),(484,945851177525372620651361124454),(487,114861087508177387602157604),(488,2072728),(495,125358554259597),(499,15237560108916392214578),(506,67),(511,197),(512,199),(513,211),(515,2535568626940742236125506387886084),(516,1135037413527871660),(517,107598235323386771469148165),(520,11953868503918762827780),(521,8191322758109136601190),(523,1896077572308312105),(524,15369666760),(525,125358017413317),(526,596756015640326151694317305952),(528,14966800539),(529,179226167279687),(530,765111928727205296960700866613),(531,7933059328928937877606),(532,14362935495),(533,1080995318114664551),(534,9335137998012799066214),(536,886454532439467942269098991652),(539,35667481097708563572564009),(540,436890949927436297),(541,1139527816331092064),(544,1080995317913362535),(548,108859101069351),(551,1080994217999425708),(552,206716105793637),(553,206715770150965),(554,117110136283164),(555,4686036000205548462125),(557,14363033697),(558,205),(559,563012079385419817),(561,531481387657101348),(562,219),(563,235),(565,1053963273715228876),(566,3501389877225516240667385718849260093448437764),(567,140200686117008),(569,4612172464368526991396),(570,881503981245039526144649830436),(572,13134644792563807584292),(574,122059549311072),(578,116556756066369),(580,828755249295925287),(581,572014331240570918),(582,1053963273715155028),(583,11806425167262682259485),(584,1387164214527172653),(585,1080978823225868432),(586,7),(587,76473192148753622219956320),(588,1022603460071742158537467846711),(590,9335183033461129257164),(591,72845935074561068864381097),(593,9334921792793481552025),(594,12396644407632368042000),(595,114912724066400),(596,9335106463470901100640),(597,132505178579040),(598,114912723607648),(599,132505178546272),(600,114912455172192),(601,1085498365570318481),(602,132505178087520),(603,15301681193),(604,7121285486199130292377),(606,999917328870736022),(607,32039744327097051387052036),(608,106114751766686),(609,14647120165776485146642),(614,32702415033070578003108090510171854680485580521502),(616,207266331328604),(617,4203860631379603468794114611848513717105164309),(619,31435871586986662495100969),(622,126035128867289459990429732),(628,14765695124),(631,9334921797192467611692),(632,468404601373360148),(633,8892199941622461800608),(635,1022576860456646808565098930229),(637,237713202851810149244262924306),(638,933445177627932783490850267142),(639,14295908500),(641,13208364209366475661353),(644,1711436585059000412),(645,609133602644441523650286567576),(646,1711436585461579821),(660,2576175540340732545208767740264454),(661,49186790679983134944786047729284612112),(662,532378597653407252362233159778),(663,1031441969928912940),(664,124826092304153396034289690),(666,1108007019066613958),(667,14362542165),(669,1720444884026351671),(671,75566055071195379098968215),(676,169330495365139),(677,208915598630941),(678,3416365),(683,1966192),(686,106115422920873),(687,262472305979671137239836409884),(688,121510733455456),(689,139103053766752),(690,206716709773353),(693,121510330736736),(694,9408708773487171707040),(695,121510330343520),(696,139103053652064),(697,13909353995516277858349),(698,139103053258848),(699,13490266265),(700,1139540461855711389),(701,89464680084040121072164881),(702,8154442781860312612961),(703,3383611),(704,9298154428527721807969),(705,9298154428528259014812),(706,206716105793577),(708,3456776133007666000853139091996038692979392516),(709,38387305919409498479984711),(710,138552827412577),(711,15385147564608570368041),(712,117110337872025),(713,309515537633553322256166625286),(714,122610245099616),(715,140202699612256),(716,140202699579488),(717,122609976205408),(718,140202699120736),(721,64382716354890880355868817),(722,1144036915529629793),(723,1144036915530088606),(724,7674714822310257369228),(725,64079857652130375701569686),(726,3542162208557451509784),(729,9334921798841265365145),(731,122610379268192),(732,122610378874976),(733,121510061940832),(734,122060556337248),(735,563012082606710820),(736,122060555944032),(737,139104060186811),(738,4612172441275964211226),(739,120960239009888),(745,1387164214527172649),(747,37782769240638636752740393),(748,76473450380646057805398112),(750,1072092950132913222631555522566),(751,911213333594110427042786172969),(754,14765695186),(755,1445712661769125924),(756,37782916814578032423903268),(758,106114751733918),(761,106115020071065),(762,64986551989824697889136788),(763,25233776741),(764,7121298997547969486944),(765,58337607600932823378354320),(767,11363649242107526488089),(770,106114550341785),(771,229),(772,14765711573),(773,8892199941622730260640),(774,4612217500364532310045),(775,9334921798841332474009),(776,4169428086948872208429),(778,1135039063399366701),(781,139102986444987),(784,37783285803520845226197021),(786,37783433377473435775082532),(792,2292179710789637620596498720129049),(793,990906280184062048),(796,152464613262181271276534353499174926958598),(797,93696104951670452951334959),(798,1139548160450371757),(799,9224241334949502181546),(801,1711436585461309485),(802,8892267498364174385248),(803,4612235522460697296997),(806,1026881195092664361),(808,50779459603700455433273368),(811,208915598762029),(813,869297544769151129),(816,111225787599531549472981037),(817,8412683688642851807385),(821,57178161823764),(822,833258850064269364),(823,860217768954478612),(824,28319894875150207070679122471971175489453024133124),(825,111228886706580777473515561),(828,8892326058906380476592),(829,64383085276263205536276632),(832,132507057823788),(835,7121271975399778410649),(836,8892199941622528925856),(838,16980115583),(841,34155954888288459867660308),(844,9408965512754617835616),(846,7121298997547969658976),(847,9335137998565373460582),(848,7933045816480721207398),(850,13503521126143666995246),(851,7933059328928870760550),(852,13503584176538450182190),(853,176479200387127),(856,1085473624947957913),(857,5152358504393171558374292642529376),(859,60453080206801685374558361),(860,11437841596249796960306),(861,4612149944718035689517),(862,37783433336941036981035049),(863,1139527817203515488),(865,16577388646),(867,1139548158973935712),(868,1067479014090604588),(869,959369537115201689),(872,869298094457823328),(879,1085498367919333472),(881,8781541991879001047142),(887,1085498363892342880),(893,15532708014095745040434),(894,27038940019215711862439869974381233780620670418950),(895,1783494180170465346),(899,77077913407542564054499424),(900,117110136283160),(901,572025879065829421),(907,933444572279579254040194949126),(909,32644797613767974376046633),(910,68626385287536469585213308722051694630),(911,51509349569727833335590680667038547972),(912,1572889),(915,1573016),(916,1802453),(918,1744989),(925,4058747622506749141033),(926,999917329072070758),(935,8892199942722308874400),(936,9335178522156933226537),(938,4612194980716792324132),(948,1139543212648169574),(951,8117526758669977591956),(952,1085497266058690656),(956,1026937271796539457),(957,631425893818092100165853421664),(959,519972560624373217060128007931353023217730),(960,1139540461855670368),(965,140203706269886),(966,7416419872882147139734),(967,8892321545957481324640),(968,1572928),(969,14499438098204019703812),(970,596754504409215113118258241632),(971,9408744807232663920777),(972,12986944727088527310875),(974,13960290502),(975,1783450743219552262),(976,1753173),(977,1841997538375368710),(978,128658230165717),(979,1085485721185992800),(980,77077913236405777744527456),(981,3481897),(982,8892299027961961300064),(983,968388282584432742),(984,999909631148040288),(985,7121271967701787017240),(987,9408947481311798935648),(988,2760969),(989,1148536116775272544),(990,99516339626069),(991,1867876),(992,7121289990349184671904),(993,8892330553157876916320),(994,3481959),(995,1638485),(996,3481969),(997,1080961228892078239),(999,3350805),(1000,7822239172075402272789),(1002,869299743725199456),(1004,1139516820946329778),(1005,3350807),(1006,1085488470233972832),(1007,1711436586065731685),(1008,1474612),(1009,1441256888481480736),(1010,968378385771700377),(1011,563006585048506404),(1012,15975389300981395406856),(1013,3416349),(1014,1783483732595408962),(1015,1765436344710070278),(1016,1837526928123854914),(1017,3547421),(1018,7971868421699069449160649796501540),(1019,8892235966570518880409),(1020,1612349146651205702),(1021,262470491963644309505084358662),(1022,3991994022093162792976291258303359534369996806),(1023,163424709428498568361369796612),(1024,138551887888469),(1025,3252517),(1026,1711436584656003117),(1027,3350821),(1028,968388282047258720),(1029,933444572279579254039859404806),(1030,139103053717600),(1031,57430839444748549134696472),(1032,11275149413),(1035,31434469602905265302405128),(1036,14610114065644726231046),(1037,3547433),(1038,37783433354926297895436300),(1039,9335011874132683202584),(1042,517282369375181913734801562681486497546246),(1043,131956697792617),(1044,13208364209366676987945),(1045,3547437),(1046,17614096549201299611998955276368740358),(1047,8782563163357863997766467527614470),(1048,262470491963644302907209203716),(1049,1148557007965921461),(1052,262470492258837264976979705860),(1053,102816082649132),(1056,7221134570986109106067613355343908),(1057,1139532766214004890),(1061,3547447),(1062,17046683748),(1063,311994743918519654298616873006),(1065,8892235973166782791776),(1066,119997251088368065889673222),(1067,37782732347150489736290345),(1068,563014832191479876),(1073,7859182269644892479638),(1074,14228324449),(1075,532374972536421128723236069513),(1077,3252549),(1078,8892159402078049992806),(1079,7933005281335362920544),(1081,117661971939353),(1082,7121298999746992775264),(1083,1414200105942573098),(1085,3318111),(1086,1396146124611698710),(1087,8892199942721033724057),(1088,106114550341728),(1089,14228717593),(1090,8892402629995650195614),(1091,1720444885033271358),(1093,531481934996946976),(1094,1753174),(1096,995415928602173542),(1097,1396149973036736550),(1098,1396149973036736534),(1099,33249445000048514215288873),(1100,88521223381088),(1101,14362935381),(1102,968380035307593881),(1103,1376296),(1104,563009334029017143),(1105,2150123604822501335320604474130436),(1106,16510730342),(1107,833265441161150488),(1108,9335011878531535118432),(1109,1108016361962283110),(1110,1085488469965537376),(1112,3514721),(1113,8855464068462991482920),(1114,8892272001965815717984),(1115,59380540940324),(1116,121506571976800),(1117,869295345141883030),(1118,3449189),(1119,3121509),(1121,1085498366040080493),(1123,990902429678706784),(1124,72845197015620544632070284),(1126,12282175574),(1127,999909628463685728),(1128,139104261857468),(1130,1085489569477165152),(1132,95668317397088),(1133,13134550210372348321833),(1136,13423018081),(1137,139104396091436),(1138,14362935448),(1139,2548021),(1140,279253417023684628),(1141,1085488467213951072),(1144,1245281),(1145,42207877479071501191200531314084397152),(1149,1753113),(1150,1753240),(1152,968378385838825625),(1153,58337681405925716353351833),(1157,163421989087109479419942584324),(1158,623980117296747624976764706840),(1159,6789163011584847650912),(1160,117108525662304),(1161,139102919499972),(1162,37783101313565410676498480),(1164,11437445226701668032534),(1165,7859218298442515480729),(1166,8377167544905018515577380977172533),(1168,9076784490795289329812),(1169,869298643542179898),(1170,1139548158973935644),(1172,139101174472748),(1174,626455997522577048208367067186),(1176,9334921800490868220000),(1178,51987869013570661997010985),(1180,139104060186682),(1181,139101173817402),(1182,122056528887901),(1184,106115557187628),(1185,58337681401414966141394985),(1186,117659959255191),(1188,132504104607788),(1190,7708197127078654145447116806094949),(1191,27649703991),(1192,1085493418237755436),(1194,139103052759068),(1195,121504357154844),(1196,8892321545959897243744),(1198,1031441968184066120),(1200,16576725078),(1201,14362116182),(1204,995415928132075616),(1210,72846193337988046080114784),(1212,1148548761293144160),(1221,139648178307157),(1225,12913153249393756512286),(1234,125357748199465),(1246,11437553318590417379366),(1266,32644797613767974040477737),(1279,7010591510958326489190),(1283,15369674953),(1292,109963645722682),(1295,572025879401398364),(1298,125357748953229),(1319,13134644787066249257001),(1321,117659958681654),(1329,9371810715761507786807),(1333,999920077515260000),(1335,837769594772398143),(1337,7416419872882147139732),(1338,1139528917520195737),(1344,15532721522146049073188),(1346,138001327235220),(1347,121509793833158),(1348,124826276812127627341389865),(1349,7121289985950198530201),(1352,117659824562228),(1357,1387207652819820585),(1362,14362787959),(1363,90673421170501635002310673),(1376,4685981958111746170921),(1386,2576128492272046993798200480104454),(1398,886458768070675113715790438441),(1399,1139543211641413805),(1400,14362542177),(1402,117661166739542),(1403,886458763938104537795170590761),(1404,9224362949183414984863),(1406,13208332683067693391913),(1407,3416373),(1408,3088693),(1412,563017031550337128),(1413,93696104843582412627001375),(1415,208915598770235),(1416,3449141),(1418,95668787273831),(1419,1139548160517480629),(1422,864796144299327633),(1423,16980516964),(1425,3547457),(1426,169328482099220),(1427,3481957),(1428,196266382737444),(1429,139102986403898),(1436,1139511872942653613),(1437,1638472),(1438,3383607),(1441,3383655),(1447,959366238378991769),(1448,117110270763161),(1450,3416445),(1453,169328750534676),(1454,4612140932570844381229),(1456,1387164214124494889),(1462,1387164214124494893),(1463,11437445230550093045801),(1464,1387137825644060713),(1466,846776247090618516),(1467,886458763938104537794700689430),(1472,117661166641224),(1475,1108007568553976006),(1476,3547445),(1477,107598382910851810972770345),(1478,14093884482798926438459),(1481,139104999669869),(1482,1711437685778554909),(1484,1108007568553975958),(1485,170428463505415),(1486,3984960646211776692265),(1488,3449209),(1489,139100771778741),(1490,549700692440473184699245199412),(1491,3383679),(1492,116010826244244),(1494,9335011874132884627609),(1497,37783433377478385121165360),(1498,1108003720128938134),(1499,1490998),(1500,4612172457769041264672),(1507,1387138925356941332),(1509,1245208),(1510,38388006913682203868504096),(1511,833265447134036008),(1512,1085498366040219817),(1516,7859141737247776358536),(1520,208915598639163),(1521,1026915276597567525),(1522,531481934996832288),(1523,1711437685778587693),(1525,1523770),(1526,8412440461270913384512),(1528,129757741752521),(1530,122060220711091),(1533,140204713017564),(1537,1085468676877262984),(1542,1387138925357015081),(1543,1148536116775272598),(1547,9076667381809868628118),(1549,210565000568940),(1555,208915598639155),(1556,109962437763112),(1557,116561655111764),(1560,1441187617906696224),(1565,106115490046133),(1566,4686035995256739479588),(1567,208915733127276),(1568,139101174423733),(1569,169328750534692),(1570,1333157856262234119),(1572,25233973352),(1574,905324691983769753),(1575,905329639786094745),(1576,1085478024068276377),(1581,3137845),(1583,1441221704109449264),(1585,9298154428528259072029),(1587,1148557009375551696),(1588,13134590746069945851940),(1589,1139548159443738805),(1590,14093884496544566927454),(1595,9224241334949502181530),(1596,1387155418031357977),(1597,57178296066084),(1600,89464311135655545251635236),(1604,1396180759362289671),(1605,4612172442925231693872),(1607,11437445230550093021225),(1608,7932928714643804045465),(1609,1387141124380270633),(1611,2080894),(1612,11437512782895236112425),(1613,1085497266528592041),(1614,16980598910),(1617,1441214007527940128),(1619,968389381894627481),(1622,11363649243207575085076),(1623,13171443665532405186568),(1624,1441187619047448601),(1629,138003474981060),(1630,7859182273494592667801),(1631,846777897163366428),(1634,37783101313563760603562032),(1636,169328482099236),(1637,1860053724232704050),(1638,7464758664006427647793953608433680),(1640,37782916828106975730884644),(1641,9261121310098747441318),(1644,959374485118951572),(1645,7859258841836291260553),(1648,135804451725508),(1651,32644797613767974040444964),(1656,869298094323605652),(1657,1736801),(1659,11437553339481406758953),(1660,9334921800491069710505),(1662,1139546511585804493),(1667,14093884498194169839678),(1674,117659824463924),(1681,109964048375872),(1682,109961364021272),(1683,15237830327094399754299),(1684,1026913077574344741),(1685,117660629770304),(1686,905319193217540233),(1691,10920940892388331929605),(1694,37782916828106975730901028),(1695,1245269),(1696,13134568226422339739683),(1698,208922041376893),(1700,100067638698036),(1703,89464347776934416151093256),(1705,139104126632036),(1707,1441214007528112169),(1709,1736856),(1713,207262304419888),(1716,1396215947962236935),(1718,999917328065093785),(1723,13134568228071808999492),(1724,277332120402588647808542720049),(1725,1711436583582261277),(1728,13134563722822712401961),(1729,828761848849604761),(1730,138551887888481),(1731,14093884494344469831742),(1732,8892199939423304261792),(1733,206716105695273),(1734,1139548160517644384),(1735,1139548159980765381),(1737,7121298993149721706653),(1738,8892199942721302167709),(1743,959369537115234457),(1745,4169428086949006385193),(1748,25233784887),(1756,309519166034501308108228821040),(1760,14056968488198980911154),(1761,1135009372893569078),(1762,120960574709908),(1769,139104396075196),(1770,7121289990348245041297),(1771,139102919499964),(1772,1387164214258737193),(1778,1603406818917769252),(1782,120960709206212),(1783,6004048852978029629298393301196838),(1784,64684320570944889677881480),(1786,100616656707686),(1788,125359158362309),(1789,881479806750528351035410128994),(1790,959374485118951577),(1791,4686036004053637849120),(1797,101167216934956),(1798,208915598811243),(1800,89464680070535919931039782),(1802,940942028867007175288410570820),(1803,107605761626497342771732516),(1810,208915598680155),(1811,13208400242012188368963),(1816,1085498367919104169),(1817,25233776681),(1820,13577312604388730216457),(1824,107598382910851808959569961),(1826,107605761608481292780216356),(1833,138552827412565),(1838,14020912673430140526628),(1839,69827377856616),(1840,208915598762085),(1842,60453080139243292447654032),(1845,103915996815404),(1847,1878069769794969629),(1849,13134644792563942072356),(1860,4612235519711247114276),(1862,196271215050844),(1863,527425930801901020290755633250),(1866,103366442524730),(1867,508963389520125997),(1869,58337644476375782539436084),(1873,64684320570949837614424209),(1876,1031441426750709908),(1879,1144036915731415198),(1880,139104126631980),(1881,12148170806),(1882,74356059205296692592320662),(1883,12064494896574430781444),(1884,119988322805682997972582406),(1885,9371972910221762240575),(1889,1139543212648267964),(1890,37783433323401100503883788),(1891,1031441426616492230),(1899,1396185707433091110),(1900,139104999809212),(1909,1026937274548166740),(1913,139100905971740),(1917,1603340847951945795),(1921,846777347407552660),(1922,117108257234972),(1924,28253798504),(1925,869295895300218908),(1927,119857371897885),(1930,1711436585461456925),(1934,563017030879215719),(1935,206715770150967),(1938,111225344864159679268397065),(1939,218258830065735),(1940,1441187618846335024),(1944,139103053717532),(1950,107598567396306946577735716),(1952,117107921231941),(1956,140203773485158),(1957,16845856894),(1969,3800484176835083935785),(1970,109964048474176),(1971,1139531664621174828),(1972,237708971094869580593655521284),(1973,139104395681965),(1977,118211594346649),(1978,118209782374553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a406acb43129d 0x2f2a12bc61f0407 0x23d46d440318062 0x2cf44a744598f56) (w 0x14543048ac288ef 0x2b6c28e8ab9101a 0xc4290861f0406 0x131403b40319796)) (q (w 0x2a4c5618077901a 0x80e56c8adb1572 0xc228cc8ed0e5d 0x1b414f40318c0e) (w 0x2ed4754812c853f 0x7ba29cc4c50e46 0xfac30281970742 0xd94419832707da))) (q (q (w 0x2dc403341ef8e82 0xd943f046a386d2 0x2b6c53a89a68f37 0x1f363038ab91586) (w 0x1f32411c5430a8a 0x208c01b85510a9e 0x1546211887107f2 0x2bb43e6c95d1585)) (q (w 0x2cf42a885b50b0e 0x20a46d485cf11da 0x187c28b80310a06 0x14622a8c51f0a22) (w 0x1c4c2a885cf9686 0x187c14980850302 0xe1c01583850f46 0x147c288842310f2)))) (q (q (q (w 0x1c4c78488ae8303 0x187c23b45518c3e 0x23e440d818088ef 0x187c389872f0aa2) (w 0x6042e786028303 0x6060f3861f0e26 0x60406ac0d515ed 0x3520c0c61f08ee)) (q (w 0x43206ac4770c3e 0x3147548a51064e 0x253a086c11b098a 0xc9c6fe45518c3e) (w 0x20a428b87cc9047 0x15445a185110a3e 0x20ce3918c968f9b 0x19ac5014835976a))) (q (q (w 0x34420f8517106a 0x21e43ed81b1013a 0x3d428f86030846 0x2ddc28886f70062) (w 0x161c3b981e70c3e 0x2e9c23b87cd15da 0x2d0c28186f10e26 0xc40ff810d0aa2)) (q (w 0x2ddc06887cd0a3e 0x79c2a88b4308ee 0x43628b81810c3e 0x43455c8c0f15b9) (w 0x1f3457685870ee6 0x2ddc378841f01a2 0x2e9c28188290c06 0x1c4c23b85511686))))) (q (q (q (q (w 0x43628b81e70c3e 0x73c009c0130ce1 0x15461938bac8303 0x19fc34289351585) (w 0x363418946718c96 0x354a33fc10d193a 0x1a14033864b112e 0x169a33fc88d0cfe)) (q (w 0x22b42de81890332 0x626257880d018a 0x141b283270d65 0x345f68a5b0b8e) (w 0x144c54984af0312 0x1db407a8ac31412 0x281428989fc801b 0xc4303800c8313))) (q (q (w 0x170c51f400d821a 0x20a2338c67114ae 0x187c389800d0b9e 0x2034189400d8cfe) (w 0x173e086803112b2 0x1f14303882914b5 0x1a1447a872e8d0b 0x223430f87130b9e)) (q (w 0x79c23b89bc8b9f 0x144c3038a928d0b 0x21243e2882912c6 0x1b1c2878a8c8d67) (w 0x294451b874706a6 0x1acc76b86710a26 0x19fc00686850b9e 0x362ab810d03ce)))) (q (q (q (w 0x212c40d80131959 0x20a40e788cb1712 0x34007401383ce 0x71c13d8950801b) (w 0x112c01a820f0422 0x4342878a8d095e 0x173e30f81e70a26 0x173e2e7850f1571)) (q (w 0x2d0c43e84f50c05 0x2dc441b8671967a 0x173c33888128cff 0x3d428789470026) (w 0x187c0f385130062 0x19322e7c5570e26 0x193608684af1d8e 0x3d449f8013043d))) (q (q (w 0x144c32680310c3e 0x19a10fc5cf0aae 0x187c389821f0cfe 0x3c9a10fc2c503ce) (w 0x5841ce838f086a 0x2dbc301820f1892 0x2d0c3d588ef10fa 0x20dc41e8aff167a)) (q (w 0x2dc413e82890516 0x187c38984d7038e 0x7aa13ec2c503ce 0xb141708b25039a) (w 0x20a42978ac283d7 0x87c4a5827d1686 0x187c389851902e6 0x9f66c48066843f)))))) (q (q (q (q (q (w 0x135e0d6839d864e 0xfc406287970265 0x2a4c28787a90236 0x23b45278c49192e) (w 0x144c4628b430482 0xc9c6c480670c3e 0x14660868031035a 0x1ea438388c30eb9)) (q (w 0x51456e452f895e 0x13d45bb452f8a5e 0x14bc47f8b3d0b9f 0x1bc454989590a82) (w 0x146428188290c06 0x344468513064e 0x6b4389861f03ce 0x87c3f0810d0062))) (q (q (w 0x14be12b8ad88a33 0x143c55e45198a32 0xc450683270b22 0xd8c060814a8c9b) (w 0x1242c180ff00be 0x11142998679150e 0x256450380050896 0x6b41938d89095e)) (q (w 0x143c2c8811a8093 0x17e0188327111a 0x12bc763850f1405 0x1464326805f0312) (w 0x223410f8173021a 0x2234503831280bf 0x6262898b3a8297 0x4220a5c88d0296)))) (q (q (q (w 0x171c2ce813f1a5a 0xd1411988d90f86 0x19c068831506aa 0x2045bb82d70e9a) (w 0x3aec1c48b431486 0x296c47684af060e 0x28245498a7712a6 0x35412b8da906f6)) (q (w 0x17c0a5852f08ee 0x3410f888d0a26 0xc40f3861f05e6 0x208c3f0400d821a) (w 0x17e202fc11b082a 0x4fe5048081864e 0x2d0c30184770b9d 0x79c006858511da))) (q (q (w 0x7720a5c7130c3e 0x6c4001809d164a 0x1e7c3eb88030296 0xa3414b8359050a) (w 0x2e2412b820f0422 0xac28185d10dee 0x180c23b8b7702c2 0x23e440d88ed1686)) (q (w 0x3406a87130b0a 0xc430f81e701ea 0x52e14b8f248007 0x10cc25287b90a55) (w 0x52c36786d30cbe 0x21e427a8422843f 0x206c10f82850f46 0xc407a810d11f2))))) (q (q (q (q (w 0x1f240a586030056 0x2d0c5bb816111ea 0x187c389858511da 0x10d406a847703ce) (w 0x23b45a186030006 0x79c30f87130b0a 0xdec1f74003801a 0x4340d6827b01aa)) (q (w 0x2c04621421f8062 0xd844918a0f1b52 0xc30f821f06d2 0x1e44006828d00ce) (w 0x81e0068295040e 0x36a2119c61f08b1 0x1ee466643158c3e 0x52c36984330a56))) (q (q (w 0x23d45a187c90c06 0x1c4c103831511da 0xc407a81e70c3e 0x52e119800d021a) (w 0x4fc1b4805f1531 0x3ae42878791043e 0xac0b080db0f3e 0x2d0c713860316ee)) (q (w 0x11dc018871311da 0x9ec10780d506f6 0x144c0338285052e 0x844146829512c6) (w 0x8cc30f81e70296 0x4340018257001a 0xe30f87130e5e 0x325a006c3270ad9)))) (q (q (q (w 0x1dcc42640318b32 0x2bb437885870b32 0x23b45a18ba70a06 0x1c4c23b82571b52) (w 0xe08680030c3e 0xb140f581c105c1 0x3561be8a6280bf 0x134a06dced7192d)) (q (w 0x79c06d410d855e 0x364a06dc8ed167a 0x3c44c8413f8982 0x167454d84c1027e) (w 0x52e6bd81ad0f16 0x2f84649810d16b5 0x23e45c4814b13ee 0x43639c88ef16aa))) (q (q (w 0x52e34a89791a55 0x23b459e835f0f21 0x3fc32189aa83d7 0x342fc859d00ce) (w 0x6b419385f30f16 0x1a5406d810d03d6 0xdec6b4835f0006 0x349c1668b3d191e)) (q (w 0x1c4c179873911da 0x364778b551af6 0x36432b807b109d 0x259406b89a281b3) (w 0x4341b38874821b 0x1e2c2cc859d0982 0x52e34a814b021b 0x26bc57281a71b29))))))) (q (q (q (q (q (q (w 0x364033814b01aa 0x3565aa8d7b06f6 0x27dc1b687bd05e1 0x262c0868331132e) (w 0x354157864300ce 0x1a540ff8d7b001a 0xd7c4778b550006 0x79c1808ed71932)) (q (w 0x2cf4647837b1ad2 0x1ce44768d27059a 0x1412006c71305e6 0x295c26287230b32) (w 0x3c543fd40d594aa 0x15ec06a810d0a96 0x190c03380d101ae 0x1a540f386971796))) (q (q (w 0x18dc2ad884e81b3 0x1ce42a587590eb6 0xfbc1b1896a8297 0x259403381a71926) (w 0x1e2c2ce80ff021a 0xbaa103c971130e 0x195c37e821f8516 0x35c06a810d00ce)) (q (w 0x3640a5820701a6 0x23e440d8b890d2a 0x32641af88ef16aa 0xe441bd8d691dae) (w 0x2cf418080d1191e 0x23b469381e7059a 0x187c64b82f30e72 0x2cf40f38ed70006)))) (q (q (q (w 0x34e006871311da 0x310c0e681c10b11 0x35a447c8b8916b6 0xb3417988ed167a) (w 0x110c049805081ab 0x30c2e384eb0212 0x218c4c840d78ade 0x35e08d81ad01ae)) (q (w 0x29544cb80c11221 0x7fc06a80d713ee 0x23b459e830101a2 0xf9a060c0f5059a) (w 0x6e40d8860109f2 0x1f4c40381dd0012 0xdc3f8820b1a6e 0x190c78a86c50322))) (q (q (w 0x52c3ef87591c1a 0x34c07a80c10a96 0x187c39c8d27001a 0x206c5c48b430006) (w 0xd7c4778b5511f2 0x79c1808ed71932 0xbcc4768b3d1ad2 0x1f82004c2cd0e26)) (q (w 0xb34647837b1262 0x37ba006c8ed167a 0x283c19385f904f6 0x206c30f81ad001a) (w 0x1c4c18080d111f2 0x323c1bd81e70012 0x3616688ed167a 0x1e42060c28d043d))))) (q (q (q (q (w 0x23b459e835f001a 0x1b245f8805081a7 0x1f401a8211052e 0x2b6c42a838f0212) (w 0xfbc3518a83157e 0x325c3c5859d0982 0xb340f381ff035a 0x19c62181cf06f6)) (q (w 0x2a43c8818b1926 0x1a5430f80d30046 0x23e440d8b890006 0x35a46478ed706be) (w 0x2cf418080d105e6 0x1c4c0f382cd11da 0x1a8c1f740518012 0x19c09f84c1135a))) (q (q (w 0x343c58c930b3a 0x1443c881ad06f6 0xd7c1668c8f0012 0x23e45c488ed167a) (w 0x3b5c64b80030d2a 0x260f388ed167a 0x1c4c18082371795 0x325c3c58599059a)) (q (w 0x3b5c00186950012 0x2cf4647837b03ce 0x1802004c2cd11da 0x22006c3f907fa) (w 0x17a028cbcb0a42 0x35a447c8b890a22 0x341668b3d05e6 0x3d40f388ed1686)))) (q (q (q (w 0x1c4c30f800900a2 0x187c306800e80bf 0x7bc3f040d38e26 0xdec02f80d303d6) (w 0xb344768b3d191e 0x17e06d80510012 0x2822069c0d51409 0x14e438e85c901aa)) (q (w 0xc0406880c3098a 0x2d0c00682cd167a 0x1c8c07a81e711da 0x30c06a8a028187) (w 0x2d0c00685f301a6 0x30e07a81e711da 0xc9c0628cdb17b1 0x1c8c2628bb51322))) (q (q (w 0x26844ce89a301aa 0x145c28f85110186 0xb3459e830101a2 0x79c4768b43001a) (w 0x7ac07a87130c3e 0x2402880db00be 0x2630f87130e5e 0x16d2006c0a90045)) (q (w 0x14625086d3010e 0x2e240f381811959 0x2cf464488f91036 0x17e162803d11da) (w 0x16ca05fc7cf017d 0x4045db40c38c1e 0x1e40cb85f481a7 0x124c00240d58656)))))) (q (q (q (q (q (w 0xfe01f8d4e81af 0x19a06cc7230d31 0xd6c03340db86c2 0x4fe1598066821b) (w 0xde20a5c2b100cd 0x8ec1bb41818476 0x64611d82388317 0xb020cbc68b00cd)) (q (w 0xab403341b18476 0x7061b980668373 0x1a420e6c23b0d1d 0x19f403341dd8476) (w 0x7be124806683d7 0x19a030c23b00c1 0xadc03342078546 0x87e12380668423))) (q (q (w 0x19a02ec05d00cd 0x2ce403342339806 0x8e61528066846f 0x19a078c0f100cd) (w 0x2bbc03342478972 0xa1626080668493 0x2f8a14bc90300cd 0x367c03342a38476)) (q (w 0xab667c8066854b 0x19a136c26d00cd 0x1fdc03342af9b06 0x47e11d811e8563) (w 0xcda14ec29d00cd 0x8ec20442b38476 0x1d603a8066856f 0x19a160ce3100cd)))) (q (q (q (w 0x18f40334007800e 0x5a60b480668603 0x19a18ac7c100cd 0x196c03342a18542) (w 0xcde1ae80668663 0x19a1aac23b0f95 0xb8c03343599ed6 0xd6e442806685c7)) (q (w 0x19a1aec23b1219 0x8ec227424d849a 0x92e12580668477 0x138a033c2b500cd) (w 0x2faa15ac483090e 0x1d0c180435f9af6 0xd8603f8bca8603 0x33ca11fc295047d))) (q (q (w 0x139c6794367818a 0xd9e20183ff06ce 0xd3e3c88327069d 0x171a1b4c4e11bf1) (w 0x185c0094105820a 0xdb626187ec8027 0xdce1f686b1044d 0x3fc2fc88f30429)) (q (w 0x3ea10ac1ad0d6e 0xd341b98227057e 0x3ec0d7860a844f 0xdde0fe889e86e7) (w 0x13721bcc39f00cd 0x254a1c7c1cb0cce 0x8da015c02b15fa 0x3cf21fcc89f064a))))) (q (q (q (q (w 0x102632c87df117e 0x236220ac1b905c5 0x81c1f5443384ee 0x24a42778605074e) (w 0x9cc64844358642 0xb5418e83bd0fca 0x1dd41bd869c84e7 0x1c343998695067e)) (q (w 0x113e0dc8c4e877b 0xe3222cc6ab1e51 0x3141b04477898a 0xca46fe44a180d2) (w 0x1ce03985a28973 0x10a1b9c3730591 0x220403344c1835e 0xcac5e789b28987))) (q (q (w 0x174c5f544d3878a 0x13862f9806289bb 0x18a0d3c1a700c5 0x5403144e38ade) (w 0x154c78284ea802b 0x1227ac4050a82 0xfca27cc5c71d5e 0x37c2281c1b91252)) (q (w 0x226403145058126 0x41e43381068a33 0x227a295c2c70c21 0x12bc0028533093e) (w 0x14be28b81ad12b2 0x4543c9840f0041 0x128c07080630fa6 0x1ac54c80a302ba)))) (q (q (q (w 0x28dc39f80b90676 0x243c08780fb006a 0x20f4474857f01a2 0xb145e3837b106e) (w 0xcac15d8a1b0bf2 0x299449f89bf0202 0x143c28d81ad0a5e 0x860ea80f50a2e)) (q (w 0x17e2035c3ff1225 0x21ec4c940a381fe 0x1cac08340b991ae 0x1112070c2d50462) (w 0x131427f41079b1e 0x8163618204822b 0xeea104c209192d 0x3522118c2d500e6))) (q (q (w 0x1c644f94445807a 0x1edc44644a3807a 0x14be20184010a1e 0x1e3a1a7c34f0fc1) (w 0x1f8c4bc45399172 0x1f0c00286b502fa 0x21742878ac90b32 0x14e403183711622)) (q (w 0x325c4e88289038e 0x121625784cb090a 0x3663a080d91119 0x319c33b85b717f5) (w 0x14257818c8a73 0x3641378725044a 0x1e14324833d0236 0x19dc6c6878b0eca)))))))) (q (q (q (q (q (q (q (w 0x3663a085390d5a 0x1e2c06c84c108dd 0x46a06cc6ad0a72 0x9be59d818d8a36) (w 0x223219ec7410ef6 0xcf42cc846f8312 0x143c24b811a867b 0x16642cb888d0806)) (q (w 0x143c0f6852e892f 0xcf424b877b0236 0x72206cc0d90e82 0xd8444f81ed8802) (w 0x3634297811a867b 0x1e8224bc74101b2 0x363408d84970e46 0x46a06cc74101b2))) (q (q (w 0x79c65744978f42 0x227c01a8b8b0396 0x7242238bb70b92 0x2cec65387ad095e) (w 0x46c287851b111a 0x354c471864b0952 0xffc20084030d82 0x632260c3d10d06)) (q (w 0x1dc459d852f8952 0x14e644f82bb0982 0x14744df80771389 0x66c2d38bcb0a46) (w 0x3643ee85bd035a 0x12ac64d85710956 0x17e203bc5390982 0x1c143b1453989a6)))) (q (q (q (w 0x39c33780a28adb 0x329c0858bb701a2 0x1f8406780bb092e 0x255c2ba84010806) (w 0x6b4406811b0ea6 0x15be1e887d9019f 0x1d941b280cf1a7d 0x203408d856f0e0a)) (q (w 0x256413740cf8982 0x33e06783d10952 0xf462b881ad0fb9 0xc3c49583970ff9) (w 0x9d439d877d0b92 0x1b9439f8695067e 0xf641f2858717d6 0x1f742de82031102))) (q (q (w 0xfc28e85150a46 0x20f45a18ba70f56 0x1e6c15180ed106e 0xd4c03183d11796) (w 0x33f430382490ada 0x15c425587810af2 0x1c343a986c1019e 0x1dc26080d9192e)) (q (w 0x171c2578b3a807f 0x3b6406811a819f 0x3b43b583e3019d 0xfc260851d0a46) (w 0x33c3ee852e8407 0xe4c7b1841c8493 0x3b45db851b1676 0xc84124880d092e))))) (q (q (q (q (w 0x1dc06c8c97035a 0x2f2c58f85d5007e 0x130449c40778406 0x32c542407780ee) (w 0x1f841b283270eca 0x1daa065c575101a 0xfc03b80cb0f36 0xaec3b8403f8982)) (q (w 0x32e190808e80ef 0x3b0a076c6770bdd 0x2a2a101c57506d6 0x294c5104249835a) (w 0x2ec0e384f08547 0x239c67b41c79a2a 0x71c5018a3d181a 0x144c54641c78546))) (q (q (w 0x36344e28ab500ee 0x2a3a1b5c6770e86 0x146c28789c700ee 0xd4c49481c706d6) (w 0x2c5c10180631ba6 0x325c33b87431b1a 0x2c5434341c781b2 0x36425784f900f2)) (q (w 0xdae1908101035a 0xc841b580d90429 0x71e01f81c70202 0xdae19080e90b55) (w 0x15fc593840b08d9 0x12443348837107a 0x3b455c85c9018e 0x2a341638a210726)))) (q (q (q (w 0x280c4a38a6d147a 0x19dc3a18b170c6a 0x840768a92872f 0x2c9441b8b3d16de) (w 0x27f451b80bb0726 0x1d0c58b86c10a36 0x146c50d40218cee 0xdac1cb802101db)) (q (w 0x18c33b8743162e 0x38c03088c88043 0x202407f86e50d5e 0x325c0e38021095e) (w 0x1d0c6c6846101b2 0x374c49483530cee 0x860d6803f0406 0x1a7c196842d0dc5))) (q (q (w 0x71e0df84290cee 0x3640e383210429 0xeea0dfc1bf085a 0x3b451041c79eea) (w 0x71c0ed83c08407 0x1da425a81bf0612 0x19dc010869f085a 0x3fc3b84021807e)) (q (w 0x147428a8ab51012 0x363444184af1796 0x845e586770e86 0x1dc59d4021807e) (w 0x1b0430e86131aa6 0xec43df403f8042 0x8403b8607037f 0x1eb40e48536838f)))))) (q (q (q (q (q (w 0xffc20086291676 0xfc0e38d530236 0x354a01fc0210d82 0x11aa0e3c6c10762) (w 0x17640e386e90956 0x203415d8021085a 0x1dc549403f807e 0xfc30e86131aa6)) (q (w 0xfe01086c10c0e 0x71e309861f1395 0x1efc01f88110041 0x23642fa40218c0e) (w 0x325c010868c807f 0x46a010c46501b2 0x145451140d98ef2 0x2cc0588a0283b7))) (q (q (w 0x2ce28e88728163 0x17020c8c19104f1 0xba456d42158b2a 0x191a13cc6230c5a) (w 0x59426642e98c46 0x514713865f0a4e 0x8d434d8e5f18da 0x59630c870f0e66)) (q (w 0x46c47d84010f75 0x59211ac51d0a42 0x23bc5a18ba716aa 0x148c29082d311da) (w 0x8d464b41658a2a 0x220403a416582ca 0x129c24642359076 0x148c59d42d38b7a)))) (q (q (q (w 0x3ae18f80ea86d7 0x18a1b9c34d06e5 0x8454c43978ad2 0x12620080488763) (w 0xf066ec88e71dad 0xc6427987d50591 0x89e193822687a3 0x82157c2af00c5)) (q (w 0x1c1466943e58a2e 0x92615d82488817 0xf439983e70031 0x10b66e08758883b) (w 0xf439c82c71995 0x12bc2008ec6858f 0x9540da890a88c3 0x21c04e801b02ae))) (q (q (w 0x2c9466488951126 0x2e244258c5f079a 0x1cba00dc3891646 0x21e311803d0ae6) (w 0xbf204ec10d00c5 0x21f4495410d86fa 0x31aa013c0270052 0x25418841b58e8a)) (q (w 0x25618c82d505f2 0x4dc09e80571145 0x2dc0558830826f 0xbf60108ac884ab) (w 0xa4a188c597192d 0x2c5c50240418082 0xdbc3f043cd94ae 0xa6e206829a88db))))) (q (q (q (q (w 0x155a246c6c7092d 0x358c78f44918042 0x203424b42918522 0x26ec18389b6894f) (w 0xe2a255c9d1123e 0xc84343438b8e06 0x6d62b181b48983 0x1dd2231c70f08c5)) (q (w 0x36c01944cd8e66 0x13ce49489248067 0x55211ec6270479 0xc7407041558c4e) (w 0x13e61fb883881c3 0x236a086c2cd0219 0x18bc45045278c56 0x30612c80c08ad3))) (q (q (w 0x126212cc64f1229 0x1c3429444998e32 0x15b63928c968a53 0x325a2b7c749192d) (w 0xc5c64b45738e96 0xed61da8c96862f 0x325a2bac783192d 0x1ad464b41a18342)) (q (w 0xeae1d58c968af3 0x325a199c333192d 0xeb464b457b8b3e 0xebe1d78c96875b) (w 0x325a1dcc3b9192d 0x3d2464b43b7876e 0x16262ce8c968b07 0x325a2c8c78b192d)))) (q (q (q (w 0x1e2464b45958f0e 0x16663c28c968b2f 0x16922cec76d0b4d 0x1db41e1459f8eda) (w 0x48609080628787 0x18a1b1c36300c5 0x68c031435186a2 0x51e0a380628347)) (q (w 0x18a0a1c14300c5 0x64c031405d80ba 0x6960d280628327 0x18a0cac19500c5) (w 0x39ac03141c18382 0x5360a680628b47 0x492031c14f00c5 0x4ac03041258256))) (q (q (w 0x53e095818080c3 0x15f20c0c12b0b01 0x4ac0c5457d8256 0x62e2bc85948257) (w 0x170404b819501c5 0x160602e809a832b 0x6960d2804b0962 0x167a2d2c6950b21)) (q (w 0x141e283859f82ee 0x13aa1e4c4c50791 0x16ae78285a789c6 0x39022d9c3b50b29) (w 0xe8a2dac1cf1652 0x138c27243a39e0a 0x90400f45cf9e0a 0x174647c88ef1712))))))) (q (q (q (q (q (q (w 0x2e62031c05d00c5 0xb7a2e9c8330062 0x147c01045d58342 0x147c59d45d99676) (w 0xcac0cf83f28bdf 0x17d649d8e168be7 0x1cf2300c3ff1975 0x67423bc4770b3e)) (q (w 0x17640108dd70b3f 0x182e67980208c07 0x116c01046038c06 0x14d4543857c8c1f) (w 0x8430783090706 0x1846301822d0bb2 0x176430885670b3d 0x18043b145678042))) (q (q (w 0x167e2b3802119e6 0x82300ca910041 0x17641ba86a715e2 0x159c035846a86eb) (w 0x182c2cf8683065a 0xcb624e876280d7 0x104a235c1770a7d 0xf044e344138b42)) (q (w 0x14445db8ac3147e 0x8141e0c0210c02 0x181c301836506a6 0x104c03582df03be) (w 0x21fc1ba449d8bb2 0x43c1f086e686eb 0x1814489843f087a 0x10f621e891287c3)))) (q (q (q (w 0xdd424e83e111e1 0x8457c84130c1e 0x1ac2b386030bb2 0x183a1bac0790e8a) (w 0xdd61ba84c70992 0x11ac42184c908b5 0x841ba817702de 0x6420b7c7450ace)) (q (w 0xf020c8c1f9074e 0xb7c0ef81f502f6 0x38c0c8860b087a 0x5bc07f84b30dce) (w 0x24a41a985d908d2 0x1ac303860306ca 0xb6c288896082df 0x64601087610cee))) (q (q (w 0x6441a4832d19e5 0x1b0c45241918042 0x1ac02d816f0322 0x180c1a983650ace) (w 0xc5c452405b8bb2 0x5be02d806b8342 0x23f20c8c32711f9 0x165a0fac191197e)) (q (w 0x16720fcc56d0756 0xea425a80051ee6 0x137c0d683ab0246 0x3dd4047814718c6) (w 0x12d400285330b3a 0x841d581230752 0x16420a3c16b035a 0x3643c842df8af2))))) (q (q (q (q (w 0x29cc1b482fa865b 0x12bc5e842fb809a 0xda606282ec8693 0xdd61d783ad01c5) (w 0xe9e0d3836307e5 0x16a21d4c60703b9 0xdd40a784b503de 0x7be1248021074a)) (q (w 0x318a1e0c88104f9 0xf86062821d12d2 0x85a209c6d70009 0x38c1f0841302ee) (w 0x121c0108233008e 0x11e0fd88d90dae 0x5de4e880031459 0xfd4397808d1c15))) (q (q (w 0x1c4c00189a5092a 0x227c00787910cf2 0x840028533176e 0x1a0436b86d90d2a) (w 0x2364023821b09ae 0x287c0bb40478db2 0x15e410d808d838e 0x840238275067e)) (q (w 0x1b6434a864b0a82 0x2342bc40478d02 0x23634a8021067e 0x2340bbc3c10e4d) (w 0x11c340864b0a82 0x86c13a8176811b 0x11e36c8047011a 0x1429986791675)))) (q (q (q (w 0x15e4046c8d90a36 0x1b5c36c811b01b2 0x2d443c886810e4e 0xf420bbc0470e4e) (w 0xea4023817701b6 0x11e24386410042 0x1b5c36c833f0119 0x2edc001889e811b)) (q (w 0xca418e8695011a 0x23608d80470e4e 0x5de062840309fd 0x3a046c727011a) (w 0x1ebc1b541fb8042 0x227c1ff800311fa 0xc941938bb71796 0x1b5c023808d0632))) (q (q (w 0x1a8447e40478d2a 0x814201840102ee 0x13a046c0470802 0x3e4002844b0f2a) (w 0xada027c561095e 0xe9c13e8c630832 0x121c01086dd0b76 0x23420c40f9811a)) (q (w 0xb240bc8004840b 0x81415b8c6306c6 0x1b9c322894901fe 0x11c243802101f2) (w 0xc2445240f9811a 0x81618b859482f3 0x64210bc8831a49 0x3e602380f902f2)))))) (q (q (q (q (q (w 0x840bd804911f9 0xd8c0fa4049808e 0x1243d382b718c6 0x8425786e71292) (w 0x3e40468047090e 0x20240b9804e8093 0x1b9c15580ff1102 0x11c0248349095e)) (q (w 0x16e416f8880808f 0x13e26b87e08093 0x2e1a046c56d0b65 0x2b2207cc0311066) (w 0x75469e41798a26 0x3e4289888c82f7 0x1f9a0c8c4011676 0x20cc2cc41f58396))) (q (q (w 0x6440c6421b8062 0x1a451b418d9676 0xc441985008323 0x10043ce42c98802) (w 0x6360c682df895e 0x12644083ad0091 0x34b219fc4d10e5d 0x3fa1d4c44b0b12)) (q (w 0xb221e0c5910b12 0xf4610d82c98e06 0x46c28d82df1675 0x161c298877e85bf) (w 0x1409880590df2 0x30f46f282e70c6a 0x34a40ee88810486 0x9ec4a482ab038e)))) (q (q (q (w 0x11c33c849f0fc2 0x1c3424380210d82 0x2e2447f8ba708ca 0x312445e89091056) (w 0x1ccc3ab89051742 0x138c0c6864b0a82 0x4c616f8461095e 0x118425b833d1371)) (q (w 0x246c43688d8838f 0x288a121c04d0652 0x60e0c185151bfe 0x71c3c881ff0679) (w 0x1d5c4828ba11892 0x1504098864b0e66 0x1e92098c2df031a 0x4c416f81bf0cea))) (q (q (w 0x1d5c4828ba11892 0x63432585410e66 0x84007813188ca 0x28a0dfc6e1031b) (w 0x120e3c3210982 0x16742ba42df8062 0x63400286e50a66 0x104e0c686e887c3)) (q (w 0xbba20cca2502a1 0x10f622a85a309c6 0x10fe304889108ed 0x155a005c00b001d) (w 0x1a34007444b8c46 0x118678284e888b7 0x27a20cc4190b55 0x27e5d3857f0726))))) (q (q (q (q (w 0xfc21c9c83b0689 0x2c046c544698756 0x1652235c03d09ba 0xccc0d844958342) (w 0x127624a859507e2 0xc1a15fc2bf07e1 0x127e5158a7f12b6 0xdbe382836f0ecd)) (q (w 0x291a0e9c1d31491 0xc42cb449f893e 0x12de0c686148967 0x107c34a87f90341) (w 0x131e01880f90b22 0x28b2264c5891ad9 0x13463888713119a 0x137e1d5856d0b29))) (q (q (w 0xd1a27fc1ad0009 0xe4a1a3c09d0242 0xd1a1c9cf4b076e 0xc3a298cf4b0772) (w 0x524178411f823e 0x14fe0d78dd4861f 0xfac1f682071101 0x68c14280f68ac3)) (q (w 0x25207bc3150326 0xe4a04ac3ab0ada 0x74418b456785ae 0x3d2c2c883450b2e) (w 0x1a5400181a083a3 0x29ac09886e48b3f 0x16442c480a28b43 0x39c3e18e648b53)))) (q (q (q (w 0xf842e340e78b36 0x31448d82ec87c3 0x36c1a682b285db 0x166e18881f88567) (w 0x8562b181ad0429 0x4922d9c38301f1 0x123a092c5c10332 0x13aa06fc03d01be)) (q (w 0x416241847f020a 0x11820ccc5890509 0x3c1420c448389c6 0x1084535441989c6) (w 0x16ee1d78284891f 0x18061f985d987da 0x180e45687dd0835 0x69c1d2835107d9))) (q (q (w 0xe941a8874e8c0f 0x11044ff4609834e 0x165c2c887050ade 0xfc415d85ed0b12) (w 0x15b40d383ab063e 0x3a607485d28883 0x2342cb85790751 0x12bc2b68f4b076a)) (q (w 0x182e2c487c28753 0x12bc36f813102d9 0x183e19085f882db 0x28c0a780e5182d) (w 0x16f2308c32102d6 0xc407746158262 0x7cc45d840b03f2 0xc7c080819b1102))))))))) (q (q (q (q (q (q (q (q (w 0xbec4ac41f38756 0x3d2c1db818a85f7 0x9dc1dc80e28317 0x2c8c0ac83d2876f) (w 0x424018894482b3 0xd040d943b98b82 0x14c407143d38f7e 0x322c0c8440b8ace)) (q (w 0xbc418e851b1436 0xa541e9821d0b46 0x2e920c8c7bf0cb2 0xf4e38881030062) (w 0x1efc30bc3410fc1 0x87403446198aae 0x1aa471c82928c3b 0xdc44488d3094a))) (q (q (w 0x103437987370c76 0x3bec70a85090eae 0xa5432c86d50d9e 0x1504247814c8527) (w 0x1b5424d861d0526 0x206c1208b550f92 0x23e447788f5167a 0x18ac78f871311da)) (q (w 0x168c2178659052a 0x2eda149c519043a 0x8742d182f1063a 0x102e2d1840a891f) (w 0x64430c8293091d 0x6463df87910aae 0x6ca046cf4b0119 0x136c6134293839e)))) (q (q (q (w 0x2d5417082e70a4e 0x23e44778b890482 0xb86315803d0e5e 0xa4e3df82930366) (w 0x102c25a82110dd1 0x844373448f85ae 0x286416b840b096a 0x36a44778b55161e)) (q (w 0x3b43df862b0b3e 0x29942c98a368423 0x123c076851b127e 0xbc418e82110c96) (w 0x1efc149821d0b46 0x34b42c080e281db 0x162411c835b0af2 0x12bc2e38005031a))) (q (q (w 0x1e4428c819101da 0x58a0c8cc2901db 0x155439a8b8916aa 0xcfc58488f911de) (w 0x16fc0e281d908a2 0x247c4dd89b3007a 0x187425541638c46 0x168c178831d136a)) (q (w 0x1d4c3118163043a 0x64419e85571166 0x3b63c887bf01da 0x58e08180e90889) (w 0x16ac27185190c05 0x64442c85568323 0x16ac21e840502c6 0x3b63df80ed0236))))) (q (q (q (q (w 0x5644608909079d 0x204444f81cb0512 0x1efc07a879101da 0x25540e0876681db) (w 0x3bcc3b34159993a 0x28b408e81088423 0x84c78f850f006a 0x2304120881b11de)) (q (w 0xd614a862b01ea 0x84c36a8e391ed1 0x23e447a881b0f92 0x103420786ed0b0a) (w 0xa5431585eb0bc6 0x28b41398ac88213 0xba08ecf1f0a1e 0x1410d849b0d2a))) (q (q (w 0x564007402f8062 0xd4084415981da 0x72c07a8801085e 0x2b2201ac7bf0cba) (w 0x10dc27182670e22 0x283c10e80350236 0x14645308ae3010e 0xd63df815901da)) (q (w 0x237c0aa849b0b8d 0x1efc28c8557082e 0xd60ac803512aa 0x42601084851001) (w 0xd607681fb0069 0x155c10880871365 0x274464e802112aa 0x1efc0768159006a)))) (q (q (q (w 0x2d543af40358e4e 0x5560e782e081db 0x86c2e084330b2d 0x182a0accc9d0062) (w 0x100407c407980f2 0x19404281c284e7 0x1163da88d3008a 0x1e43e1857906b5)) (q (w 0x47c1a54065895e 0x15b47a5808d076a 0x46c0aa8d14823f 0xa4e0e783708387) (w 0x16142ab850f05f9 0x46c1498aff11de 0xbf625385c685c3 0x70c08182e10fc1))) (q (q (w 0x11120e1c7bf006a 0x155a170c70f07a6 0x1884325866700ca 0x146c4fe82e1067e) (w 0x1564315815513f2 0x55601887bf0236 0x2a64032864b1081 0x16142ab80210212)) (q (w 0x20f457f8b2711de 0xf40e7851b0526 0x1f8431580310236 0x1e4401a81c302aa) (w 0x98c14d40658f7e 0x22f46ab8c450bc2 0x24145d98b231036 0x5fc37586ed1212)))))) (q (q (q (q (q (w 0xcfc3af8cc5030a 0x146c14a8659047e 0x22b2084c5590c56 0x4c413d8bb902fa) (w 0x68436f86e70c96 0xf7c4644155895e 0x34b4071841f088e 0x1a542bc88d90bfa)) (q (w 0x199c5a1823906b6 0x38cc19f88ed0c96 0x1e40aa870f0b92 0x4242ab87c7095e) (w 0x1e4401a85590c56 0x74a084c7bf0236 0xdec3f285971e96 0x47454c417d9066))) (q (q (w 0xf2c28d885d1742 0x476018829502fa 0x236442f87c9005d 0x165c1bd82770796) (w 0xc408e8c9d0b32 0x1efc14a87a11066 0x476248800e805f 0x46c3c88109005e)) (q (w 0x46c28e8bcb00ca 0x27e42ef882c805f 0x355c6518c451e2a 0x1f2440d834110b2) (w 0x23e459183b311ea 0x23bc5aa8e610a96 0xc5a032c62b0e5e 0xe142ca82eb0006)))) (q (q (q (w 0x2f941e5817f06f6 0x37643f041098766 0x58c39788f91712 0x285c38b417d8c56) (w 0x1fea0e1c9f31256 0x249c1bf8be10ab6 0xecc26e89f513f2 0x27d41c08e610a96)) (q (w 0xea4237423989ba 0x3a404681a102e6 0x2d5411c817d0386 0x23e45918b8911de) (w 0x1efc31581630e5e 0x1efc0b180650aae 0x1963c8802f006a 0x5f637884031d1d))) (q (q (w 0x8e6376852d1549 0x18ac11c817d05d1 0x19944a6417d8cb2 0xe1408487fb0e06) (w 0xf2c519892f02fe 0x9043898f2917ca 0x152c47c8b230766 0x36a44778b551cc2)) (q (w 0x199419f41098c56 0xe1c445423f8ab6 0x1fea131c71302fe 0x164a149ca33125e) (w 0x1ce41be8d271736 0xa0c11f82630526 0xa9424f859f0212 0x163c1d9854b1cc2))))) (q (q (q (q (w 0x23bc59e8b2316aa 0x1c4c6d488ed11f2 0x23ba084c0c50c56 0x4245db42638b1e) (w 0x1940628b5102fa 0xbc3c880350f7e 0x4267a5833680cb 0x38445f2825f1031)) (q (w 0x283c541882f10aa 0x206c5c482950c56 0x11b20bec58511f2 0x327440686c70ea2) (w 0x23e440d8c4502fa 0x4742658585086e 0x194017803502c6 0xbc0bb87bf0f22))) (q (q (w 0x12017c79106c2 0x164c4b740358b12 0x1964b9891712da 0xa1c2a58e610fd9) (w 0x31ec47780ab16aa 0x1c4c6d48023047e 0x954165866a82fb 0x7642a58e611062)) (q (w 0x23bc4058b55038a 0x227a12ac72f047e 0x16cc1b5402f805e 0x8745e782f084bf) (w 0xa4e0d082c08507 0x216214ac4cf0bc1 0xa6e2d58557080a 0x101a152c6531aed)))) (q (q (q (w 0x188c2df81c503b2 0xf412a41c58cb2 0xb86188859683b3 0x1e32092c80d0249) (w 0x9dc11283bf02ea 0x20cc018821b0b2e 0x86c1db859685d7 0xbc601888331e96)) (q (w 0x9dc1128b1d01ad 0x56410d85970ae2 0x8464e88330062 0x2d414386fe81af) (w 0x9c2a48e1705d2 0x23e45c488ed167a 0x23bc1208efb16aa 0x1f8432c862308a2))) (q (q (w 0xaba112caa5016b 0x155437f431d8652 0x385c19f8b09050e 0x152447782411df6) (w 0xa1e39788f91712 0x288c538863918f5 0x1ec14386650a1e 0x2cf401385491cc2)) (q (w 0x2d5447c8b8911da 0x1ee552872f11de 0x274298839301c5 0x89403d87e0866f) (w 0x4c4067434b863a 0xd2c30986290526 0x146418e82250aae 0x188c32c833e819f))))))) (q (q (q (q (q (q (w 0x27f432587708263 0x52c28d807b067e 0x1ee55281310aae 0x1ec30981551701) (w 0x156428d81310aae 0x4c203dcaa5019e 0x2e020aac559154a 0x1ec0aa85570562)) (q (w 0x43203dc0cf0a36 0x33e52484590912 0x4360a5826d0ee1 0xa1a03dc07b1ca5) (w 0x2332112c6230cb2 0x46c03d826d8a1e 0x1ee08d851d1796 0xd1c19b82a10349))) (q (q (w 0x111405a41a59e96 0x23345db40b5863a 0xa4e2bb8a1a850f 0x1d7c4828ba11e3e) (w 0x13b446680b50ab2 0x2d608d851b0cb2 0x24fc532800117d5 0x18543b840019436)) (q (w 0x6ac02142a1895e 0xbc428d80008087 0x155c0a582a10086 0xc408d81ff016a) (w 0x603d84ed119a 0x2d628c89570b81 0x33a0bfc17f0fdd 0x2a6402688cf05e2)))) (q (q (q (w 0xc6c50783290a36 0x23b447c8b3d016a 0x257c26880311e3e 0x13b44668a2d1506) (w 0x38c09684c8809b 0xf4402185790342 0xc40268557021a 0x1e4403d811b0002)) (q (w 0x66ad87bf005e 0x1e32026c2a1042d 0x5cc0d0407b81e6 0x12bc03c81c9057a) (w 0x874539889a816b 0x1f8419481550a32 0xc3c51b40cf810e 0x2d444d4155843a))) (q (q (w 0x1efc13680cf0aae 0x36e205ac00f005e 0x2d72067cbb30de2 0x286c16285e909aa) (w 0x1f840ea851b0aee 0x6ae33384ed119a 0x2994183815b02a9 0x15dc3118a1b127e)) (q (w 0x6ac19484ed119a 0x1e4428d802f016a 0x184c2ee41558f7e 0x201418387391212) (w 0x286c49f8a65146e 0xa8415487c282b7 0x155c02182f102b6 0x1e443df851b02aa))))) (q (q (q (q (w 0x2d427688cd0062 0x408d800f005e 0x15dc59d40019ab6 0x24ac50b882e816b) (w 0x2ec397802311f2 0x35a0aac623007a 0x1fe410040398072 0xbac2648329083e)) (q (w 0xe446782f101c6 0x1a5427688ed1686 0x86c419859704ee 0x2eda01cc031193a) (w 0x25540aa80391e3e 0xc42cb815906f6 0x2f2c64e84971066 0x1e443df811b0a3a))) (q (q (w 0xbc00080210aae 0x46c28e8bcb04da 0xdec1488bb68073 0x20cc01888cd0b2e) (w 0x155c01c849709da 0x464e80211796 0x1e443df811b0a3a 0xc4409288428003)) (q (w 0x64414d40398952 0x35e38980010f7e 0x2164098800d1e81 0x5f2006c7130c46) (w 0x29c44a58a8f0c52 0x5562898a64824b 0x23b459e802703b2 0x1c4c17986130e5e)))) (q (q (q (w 0x155c21481250412 0x342ab81ed04e6 0x401787bf01ae 0x27420c400d8fc2) (w 0xdec0e981a501af 0x37142ab827900de 0x1464782819109c6 0x257c1798001005e)) (q (w 0x23e2037c7911506 0x2a62092cf1f0636 0x4b40d0417982f2 0x4340bc80f907a2) (w 0x283c03781250aae 0x1efc006895f1506 0x360008791005e 0x209401b818502fd))) (q (q (w 0x17a439b84710abe 0x39843af87591bca 0x2c9c0ea866704fe 0x2c44482885d107a) (w 0xa3c41b8b3d004e 0x131a01bc2f30f7e 0x1be38985d30d72 0x21c2ab803703f5)) (q (w 0x132c3df800d0fc2 0x2006c7910002 0x2a4335403782ee 0x1014379854109d6) (w 0x188c42c82e90262 0x4ec0aa8254821b 0x172439788ed1686 0x37d45db41258c26)))))) (q (q (q (q (q (w 0xe6c21481250baa 0x286c3148254824b 0x13b407485ad1256 0x155c0c881ed024a) (w 0xbc0ff87bf021a 0x40b1800f0002 0x2f2c01b800d0fc2 0xde15a81dc801b)) (q (w 0x3a6271845509c9 0x43642c83f70c41 0x363c8807f0019 0x70477980870fc1) (w 0x842ab8c9d0d8e 0x7ac0848038824b 0xd8464e8d8d032e 0x1f84062876e8073))) (q (q (w 0x842ab8087101a 0x34092803906c2 0x1efc01787910002 0x162418b85968003) (w 0xfbc4a182850e36 0x3da006cf4b074a 0x16242e0402f8642 0xee201cc3ef050a)) (q (w 0x16ac2e3814d0886 0x40d38f050832 0x16ec1f940f789c6 0x10f407b832f00ea) (w 0x3de00081a7002a 0x106a084c1a102d9 0x171c099847b0886 0x69c78283210b56)))) (q (q (q (w 0x1154177412589c6 0x6640e8413386c6 0x159c44084c307de 0x55606d83a505ae) (w 0xa7a0b1c88107dd 0x36c04a40838106 0xc5c1ba849c82f3 0x1cc33180f282fb)) (q (w 0x1c60d6886300e2 0xb6408f859b1e1d 0x18440a783551e96 0xeac1f883ed0ada) (w 0x1c7a08fc1ad0642 0x27d450282cd1616 0x23b459e80f10606 0x161447782411df6))) (q (q (w 0x3c632c862b0e26 0x6520bfcdd91405 0x3b407885410062 0xeb4142807d02fe) (w 0xdec1d283af06ea 0x23e45c481a7078a 0x1964389858511de 0x1b3c2c485a481db)) (q (w 0x3b41f7827b050a 0x161432c88f50f92 0x18ac00a81a70e26 0x18c210819481db) (w 0x92c2cf824e80c7 0xebc1ba805d0aae 0x17618b801505e6 0xfbc078c9490aad))))) (q (q (q (q (w 0x540d380ed00ba 0xdd41d6806280bb 0x18e00a81a7074a 0xfbc4a482250aad) (w 0x27144d9801100c6 0x1c4c1e2805d123e 0x155a02ec015034e 0xebc1428063037e)) (q (w 0x6642c8417f8002 0xc34a817f07de 0x3dc0d387bf01da 0x3b6000801505e6) (w 0x26cc00880630071 0x1efc02e80ed138a 0xbcc07b81a7078a 0x2f2a01cc001002a))) (q (q (w 0xa141d3805d864e 0xc9c6ad4063875e 0xe400a80630ac2 0xe6179800101ee) (w 0x23bc08d8e6f13e9 0x18ca031c58508d6 0x4428d8b3b0962 0x1e9c4c340ed878a)) (q (w 0x146c076897f12ee 0xc41f040ed8a1e 0x10e25a804301ef 0x3d8c076897d157a) (w 0xa140d780630fc2 0xdec1d283af06ea 0x3b63df87130002 0x4fc08d82f11a29)))) (q (q (q (w 0xcbc0d683ef001a 0x196403189410ac2 0x3452006c2f30e26 0x28342cf85910062) (w 0xfbc4a0811b08d6 0xc44bf4063801a 0x261c2bc850f0b22 0x5fe0d6888112fa)) (q (w 0x340bf80f100c5 0xe400087bf01da 0x155c4ac89be801b 0x259c00881c50a36) (w 0x3448f89c51366 0xe400083c50f7e 0x18e23589f4801b 0x1b54142849b0069))) (q (q (w 0xcbc0d6894307de 0x18c1d289410ac2 0x23d45aa87c9161e 0x1c4c2c2865911de) (w 0xa9201ac62b05e6 0x208417a822f002e 0x6ec03687ff053e 0x225464c811702ba)) (q (w 0xcec19c8b9b1126 0x2cf42bf87ab164e 0x20dc41e8739058e 0x1f8416284dd17d6) (w 0xdec1d2837500fa 0x18e3158713078a 0x82c10783910105 0x1b617980271126)))))))) (q (q (q (q (q (q (w 0x79c18b816d0615 0x167c037806d03be 0x2d0c3d58c990aae 0x2fac41b883d167a) (w 0xf140e782c509ba 0xfbc4a0862b0e26 0x18e01a80630fc2 0x239403681e710a5)) (q (w 0x944171806f17d6 0x6b4440832f130e 0xb140e783c500c6 0x1eac41b8b43167a) (w 0xbcc3f08dd9107a 0x4006862b006a 0xd407887bf0072 0xdd2006c0010f7e))) (q (q (w 0xe60d683af0086 0x227a021c56b0fb9 0xc9c300400d801a 0x2f2c031c0db035a) (w 0x1652006c001001a 0x1b618b856f0b06 0xe2006c00d001d 0x15a4506803981fe)) (q (w 0xebc33384e113ea 0x18ac00083a5059e 0x3dc2d0406f8f7e 0x261c2cf84b501fe) (w 0xdd4037896f0ad2 0x1efc33383a5075e 0x46a037c001034e 0xb142eb85b509aa)))) (q (q (q (w 0x18ca041c62b0cce 0x2a042a088df0ce6 0x3b60e5862b0eaa 0x3fc45684b70dc9) (w 0x28342cf8079095e 0x46c28d89fd01da 0x3b63df80010106 0x23045c48c0d0fc1)) (q (w 0x3b42d584050bd6 0x72c315866709c2 0x3de00081a70f7e 0x84c6c083030089) (w 0x237c40d82410fea 0x2a0447c88ef0a8e 0x18ac33385850eaa 0x167c1e0415d8396))) (q (q (w 0x9ec673815d130e 0x146c4b5836307de 0x199c389897d0106 0x20e4b981a70396) (w 0x57622f8975130d 0x138c0ae813312d5 0x69c03780f70106 0x1be3df800d0002)) (q (w 0x323c2ba816d0aad 0x334459d8845119e 0x156428d838f0eaa 0xdd40e586670236) (w 0xe2041c62b06f6 0x1c45064039875e 0x20c26584370072 0x41ba82cf05e6))))) (q (q (q (q (w 0x1c63df87130c56 0x12d437284b70b8d 0x15a44c3859f01fe 0xdd40d7807112de) (w 0x199c00083a5075e 0x1c603787bf001a 0x2cec2ab807901fd 0x156428d83f10eaa)) (q (w 0x72c076811b064e 0x20e00081ad0f7e 0x10142ab8cbb0929 0x175c18b85b50a82) (w 0x18ac33386bb058a 0x3b638984cb086e 0x167c2d483270fc1 0x132c21b80ed0aae))) (q (q (w 0x1efc38980010106 0x3403780711796 0x2eda006c00f113e 0xe4515406f8642) (w 0x370c038c44505d2 0x183a041c3a50756 0x1bc1f840ed9292 0x1be0d68589050a)) (q (w 0x81c4a483050775 0x11a4382856f027e 0x16445db832103f2 0x2832037c1ad00de) (w 0x1ba076c9f301da 0x43df80630106 0x69c00a83ee80c7 0x340318bca80df)))) (q (q (q (w 0x20e58a84c080c7 0x1c2031c063001d 0x1bb420440718756 0x228c2e240f785d2) (w 0x172c2e6805700b2 0xa342048ec50dee 0x1c427080391456 0x284c6e1892b142e)) (q (w 0x41bd83a50756 0x18c0e58667001a 0x13844f940398f7e 0x27f44378d1480b3) (w 0xd8c4fa87390c4a 0x49430383ed0236 0x3422f805906ba 0x18c0e58001035a))) (q (q (w 0x286a038c0390f7e 0x28ac51189590a26 0x18ac3338472824b 0x2812099c7bf0396) (w 0x39c0d089fd036e 0x16a415581df00f2 0x28340e380a3057e 0xc841f683f106c6)) (q (w 0x34038813300b2 0x72c00081ad0cce 0x16601c87bf00c6 0x203c0568117014d) (w 0x189401280450f26 0x172c2e680570a1e 0x241437b86f507fa 0x3a2408d80d1041a)))))) (q (q (q (q (q (w 0x77c3ef8409103a 0xbe439881771d6a 0x47c26f808d05aa 0x1b3c34a8bb70ada) (w 0xa342c7881511ba 0x1160e5862b0cce 0x15042e080310249 0x199c16e811f1a7a)) (q (w 0x15e0e5862b035a 0x16a42c486db09fd 0x28ac19380810146 0x28c2ab407193e6) (w 0x47c16a8eb501ca 0x15c038856d0642 0x1efc01c8059008a 0x227c0008063001a))) (q (q (w 0xe601888e4801b 0x1162e385c1095e 0x36007800d1795 0xdaa02bc3410f7d) (w 0x2c3c5f540598f62 0x1c4c2c288ef16aa 0x41d287bf0cb2 0x1c6018805880c7)) (q (w 0x18c6e182e9154a 0x43df83a506ea 0x145451f4063801a 0x2060aa803100f3) (w 0x95c13d833302c5 0x2042c886950d9e 0x36c5aa87c9161e 0x161401a88ef11ea)))) (q (q (q (w 0xd632c862b0e26 0xba478e825f1549 0xd44f981551b86 0x15c031851d0236) (w 0x1964006862b0002 0x5e430b40358f7e 0xd63df8001006a 0xdac56384af07c1)) (q (w 0x16401880578a2a 0xdd40d783af050a 0x2062098a6a80c7 0xcba031c0630001) (w 0x2361f883ef01b6 0x16e401887290165 0x3d42c48285011a 0xccc0018a2a8147))) (q (q (w 0x232053c6950af2 0x1644053888101e2 0x3d400080630146 0x28e01888fa80c7) (w 0x12bc2ab40ad801a 0x14024855681cb 0x14741b582d301ca 0x18c0fc856f0ae6)) (q (w 0x3401a80ad0002 0x12625a8080806b 0x88201ac035113d 0xeac4978a130a3a) (w 0x2a044828b0f074a 0x3da031c6670396 0x1a5403185950e62 0x22dc46f8317047a))))) (q (q (q (w 0x18e0e586671502 0xdd40d783af00ae 0x145456340578062 0xc402b80ff0103) (w 0xdd402c83af00c6 0x166031855680af 0xdaa056c0010f7e 0x29c44080ad11aa)) (q (w 0x15c03180a30b22 0x112051c7bf0002 0x1f84440817b0a82 0x199c00081670316) (w 0x29e2b687bf0c56 0x1b9433d856f006d 0x1f842bc831909be 0x2e240228c931102))) (q (w 0x293c0fe88c10a82 0x28fc25787390212 0x3fc28a836b0166 0xc404080a70b12) (w 0x402b80a300c6 0x3407a80350f7e 0x6f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125357211500640),(1,60480052191273),(2,122059750637664),(3,72844901795638525223673900),(4,56628808704041),(5,8523841601),(6,9298185926232087724056),(7,2064508),(8,995364242830393397),(9,2231320102577810059113947012988934),(10,106115556016156),(12,15200689142615601750066),(13,130870905743551643613831174),(15,7221300421399992395799761864916998),(16,16980516960),(17,57178296066068),(19,170436516552711),(21,13208895634119619584007),(22,869294245227429932),(23,7121289989797414535196),(24,122609975935072),(25,959372835649953836),(26,76170739107693264582213676),(27,623990696799554223301597069353),(28,1004412678267977824),(29,3514653),(30,974901),(31,64986551989824697419333728),(32,732891939128613180793608806417),(33,1085484621943275616),(34,8892321523417157189728),(35,596758735944785717094103031904),(36,8892330539413041979488),(38,596754202140754108779114266709),(39,8892199922375168786476),(40,7464798278087684779963301612978193),(43,3914977984685554865882419297591321),(44,594269554176921449865844957209),(45,1139543209828933734),(46,106115288703000),(47,7646725943238417530594296628322328),(48,112159648751645),(49,477882940939669627643703402521),(50,460568706347327131780747960344),(51,8892199942722241691692),(52,102816485113900),(53,16174268518),(54,129205367980134),(55,7121298993144553373724),(56,7932969226146239217689),(57,7859218305040390496401),(58,477902286077384006810618495020),(59,8892393603553935302752),(60,117660226895897),(61,529899092125799959949621837977),(63,532505),(64,131955757547545),(65,58337423088455540186226791),(67,62129185398829),(68,855784546662424678),(69,282116493973540197222739830083279210787101091624714246),(70,477902285855996049731269885996),(71,7932928714643803938964),(72,64684320570954235660935313),(74,869298094457921662),(75,122060555821152),(78,103916398542876),(79,562167574041311186330745186004486857072646),(80,68629448161616872110954949991909859334),(88,954862078995406869),(89,14363033625),(90,11342651464),(92,13540342547899881267230),(94,11363649259700249575429),(95,123615764234714201433718788),(96,311994441502340579984106831878),(97,1139516821147558041),(99,3984960646211910934573),(100,98966248267805),(101,7932969247040450273428),(102,132506990280815),(103,309519166034519324156207071280),(105,106114214731830),(106,7932969239342593810580),(107,4624916812542507212332165889359900),(108,125358553686081),(109,106115557138476),(110,1603406819253313572),(111,4169401045559898611741),(112,64987179264699294924611702),(113,11678236816),(114,114912454901856),(116,959382181498322972),(117,7932969247040450404496),(118,3914975525127007927127087597912108),(119,117658348617879),(121,117659959279767),(124,968391031161602144),(125,106115691405456),(126,40047618312122099547930822701227368544),(127,132504104607902),(128,106115154387097),(129,14362771575),(130,71636972338938643792207968),(131,76473782489599427309281478),(134,4612217505312603176989),(137,15237848374478862467139),(138,14430150804),(141,1736788),(142,8322416736),(144,102815008776220),(145,106115691372688),(147,3210012722242485723161),(149,9298023808194400591901),(150,13423403111),(151,572025879132938285),(152,563014832191479900),(154,563017030879215671),(155,3166850113202586542088909032765238270226497542),(157,13208400238713586335751),(159,106114751537196),(160,1387210952025743396),(161,121508719763484),(162,208915733127260),(163,4888607945639754814100028949471328),(164,103916399665180),(165,132503030800428),(166,8117414157133414563868),(167,9298010295745848385565),(168,8117414157133011845148),(172,76473634879619686189744224),(173,495232237479942038530141200429),(175,115464000900497403604779039),(178,68727060881433),(180,869299193835233324),(181,1085473625686335641),(182,72846562187290129885610080),(183,139104395731046),(185,14362927207),(190,5071080301384868291709746002313261),(192,9298154428527721324573),(193,529893347624971227337911935001),(196,1638487),(197,1108018012035080318),(198,132507057758304),(199,237703832053155936910694285318),(201,106113677910044),(205,106113677910112),(206,1753185),(207,106113677860892),(209,106113677795356),(211,106113677393948),(214,106113677860960),(215,106113677795424),(216,8855234388183416438829),(217,109963243069492),(218,1139531115201470560),(220,106114751733804),(222,4650245759075634427125903921204969410217951236),(224,139100904849436),(225,933461802387360064919210106909),(228,8892235975916099149920),(230,8855504637150434525229),(232,72543740387033773367509118),(236,37782769240624343101448198),(237,117659958427673),(240,869297544702009446),(242,945894393560827465046751043625),(246,1085478022457532512),(247,40047800781999244130750106837214560285),(248,12214247475),(249,7121267464103233831008),(250,563006585048506409),(251,38388006967746842961027101),(252,1126021965586817150),(253,16174252128),(257,116561655808054),(258,1126030761478045798),(264,1139548159443640348),(266,9335038907825880506464),(268,6789194548878142144614),(269,1126030763155767392),(270,99516071190556),(271,130304007315500),(272,34155881024748771803996166),(275,1085473625619210393),(276,102266795630643),(278,139101174472732),(280,64382716354891980337258598),(281,1085468676608557100),(282,32071479521657768019980447364644864044),(283,1139511872942653484),(284,527417468321163723934115102821),(285,1080994217999425581),(287,4612217500364800892957),(288,3416421),(289,596751481651854133587725828192),(290,4686035998006323896349),(291,7121285486198257819692),(292,8892199941621522047072),(294,8892235968219517755436),(297,130855172096039),(300,4612194984016133021744),(301,1720444882952609847),(304,1026937826452070548),(305,13909408038711806238761),(307,990910129817165977),(311,1736904),(312,15237690713303169818674),(318,8892199939423304155180),(320,277332120402588647808542720046),(321,6936791007364280287260),(322,106114751643692),(323,10268360758),(329,819748051182223414),(330,107598382910851810973098067),(331,58337681405923516726059052),(332,111225787599528249327460393),(334,139100771188780),(336,8892330553158010904672),(337,117661972742198),(342,9334921800491069677612),(343,828761847506501660),(345,114856365447986027231682652),(347,1135037413527871533),(351,8892199942722040365201),(352,1085498367919071276),(356,138003138723936),(359,563007134804385837),(365,619044377214654560521313239220),(367,968388279832395872),(368,9224480042772383907936),(372,563017031550378085),(374,68916630859771111808434329),(376,968376733886562400),(379,68916630976858103976460425),(381,4888625275893610413179460383875168),(382,1139528367428862048),(384,139103993077804),(388,16577650790),(390,855785096552431766),(392,122610244370528),(393,1736791),(394,7121289990349184565292),(395,16576921702),(398,815244451554623516),(406,125358554218623),(408,869297544768987180),(409,131403384602726),(410,34156213151735780800331821),(414,1085478017557864488),(416,563012082606710825),(417,855787295844155546),(420,8892402610753190043744),(423,6936664903825934991412),(424,106115557187612),(426,1080961228623568941),(427,117659018788889),(428,139104395681836),(431,1711470121371475997),(433,106115557138460),(435,12147957857),(436,8412674674295697744025),(437,1638425),(438,262470492332660276116620591122),(439,1139531664151961644),(441,8892199941072773095520),(442,106115691053182),(443,50779496659328638892343341),(444,8892199941072705814572),(449,118210990497894),(453,14161469621),(454,968389382095683686),(458,115464000900497403604779055),(459,121510733455388),(460,1711436585126076507),(462,8892199937772627370028),(464,131403519107230),(465,990910129816936476),(466,106115691405438),(467,7121271974300937355292),(469,106115691372670),(470,106115691307134),(471,106115691176062),(472,1085477469681352776),(478,63475525451237889222131658162317344864),(481,7047494005754975993983),(483,4686036001307274682413),(484,945851177636053085093618434150),(486,76473782525629315651469364),(487,114861087508177387602157604),(496,596751784141608494121987850336),(498,16980516949),(499,15237560108916392214578),(506,67),(508,9334921795542863675432),(511,197),(512,199),(513,211),(520,11953868503918762827780),(521,1085489020191244384),(522,7121285486748617146412),(523,1896077572308312105),(524,564565040593572278542518714396),(526,38388006913700347622367282),(529,179226167279687),(530,765111928727205296960700866613),(531,7933059328928937877606),(532,14362935495),(533,1080995318114664551),(534,37783433399995283075121202),(536,886454532439467942269098991652),(538,1139516820878991404),(539,35667481097708563572564009),(540,436890949927436297),(541,1139527816331092064),(543,7933059328925179363425),(544,7121267464100884774940),(546,12215287927),(548,108859101069351),(549,16106987621),(551,905329639316201516),(552,206716105793637),(553,206715770150965),(554,117110136283164),(555,4686036000205548462125),(557,12885942396),(558,205),(560,120960574496796),(561,56631627382820),(562,219),(563,235),(564,7121271975400449507454),(565,102261359812649),(569,4612172464368526991396),(570,881503981245039526144649830436),(571,65894390228326215200850017),(572,13134644792563807584292),(574,122059549311072),(577,117108256800796),(581,572014331240570918),(582,1139548159041044576),(584,16979460192),(585,1080978823225868432),(588,124829523934538837711609911),(592,959369537114349612),(593,100067638763639),(595,139103053725792),(598,114912723607648),(599,132505178546272),(600,114912455172192),(601,9224480040573360652384),(602,132505178087520),(604,959374484917526681),(606,999917328870736022),(607,32039744327097051387052036),(614,14093884498194169970750),(617,869296443176157224),(619,8892199937772157141036),(622,1387210946589925417),(623,1126030761679839358),(624,106115020038172),(625,121510329843740),(628,14765695124),(631,9334921797192467611692),(632,468404601373360148),(633,9335178518314816471068),(634,7859002094869243732037),(635,1022576860456646808565098930229),(636,32039855012065095822385156),(637,237713202851810149244262924306),(638,933445177627932783490850267142),(639,999913479438803040),(641,9334921797191528087596),(642,529901509977439184260034666641),(643,609133904986599416346117660769),(644,1711436585059000412),(645,609133602644441523650286567576),(646,1711436585461579821),(652,88520954478620),(660,314474552747727214167479173126),(661,4169428086949274886189),(663,9335106463470296236105),(666,1108007019066613958),(667,14362542165),(668,58337681351871520808796200),(669,1720444884026351671),(671,7121289990348244918368),(678,3416365),(680,1139527816666587289),(683,1966192),(686,106115422920873),(689,139103053766752),(690,206716709773353),(693,121510330736736),(694,16577388670),(696,139103053652064),(698,131406606360702),(699,13490266265),(700,132507191599230),(701,122610245099646),(702,8154442781860312129565),(703,3383611),(705,131407411134566),(708,122606217838688),(709,38387305919409498479984711),(710,138552827412577),(711,15385147564608570368041),(712,130856783429758),(714,1126035162746306686),(715,1126035161672564862),(716,1126035162746568830),(718,1004422578033639551),(720,596759038213111577154568560736),(721,103915995889692),(723,959374482702336028),(725,959374483037880348),(731,122610379268192),(732,122610378874976),(734,122060556337248),(736,122060555944032),(737,139104060186811),(739,120960239009888),(743,959382179619274780),(744,933438225419107352476486238214),(748,58337607600937221424660524),(754,14765695186),(755,1445712661769125924),(758,106114751733918),(759,1638497),(761,7121289985950198472732),(762,7221300466435873467442196981915684),(763,25233776741),(764,7121298997547969486944),(765,58337607600932823378354320),(767,11363649242107526488089),(770,106114550341785),(772,72844901917259907170304028),(774,4612217500364532310045),(776,343045504505714974100118876073640103092253),(781,139102986444987),(792,2292179710789637620596498720129049),(797,93696104951670452951334959),(799,9224241334949502181546),(808,50779459603700455433273368),(816,111225787599531549472981037),(821,57178161823764),(822,833258850064269364),(836,8892199941622528925856),(838,16980115583),(841,34155954888288459867660308),(846,7121298997547969658976),(850,13503521126143666995246),(861,4612149944718035689517),(862,37783433336941036981035049),(863,1139527817203515488),(865,16577388646),(867,1139548158973935712),(869,959369537115201689),(872,869298094457823328),(887,1085498363892342880),(893,15532708014095745040434),(900,117110136283160),(901,572025879065829421),(910,68626385287536469585213308722051694630),(912,1572889),(915,1573016),(916,1802453),(918,1744989),(926,999917329072070758),(936,9335178522156933226537),(938,4612194980716792324132),(966,7416419872882147139734),(968,1572928),(972,12986944727088527310875),(973,139101174472756),(976,1753173),(979,1085485721185992800),(981,3481897),(985,7121271967701787017240),(991,1867876),(996,3481969),(1000,7822239172075402272789),(1007,1711436586065731685),(1008,1474612),(1010,968378385771700377),(1012,15975389300981395406856),(1013,3416349),(1014,1783483732595408962),(1016,1837526928123854914),(1017,3547421),(1020,1612349146651205702),(1023,163424709428498568361369796612),(1030,139103053717600),(1032,11275149413),(1035,31434469602905265302405128),(1037,3547433),(1039,9335011874132683202584),(1043,131956697792617),(1045,3547437),(1048,262470491963644302907209203716),(1049,16577650814),(1067,37782732347150489736290345),(1074,14228324449),(1077,3252549),(1083,1414200105942573098),(1088,106114550341728),(1091,1720444885033271358),(1094,1753174),(1102,968380035307593881),(1103,1376296),(1107,833265441161150488),(1108,9335011878531535118432),(1109,1108016361962283110),(1110,1085488469965537376),(1112,3514721),(1114,8892272001965815717984),(1115,59380540940324),(1118,3449189),(1123,990902429678706784),(1126,12282175574),(1127,999909628463685728),(1128,139104261857468),(1136,13423018081),(1137,139104396091436),(1138,14362935448),(1140,279253417023684628),(1141,1085488467213951072),(1144,1245281),(1149,1753113),(1152,968378385838825625),(1164,11437445226701668032534),(1165,7859218298442515480729),(1166,8377167544905018515577380977172533),(1168,9076784490795289329812),(1170,1139548158973935644),(1172,139101174472748),(1174,626455997522577048208367067186),(1176,9334921800490868220000),(1182,122056528887901),(1184,106115557187628),(1188,132504104607788),(1190,7708197127078654145447116806094949),(1194,139103052759068),(1196,8892321545959897243744),(1246,11437553318590417379366),(1266,32644797613767974040477737),(1295,572025879401398364),(1319,13134644787066249257001),(1335,837769594772398143),(1347,121509793833158),(1348,124826276812127627341389865),(1362,14362787959),(1363,90673421170501635002310673),(1376,4685981958111746170921),(1386,2576128492272046993798200480104454),(1400,14362542177),(1402,117661166739542),(1406,13208332683067693391913),(1415,208915598770235),(1419,1139548160517480629),(1425,3547457),(1429,139102986403898),(1437,1638472),(1438,3383607),(1441,3383655),(1447,959366238378991769),(1448,117110270763161),(1450,3416445),(1456,1387164214124494889),(1462,1387164214124494893),(1466,846776247090618516),(1476,3547445),(1478,14093884482798926438459),(1481,139104999669869),(1482,1711437685778554909),(1485,170428463505415),(1486,3984960646211776692265),(1488,3449209),(1489,139100771778741),(1491,3383679),(1492,116010826244244),(1494,9335011874132884627609),(1497,37783433377478385121165360),(1499,1490998),(1509,1245208),(1510,38388006913682203868504096),(1511,833265447134036008),(1522,531481934996832288),(1523,1711437685778587693),(1525,1523770),(1530,122060220711091),(1542,1387138925357015081),(1549,210565000568940),(1555,208915598639155),(1556,109962437763112),(1557,116561655111764),(1560,1441187617906696224),(1565,106115490046133),(1567,208915733127276),(1568,139101174423733),(1569,169328750534692),(1572,25233973352),(1574,905324691983769753),(1575,905329639786094745),(1576,1085478024068276377),(1581,3137845),(1588,13134590746069945851940),(1589,1139548159443738805),(1595,9224241334949502181530),(1596,1387155418031357977),(1600,89464311135655545251635236),(1609,1387141124380270633),(1612,11437512782895236112425),(1614,16980598910),(1622,11363649243207575085076),(1624,1441187619047448601),(1630,7859182273494592667801),(1636,169328482099236),(1640,37782916828106975730884644),(1644,959374485118951572),(1648,135804451725508),(1651,32644797613767974040444964),(1656,869298094323605652),(1657,1736801),(1667,14093884498194169839678),(1674,117659824463924),(1681,109964048375872),(1685,117660629770304),(1686,905319193217540233),(1691,10920940892388331929605),(1695,1245269),(1696,13134568226422339739683),(1698,208922041376893),(1709,1736856),(1724,277332120402588647808542720049),(1728,13134563722822712401961),(1730,138551887888481),(1731,14093884494344469831742),(1733,206716105695273),(1734,1139548160517644384),(1745,4169428086949006385193),(1748,25233784887),(1772,1387164214258737193),(1782,120960709206212),(1789,881479806750528351035410128994),(1800,89464680070535919931039782),(1810,208915598680155),(1824,107598382910851808959569961),(1826,107605761608481292780216356),(1838,14020912673430140526628),(1839,69827377856616),(1849,13134644792563942072356),(1862,196271215050844),(1866,103366442524730),(1867,508963389520125997),(1869,58337644476375782539436084),(1873,64684320570949837614424209),(1880,139104126631980),(1881,12148170806),(1883,12064494896574430781444),(1899,1396185707433091110),(1900,139104999809212),(1909,1026937274548166740),(1921,846777347407552660),(1922,117108257234972),(1925,869295895300218908),(1927,119857371897885),(1930,1711436585461456925),(1944,139103053717532),(1957,16845856894),(1969,3800484176835083935785),(1970,109964048474176),(1971,1139531664621174828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22041b580e50009 0xdc2c880590af2 0x34000806300ae 0x3c44f87bf006a) (w 0xd61958ea2801b 0x250411a8f0f0685 0x15e2bc8348806f 0x16618b83331155)) (q (w 0x18242cb870103a1 0xe82031cf4b06a2 0x28e1f683eb0336 0x155a053c32b1795) (w 0x28fc39c82e90dde 0xdd41d785ed074a 0xeac0188aa50aea 0x400680a70a2a))) (q (q (w 0xb3c4b540a78f7e 0xe9c0d78623006a 0x2b629f80150bda 0x3962ab84b507c1) (w 0x6bc1d587bf015a 0x29c1d785ed0062 0x2b60008375001a 0x138c073c8c706d5)) (q (w 0xc40d780ad0166 0x2f2a056c00106ea 0xdd425a86e503de 0x432078c3af0bda) (w 0x1ce417440f7885e 0x4365528beb0213 0xe943df80f10aae 0xdd429f80db0756)))) (q (q (q (w 0x49c3f040f18002 0x36c0788bb7111a 0x15d401883ab06f6 0xdd400680a70a7e) (w 0xd2056c0ad0002 0x10bc3d940f1835e 0x1e2078c0f111ca 0x4d40ed40798e72)) (q (w 0x199c31180f100f2 0xc405380ad01ca 0x17b41d583a50f7e 0xdd40d7800d075e) (w 0xb3c3f040798002 0x2b63118325014f 0x3962ab810d0f7d 0x3c65f584450211))) (q (q (w 0xb242cc4109864a 0x241c3e486cd0d2a 0x142a0849b0ebe 0x19640728833012e) (w 0xe943df85570c46 0x41ba81af0756 0xebc2f6804900f2 0x41ba81af001a)) (q (w 0x2b41f8404980f2 0x27d203cc1a700de 0x2d5458783cf03aa 0xfb446e83630482) (w 0x18c34a80ad0cc2 0x6e42f685890b22 0x188c0d3807904f6 0xb8401b40638cb2))))) (q (q (q (q (w 0x1d41a2819b0e02 0x29c7a58941046a 0x157403186230656 0x75c2ac84f8806f) (w 0x144c739850d1e2a 0x1cdc502824116aa 0x33c12c833511ba 0x1a5418b86611766)) (q (w 0xbc42c485910b2e 0x188c13d82b90bda 0x1d67a5855d0cb2 0x157401b80a70829) (w 0x5a407840378c46 0x2d5449e82b280f3 0x164434a866111ba 0x9ec2f6814f0b12))) (q (q (w 0x3400083f107da 0x29e3df86230092 0x241425d88bd1bf5 0xb3439c8b0f085a) (w 0x17240b2896d12de 0x188c29b811b00b2 0xc42dc8aa50cb2 0x239202cc881035a)) (q (w 0x1fe2056c70f01ee 0x23fc5a18501083e 0x165c38187310fbe 0x1a5419980ad1066) (w 0x6b444080590b22 0xdc0848079014e 0x3400087bf00c6 0x3e44be40378092)))) (q (q (q (w 0x1dc09688e506d6 0x1f84022818d0022 0xcac192806b078a 0xe42c840118002) (w 0x220401cc57900ae 0x124000832b0022 0x4600680370aae 0x4434e85f90071)) (q (w 0x401b85570576 0x29a008c049001a 0x6e415d855700ea 0x110418f81f308d2) (w 0x43df80490022 0x12ca006c00f001a 0x1ac2ab40119066 0x4f40ab818e806f))) (q (q (w 0x26c2e380530a82 0x2a3c64c8d2d0962 0x146c4748b3d0076 0x137405d8837107e) (w 0x1f44e3894b140a 0x143c5f5844501ea 0xee22587be8073 0x26da022c30105b5)) (q (w 0x134a024ca471b46 0x1242488da30a56 0xe408d40498042 0x1d9c4aa82a30073) (w 0xdec1e287bf0062 0xeb41ba83af074a 0xf5436383db07ba 0x4193800d193a)))))) (q (q (q (q (q (w 0x14c467826e80a7 0x41ea86c706ea 0x142a029c00d193a 0x223441980310806) (w 0x14c08d850f0802 0x41d783d50d8e 0x1232029c00d193a 0xa142c485971066)) (q (w 0x3274000892907de 0x3b640e64057801a 0xbf202cc8d10b86 0xfbc13581b10132) (w 0x3401081ad00ae 0x171a031c00100a6 0x129c07182db095a 0x15c024806d0666))) (q (q (w 0xc9c1888589035a 0x32742ca806306a6 0x1efc006800100a6 0x1d632081cc80c7) (w 0x846c6880d020a 0x1e403182a280f3 0x6b402b8c9d0b2a 0x18e0008053001a)) (q (w 0x124515852b13e5 0xc5c246835317d6 0x1261938021193a 0x1efc02480630b2d) (w 0x40d68057193a 0x1232024c00d00a6 0x14c00880579252 0x18e0068001193a)))) (q (q (q (w 0x1e63b2864105b5 0x16403c8075162d 0x16601087670ae2 0x165402c8365065d) (w 0x327402980110092 0xc44031800d0002 0x368c3188a1a80b3 0x155c13d8c290396)) (q (w 0x16dc08d810707de 0x31ac363864b0b72 0xcbc0b98365162e 0x843df8059062e) (w 0x14c00880491796 0x18c0068001193a 0x1d676c807480b3 0x16441978365162e))) (q (q (w 0x44024806300b2 0x8464e800100a6 0x4447d4049801a 0x40068c9d0756) (w 0x16603a876480a7 0x32741d58011094d 0x2f2a031c001001a 0x4024832100a6)) (q (w 0x1162b880448093 0x112029cc9d00ad 0x20cc18f83250ac6 0x32740298011074a) (w 0xc40088375012e 0x40248c9d00a6 0x1a4c2c14045801a 0x2cc02c821a80a7))))) (q (q (q (q (w 0xcac5e5802100af 0x3464e86c7008a 0x2f2a02cc0010092 0x2ca03ac32b0166) (w 0x1d402440798022 0x327402c83d50022 0x171a03ac001001a 0xc5c03682db08fe)) (q (w 0x8ec3f0806d8a56 0x2fac03a8d8d101a 0x1641a983d507c6 0x155c192831f008a) (w 0x327400087bf0092 0x244022c00d0042 0xb7c5e58001035e 0x12604c8001035e))) (q (q (w 0x3274363802100ae 0x1141f9813f0756 0x40068375035e 0x16442dc876680af) (w 0x16664e83ed0146 0x16203ac4670399 0x114006800100ae 0xa8c01c8bca80af)) (q (w 0xd4c1b2822d078a 0x203428285c68073 0x26ca01ccbcb0072 0x2a42c188e90006) (w 0x44410182db01a2 0x1a54049880d021e 0x233c002847d02b2 0x85441980310436)))) (q (q (q (w 0xd4c64e8bcb0072 0x2034073400386ca 0xf5c00180710166 0xebc1ba83ad07b2) (w 0x15c022837b0756 0xe3df800d0002 0x2fac166892d0aad 0x3a6c4f2403986a6)) (q (w 0x5f401c89b3141a 0x4449480490546 0xd9401087bf193a 0x6b41f8827b00ae) (w 0x114001800d1796 0x33842ca40398002 0x124c087826b0886 0x171c07980e308fe))) (q (q (w 0xe46c6880d0122 0x2f2c0d683f106aa 0x15c49480450042 0x3464e80030022) (w 0xc03c40398002 0x12601c800d193a 0x44010806d0101 0x1e6c02b406d993a)) (q (w 0x81203cc00d0002 0x2204295807d8666 0x1e428a806d158e 0x1246c6880d0476) (w 0x2fac49480210072 0x1efc02b835306ca 0x3464e80030022 0x3bc18640398002))))))) (q (q (q (q (q (q (w 0xc00882fc8093 0x137c13580e30132 0x11a464e81f90b12 0x3400080450072) (w 0x38a02bc001035a 0x9d4031888101ce 0x162402b8bcb0092 0x4401c81f909be)) (q (w 0x3464e80010006 0xdd402c4003808a 0x40401a40398a7e 0x14c16d4049835a) (w 0xfc10d847d0152 0x12410a88330062 0x4040108557193a 0xd945f581ad0a06))) (q (q (w 0xdd45e580c30072 0x1e6c01c403f875a 0x340228003007e 0x1a4a01fc0010f7e) (w 0x12632e80c70fa2 0xc5c0248d150235 0xfc42f685890b2e 0x140c64e803f0022)) (q (w 0x8b45f58557035a 0xd943df80210186 0x2f2c08080450072 0xfe0008003001a) (w 0xc403d80350925 0x171c23f85c10b12 0x6b401f8d8d101a 0x32740008bcb0202)))) (q (q (q (w 0xc022800d0042 0xdd403880b28063 0x1a4c18983cc806b 0x16442cb83170856) (w 0xfc42f682a70b12 0x32741e280350022 0x2fac49480210aae 0xd9411680b106a6)) (q (w 0xc01887bf0072 0x46000800d008a 0xc440680e706e9 0xc6000800d0022) (w 0x16442cb842b062d 0xfc42f682a70b12 0x40088d8d0062 0x1140068021193a))) (q (q (w 0x14ac3f040118006 0x4444083d900fa 0xd94494835317d6 0x11400185570072) (w 0x40068c9d0042 0xe67980018f7e 0xfdc3f88553017d 0x38941658c27003a)) (q (w 0x2d545b082e71c8a 0x194c3328b890482 0x1cbc23988f911de 0x36315803d039e) (w 0x1f82008c42713f9 0x43df84cb001a 0x8e4397400d8006 0x18ac333858f11de))))) (q (q (q (q (w 0xd61b380008063 0x98c2504039801a 0x25b431580651b52 0x1e443df80030072) (w 0x2d440014039801a 0x3c5e5800d0072 0xa006c721113e 0x70449240398996)) (q (w 0x37c3f0403f993a 0x40c0088444808b 0x61c5f2851f0e1e 0x11602280008023) (w 0x11414e846b0fc1 0x46c3c887bf007e 0x2f2a01cc00d0072 0x1f8201ac039006a))) (q (q (w 0x46798f310ea2 0xe63df800d193a 0x2f9401e801112d5 0xe40c3862b19e6) (w 0xd414480010f7e 0x144456340118f22 0x33cc79882108073 0x340088c9d0002)) (q (w 0x15143cc8138801b 0x10e427c8055010a 0x22c400b84751b02 0x179c3f5854d0482) (w 0x30c440b885b10c2 0x61c315851f0a2e 0xd414481cb001a 0x1c8400087bf0f22)))) (q (q (q (w 0x15dc528400d913e 0xd618e87e08023 0xa1a01fc4f50bc1 0x50c27240458a22) (w 0x144446640499236 0x156365812a80a7 0x14845e585770019 0x3600085ef0002)) (q (w 0x15e39785170ba1 0x3202cc3630505 0x3a5c3f0406398a2 0x18e3df80630aae) (w 0x12e2032c48700e9 0x18e031800307fe 0xfc407f82ab0105 0x19445c98b9c80db))) (q (q (w 0x1efc0f885170a22 0x8b464e87530002 0x3762038c7e1001a 0x20cc262871d106e) (w 0x274455f8ac903ce 0x145c2888bb70d76 0x1d630985c903e2 0x1d44d981f5141d)) (q (w 0x1c600087bf00e2 0x1c41d5832100d9 0x34031819f01ea 0x1c611683ec80db) (w 0x22da036c06d0aad 0x3a5c4d980758396 0x1efc03680798cba 0x584060406d80c6)))))) (q (q (q (q (q (w 0x1eac32a89191902 0x20dc41e8b9d167a 0xb146ec80131ec6 0x20c071401383aa) (w 0xc841d58605057e 0x137c64e814e80f7 0x5ac03d85790316 0x18c44f40818ada)) (q (w 0x20dc5a1802a8107 0x2edc3df8dd90026 0x1ea009c42f0fc2 0x2404563402b8af2) (w 0x327426f802b0a22 0x53a015c3210756 0x15b403d816b0316 0x1ec4ad805680f7))) (q (q (w 0x1c3c309842f0056 0x204506402b8396 0x3d404180130056 0x4006806300da) (w 0x18c3df80790f7e 0xae2a988568027 0x46c1f5807306e9 0xc9c673851704f6)) (q (w 0x327458b864b06ca 0x18e1b28095176e 0x1b603a8667001d 0xae516802b1425) (w 0x199c2a98e8d149d 0x72c031806c80e7 0x3400087bf0106 0xbdc11140138026)))) (q (q (q (w 0x400985ee80c7 0x1661e280588027 0x4e000801311e1 0xdd2036c5211311) (w 0x1d61f583f30346 0x145c4be845519e1 0x1e6290836312ce 0x1c61ba819300e1)) (q (w 0x155a03dc01300d5 0x340b787bf010e 0x1ec2ab40818026 0x188c167800e80f7) (w 0x1f8404087bf00f6 0x237c2d882988103 0x18ac0e584170eaa 0x31ac0b780648107))) (q (q (w 0x4c0068c9d162e 0x16404040658102 0x2040008079001a 0x8643024079801a) (w 0xbdc06a81110bda 0x3145d48af5010b 0x144428b85771856 0x4c04083250002)) (q (w 0x2a1c0c04081801a 0xe0c262857b0bca 0x1484432897f0e7a 0x404088e10a22) (w 0x4e03280790026 0x227a03cc3ab0fc9 0x19400740138026 0x1efc000807b0106))))) (q (q (q (q (w 0x54c3ff40138026 0x9ec14280511c22 0x165c1f786950b0e 0x1c414240518b2a) (w 0x19600a8075027e 0x1c600a81b90be5 0xdd2017c015005d 0xcac28182ad0352)) (q (w 0x1f4302805080f7 0x1f2405b80ab062e 0x22dc1d2881b1162 0x23e447b88f509e2) (w 0xec22881cf08d6 0x10d403d8bb7113e 0x150427980010f7e 0x3ac4471864b0ece))) (q (q (w 0xfd43f0803d0eca 0x4c0068929193a 0x14406484e680a3 0x3274279840307fe) (w 0xc0078013001a 0x184c035803a8007 0x1ee232857c80a3 0x1ea02ec05d00c9)) (q (w 0x327463580db1db2 0x15445e5405d80ba 0x34000805d001a 0x3c00085210026) (w 0x67c2ec40038006 0x6e44b3405d80ea 0x19600a805d00ea 0x227a028c0510f7d)))) (q (q (q (w 0x253203ac00d0656 0x2f2a03dcaf1098a 0x4c006806500ea 0x26ec48f81d880cb) (w 0x76203ac32b09a6 0x1d44b58973122e 0x19400687bf00a2 0x184c30640518006)) (q (w 0xf41988beb00d6 0x20601e813080fb 0x1ae035861303b1 0x154c040807d0aad) (w 0x3400087bf0fc2 0x1aa03ec0030026 0x2042ab891712e6 0x154c028807d12d6))) (q (q (w 0xc00087bf00ca 0x18ac218805e80a3 0x23e440d88ed1686 0x2edc01b805f839e) (w 0x3419084450e5e 0xde3df80510c56 0x21ac00e851f0821 0x153c37b87ed05ca)) (q (w 0x31a406e85e30732 0x145c32c84790eaa 0x23e45c481cf006e 0x1cbc4778b550482) (w 0x40068321088a 0x1efc00180510c56 0x17200ecbcb0fc2 0x397201bcbcb002a)))))))) (q (q (q (q (q (q (q (w 0x2e245aa80370aa6 0x73c39788f911de 0x743f0862b007a 0x3400087bf00a2) (w 0x200ec0030026 0xb200ec01d0a42 0x1644b3897d08aa 0xf619382ae806f)) (q (w 0x4c00e800d1796 0x41b3801c80a3 0x2194384802c80b3 0x4c000805912ce) (w 0x2882016c00d003a 0x3acc65e8ab500f2 0x1c4c3068e9480b3 0x36c28b851100b2))) (q (q (w 0xb45e583270c56 0x1efc001800100a2 0x14840068013003a 0x14f40a640018002) (w 0xe7c0a74003872e 0x36361816b0c22 0x3cc41d1851114ad 0x298401083e50236)) (q (w 0x1a22009c0010016 0x40419089d1045a 0x2e245b6401d833e 0x4386872f11f2) (w 0x740f887bf0c26 0x3d92009c5570026 0x400589b90aee 0x3c142628062803b)))) (q (q (q (w 0xcac5648517157e 0x16c4e885110576 0x4c2ab8001003a 0x2009c55703f6) (w 0x16c036402d88b6 0x7ec00988f080a3 0x8b40b540138aae 0x292444e858c80b3)) (q (w 0x264226405980b2 0x9940718a971a5a 0x2b1c1f481210a26 0x22741cf863f18ee) (w 0x2b8c523822d0e8e 0x67c5db832100b2 0x324c07a805f005a 0x1c346c588f91712))) (q (q (w 0x7540008463080a 0x7542fa405d8f7e 0x2e240368c930c56 0x362c477824111f2) (w 0xb43df80010e1a 0xc39e405d80ba 0x145c55f8d8508ee 0x14441a880a91592)) (q (w 0x16c0f88a4905ca 0x2e2464981d500b2 0x43868d8b11f2 0xb40cf805d0f7e) (w 0x23e45c48c0c8007 0x1efc000870d1b16 0x2edc44e803880b3 0xb40018a4700b2))))) (q (q (q (q (w 0x362c47c8b891926 0xe000870d0f7e 0xb402e80510001 0x4c08e85570006) (w 0x2e2466480448007 0x1efc5f381d51212 0xc2908bcb0002 0xe631586bc8027)) (q (w 0x101426c85ab0235 0x2e240ea845705ce 0x1efc0008be71212 0x101405485a680a3) (w 0x31e422b82e70236 0x24245c481d51796 0x1443df800117ce 0xe3f080030026))) (q (q (w 0x4e3df862b0039 0x24cc009851f00ad 0x2c3df81d50e1a 0x31444e840138002) (w 0x18a4315805b1532 0x7600087bf0c26 0x2edc065894b00ad 0xb9c05485110a3e)) (q (w 0xb1439788f91712 0x23e45c48b6d0586 0x754386801d0e5e 0x155c00980010f7e) (w 0x14c5e5401391e2 0x2e246648521176e 0x7540008b951212 0x4e00180130f7e)))) (q (q (q (w 0x108c14580171d6d 0x4c3f04017841e 0x1e4200ec11d0027 0x11cc3148b3b067a) (w 0x1ccc01c866703aa 0x1b9a028c0010f7e 0x53c1de85f9116a 0x26d412482bb0656)) (q (w 0x2e246648051001a 0x23fc4848557174e 0x1ccc1e38be70072 0x4c000801d0ea6) (w 0x3600187bf03aa 0x2fac4b381e112d9 0x1440ea8c430bfe 0x24242ab8b891992))) (q (q (w 0x1ccc1e38be70072 0x40ea800d003a 0x1f8400980030f7e 0xc270802c8007) (w 0x16c007400d9796 0x36290800c8027 0x763df870b0001 0x11541948ba90091)) (q (w 0x28dc5c688cc8073 0x52401c8a5102b6 0x2f9c28f88ff174e 0x227a01cc0010f7e) (w 0xe447840499b16 0x2f9c4828ba10092 0xe6000870d0f7e 0x2f341c485af110d)))))) (q (q (q (q (q (w 0xc447f89b5174e 0x3c0c5ba879117ce 0xe422a80010f7e 0x34001811b11e2) (w 0x11544be40318a2e 0xd8c6784039843a 0x13844be40518072 0x14e00185170062)) (q (w 0x23bc1208b5500f5 0x13844b3862b1b16 0x1c3401c805100a6 0x1efc00686670002) (w 0x148400180310a2e 0x31340968bf4801b 0x12040c08533169e 0x1444564826709ce))) (q (q (w 0x229c4c480c51752 0xaec000800b03fe 0x14440428ac88063 0x262401880c51752) (w 0x46c453802d103e 0x4005800d03fe 0x2712018c0030a2e 0xe619389d1175a)) (q (w 0x10c457e80171901 0x23b447c8b431036 0x72c0f38da908c6 0xe44b340178c26) (w 0x5e3df8511002e 0x31416a808f0b19 0xd341b28abf0056 0xc9c3df8517001a)))) (q (q (q (w 0x5ac5db402b8006 0x31408a402b8056 0x5c02d8abf1592 0x5e5e580010a22) (w 0x5c44f802b0025 0x4018802d1796 0x4e29080030a2e 0x1d4c062805516e9)) (q (w 0xae3158da8802f 0x14845e580170091 0x24145d0870d0236 0x5e3df8001172a) (w 0xaec4be8c4f1519 0x10143848cd88063 0x199c2e486130bc2 0x45ca8905117a))) (q (q (w 0x2482024c3250f7e 0x25fc18484770706 0x21454740518aee 0x2ea4000805112ee) (w 0x1243848511064a 0x148400b851f0062 0x2ad40708a208063 0x3bac54685111b52)) (q (w 0x126000870d12fa 0x271a028c073113d 0x144401589bf087e 0x288a029c0010f7e) (w 0x3142738231098a 0x1541e4897e80ab 0x17ac28884051676 0x14c44f81cb0c56))))) (q (q (q (q (w 0x147c333804900a2 0x23fc5d3870d0e66 0x2e544828ba1117a 0xc400b87bf0002) (w 0x3428b80130a42 0x7ec006c5570006 0x3145d482f68027 0x66c6f6859c802f)) (q (w 0xadc45685bd07fe 0x42578077008e 0x8600680210006 0x348a009c0130aad) (w 0xc600084cb01b2 0x34aa00ec01d0025 0x72408d80d90706 0x74000800d0486))) (q (q (w 0x4ac2e740478006 0x2d3c5d48b7505ae 0x11c018811b018a 0x1d4c00680030652) (w 0x204409740318026 0x400987bf008f 0x1bea018cbcb0062 0x1a942e48613052a)) (q (w 0xe5411581190172 0xb3443b833b02be 0x3428d8a371436 0x22f42bf87330cce) (w 0x2e9c68384cd120a 0x1efc0098be711fe 0x46a024c0010e1a 0x1a541a4804905da)))) (q (q (q (w 0x40429c837b099a 0x7fc38682dd035a 0x2f9c47f8ba706e6 0xc19282bb074e) (w 0x4c0008031001a 0x161c02640498f7e 0x25dc1a486950ee6 0x1c3439984cb0a36)) (q (w 0xaec5f388ff174e 0x1243df80130002 0x4ba026c00d0062 0x43df80130c52) (w 0x13408d802112ee 0x5b2024c0310092 0x161c3b9869506ee 0x12bc4ac80050a82))) (q (q (w 0x2e9c0d6870d0e66 0x1240188be711fe 0x1efc0098001001a 0xe540c78136800b) (w 0x334420684d902be 0x2a9c6c08d410bd6 0x28dc4df81cb0c56 0x156428d893f14ca)) (q (w 0x15fc3868667001a 0x20ac3f988ff174e 0x2f9c48288bd1212 0x1363df80130002) (w 0x1402683690235 0xc11383271e16 0x2f2c0248031078a 0x13a2018c51d000b))))))) (q (q (q (q (q (q (w 0x46c00184e308aa 0x60a024c00d0062 0x136658837b0112 0x11c026851514ad) (w 0x1245f389091646 0x34001801d0f4e 0x400287bf0cce 0xe002836b0026)) (q (w 0x7619282bb074d 0x362c38587a706ad 0x2e84018811b0042 0x1efc3868be7120a) (w 0xc00280130002 0x155c002836b001a 0xd5413483c28007 0x6b4193893107e6))) (q (q (w 0x161938ba306ca 0x1efa006cb891bb1 0x4e3f08003010e 0x1efc00185170441) (w 0xc62918bca8043 0xb405a85170071 0x26d201cc8f10026 0x10fc08d40479882)) (q (w 0x294452b80498a2e 0xc0008ac10016 0x13601c85110f7e 0x23e401280290fd1) (w 0xa343df802b0042 0x866208bb70006 0x8454c80491591 0xe45608511009a)))) (q (q (q (w 0x4c00180010f7e 0x17ec3c68b3a8043 0xc941b2853f035a 0xb401080131a7e) (w 0x940028d3e804b 0xbcc00186c10002 0x9601680210026 0x9408d86bf1675)) (q (w 0xb4010801306ca 0x1b445db4025801e 0xb4012802106ca 0x15ac03040398026) (w 0x12c402585e50136 0x2b2407581af0572 0x2afc1c5851501d2 0xb540808bcb0a3a))) (q (q (w 0x4c01c8a99145a 0xe6012802d0042 0x9401c804713a1 0x12012c013005a) (w 0x1b0400083651876 0x84009800f0006 0x16016802503fe 0x145e5851d086d)) (q (w 0x1c343df8021004a 0x147c002c0030002 0x1174233852e8043 0x8400981b5000a) (w 0xda455f4021805a 0x4c19380210a36 0x4e0168005085e 0x1600980310009))))) (q (q (q (q (w 0xec3df865d1cbd 0x400280030d82 0x2d3c06282608007 0x14d42838500800b) (w 0x861b58bca8027 0x1a542c38c1b0ee5 0x1dc1a482a10c96 0x474399870d0042)) (q (w 0x155c001814b0002 0x45c08c84fa804b 0xf9c0af833b0eee 0x13a018c57f174e) (w 0x12fc01840398006 0x64329802903d2 0x8fc72f848b083a 0x184c0698023016e))) (q (q (w 0x128c39984cb0b92 0x1efc03884d717d6 0x52c0d683f106f6 0x40401c82290002) (w 0xa619580030662 0x285c495862903b1 0x94a018c7bf1436 0x126476b83bd0852)) (q (w 0xc400c8b3d174e 0x40401c82290052 0xcac1988beb0296 0x43df800300e2) (w 0xcac0d682fa8053 0x47401280290063 0xa639380258aae 0x93401481891199)))) (q (q (q (w 0xa400185570646 0x11e28c84188073 0x44fb82c50a51 0x18a450a8933149a) (w 0x88a024c7bf14a2 0x4740248bcf002e 0x9400185570296 0x12f2012c0390052)) (q (w 0x35a024c4c501fa 0x285c4f981d90a32 0x161c683838914de 0x2d5409d8d450092) (w 0x23b44778b43174e 0xc2e486130e5e 0x126000870d0f7e 0x14a4023809d0451))) (q (q (w 0x285c495862903b2 0x400187bf1436 0xb1448e8018808f 0x1243f080470712) (w 0x12600087330f7e 0x11c27b8a7109f9 0x23b45a1813b0fc2 0x1efc2e486130e5e)) (q (w 0x1332025c0010e1a 0x2cf45d389bd0892 0x11c1c482c50032 0x124214804b0fc2) (w 0x66000870d0f7e 0x6419480170465 0xc2ab811d004a 0xa40f680390052)))))) (q (q (q (q (q (w 0x23aa00bc89f0aae 0x19aa00cc123028e 0x44c5db8025813e 0x186c59582290282) (w 0x24a4368880d004e 0x43868003001e 0xdbc11b4029967a 0x23e45c480288073)) (q (w 0x4624802991da 0x397c00040478fc2 0x1402386590093 0x843df86c1104e) (w 0x209c72f4005802e 0xb432c80010d82 0x1600b80050f7e 0x114a023c8a9001d))) (q (q (w 0x1402387e10052 0x1600b87bf0c46 0xa632c86230091 0xb400b80050f7e) (w 0x11e3968a1e800b 0x43df86590c46 0x113a002c017000a 0x1444f40178006)) (q (w 0x1261d88a96800b 0xc00789290d7d 0x10ec007404b8042 0x13e4068f66809b) (w 0x252439484af0825 0x18ac023800080a3 0x14023c7bf0cb2 0x1442ab404b8096)))) (q (q (q (w 0x8602580210006 0x12e5718929009d 0xd0423589410099 0x13600287bf0006) (w 0x36c65e880d06dd 0x13402387e1001e 0x11e00280030042 0x13600180330fc1)) (q (w 0x7ec025404f8042 0x13a025c0470006 0x23e40e18b891bb2 0xc01080331892) (w 0x12c00287bf0c56 0x10c00c404b8002 0x91c2358a0d01da 0x143df82f30642))) (q (q (w 0xc0108033035a 0x19a00cc04b008e 0x64241403381f6 0x1ca200cc02d0042) (w 0x362c4778b551a8a 0x64000870d0f7e 0x41968005800a 0x40fb87be8033)) (q (w 0x28b419585028043 0x140a016c1ad136a 0x6b44d98a0f0cda 0xc8427789d08087) (w 0x8a023c1ad0202 0x64023802d0176 0xc44e840238006 0x18a401d804902de))))) (q (q (q (q (w 0x10c01186230c26 0x1406c80030f7e 0xd7a011c0190002 0x1cbc4778b550662) (w 0x1c343df800300ea 0xb601180190002 0xec018c0070fc1 0x8c01681ad0006)) (q (w 0x91c5db40238032 0xc05d846b195a 0x23e45c48019035a 0x18ac000870d0e5e) (w 0x8e3f087bf0046 0x146c59d8017113d 0xe343d040178032 0xa145db800902ea))) (q (q (w 0xfcc18a840317d6 0x36c0d689310662 0x146c59d800f064e 0x640018023002e) (w 0x135c2ab803b0042 0x34fc00c80030046 0x861b783f8802f 0x5e00280170235)) (q (w 0x5c00789550041 0xba43df40218006 0x401087330e1a 0x7428e89668043) (w 0xc010855709ae 0x3a00ec019002e 0xc69f832b0a06 0x8644f8017034e)))) (q (q (q (w 0x155a011c7bf0052 0xc00e80230062 0x1e440108017034e 0x76000800501b2) (w 0xe2010c0051ab5 0x3c4aa87e1064e 0x8e01080170006 0x87c094817100dd)) (q (w 0x20c40a8814d0a4a 0xb9420680a9015e 0x8a46a08e41017a 0x1dac017864b004e) (w 0xc00a800f12aa 0x2e244768b3d034e 0x14745e5862b18d2 0x8c12081cf01ba))) (q (q (w 0x1efc2b288ef11f2 0xa60008017003a 0x91c5db800d0f7d 0x8c28e8bcb0052) (w 0x4001856511f2 0x47400b81a7003a 0x18ac26a8e40801b 0xf2011c8ef0482)) (q (w 0x8c3f080170006 0x346248659143e 0x400e87bf0c56 0x291a011c0051ab6) (w 0x155a014c9f5073a 0x6ca016c32704fa 0x1a542c385a1095e 0xbc5db853b04b6))))))))) (q (q (q (q (q (q (w 0x2e9c0148a0d1292 0x743158c4911da 0xb400680010f7e 0x5c0d380230042) (w 0x310c52340218006 0xc01081cf000e 0x23e45c48017034e 0x18ac000800d1892)) (q (w 0x1e01187bf003a 0x341c34a85870b41 0xcc1bd84b5099a 0x1c340018949011a) (w 0xde40008017034e 0x155c00b81a70006 0x31244768ba703fe 0x743158001001a))) (q (q (w 0x8600380230f7e 0x12d4683858709fd 0x1c34033803306f6 0x400b81a70006) (w 0x8c00380210aae 0x3462488ed174e 0x1efc00e862b0002 0x16002811b0032)) (q (w 0x3608d80078a2e 0x2cea00bc5110009 0x4002888d087e 0x131418480128033) (w 0x40028401111a 0x5c0068f0509d2 0x3cc427440139796 0x2eda00ec00d1e0a)))) (q (q (q (w 0x1c543df8d8b00be 0x241a740218002 0x541e28021176e 0x340098f050006) (w 0x361c052836c8013 0x227c14b837b05fe 0x150450f85090cca 0x14440cf8015000e)) (q (w 0x2d544768ba7167a 0x14000872f11de 0xf9c23080030f7e 0x1724162872f11da) (w 0x1ccc3df86130e2a 0xbdc08840218002 0x26cc2698a05098a 0x42a011cf05033e))) (q (q (w 0xa5c476837b04e2 0xb144e8872f0656 0x2edc28880230042 0x3c143098009006e) (w 0x1c00287bf033e 0x438a8003002a 0x745e58013001a 0xc01740099796)) (q (w 0x12004cbcb0012 0x26004800d8a42 0x7a009c4550fc1 0x194c28f87ed0142) (w 0x439980070f7e 0x56002854f0a86 0xb144fc801300d1 0xac47683e70226))))) (q (q (q (q (w 0x29b41fe83fb0006 0x438687bf000e 0xfd40044013942e 0x3d400ec7270013) (w 0x40058a60803f 0x227c00180348043 0x332462d84cc8047 0x44149870d0712)) (q (w 0x400182c10d2a 0x10944e340118042 0x26d41c48cc90a22 0x18a42ed80111372) (w 0x155c32580050002 0x4601087bf0cb2 0x2d5401380150289 0x23bc59e8b890482))) (q (q (w 0x5639788ed11f2 0x7c5e580230022 0x2401080010e1a 0x9c00d80448023) (w 0x30fc47f8909167a 0x843c880050002 0x240068bcb0046 0x34dc0de40118022)) (q (w 0x18ec0f1825d05a2 0x361c6bc82810fda 0x23bc1c48b9b099a 0x206c4768ba7167a) (w 0x14315872f11f2 0x194c32c80010e1a 0x845db87bf0cca 0x397c00480110f22)))) (q (q (q (w 0x843df80110c56 0x1e42008c0010012 0x334266401b8012 0x27cc4768389174e) (w 0x6c18e814b0bee 0x443868003113e 0x1efc32c85570c96 0x2400f8bcb0042)) (q (w 0x438680150002 0x843df80110c26 0x1042c540158012 0xe2457e8a8915aa) (w 0x2e9c0f280050f7e 0x4ec5db8b430002 0x23b447c8b431036 0x199400a87911b16))) (q (q (w 0x84000870d0ca6 0x4430985c90012 0x90401f40158f7e 0x1cbc50f8bcb11de) (w 0x1c34003811b001a 0x2401080050002 0x1efc00886130b92 0x24000868d002a)) (q (w 0x464788004801b 0x5617980450009 0x3400d807f1796 0xc7400989ba801b) (w 0x1ccc00185a31e06 0x40068a4d0016 0x2408d801d1e0a 0xb140224013800e)))))) (q (q (q (q (w 0x7400989f9083a 0xfec1fe8a4d0016 0x43df8009001a 0x10fc0004009800a) (w 0x134008400d800a 0x15dc2f740138f22 0x3459d401b800a 0x6c4e3800d8a3e)) (q (w 0x3a00dc0050a22 0x1cbc4778b55172a 0x1efc004801b0c26 0x3e00280010e1a) (w 0x140ce800d0009 0xc0128c42801b 0x23e45c488ed058a 0x6e000870d0e5e))) (q (q (w 0xd642ab851f0115 0x2cf4013801b17d6 0x34309872f11da 0x1c343df80030a22) (w 0x4c00780050002 0x12001cbb70022 0x144402f80190a3e 0x1efc6c5801101ea)) (q (w 0xc000870d000a 0x42001cbb70026 0x1c08d8003002a 0x2412280048007) (w 0x23345db80010016 0x142908bcb002e 0x41fa80028003 0x3ff0be2)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h44 h58 h60 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z971,Z4024,Z971,Z971⟩,(R u101 (R u65 Z1698 65) 101),Z2618⟩,⟨⟨(R u7 Z339 7),Z3665,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1186,Z4096,Z1186,Z1186⟩,(R u101 Z1936 101),Z2792⟩,⟨⟨Z577,Z3874,Z577,Z577⟩,(R Z1365 u28 28),(R Z2217 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z768,Z3953,Z768,Z768⟩,Z1556,Z2379,Z3256⟩⟩,⟨⟨⟨Z61,Z3524,Z61,Z61⟩,⟨(R Z1021 u116 116),Z4041,(R Z1021 u116 116),(R Z1021 u116 116)⟩,Z1773,Z2657⟩,⟨⟨(R u1 Z396 1),Z3746,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1209,Z4116,Z1209,Z1209⟩,Z2031,Z2821⟩,⟨⟨Z628,Z3900,Z628,Z628⟩,Z1426,(R u60 (R u44 Z2242 44) 60),(R u121 Z3036 121)⟩,⟨⟨Z797,Z3971,Z797,Z797⟩,Z1581,Z2421,Z3326⟩⟩,⟨⟨⟨Z160,Z3570,Z160,Z160⟩,⟨(R Z1097 u30 30),Z4058,(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z1851,(R u101 Z2729 101)⟩,⟨⟨Z478,Z3783,Z478,Z478⟩,⟨Z1231,Z4140,Z1231,Z1231⟩,(R u57 Z2080 57),Z2859⟩,⟨⟨Z690,Z3916,Z690,Z690⟩,Z1489,Z2329,(R u121 Z3132 121)⟩,⟨⟨Z866,Z3988,Z866,Z866⟩,Z1603,(R (R Z2484 u108 108) u128 128),Z3385⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3618,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1148 7),Z4077,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 Z1892 101),Z2768⟩,⟨⟨Z515,Z3829,Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4160,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2161,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R u7 Z722 7),Z3936,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1537,Z2356,Z3193⟩,⟨⟨Z919,Z4005,Z919,Z919⟩,Z1643,(R Z2562 u58 58),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z991 u28 28),Z4028,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1726,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z343 7),Z3690,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z4103,Z1193,Z1193⟩,(R u101 Z1940 101),Z2797⟩,⟨⟨(R Z594 u108 108),Z3879,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1377,(R Z2221 u108 108),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z777,Z3958,Z777,Z777⟩,Z1560,Z2385,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1028,Z4045,Z1028,Z1028⟩,Z1813,(R u60 Z2661 60)⟩,⟨⟨Z440,Z3755,Z440,Z440⟩,⟨Z1215,Z4120,Z1215,Z1215⟩,Z2049,Z2832⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3904,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1434,(R u37 Z2281 37),(R u121 Z3040 121)⟩,⟨⟨Z801,Z3975,Z801,Z801⟩,Z1585,Z2435,Z3334⟩⟩,⟨⟨⟨Z185,Z3577,Z185,Z185⟩,⟨Z1122,Z4063,Z1122,Z1122⟩,(R (R Z1868 u108 108) u116 116),(R Z2748 u113 113)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3789,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u57 Z1244 57),Z4145,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2102 121),Z2869⟩,⟨⟨Z698,Z3922,Z698,Z698⟩,Z1497,Z2336,(R u121 Z3142 121)⟩,⟨⟨Z876,Z3992,Z876,Z876⟩,(R (R Z1627 u28 28) u30 30),(R u57 Z2490 57),Z3397⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3633,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1163 71),Z4083,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u101 Z1901 101),Z2772⟩,⟨⟨Z529,Z3837,Z529,Z529⟩,(R (R Z1336 u82 82) u122 122),(R Z2168 u122 122),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R u71 Z736 71),Z3941,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1541,Z2362,(R Z3209 u122 122)⟩,⟨⟨Z932,Z4009,Z932,Z932⟩,Z1653,(R Z2566 u58 58),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z995 u28 28),Z4033,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1734,Z2648⟩,⟨⟨(R u71 Z366 71),Z3699,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z4107,Z1197,Z1197⟩,(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨(R Z598 u108 108),Z3883,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1390,(R u60 (R u44 Z2229 44) 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z785,Z3962,Z785,Z785⟩,Z1565,Z2401,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3548,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u5 5),Z4050,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1822,Z2666⟩,⟨⟨Z452,Z3762,Z452,Z452⟩,⟨Z1221,Z4125,Z1221,Z1221⟩,Z2055,Z2837⟩,⟨⟨Z657,Z3908,Z657,Z657⟩,(R Z1445 u124 124),Z2299,Z3105⟩,⟨⟨Z805,Z3980,Z805,Z805⟩,Z1590,(R u44 Z2446 44),Z3339⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3593,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1129,Z4067,Z1129,Z1129⟩,(R u37 Z1875 37),Z2757⟩,⟨⟨Z493,Z3816,Z493,Z493⟩,⟨(R u57 Z1251 57),Z4149,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u44 Z2121 44),Z2882⟩,⟨⟨Z704,Z3926,Z704,Z704⟩,Z1529,Z2344,(R u121 Z3150 121)⟩,⟨⟨Z880,Z3997,Z880,Z880⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2503 57),Z3422⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3644,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z4087,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u37 Z1910 37),Z2777⟩,⟨⟨(R Z543 u73 73),Z3860,(R Z543 u73 73),(R Z543 u73 73)⟩,(R (R Z1340 u82 82) u122 122),(R u44 Z2174 44),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z745 71),Z3945,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1545,Z2369,Z3231⟩,⟨⟨Z943,Z4015,Z943,Z943⟩,(R Z1657 u128 128),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3512,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1017 u82 82),Z4037,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R Z1760 u66 66),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z370 71),Z3713,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,Z4112,Z1202,Z1202⟩,(R u101 (R u71 Z2000 71) 101),Z2808⟩,⟨⟨Z609,Z3896,Z609,Z609⟩,Z1421,(R u44 Z2236 44),(R u57 Z3012 57)⟩,⟨⟨Z791,Z3966,Z791,Z791⟩,Z1571,Z2414,Z3322⟩⟩,⟨⟨⟨Z153,Z3564,Z153,Z153⟩,⟨(R (R Z1074 u69 69) u81 81),Z4054,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,(R u44 Z1833 44),(R u37 Z2706 37)⟩,⟨⟨Z458,Z3775,Z458,Z458⟩,⟨Z1225,Z4134,Z1225,Z1225⟩,Z2060,Z2845⟩,⟨⟨(R Z676 u30 30),Z3912,(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1469 u30 30),(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z821 1),Z3984,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1595,Z2465,Z3359⟩⟩,⟨⟨⟨Z267,Z3614,Z267,Z267⟩,⟨(R u7 Z1139 7),Z4072,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u37 (R Z1888 u5 5) 37),Z2764⟩,⟨⟨Z505,Z3825,Z505,Z505⟩,⟨(R u121 Z1274 121),Z4154,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u44 Z2132 44),Z2889⟩,⟨⟨(R u7 Z713 7),Z3930,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1533,Z2348,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z884,Z4001,Z884,Z884⟩,Z1635,Z2548,Z3428⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3651,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,Z4092,Z1177,Z1177⟩,(R u37 Z1915 37),Z2783⟩,⟨⟨(R u44 Z564 44),Z3864,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1361,Z2185,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z751 71),Z3949,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1551,Z2375,(R Z3235 u64 64)⟩,⟨⟨Z961,Z4020,Z961,Z961⟩,(R u37 (R u1 Z1672 1) 37),Z2601,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,Z4025,Z974,Z974⟩,(R u101 (R u65 Z1703 65) 101),Z2619⟩,⟨⟨(R u7 Z340 7),Z3666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1187,Z4099,Z1187,Z1187⟩,(R u101 Z1937 101),Z2793⟩,⟨⟨Z583,Z3875,Z583,Z583⟩,(R Z1366 u28 28),(R Z2218 u108 108),(R u121 Z2940 121)⟩,⟨⟨Z770,Z3954,Z770,Z770⟩,Z1557,Z2380,Z3257⟩⟩,⟨⟨⟨Z88,Z3527,Z88,Z88⟩,⟨(R (R Z1022 u82 82) u116 116),Z4042,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,Z1787,(R u60 Z2658 60)⟩,⟨⟨(R u1 Z398 1),Z3752,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,Z4117,Z1210,Z1210⟩,Z2032,Z2824⟩,⟨⟨Z635,Z3901,Z635,Z635⟩,Z1428,(R u60 (R u44 Z2243 44) 60),(R u121 Z3037 121)⟩,⟨⟨Z798,Z3972,Z798,Z798⟩,Z1582,Z2430,Z3328⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,⟨(R Z1102 u30 30),Z4059,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z1857,(R u101 Z2736 101)⟩,⟨⟨Z479,Z3784,Z479,Z479⟩,⟨Z1235,Z4141,Z1235,Z1235⟩,Z2086,Z2860⟩,⟨⟨Z694,Z3919,Z694,Z694⟩,Z1494,Z2332,(R u121 Z3136 121)⟩,⟨⟨Z868,Z3989,Z868,Z868⟩,Z1605,(R Z2485 u128 128),Z3386⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3619,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z4078,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 Z1895 101),Z2769⟩,⟨⟨Z519,Z3830,Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4163,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2164 u108 108) u122 122),(R Z2908 u116 116)⟩,⟨⟨(R u7 Z723 7),Z3938,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1538,Z2358,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z922,Z4006,Z922,Z922⟩,Z1644,(R Z2563 u58 58),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z992 u28 28),Z4029,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1728,(R (R Z2644 u113 113) u116 116)⟩,⟨⟨(R u7 Z344 7),Z3691,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1194,Z4104,Z1194,Z1194⟩,(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨(R Z595 u108 108),Z3880,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1384,Z2222,Z2999⟩,⟨⟨Z778,Z3959,Z778,Z778⟩,Z1562,Z2388,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3534,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z4046,Z1032,Z1032⟩,Z1814,(R u60 Z2662 60)⟩,⟨⟨Z446,Z3756,Z446,Z446⟩,⟨Z1217,Z4122,Z1217,Z1217⟩,Z2051,Z2833⟩,⟨⟨Z652,Z3905,Z652,Z652⟩,Z1437,(R u37 Z2285 37),(R u121 Z3041 121)⟩,⟨⟨Z802,Z3976,Z802,Z802⟩,Z1586,(R u44 Z2436 44),Z3335⟩⟩,⟨⟨⟨Z186,Z3579,Z186,Z186⟩,⟨(R Z1123 u82 82),Z4064,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R (R Z1869 u108 108) u116 116),Z2753⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3792,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u57 Z1245 57),Z4146,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2117,Z2872⟩,⟨⟨Z699,Z3923,Z699,Z699⟩,Z1499,Z2339,(R u121 Z3143 121)⟩,⟨⟨Z877,Z3993,Z877,Z877⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2493 57),Z3405⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3635,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z4084,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u101 (R Z1904 u69 69) 101),Z2773⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,(R Z1337 u122 122),(R (R Z2169 u108 108) u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z739 71),Z3942,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1542,Z2366,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z935,Z4011,Z935,Z935⟩,(R Z1654 u128 128),(R Z2567 u58 58),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3508,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z996 u28 28),Z4034,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1749,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z367 71),Z3701,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1199,Z4108,Z1199,Z1199⟩,(R u101 (R u71 Z1988 71) 101),Z2805⟩,⟨⟨Z599,Z3884,Z599,Z599⟩,Z1391,(R u60 (R u44 Z2231 44) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z787,Z3963,Z787,Z787⟩,Z1566,Z2404,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3550,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,Z4051,Z1051,Z1051⟩,Z1825,(R u60 Z2667 60)⟩,⟨⟨Z453,Z3763,Z453,Z453⟩,⟨Z1222,Z4128,Z1222,Z1222⟩,Z2056,Z2839⟩,⟨⟨Z661,Z3909,Z661,Z661⟩,Z1447,(R u101 Z2304 101),(R u57 Z3106 57)⟩,⟨⟨Z808,Z3981,Z808,Z808⟩,Z1591,(R u44 Z2448 44),Z3341⟩⟩,⟨⟨⟨Z247,Z3596,Z247,Z247⟩,⟨(R u7 Z1132 7),Z4069,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u37 Z1882 37),Z2758⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,⟨(R u57 Z1253 57),Z4151,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2124,(R Z2884 u64 64)⟩,⟨⟨Z705,Z3927,Z705,Z705⟩,Z1530,Z2345,Z3158⟩,⟨⟨Z881,Z3998,Z881,Z881⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2511,Z3424⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3645,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z4088,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u37 Z1911 37),Z2778⟩,⟨⟨(R Z545 u73 73),Z3861,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1341,(R u44 Z2177 44),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z746 71),Z3946,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1546,Z2370,(R Z3232 u64 64)⟩,⟨⟨Z948,Z4017,Z948,Z948⟩,(R Z1658 u128 128),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3515,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1018 u82 82) u116 116),Z4038,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R Z1761 u66 66),Z2654⟩,⟨⟨Z386,Z3716,Z386,Z386⟩,⟨Z1203,Z4113,Z1203,Z1203⟩,Z2011,Z2811⟩,⟨⟨(R Z620 u5 5),Z3897,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1422,(R u60 (R u44 Z2237 44) 60),(R u57 Z3013 57)⟩,⟨⟨Z794,Z3967,Z794,Z794⟩,Z1572,Z2415,Z3323⟩⟩,⟨⟨⟨Z154,Z3566,Z154,Z154⟩,⟨Z1076,Z4055,Z1076,Z1076⟩,Z1841,(R u37 Z2710 37)⟩,⟨⟨Z459,Z3776,Z459,Z459⟩,⟨Z1226,Z4135,Z1226,Z1226⟩,Z2064,Z2850⟩,⟨⟨(R Z677 u30 30),Z3913,(R Z677 u30 30),(R Z677 u30 30)⟩,(R Z1470 u30 30),(R u101 Z2313 101),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z823 1),Z3985,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1597,Z2476,Z3380⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3615,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u7 Z1141 7),Z4073,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 Z1889 101),Z2765⟩,⟨⟨Z509,Z3826,Z509,Z509⟩,⟨(R (R Z1282 u73 73) u81 81),Z4156,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,Z2135,Z2895⟩,⟨⟨(R u7 Z714 7),Z3931,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1534,Z2349,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z887,Z4002,Z887,Z887⟩,Z1637,Z2554,Z3430⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3658,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1182,Z4093,Z1182,Z1182⟩,(R u101 Z1932 101),Z2784⟩,⟨⟨(R Z567 u28 28),Z3866,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1362 u28 28),Z2188,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z754,Z3950,Z754,Z754⟩,Z1553,Z2376,(R Z3236 u64 64)⟩,⟨⟨(R Z964 u81 81),Z4021,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u37 (R u1 Z1677 1) 37),Z2607,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z977,Z4026,Z977,Z977⟩,Z1712,(R (R Z2641 u113 113) u116 116)⟩,⟨⟨(R u7 Z341 7),Z3668,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1189,Z4100,Z1189,Z1189⟩,(R u101 Z1938 101),Z2794⟩,⟨⟨Z584,Z3876,Z584,Z584⟩,Z1374,(R Z2219 u108 108),(R u121 Z2941 121)⟩,⟨⟨Z772,Z3955,Z772,Z772⟩,Z1558,Z2381,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3528,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z4043,Z1023,Z1023⟩,Z1791,Z2659⟩,⟨⟨(R u1 Z402 1),Z3753,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1212,Z4118,Z1212,Z1212⟩,Z2033,Z2829⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3902,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1431,Z2276,(R u121 Z3038 121)⟩,⟨⟨Z799,Z3973,Z799,Z799⟩,Z1583,Z2432,Z3331⟩⟩,⟨⟨⟨Z163,Z3574,Z163,Z163⟩,⟨Z1105,Z4060,Z1105,Z1105⟩,(R (R Z1865 u108 108) u116 116),(R u101 Z2740 101)⟩,⟨⟨Z482,Z3786,Z482,Z482⟩,⟨(R u57 Z1239 57),Z4142,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2093 121),Z2863⟩,⟨⟨Z696,Z3920,Z696,Z696⟩,Z1495,Z2333,(R u121 Z3137 121)⟩,⟨⟨Z873,Z3990,Z873,Z873⟩,Z1606,(R (R Z2486 u108 108) u128 128),Z3388⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3620,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z4079,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u101 Z1898 101),Z2770⟩,⟨⟨Z525,Z3833,Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),Z4164,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2166 u108 108) u122 122),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z725 7),Z3939,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1539,Z2359,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z924,Z4007,Z924,Z924⟩,Z1646,Z2564,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3503,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z993,Z4030,Z993,Z993⟩,Z1729,(R Z2645 u116 116)⟩,⟨⟨Z360,Z3692,Z360,Z360⟩,⟨Z1195,Z4105,Z1195,Z1195⟩,(R u37 (R u7 Z1971 7) 37),Z2801⟩,⟨⟨(R Z596 u108 108),Z3881,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1388,(R u44 Z2225 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z780,Z3960,Z780,Z780⟩,Z1563,Z2392,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3545,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u5 5),Z4048,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z1817,(R u60 Z2664 60)⟩,⟨⟨Z447,Z3757,Z447,Z447⟩,⟨Z1219,Z4123,Z1219,Z1219⟩,Z2052,Z2834⟩,⟨⟨Z653,Z3906,Z653,Z653⟩,(R Z1442 u124 124),(R u37 Z2291 37),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z803,Z3978,Z803,Z803⟩,Z1588,Z2439,Z3337⟩⟩,⟨⟨⟨Z187,Z3589,Z187,Z187⟩,⟨(R Z1124 u82 82),Z4065,(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R (R Z1870 u108 108) u116 116),Z2754⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3810,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨(R u57 Z1248 57),Z4147,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u44 Z2118 44),(R Z2880 u64 64)⟩,⟨⟨Z701,Z3924,Z701,Z701⟩,Z1527,Z2342,(R u121 Z3144 121)⟩,⟨⟨Z878,Z3994,Z878,Z878⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u57 Z2497 57),Z3412⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3639,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z1167 71),Z4085,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u37 Z1906 37),Z2774⟩,⟨⟨(R Z540 u73 73),Z3858,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R Z1338 u82 82) u122 122),Z2170,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z740 71),Z3943,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1543,Z2367,Z3211⟩,⟨⟨Z938,Z4012,Z938,Z938⟩,(R Z1655 u128 128),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3509,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,Z4035,Z1002,Z1002⟩,Z1752,Z2650⟩,⟨⟨(R u71 Z368 71),Z3708,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1200,Z4109,Z1200,Z1200⟩,(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,Z1392,(R u60 (R u44 Z2233 44) 60),(R u57 Z3010 57)⟩,⟨⟨Z788,Z3964,Z788,Z788⟩,Z1568,Z2409,Z3320⟩⟩,⟨⟨⟨Z141,Z3551,Z141,Z141⟩,⟨Z1058,Z4052,Z1058,Z1058⟩,(R u44 Z1827 44),Z2700⟩,⟨⟨Z456,Z3769,Z456,Z456⟩,⟨Z1223,Z4132,Z1223,Z1223⟩,Z2057,Z2841⟩,⟨⟨(R Z673 u30 30),Z3910,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1461,(R u101 Z2307 101),(R u57 Z3110 57)⟩,⟨⟨(R u1 Z814 1),Z3982,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1592,(R Z2459 u64 64),Z3352⟩⟩,⟨⟨⟨Z261,Z3610,Z261,Z261⟩,⟨(R u7 Z1135 7),Z4070,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u37 Z1883 37),Z2760⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,⟨(R u121 Z1265 121),Z4152,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u44 Z2128 44),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z707 7),Z3928,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1531,Z2346,Z3166⟩,⟨⟨Z882,Z3999,Z882,Z882⟩,Z1633,Z2541,Z3425⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3647,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),Z4090,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u37 Z1912 37),Z2780⟩,⟨⟨Z546,Z3862,Z546,Z546⟩,Z1355,(R u44 Z2179 44),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z748 71),Z3947,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1547,Z2371,(R Z3233 u64 64)⟩,⟨⟨Z950,Z4018,Z950,Z950⟩,Z1659,Z2594,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3517,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1019 u82 82) u116 116),Z4039,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R Z1763 u66 66),(R u60 Z2655 60)⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,Z4114,Z1205,Z1205⟩,Z2025,Z2813⟩,⟨⟨(R Z621 u5 5),Z3898,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1423,(R u60 (R u44 Z2239 44) 60),(R u57 Z3014 57)⟩,⟨⟨Z795,Z3968,Z795,Z795⟩,Z1577,Z2418,Z3324⟩⟩,⟨⟨⟨Z155,Z3568,Z155,Z155⟩,⟨Z1080,Z4056,Z1080,Z1080⟩,Z1845,(R u37 Z2712 37)⟩,⟨⟨Z460,Z3778,Z460,Z460⟩,⟨Z1227,Z4136,Z1227,Z1227⟩,(R u57 Z2067 57),Z2855⟩,⟨⟨(R Z678 u30 30),Z3914,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1475,(R u101 Z2317 101),(R u57 Z3117 57)⟩,⟨⟨Z833,Z3986,Z833,Z833⟩,Z1598,(R (R Z2482 u108 108) u128 128),Z3382⟩⟩,⟨⟨⟨Z287,Z3616,Z287,Z287⟩,⟨(R u7 Z1145 7),Z4074,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1890 101),Z2766⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,⟨Z1288,Z4157,Z1288,Z1288⟩,(R Z2142 u58 58),Z2901⟩,⟨⟨(R u7 Z716 7),Z3932,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1535,Z2350,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z889,Z4003,Z889,Z889⟩,Z1638,Z2557,Z3433⟩⟩,⟨⟨⟨Z334,Z3661,Z334,Z334⟩,⟨Z1183,Z4094,Z1183,Z1183⟩,(R u101 Z1933 101),Z2788⟩,⟨⟨Z573,Z3868,Z573,Z573⟩,(R Z1363 u28 28),Z2196,(R u121 Z2935 121)⟩,⟨⟨Z758,Z3951,Z758,Z758⟩,Z1554,Z2377,Z3237⟩,⟨⟨(R Z966 u81 81),Z4022,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u37 (R u1 Z1678 1) 37),Z2615,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3496,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,Z4027,Z982,Z982⟩,Z1724,(R (R Z2642 u113 113) u116 116)⟩,⟨⟨(R u7 Z342 7),Z3670,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z4102,Z1191,Z1191⟩,(R u101 Z1939 101),Z2795⟩,⟨⟨Z593,Z3877,Z593,Z593⟩,Z1375,(R Z2220 u108 108),(R u121 Z2944 121)⟩,⟨⟨Z774,Z3956,Z774,Z774⟩,Z1559,Z2382,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3530,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z4044,Z1025,Z1025⟩,Z1799,Z2660⟩,⟨⟨Z410,Z3754,Z410,Z410⟩,⟨Z1213,Z4119,Z1213,Z1213⟩,Z2048,Z2830⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3903,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1432,(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨⟨Z800,Z3974,Z800,Z800⟩,Z1584,Z2434,Z3333⟩⟩,⟨⟨⟨Z184,Z3575,Z184,Z184⟩,⟨Z1118,Z4061,Z1118,Z1118⟩,(R Z1866 u108 108),(R u101 Z2742 101)⟩,⟨⟨Z485,Z3787,Z485,Z485⟩,⟨(R u57 Z1242 57),Z4143,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2096 121),Z2866⟩,⟨⟨Z697,Z3921,Z697,Z697⟩,Z1496,Z2335,(R u121 Z3138 121)⟩,⟨⟨Z875,Z3991,Z875,Z875⟩,Z1614,(R (R Z2487 u108 108) u128 128),Z3390⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3632,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z4080,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u101 Z1899 101),Z2771⟩,⟨⟨Z526,Z3835,Z526,Z526⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2167 u108 108) u122 122),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R u71 Z733 71),Z3940,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1540,Z2361,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z926,Z4008,Z926,Z926⟩,Z1649,(R Z2565 u58 58),Z3447⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3505,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R Z994 u28 28),Z4032,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1732,(R Z2646 u113 113)⟩,⟨⟨(R u71 Z365 71),Z3696,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,Z4106,Z1196,Z1196⟩,(R u37 (R u7 Z1973 7) 37),Z2802⟩,⟨⟨(R Z597 u108 108),Z3882,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1389,(R u60 (R u44 Z2226 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z783,Z3961,Z783,Z783⟩,Z1564,Z2394,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3547,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u5 5),Z4049,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z1818,(R u60 Z2665 60)⟩,⟨⟨Z450,Z3760,Z450,Z450⟩,⟨Z1220,Z4124,Z1220,Z1220⟩,Z2054,Z2836⟩,⟨⟨Z656,Z3907,Z656,Z656⟩,(R Z1444 u124 124),(R u37 Z2294 37),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z804,Z3979,Z804,Z804⟩,Z1589,(R u44 Z2442 44),Z3338⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3591,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1128 u82 82),Z4066,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u37 Z1874 37),Z2755⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3811,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u57 Z1250 57),Z4148,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u44 Z2119 44),(R Z2881 u64 64)⟩,⟨⟨Z702,Z3925,Z702,Z702⟩,Z1528,Z2343,(R u121 Z3149 121)⟩,⟨⟨Z879,Z3995,Z879,Z879⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z2499 57),Z3420⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3641,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z4086,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u37 Z1908 37),Z2776⟩,⟨⟨(R Z541 u73 73),Z3859,(R Z541 u73 73),(R Z541 u73 73)⟩,(R (R Z1339 u82 82) u122 122),(R u44 Z2171 44),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z742 71),Z3944,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1544,Z2368,Z3225⟩,⟨⟨Z940,Z4013,Z940,Z940⟩,(R Z1656 u128 128),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3510,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z4036,Z1004,Z1004⟩,Z1755,Z2651⟩,⟨⟨(R u71 Z369 71),Z3710,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1201,Z4110,Z1201,Z1201⟩,(R u101 (R u71 Z1999 71) 101),Z2807⟩,⟨⟨Z605,Z3895,Z605,Z605⟩,Z1393,(R u60 (R u44 Z2235 44) 60),(R u57 Z3011 57)⟩,⟨⟨Z790,Z3965,Z790,Z790⟩,Z1569,Z2411,Z3321⟩⟩,⟨⟨⟨Z152,Z3563,Z152,Z152⟩,⟨(R (R Z1072 u69 69) u81 81),Z4053,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z1831,(R u37 Z2703 37)⟩,⟨⟨Z457,Z3773,Z457,Z457⟩,⟨Z1224,Z4133,Z1224,Z1224⟩,Z2059,Z2843⟩,⟨⟨(R Z675 u30 30),Z3911,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1467,(R u101 Z2310 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z817 1),Z3983,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1594,Z2463,Z3353⟩⟩,⟨⟨⟨Z264,Z3613,Z264,Z264⟩,⟨(R u7 Z1137 7),Z4071,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 Z1885 37),Z2762⟩,⟨⟨Z503,Z3824,Z503,Z503⟩,⟨(R u121 Z1268 121),Z4153,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u44 Z2130 44),Z2888⟩,⟨⟨(R u7 Z710 7),Z3929,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1532,Z2347,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z883,Z4000,Z883,Z883⟩,Z1634,Z2542,Z3427⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3649,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),Z4091,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u37 Z1913 37),Z2781⟩,⟨⟨(R u44 Z553 44),Z3863,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1358,Z2183,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z749 71),Z3948,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1550,Z2374,(R Z3234 u64 64)⟩,⟨⟨Z952,Z4019,Z952,Z952⟩,(R u37 (R u1 Z1666 1) 37),Z2598,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3519,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4040,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,Z1765,(R u60 Z2656 60)⟩,⟨⟨(R u1 Z392 1),Z3742,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1206,Z4115,Z1206,Z1206⟩,Z2028,Z2815⟩,⟨⟨(R Z625 u5 5),Z3899,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1425,(R u60 (R u44 Z2240 44) 60),(R u57 Z3015 57)⟩,⟨⟨Z796,Z3969,Z796,Z796⟩,Z1580,Z2420,Z3325⟩⟩,⟨⟨⟨Z158,Z3569,Z158,Z158⟩,⟨Z1089,Z4057,Z1089,Z1089⟩,Z1848,(R u37 Z2716 37)⟩,⟨⟨Z462,Z3780,Z462,Z462⟩,⟨Z1228,Z4138,Z1228,Z1228⟩,(R u57 Z2076 57),Z2856⟩,⟨⟨Z685,Z3915,Z685,Z685⟩,Z1487,Z2325,(R u57 Z3118 57)⟩,⟨⟨Z865,Z3987,Z865,Z865⟩,Z1600,(R Z2483 u108 108),Z3384⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3617,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1146 7),Z4075,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u101 Z1891 101),Z2767⟩,⟨⟨Z514,Z3828,Z514,Z514⟩,⟨(R (R Z1309 u28 28) u30 30),Z4158,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,Z2150,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R u7 Z720 7),Z3935,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1536,Z2351,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z917,Z4004,Z917,Z917⟩,Z1640,Z2560,Z3439⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3663,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z4095,Z1184,Z1184⟩,(R u101 Z1934 101),Z2790⟩,⟨⟨Z575,Z3873,Z575,Z575⟩,(R Z1364 u28 28),Z2214,(R u121 Z2937 121)⟩,⟨⟨Z761,Z3952,Z761,Z761⟩,Z1555,Z2378,Z3253⟩,⟨⟨Z970,Z4023,Z970,Z970⟩,(R u101 (R u65 Z1692 65) 101),Z2616,Z3488⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
