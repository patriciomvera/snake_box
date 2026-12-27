import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2480546 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 129204361732267) (lf 4353854988144777674774) (lf 3277083)) (node (lf 1433735) (lf 12282388643) (lf 15101321377) (lf 100065759117336)) (node (lf 6715326495144419672198) (lf 1432179320012783646) (lf 15638241481) (lf 12886376500)) (node (lf 55528088969251) (lf 1679555) (lf 2023635) (lf 15034024008))) (node (node (lf 4630814725) (lf 1062946280693907620) (lf 5973385289) (lf 3195211)) (node (lf 7674638256168252833928) (lf 1098979476296319124) (lf 15772442787) (lf 12080873524)) (node (lf 102815008792731) (lf 1613893) (lf 7315497005) (lf 13893025846)) (node (lf 125905692565667) (lf 13758931085) (lf 974903) (lf 126458065109076))) (node (node (lf 1630343) (lf 1450033) (lf 1794139) (lf 11274616839)) (node (lf 99516071190675) (lf 9076626847213796245654) (lf 9003056068993060733092) (lf 98967321215016)) (node (lf 4228112407) (lf 7822338331541218279556) (lf 140203773485287) (lf 125356808634426)) (node (lf 56628540153895) (lf 15101206733) (lf 17114816699) (lf 56628540153895))) (node (node (lf 7379382255801213173892) (lf 11879653521) (lf 123159933780124) (lf 1105999)) (node (lf 30238247673875) (lf 4501275802401721630746) (lf 7047274597) (lf 100067101294636)) (node (lf 123705863938201) (lf 3837319128084159954952) (lf 974947) (lf 647235)) (node (lf 22542605918217) (lf 14698569875) (lf 3260675) (lf 22542605918217)))) (node (node (node (lf 1597573) (lf 1053937981860438178) (lf 8191327264458147414166) (lf 3309861)) (node (lf 3288473609) (lf 1482805) (lf 1013431976446263456) (lf 13087473688)) (node (lf 396334361072549908) (lf 12953518240) (lf 1925227) (lf 12080242740)) (node (lf 24741763391493) (lf 1925327) (lf 2056371) (lf 14227767375))) (node (node (lf 11074117765) (lf 1062946280693858444) (lf 123709622509781) (lf 3244383)) (node (lf 10403111059) (lf 1499191) (lf 55531981545509) (lf 1278019)) (node (lf 981886983952621714) (lf 55531042086981) (lf 15906676941) (lf 125356540198966)) (node (lf 99517145063557) (lf 647239) (lf 17114783975) (lf 126458199326806))) (node (node (lf 22541666230281) (lf 106114751783085) (lf 1794259) (lf 12080021511)) (node (lf 117110136283283) (lf 101717107974297) (lf 61029808365639) (lf 11274838056)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 16040960209) (lf 1597632)) (node (lf 100616656707747) (lf 14027399313) (lf 892989) (lf 100616656707747))) (node (node (lf 95118293049477) (lf 3959857203) (lf 1576312102422429726) (lf 14362402902)) (node (lf 47832447000599) (lf 102816283967642) (lf 7047274537) (lf 13087637548)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 1007699) (lf 14362001475)) (node (lf 468400752277372936) (lf 48384216547396) (lf 3211529) (lf 468400752277372936)))) (node (node (node (lf 1597587) (lf 33538393350181) (lf 9076798001593970114710) (lf 3244349)) (node (lf 10805715085) (lf 29140413874196) (lf 6778806307) (lf 116558433779736)) (node (lf 6789122479188201341064) (lf 565315) (lf 16040943787) (lf 15033860148)) (node (lf 55528088969221) (lf 5436448837) (lf 9224480056518695862450) (lf 1835215))) (node (node (lf 13221798021) (lf 7449468967) (lf 123709622509721) (lf 3285391)) (node (lf 46730922074131) (lf 531458844581576742) (lf 468429893160960036) (lf 1695900)) (node (lf 88521223348365) (lf 125907840344261) (lf 1067481769849749676) (lf 12482797626)) (node (lf 125906229502117) (lf 1695943) (lf 16577781943) (lf 2080992))) (node (node (lf 79791760533807327459983364) (lf 12953460911) (lf 15101288661) (lf 12482723847)) (node (lf 117108257235077) (lf 106115288703145) (lf 4353927054535982366758) (lf 13892911144)) (node (lf 1318945) (lf 7896134315035445444742) (lf 15638077617) (lf 14228652116)) (node (lf 127005875314855) (lf 5839167571) (lf 140204511772910) (lf 127005875314855))) (node (node (lf 647185) (lf 3691405347) (lf 140202833862815) (lf 15301927012)) (node (lf 100615582834835) (lf 1126002723126591642) (lf 57731139051561) (lf 116559775957036)) (node (lf 1335331) (lf 8560262142083443753096) (lf 679987) (lf 15301640259)) (node (lf 8560118009301034123428) (lf 14564368581) (lf 3244303) (lf 8560118009301034123428)))) (node (node (node (lf 1409359877) (lf 97318390292645) (lf 48934106603545) (lf 3211591)) (node (lf 11879456905) (lf 134702591025317) (lf 15772459235) (lf 126454038577176)) (node (lf 7969822190145161576584) (lf 1614019) (lf 7315742821) (lf 12886392886)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 134705476960436) (lf 2080975))) (node (node (lf 581639) (lf 11745452199) (lf 119311307448473) (lf 10200743943)) (node (lf 46732801155093) (lf 135802102669479) (lf 130307497435301) (lf 15302099044)) (node (lf 1302559) (lf 125907571875973) (lf 17114718443) (lf 13893058618)) (node (lf 30239321546787) (lf 44535388905489) (lf 1007707) (lf 30239321546787))) (node (node (lf 110511187435657) (lf 12953460909) (lf 15101239453) (lf 1597575)) (node (lf 117110136348821) (lf 864792845495992488) (lf 9076843046387410583718) (lf 125355600674856)) (node (lf 106113677910169) (lf 40136939708425) (lf 130857723101360) (lf 15436611686)) (node (lf 6715398561535624495238) (lf 14430150867) (lf 3162371) (lf 6715398561535624495238))) (node (node (lf 9961593105864873607174) (lf 12550840499) (lf 8265145767599913156766) (lf 10470227992)) (node (lf 118209782161559) (lf 4094074925) (lf 128108608659625) (lf 126455380754476)) (node (lf 8338730055520019054755) (lf 745551) (lf 2007267) (lf 2080963)) (node (lf 1400875) (lf 47834326425623) (lf 3178773) (lf 1400875))))) (node (node (node (node (lf 1106053) (lf 102815948431523) (lf 122610110881991) (lf 3178785)) (node (lf 1433759) (lf 12282388627) (lf 123710025113761) (lf 102264782405656)) (node (lf 7895918115861830975622) (lf 106115288670369) (lf 15638241449) (lf 12080144436)) (node (lf 29140078338083) (lf 1794253) (lf 2023603) (lf 125357748158536))) (node (node (lf 10000343173) (lf 8707655931444491223180) (lf 48933972287513) (lf 3244363)) (node (lf 1204243) (lf 9002839869819446395028) (lf 8634112179769926238370) (lf 12215091254)) (node (lf 102814874558611) (lf 46734412161093) (lf 15906726117) (lf 116560447045686)) (node (lf 125906229436579) (lf 1941709) (lf 7986798679) (lf 17047388244))) (node (node (lf 1122313) (lf 26941189365801) (lf 6376087579) (lf 11275395112)) (node (lf 117108257235091) (lf 1107986675685179542) (lf 9003074083391570215076) (lf 100066832859176)) (node (lf 6375596055) (lf 8412670172895966150788) (lf 140203773485231) (lf 126456320278586)) (node (lf 56628540137507) (lf 14027432081) (lf 16846250171) (lf 56628540137507))) (node (node (lf 95117487743109) (lf 12953460881) (lf 119860996178076) (lf 1695879)) (node (lf 47830433718291) (lf 4501284809600976371738) (lf 57731273498697) (lf 102266124582956)) (node (lf 106113677893777) (lf 114912455614661) (lf 974931) (lf 1597519)) (node (lf 26940786647049) (lf 8043744303020015894674) (lf 3293443) (lf 26940786647049)))) (node (node (node (lf 1204359) (lf 1053944579064422562) (lf 9076798002144061571222) (lf 3211559)) (node (lf 5435957257) (lf 33538661720085) (lf 1859683) (lf 109961363914776)) (node (lf 396330512580509704) (lf 12953452704) (lf 16040960235) (lf 13893009460)) (node (lf 55528357437477) (lf 1794243) (lf 1859795) (lf 14228774996))) (node (node (lf 13221601413) (lf 3288719399) (lf 119311441764553) (lf 3318163)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 59930162274341) (lf 1597596)) (node (lf 88521223397517) (lf 55531042021381) (lf 15906676909) (lf 126456051843126)) (node (lf 125906229469349) (lf 778319) (lf 17114783959) (lf 17047404630))) (node (node (lf 40134926016521) (lf 11879702701) (lf 2056411) (lf 12080701492)) (node (lf 86321931657349) (lf 106115288719529) (lf 4353927054535982596166) (lf 13087604776)) (node (lf 14966579355) (lf 98531217785703672605851654) (lf 16040960177) (lf 13423345736)) (node (lf 127004935774371) (lf 15101206673) (lf 8188166204) (lf 127004935774371))) (node (node (lf 112711552966797) (lf 3557187619) (lf 140202833862875) (lf 1835015)) (node (lf 47832446984211) (lf 137451504287914) (lf 57731273269289) (lf 109962706092076)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 1007667) (lf 14362894422)) (node (lf 468400752277356552) (lf 48384216547348) (lf 3227913) (lf 468400752277356552)))) (node (node (node (lf 1597603) (lf 59926672416805) (lf 1777753) (lf 3211583)) (node (lf 11879456909) (lf 270245118056103956) (lf 7181492323) (lf 117657945423896)) (node (lf 7969714099905612644488) (lf 581699) (lf 15772442795) (lf 125356405981236)) (node (lf 29140078338053) (lf 7315497029) (lf 16443547861) (lf 15301640271))) (node (node (lf 73735) (lf 7449600047) (lf 119311441666201) (lf 3252619)) (node (lf 46732801122323) (lf 531458844581576726) (lf 486444291670442020) (lf 14228357204)) (node (lf 10805813397) (lf 112713432342661) (lf 1957999) (lf 13087752250)) (node (lf 125905692565637) (lf 1827023) (lf 16577650871) (lf 17047519332))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 15101288605) (lf 12483354682)) (node (lf 117110136316053) (lf 106115288703129) (lf 9076870068535266394310) (lf 116559507521576)) (node (lf 158331889238032) (lf 8486430125394151096454) (lf 130857723298000) (lf 14362869846)) (node (lf 100617059360931) (lf 6107603027) (lf 140204511772894) (lf 100617059360931))) (node (node (lf 385055) (lf 3691405331) (lf 140202699612375) (lf 15436144742)) (node (lf 118207768879251) (lf 33539064504365) (lf 7047028777) (lf 117659287601196)) (node (lf 11208532131) (lf 647245) (lf 549504032302579762) (lf 15302418532)) (node (lf 8560118005452542083208) (lf 14295802005) (lf 3260687) (lf 8560118005452542083208)))) (node (node (node (lf 2483101701) (lf 97318390292621) (lf 5973401673) (lf 3227975)) (node (lf 14026940553) (lf 134702591025301) (lf 15369789603) (lf 17046896664)) (node (lf 7969822190145161560200) (lf 1630403) (lf 7315742765) (lf 13087719478)) (node (lf 88255274414894044026257412) (lf 14027432077) (lf 2023543) (lf 117661971955796))) (node (node (lf 1122439) (lf 16040452267) (lf 123709622395033) (lf 10201653272)) (node (lf 10182836929063844724740) (lf 828762948696850582) (lf 9003074085041039229124) (lf 15436316774)) (node (lf 2214846491) (lf 125908377247941) (lf 17114718439) (lf 116560715481146)) (node (lf 56627600613411) (lf 1513254010252525584) (lf 1007675) (lf 56627600613411))) (node (node (lf 110512261177481) (lf 11879686289) (lf 15101173917) (lf 13422362631)) (node (lf 117110136283269) (lf 833265998702641304) (lf 9076870068535266164902) (lf 126455112319016)) (node (lf 123705863954585) (lf 3837319128084159971396) (lf 130857454665904) (lf 2080960)) (node (lf 8486285992611741450374) (lf 14295916691) (lf 3195139) (lf 8486285992611741450374))) (node (node (lf 1187975) (lf 12148170915) (lf 9371954918371161129118) (lf 92369177608216)) (node (lf 118208171532435) (lf 1423171021246464044) (lf 15638257865) (lf 17047060524)) (node (lf 1351717) (lf 876623) (lf 2007219) (lf 13422420040)) (node (lf 32438747504683) (lf 4353854988144777773126) (lf 3277077) (lf 32438747504683))))) (node (node (node (node (lf 1204357) (lf 129204227498147) (lf 122609976533143) (lf 3244321)) (node (lf 927837191354318982) (lf 12550824099) (lf 15101272273) (lf 12886147096)) (node (lf 1253401) (lf 106115221553312) (lf 15638012073) (lf 13087703092)) (node (lf 55528357404707) (lf 1925325) (lf 2056419) (lf 126457259802696))) (node (node (lf 11074084997) (lf 1062946280693907596) (lf 5973385241) (lf 3342667)) (node (lf 1543675923) (lf 1098977826827436180) (lf 1876069) (lf 12483526714)) (node (lf 120409073885339) (lf 55531042054213) (lf 15906726061) (lf 117659958689846)) (node (lf 99517413531813) (lf 1679501) (lf 7986798647) (lf 15034138710))) (node (node (lf 22541666164741) (lf 26941055115281) (lf 549490837693284378) (lf 11543085063)) (node (lf 99516339626131) (lf 1107986125593821334) (lf 9003074085041038983332) (lf 102265856147496)) (node (lf 6375858207) (lf 1630279) (lf 140203773452463) (lf 17047175226)) (node (lf 88858040197222780681601030) (lf 15101206729) (lf 16846119099) (lf 88858040197222780681601030))) (node (node (lf 95118293082253) (lf 1466419) (lf 123159531061404) (lf 14228185172)) (node (lf 30238650343447) (lf 102816351084699) (lf 57731273498665) (lf 12886310956)) (node (lf 123705863938193) (lf 119311039013063) (lf 974899) (lf 14227767363)) (node (lf 468400752277372964) (lf 1744981) (lf 3326211) (lf 468400752277372964)))) (node (node (node (lf 1335431) (lf 1417261) (lf 9076770979996205891734) (lf 3211569)) (node (lf 3288604689) (lf 32988906012708) (lf 6913040483) (lf 10201194520)) (node (lf 396334361072549896) (lf 106115221553312) (lf 16846266603) (lf 116560312827956)) (node (lf 29139809902597) (lf 1925339) (lf 1859763) (lf 14362001487))) (node (node (lf 11074183301) (lf 4228259887) (lf 119311441764505) (lf 3342687)) (node (lf 1220629) (lf 34638307581975) (lf 486445941139456068) (lf 13423050824)) (node (lf 10805813403) (lf 97926681079912863791333380) (lf 15906480301) (lf 17047142454)) (node (lf 125905424130181) (lf 909391) (lf 17114783927) (lf 15302656100))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 1794203) (lf 12214255623)) (node (lf 99516339658901) (lf 106115288719513) (lf 4353927054535982596134) (lf 109962437656616)) (node (lf 14966579351) (lf 98531217821735768159698950) (lf 16040927409) (lf 1572943)) (node (lf 100617059377319) (lf 8265082710607389065360) (lf 140204578824415) (lf 100617059377319))) (node (node (lf 918820095555379332) (lf 3557187603) (lf 140202833862871) (lf 1835143)) (node (lf 47832447049751) (lf 137451504287898) (lf 7047258185) (lf 11543371820)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 811091) (lf 1835075)) (node (lf 101716168335525) (lf 396363501956268052) (lf 3162383) (lf 101716168335525)))) (node (node (node (lf 873787397950718084) (lf 59927477755949) (lf 48934106603593) (lf 3244351)) (node (lf 14026940557) (lf 32988905898004) (lf 6913024035) (lf 15033630744)) (node (lf 7969822190145161576596) (lf 680003) (lf 9224444023324234498218) (lf 17047126068)) (node (lf 55528894341157) (lf 14027432133) (lf 16443547829) (lf 15302516836))) (node (node (lf 188423) (lf 11879702699) (lf 123709622493385) (lf 3187075)) (node (lf 29138736029701) (lf 531454995955236886) (lf 486445941139210276) (lf 14362574934)) (node (lf 10537312397) (lf 125908377215173) (lf 1648378493627121710) (lf 109963645616186)) (node (lf 125906229436549) (lf 1958095) (lf 2056315) (lf 17047535718))) (node (node (lf 110512261111941) (lf 11879686313) (lf 14698586269) (lf 1572871)) (node (lf 99516339626117) (lf 101716973658265) (lf 9076870068535266394278) (lf 117659019165736)) (node (lf 106113677910173) (lf 8486466157489704943750) (lf 130857723297968) (lf 1835200)) (node (lf 127005875298467) (lf 5704933395) (lf 140204511707358) (lf 127005875298467))) (node (node (lf 647199) (lf 3959840787) (lf 140202699612319) (lf 2080775)) (node (lf 100615985504407) (lf 4094124085) (lf 15638257893) (lf 15033794604)) (node (lf 11476983971) (lf 745549) (lf 2023669) (lf 15436636262)) (node (lf 8560118009301034123400) (lf 9002984002601856041108) (lf 3293455) (lf 8560118009301034123400)))) (node (node (node (lf 2483200005) (lf 95119232770189) (lf 48934106505241) (lf 3260743)) (node (lf 14027071633) (lf 828761849185206420) (lf 15772475619) (lf 11275567144)) (node (lf 1270046982769172498) (lf 1728707) (lf 7315693645) (lf 109963377180726)) (node (lf 99517145063587) (lf 1679557) (lf 974951) (lf 15034122324))) (node (node (lf 1237127) (lf 16040452263) (lf 977398781112287384) (lf 1277959)) (node (lf 10182981044251920580612) (lf 1107986675685277862) (lf 9003074085041039229092) (lf 2080924)) (node (lf 4228128799) (lf 125908377182341) (lf 16040911023) (lf 117660227125306)) (node (lf 30239724216359) (lf 123709085556937) (lf 17114816747) (lf 30239724216359))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 14295867549) (lf 13422878792)) (node (lf 6641530511650192507012) (lf 864792845495894168) (lf 9076870067985174806694) (lf 17047027752)) (node (lf 123708011454623) (lf 3837319124235667931144) (lf 129757943038128) (lf 13422362691)) (node (lf 8486322024707295297670) (lf 14698602707) (lf 3227907) (lf 8486322024707295297670))) (node (node (lf 1302673) (lf 12148170899) (lf 15101321433) (lf 94568200896536)) (node (lf 118209782145171) (lf 34638576148527) (lf 15638257833) (lf 100067638165556)) (node (lf 24741763391523) (lf 12175328519692063703106) (lf 2056439) (lf 116561655005256)) (node (lf 96218878664867) (lf 4353854988144777773078) (lf 3277079) (lf 96218878664867))))) (node (node (node (node (lf 1335429) (lf 129205167038635) (lf 9076798002144061571270) (lf 3178789)) (node (lf 1187857) (lf 12550824083) (lf 15101206689) (lf 10201096216)) (node (lf 13745439023113) (lf 12953518256) (lf 1049465172316979368) (lf 109963242962996)) (node (lf 29140078370853) (lf 1794255) (lf 2056403) (lf 17047289928))) (node (node (lf 13221568645) (lf 1062944631225090188) (lf 5973286937) (lf 3178833)) (node (lf 10134659219) (lf 1098979476296204436) (lf 59930162520133) (lf 1573020)) (node (lf 981871590655615122) (lf 55530236715013) (lf 130307900350637) (lf 15033876534)) (node (lf 125905692598437) (lf 663631) (lf 7986667575) (lf 125358687682646))) (node (node (lf 40134925950981) (lf 1369121227842879504) (lf 1827035) (lf 11543830572)) (node (lf 117108525670547) (lf 106115288719541) (lf 1892455) (lf 12886278184)) (node (lf 10805829783) (lf 56630687899719) (lf 16040960233) (lf 1572931)) (node (lf 96218610196643) (lf 123709085524113) (lf 1007677) (lf 96218610196643))) (node (node (lf 112711552868493) (lf 3691421747) (lf 1826911) (lf 14362001415)) (node (lf 47830836387863) (lf 138001260044443) (lf 7047274569) (lf 11543273516)) (node (lf 123708011454621) (lf 128107668906183) (lf 1007715) (lf 14228676692)) (node (lf 468396903785332744) (lf 46734814781461) (lf 3350935) (lf 468396903785332744)))) (node (node (node (lf 1335443) (lf 59926403964965) (lf 9076798002144061472918) (lf 3309873)) (node (lf 5436219409) (lf 32988906012692) (lf 7181475939) (lf 13892780056)) (node (lf 396334361072533512) (lf 106115221553312) (lf 16040943843) (lf 117659824472116)) (node (lf 55528894308389) (lf 1053962173398220994) (lf 1728691) (lf 1835087))) (node (node (lf 13221666949) (lf 7449485359) (lf 123709622509769) (lf 3211631)) (node (lf 29138736029715) (lf 279253416822489110) (lf 486445941139456036) (lf 1278031)) (node (lf 86322065875085) (lf 97926681115943859833552900) (lf 130307497500845) (lf 12886425658)) (node (lf 99517413499013) (lf 1712335) (lf 16577781975) (lf 15436873830))) (node (node (lf 79790579942186610048679940) (lf 11879702697) (lf 14967070875) (lf 12214919222)) (node (lf 99516071190661) (lf 101717107875993) (lf 4353900032388126785574) (lf 11274936360)) (node (lf 999887088878043286) (lf 127008023060679) (lf 15906709681) (lf 1695936)) (node (lf 127005338443943) (lf 1728595) (lf 1148555360443678942) (lf 127005338443943))) (node (node (lf 918828891648401540) (lf 3959873587) (lf 123710025162911) (lf 15301640199)) (node (lf 84023517438318590189256710) (lf 137451504222362) (lf 7047258153) (lf 13892943916)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 811059) (lf 1835203)) (node (lf 128105521160357) (lf 48384216432660) (lf 3211535) (lf 128105521160357)))) (node (node (node (lf 1089541) (lf 59927477723173) (lf 5973401685) (lf 3342661)) (node (lf 10805715081) (lf 101716973740197) (lf 15504023779) (lf 125354526933016)) (node (lf 7969822186296669536392) (lf 811075) (lf 1941613) (lf 102266795671606)) (node (lf 55528894275589) (lf 1712333) (lf 16443416757) (lf 2080847))) (node (node (lf 319495) (lf 11879702695) (lf 123709622493337) (lf 3219847)) (node (lf 46730922074117) (lf 531458844581478422) (lf 128108474425541) (lf 1835164)) (node (lf 720662262378037388) (lf 117111478853765) (lf 16040943847) (lf 12482895930)) (node (lf 1368103) (lf 1712209) (lf 1007723) (lf 1368103))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 15101239501) (lf 1572999)) (node (lf 117108525670533) (lf 106115288604825) (lf 8781695141208057757862) (lf 15033761832)) (node (lf 123705863954589) (lf 1646665) (lf 1071986469257216176) (lf 15302393956)) (node (lf 127005875364007) (lf 5839151123) (lf 140204243271902) (lf 127005875364007))) (node (node (lf 647215) (lf 12282405043) (lf 140202699579551) (lf 2080903)) (node (lf 118208171548823) (lf 4094124077) (lf 128108608659657) (lf 125355869110316)) (node (lf 15235113123) (lf 876621) (lf 2056437) (lf 2080835)) (node (lf 8560118009301034107016) (lf 1761367) (lf 3326223) (lf 8560118009301034107016)))) (node (node (node (lf 4630683653) (lf 792728653582860428) (lf 5973401625) (lf 3342663)) (node (lf 14027202705) (lf 1098979476296319140) (lf 15504007331) (lf 11544002604)) (node (lf 1270064574955216914) (lf 1859779) (lf 7315693613) (lf 12214460470)) (node (lf 99517413499043) (lf 15906480325) (lf 974935) (lf 125358553464916))) (node (node (lf 1368199) (lf 1071953480082866342) (lf 1008925627905540248) (lf 1278087)) (node (lf 86321931657363) (lf 1107986675685277846) (lf 8707908163813707907236) (lf 94569274638376)) (node (lf 2080595991) (lf 8412670172896167502018) (lf 17114718383) (lf 15033909306)) (node (lf 56628003282983) (lf 14027432137) (lf 17114816731) (lf 56628003282983))) (node (node (lf 6198790635083801870468) (lf 12953460905) (lf 123159933780172) (lf 647175)) (node (lf 1237015) (lf 4501284810151336230954) (lf 1908841) (lf 98967589650476)) (node (lf 106113677893785) (lf 3837319128084159971336) (lf 1007735) (lf 13423370312)) (node (lf 1384489) (lf 14430134419) (lf 3252619) (lf 1384489))) (node (node (lf 1302663) (lf 12550856883) (lf 15101321425) (lf 98966247473176)) (node (lf 118209782210711) (lf 34638576148511) (lf 128108608430249) (lf 102266661453876)) (node (lf 29139809902627) (lf 1695949) (lf 2023651) (lf 117661166649416)) (node (lf 102816082665643) (lf 4353827965996922093590) (lf 3244315) (lf 102816082665643))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ede3d2841b0f01 0x704266856f0561 0x1cec19283e88f73 0xc2a3ddc7350e82) (w 0x16fc1c747bd82ce 0xb5c18747bf8b7a 0x42f385e48f83 0x1f0e28b85ca8bcb)) (q (w 0xdf42ee86330c45 0x99c14747c58002 0x17762ef85dc8f8f 0x18dc2f745df8002) (w 0x1f2600080790bb6 0x12343e5c18b095d 0x1f3e134828e8f9b 0x1ee23e8c18f0519))) (q (q (w 0x6c425e47b98b4a 0x70415847d38a56 0x1f5e229838e8fab 0x1f660ae816f0109) (w 0x7723edc2590615 0x65414641dd82ea 0x61c14647dd85f2 0x1e42f385f68fbf)) (q (w 0x25e04b830e8bcf 0x1694266856f0569 0x1f8606c82a48bef 0x1f8e0f2817b0979) (w 0x1f96120854d0a96 0x2123c2c4e90f09 0xf6420347e782d6 0x1fae20f877e8fd3)))) (q (q (q (w 0x13323f6c45b0fad 0xa0c00a47ef8382 0x9f406482a08fe3 0x1fd61ec840c8fe7) (w 0xdf42f786370c41 0x52c09347f780f2 0xb4c16a86c68ff3 0x1b1c0b686d68ff7)) (q (w 0x1ffe28087128ffb 0x20063ab816d0f59 0x200e39986530029 0x52055c3db0155) (w 0x1e2c04248058186 0x1d9c00a48078cca 0x95412f86e48ecf 0x202e06082a09013))) (q (q (w 0xd3c26c480d84fa 0x20462d5840a901f 0x14ac12c83c50ab9 0x105c1e883ec9027) (w 0x126c40283f4902b 0x44a402c5930b16 0x9ec14f411382da 0x20660ce829e902f)) (q (w 0xb0a40dc24d0109 0x734161c2bb0b06 0x207e1338290903b 0x12c2410c5ad0ba1) (w 0x1302411c48d09c2 0x52412c593066a 0x18c430e48278392 0x20a629f80848c3b))))) (q (q (q (q (w 0xa7a415c5ad057d 0x125c25d482d833e 0xa1c1428014905f 0x20ce12781f49063) (w 0x21241ac20305e1 0xa043f848378242 0x11b42d585d28fe3 0x20ee12f83049073)) (q (w 0x12f2310c62106f9 0xcd425d483d8936 0x21060b3830c907f 0x1d5241bc1ff106d) (w 0x156a0b0c15f02c2 0xd6a421c53f049e 0xff2045c35d0116 0x113c23d484587a2))) (q (q (w 0xbd414948478296 0x1234257429384d2 0x98c12880849093 0x134c2c285d09097) (w 0x34606883f4909b 0x213e29184990975 0x134a127c24f0109 0x175a428c537093a)) (q (w 0x16a42ad884b08e2 0x11b41a848538a76 0x16a43df84d30b9e 0xcf426048558a76) (w 0x13020d6c593035a 0x215e24b833509ee 0x2f42ec86350bf1 0xbe414640bd8002)))) (q (q (q (w 0x216605c82948bf3 0x174c18684711095 0x5b416685ad0b82 0x18fc35386bd0d6e) (w 0x13ac0f3485b8d62 0x7040f2485d8382 0xdc15a485f89ca 0x15ec1534861806a)) (q (w 0x16943ea429d853a 0xd3c27b84d8854f 0x1f9a3eac4970b5e 0x9a43ef47e782b6) (w 0x159c25742f385e6 0x109c08548638b96 0x5240944865809a 0x6f417e82b090cf))) (q (q (w 0x21ae035822890d3 0x130a436c18903d5 0x72415e486f8676 0x21c627c84bc8393) (w 0x43a439c59d0f69 0x21de2118875809a 0x21e6258856d07d9 0x12b2433c0a910cd)) (q (w 0xf441f4487b891a 0x188e311837c90fb 0x12f243fc5a10e59 0x6c4152488189ea) (w 0x6ac168829e9107 0xcc428084ba910b 0x221e1e883ea8663 0x89a444c1d10579)))))) (q (q (q (q (q (w 0x52c094488b80d6 0x223624684ca8253 0x2122f7c5ef00f1 0xaca447c2570492) (w 0x7a2448c0e90b4e 0x15c41f54893836e 0x21ea44bc291112b 0xbd43e7487b864a)) (q (w 0x22660c7881e8f9f 0x226e07280e10f91 0x221244ec2670bf1 0x12543e248858b2a) (w 0x15ac2e544938926 0x22862be82bc913f 0xfd2451c0b9021d 0x22962cb82a30b1e))) (q (q (w 0x165c1fa858f0549 0x22a613382b4914f 0xdf2455c2790549 0xb4414e437d8c4a) (w 0x1b61d2806c8c4b 0x174240ec2cb1039 0x14ec26948ad8b12 0xd141fd48af8b52)) (q (w 0x17ae31985ea9163 0x2459c0e10215 0x13522ecc6350bb2 0x15d42bc81cf0a7a) (w 0x8262888208916b 0x109405c8895051d 0x1ccc3df451185f2 0x194c04248b78b82)))) (q (q (q (w 0x22ee24b88ae9173 0x1186232838308c1 0xf94230815f1075 0x974187446585ae) (w 0x22fe0af8308917b 0xf32460c3e508c2 0x15542ac8501072e 0x1c9a461c0850a7e)) (q (w 0x61c46082cd113a 0x1d5434a84650dae 0xe2c22f44658a22 0xf441ff43818702) (w 0x13142bc84be9183 0xed41d7855a897f 0x231616b883a898b 0x12f423f85750b9d))) (q (q (w 0x140c29184990aa6 0x22743ee817b0eae 0xe3c29c87bf04ce 0x1d3c3a4845b08a6) (w 0x231e38c86a708ca 0x14e41c784530cf1 0x1a243df85d51193 0x121c1e0847f0f82)) (q (w 0x1752465c25f075e 0x1a5a2eac5d70afa 0x175e281828d032a 0x23361d18539071d) (w 0x15742ad83a31191 0x1a3c34082670bae 0x232c12f82f90d12 0x15e02b80a08baf))))) (q (q (q (q (w 0x97c2eb816d0f81 0x175e2328511118e 0x11b423886690109 0x104c20b84890766) (w 0xf401d8118918f 0x12241d98471010a 0x102c2c782be9193 0x105c3a9846d01f2)) (q (w 0x232e16785ad0826 0x2b407c88870ea5 0x209a467c11b0232 0x1fc415f82bd01e2) (w 0x14e16785ad00a6 0x162404280f5057d 0x16b42ea85d30a7e 0x209e3df85d28fe3))) (q (q (w 0x1fc41308057074a 0x16b4467848508fa 0x1d3c32b8053059e 0x5ac3f840538e92) (w 0x1d3c16780530902 0x20ea029c8cb0cae 0x14e167805302da 0xc3402bc25d1035)) (q (w 0xc2212ec48108e2 0x162415e81cd0fb2 0x1a3c165825d0ba6 0x16b402986850c76) (w 0x14e23285110bae 0x976238884b0615 0xb3e347863b0902 0x174c2e082f30d05)))) (q (q (q (w 0x1444342867b059e 0xb3e2d6805308ca 0x5b4242c2cd0611 0x1704179872e8baf) (w 0x1a9a347c0530d8e 0x1d2429c838f08b6 0x174c2e884470e9e 0xb3c2eb868f0b5a)) (q (w 0x99c14642cf88ca 0x1c64347c1870baf 0xb3c02982f90d8e 0xec020836e8fe3) (w 0x10ec24484711096 0x11c42ea481b82da 0x1b32465c84b1077 0xc6c1b447858f0a))) (q (q (w 0x139c36d48cf8632 0x1a723c2c78509e6 0xe3a468c6cb0fda 0x1704176812508b6) (w 0x1c5c132871b0d46 0x61c17987df113a 0x14e4469c2f911a2 0x11fc2ea48d5876a)) (q (w 0x148c46cc55311af 0x1f7436888d10db2 0x236246dc2f90fbe 0x236c2b585cb0a2e) (w 0x48442548d985f2 0x1c5c13282ed0616 0x234c17987df0b7a 0x1c8432786c30d46))))))) (q (q (q (q (q (q (w 0x212c2ac48d385f2 0x175446dc47f08e2 0x190c468852311bb 0x237e17c87df0da2) (w 0x99c340816d11a5 0x235446c850711be 0x214c1e0885491a7 0x22bc01f831b0762)) (q (w 0x16a427a849709aa 0x235c42948558a76 0x10426d48d58a76 0x14c42a948d9807e) (w 0x23541bf83af0712 0xe2629d85a911b2 0x237e0ca81870db1 0x1ca428f889f0519))) (q (q (w 0x234c42a88df113a 0xec4457485585f2 0x23641c488d5092e 0xe262d4853b09f6) (w 0xed61da83b30ba9 0x156c2ae84471199 0x140421d881b0912 0x1b4433d86cb0ffa)) (q (w 0x1ff61e2818711be 0x5b421d825d0911 0x99c34087210c9e 0x21541e287fd0bf2) (w 0x1fc416780530a22 0xe5c413405388ca 0x9762d5846d0912 0xb3e2248447080d)))) (q (q (q (w 0x11260af816d08c1 0x15741d1850b071d 0x121439644658ab6 0xbe40c3828d04ce) (w 0x1b722fcc7b102da 0x1a6c0b685f9118a 0x114c23245f98f62 0x14c2fc875a8fe3)) (q (w 0x114c35340538a22 0x20241e284650a23 0x1d3c3a480530eaa 0x3cc20545f98a0a) (w 0x15b41f384b08ffb 0x1d5c0c782909037 0x217a413c2670a02 0x14441c74855831e))) (q (q (w 0xa440bd84bf073a 0x14ec3ac88550eae 0x15742a982410a72 0x1d243ad83c5104e) (w 0x1f5a288c2670e9e 0x14441d186a70a4a 0x14c372874f0e92 0x92c46445118eaa)) (q (w 0x149429c80590ab2 0x10ec1e2838f0236 0x5843ad845b08a6 0x1a143a787490eaa) (w 0x144405680b90d4e 0x145202cc0530dca 0x105c1f44511840a 0x37c15a47d787a2))))) (q (q (q (q (w 0x1b1c16c8058904f 0x16614487190bf2 0x1ec446181550615 0x204c1e484610cda) (w 0x14ac280855d098a 0x1f4216cc3e504b2 0x14fc2ea45f984ce 0x120442ac7d90fa3)) (q (w 0x976217825c9187 0x63c2fc85c91091 0x13ec36a87a90b93 0x1ad2464c4df0a0a) (w 0x1fc61e288c90fe2 0x14e4464c5250ab1 0x12342e38572919b 0x116c46886bb0bf2))) (q (q (w 0x11941c7850509f6 0x171e1e282670b42 0x114c244843b0cf1 0x221c05c85c7088e) (w 0xf1412e87f107a2 0x1ef435545c79186 0x9641e288cd0b8e 0x122421d82da8b8f)) (q (w 0x1ac42828167061e 0xf1412c83b3098a 0x19643f6863e8fe3 0x233414487f10b8e) (w 0x1ae22e3c259078a 0x171c3b987950fda 0x9641e288cd05b2 0x230c12e86b48b8f)))) (q (q (q (w 0x9641e288cd0fda 0x18ec22488c684bb 0x10941f2807b0102 0x1224236876a8f2b) (w 0x1e541e288c304ba 0xf142e38413082e 0x1ef212ec2890fe2 0x97435e85c784b2)) (q (w 0x156c29d87ae84bb 0xc2a3cac4df09c2 0x1a5445187f182a2 0x1b5c1b582d70086) (w 0x12b40c783450642 0xc1c24688490996 0x145c299853b0f5e 0x9643ca855d0ab6))) (q (q (w 0x1b5c2e487ae9147 0x1684451850509f6 0x172612c87b10f2a 0x1e5622584470ba5) (w 0x1a54224c4490615 0x1eb412c85c9084a 0x20a216cc3e505b2 0x111c18585d502aa)) (q (w 0xb641cb83c908be 0x118433687910f62 0x1641f2825904ba 0x1bdc0c7884884bb) (w 0x141428085170d7e 0x1ba4232855909be 0x1fb429c88cb0dde 0x1bbc32386e908a6)))))) (q (q (q (q (q (w 0xe2437c869f078a 0x14c12e86fb0dea 0x1fb4351425d80b2 0x1c9c12c83c5119a) (w 0x1b84396871b0e42 0x16602c805304ba 0x97627d853b0ab5 0xb6639987ed0d49)) (q (w 0x11921a1c3190685 0x16843924389919e 0xe1c22f44658b3e 0x113417645c986fe) (w 0x1a441846f98896 0x113622686f9026e 0xe9409b88370449 0xe04230844d08be))) (q (q (w 0x99c15346f98b92 0x1be41d1845e8e4b 0xe061c08461089a 0xba222fc4250d29) (w 0x7fc174c2ef0b12 0x4b40aa808505df 0xe0623085c90702 0x17ca2e4c53b1099)) (q (w 0xe1c23145f38c62 0x1604207437f86fe 0x15042e843878812 0x14ac0d384be8813) (w 0x17b431a8602881f 0x14ec2aa446380f2 0x180e29584be8b03 0xe02224c2590891)))) (q (q (q (w 0x118418581630266 0xe063e7873e8267 0x112434a80b90266 0xf943aa866d04b2) (w 0xa1410485d08267 0x48417482ed0b06 0x11262e082511096 0x4ce02981330de9)) (q (w 0x118629c88d71199 0x96c125883b0109 0x1d243f6853908c2 0x1d6c35386570e9e) (w 0x16ec3dd44618266 0x1f6a37cc5cb0ad2 0x18fc1f2837f1186 0x4cc23085c70d7a))) (q (q (w 0x1126224830a86ff 0x1bbc0b386470df6 0x14c1bf86e50266 0x145c29186f888c3) (w 0xbd437d853911ba 0x1b941f284610dc6 0x16437584210c8e 0xdfc37786e90fda)) (q (w 0xdfc34f813300a6 0x2e444b405980a6 0xe5c1d185588267 0x171e29c85d088c3) (w 0x46a37cc5ad0f7e 0x1ce445c473380ba 0x1eee07c83868f23 0xb123dfc5890579))))) (q (q (q (q (w 0xf401f86770b5a 0x4ce21281329053 0xe961d183a50449 0x20c62d980ff057d) (w 0x20de20b84250d25 0x1bec22d86f90fd9 0x1a7c37786e90dea 0x14c02c837f0df3)) (q (w 0x42ee85fe80a7 0x8140bc4059823e 0xdfe2e182ea823f 0x92e12d824b0109) (w 0x8922eec56f095d 0x161426a45ff8a5a 0x213605c828e8fdb 0xd6a44bc3250969))) (q (q (w 0x81411048a3864a 0x231e0e081e69173 0x2467c32506b9 0x73c11f45db8bb6) (w 0x15fc2ba84c291a3 0x235607482b491a7 0xff22f9c5f300f1 0x134a46bc3d101d2)) (q (w 0x1cd246cc5af069e 0x133246ec74309ce 0xecc42348df891a 0x82611d8208908f) (w 0xd421a9c31b06a5 0xc6c1aa43518636 0x11e61d9847886ab 0xcfa251c31f0945)))) (q (q (q (w 0xc741f1433f8632 0x11ee1d9847a87c7 0x76a0ecc03f03b1 0x8e40ee41db807e) (w 0x40601e810083bb 0xf32081c03d0205 0xec03043af875e 0x17e01d805e80c3)) (q (w 0x1fca1a0c3190681 0x164c42b43cd8b2e 0x215e27e88b48fe7 0x3ba3e9c5950fa5) (w 0xe9c1dd40ef806a 0xd2601c83488777 0xd321a5c0390695 0xcc027434d8072))) (q (q (w 0x1460198050809f 0x11a2197c311065d 0xc4419644698756 0x14d61d68534865b) (w 0x204a01bc0370389 0x138442441c58a02 0x21262c188ac9027 0x235a16cc73905b1)) (q (w 0x13943e648ad8832 0x201618f88048f9b 0x124a443c417110d 0xd444d4493862e) (w 0xe2626283889137 0x236a224c7db0891 0xe2c22643b38766 0x13162f08000889b)))))))) (q (q (q (q (q (q (q (w 0x1e2000c5e30001 0x17b403c45e18be2 0x1e62fa80788bc7 0x176a2f1c6350bc5) (w 0x18dc31045db8c6e 0x17c6319861a8bdb 0x2262c6310989 0x18ac03c40018c56)) (q (w 0xc7e18f801480f3 0x5218cc3190029 0xc6c00a431d863a 0xe2e1c580148637) (w 0x522fac7630029 0x1ba400a461b8ebe 0x18ae36580148c43 0x52318c7790029))) (q (q (w 0x1aac00a46338ee6 0x18de3ba80148c6b 0x52355c76b0029 0x1d2400a46cb8e0a) (w 0x1c1638d80148dd3 0x52344c6890029 0x441c740158ede 0x26004838e8023)) (q (w 0xe3a009c013071d 0xc4c1a4438f8cb2 0xd2e189834a8693 0xd221a6c3130699) (w 0xea41a543498752 0xd361d4834c8697 0xd421a9c3b106a5 0xec41aa43518762)))) (q (q (q (w 0x77601f81dc86ab 0x17d218dc0410635 0x198c1c743b18cc2 0x17d632e861a871f) (w 0x18aa30dc6470c41 0x19dc31846218c86 0x18c633886328c57 0x18da319c63f0c69)) (q (w 0x19a435546358ce6 0x18fe33287668c6f 0x1ba2323c64b0d95 0x193c38246598cae) (w 0x18ee31d86888cbb 0x22b200ac66d0029 0x4431f46618b4e 0x135c2bf84da8cc7))) (q (q (w 0x1a740c786b889af 0x15dc2c383f489b7 0x1a2614282f08ccb 0x1aae042812105d1) (w 0x1aaa365c5930985 0xbaa12bc24904ae 0x75431546ab8b82 0xa141c546e990e6)) (q (w 0x12642c8438b850e 0x16bc1a947058b26 0x1e0238dc3870816 0x1a4a3a4c695084e) (w 0x1a2a3afc41b084e 0x1e1a3afc75f0fd6 0x1a523b1c69b084e 0x4a3b3c7a5083e))))) (q (q (q (q (w 0x76a1bfc20306fe 0x15f42d882eb0406 0xaee13f82bb057e 0xaea2bec2530f81) (w 0xc14124888f01ea 0x1f22124c2cd0afa 0xaee3b6878f0cd6 0xc163d684ef0dad)) (q (w 0x15f62d4854109a5 0x7ec158855f05bd 0xd020fdc26f037a 0x157e26084bd073e) (w 0x1dae0dc817d03cd 0x7ea3b7c1b91135 0x6f43b741fb85fa 0x198e009866285fb))) (q (q (w 0x1dbe00980110c65 0x1dce00980111005 0x1dd600880130c35 0xa823bcc4f1119d) (w 0x20b23f5c27d018a 0x2432c480384f6 0x191a416c0130022 0x22b600980110012)) (q (w 0x1dd245ac3d507d5 0x12444d47758012 0x1dca467c10f0212 0x123426747738012) (w 0x235e2d281c109ca 0x236e2f085f10695 0x11ee07f847b080d 0x4c00480110cb9)))) (q (q (q (w 0xc941b048e18e42 0x2b406f810a91c7 0x1c2e38588ac91cb 0x22b624684e5095d) (w 0x1dba23dc47b0819 0x1d3c416476f8012 0x198e00486628e9f 0x79424581b709a9)) (q (w 0xf4c1f5482d895e 0x4c008862091cf 0x6bc14e48e98012 0x1b4636888e891d7) (w 0x43a231c46302a5 0x9dc16e48e9808a 0xa82476c2a5053a 0x133a477c277058e))) (q (q (w 0x1340f348f1892a 0x1bd40d887ac91e7 0x79400d81e891eb 0x67c43580128037) (w 0x9dc163829e91ef 0x23ee0c084ae91f3 0x211247ec2691099 0x9140f548458b3e)) (q (w 0x198e3c5866291ff 0x1e2e13b82c70579 0xbfc15949018b5a 0xbfe02688e28567) (w 0x792471c49b0985 0x21b2481c17d0372 0x21b648185df008a 0x1fda481c2c70611)))))) (q (q (q (q (q (w 0x19be3c987710cde 0x19323b8c49111f5 0x9f432e464d90c2 0x4f409d82e28cbb) (w 0x2186026835e8277 0x1adc06280d50029 0x2416213877c91f7 0xfa2483c04d06b9)) (q (w 0x234087490987a6 0x183e30782469217 0x21e2486c2f50e01 0x12d243cc32b0322) (w 0x177a487c29d02f6 0x173a248c6230922 0xaca488c5390b7a 0x21a2159c26f01ca))) (q (q (w 0x8bc0f2486984de 0xf542b949138462 0xedc17f427584ea 0x245624b87d285ff) (w 0x17d248bc3630aa5 0x186a48cc6ad01aa 0x9ec0d8891b836a 0x2476150829d04fa)) (q (w 0xfa248fc49b0fa5 0x248e25689218ada 0x1752492c32509e2 0x6c430149278806) (w 0x8f611e81d89253 0x226a3e5c51f0f95 0xad40f48189048a 0x16940e0885d0ed6)))) (q (q (q (w 0x249a495c04d09d6 0x1742493c8bb0a76 0x16940e084cd0a66 0x150e2a185d0925b) (w 0x162e2bc858b07e9 0x1fa22e3c5ad0b8d 0x162c260492f88da 0x176a498c593066a)) (q (w 0x1f22499c27104e6 0xc62071c0e701c6 0x93a3e4c2810506 0x48c176424f84c2) (w 0x18641a44261850e 0xf5426789358bb6 0xc622b1c56307a2 0x6ac3124937867a))) (q (q (w 0x9f413d89369273 0x12fa49bc2a3114a 0x185a49dc33d005a 0xc41a0493d8bca) (w 0x22b60c788ac8063 0x132a49fc49d0b21 0x37c1c349418ada 0x25161e883fa9287)) (q (w 0x402018c0310975 0x1034203814d014e 0x25260db84d0928f 0xb6011802d03e5) (w 0x2e437f82770541 0x534415494b815a 0x15342e885d50b12 0x1774146414d9096))))) (q (q (q (q (w 0x253e22b88b6929b 0x1dca29ac9130a69 0x2dc2ed49518a5a 0x255608589538162) (w 0x23024abc0ad021d 0x25662d280e9068e 0x256e28c81810f89 0xad24aec9330bdd)) (q (w 0x10741a383ff0ae2 0x1d0a4afc5a501d2 0x140c27e874110f6 0x544087496189be) (w 0x16b44a5814d061a 0xc324a5c7390ca6 0x11b4120885590aa 0x25640e0873d03d2))) (q (q (w 0x141c2ca894b0e2e 0x137c39c86530e86 0x1b14026842106ae 0x1cfc397874512c2) (w 0x1cfc42086a49297 0x252c29d88cb0e5e 0x1cbc3a287390ca6 0x53418648418e7e)) (q (w 0x99c0a887170b5a 0x1bfc05c884d10ee 0x194c4b086c51082 0x21063a2872f0e72) (w 0x249243bc7bd0d49 0x15a42e548cb8842 0x16d42b3892c8ad3 0x256439e85ab0b96)))) (q (q (q (w 0x232c3a084f50e86 0xb1c16887170d8a 0x108426f87450e5e 0x14c37f45b59082) (w 0x96443b45b58b6a 0x99c14681870dc6 0xb5c38b86ff0d8a 0xc3a37fc2cd05a6)) (q (w 0x16d434186ff02da 0x20ea2dac73f0e5e 0xb62420c84b0a9a 0x21de2ea82d98a72) (w 0x204c0df819101c5 0x1a0c42284cd0ee2 0x21418680870dfe 0x1cdc299853f0fb2))) (q (q (w 0x210426f86510e62 0x12342ce86530e72 0x23344a840e3882e 0x1f2c37146ff8e72) (w 0x1cf407185590dfe 0x119c238846b08da 0x141436284df10ee 0xf1412e8743091a)) (q (w 0x16d439a85010e82 0x1cfc39787451082 0x156a071c6530e72 0x1cfc1e282d985b2) (w 0x1cfa2dac0e30e8a 0x1b1216cc74505b2 0x134434181c105ae 0x237438b834712b2))))))) (q (q (q (q (q (q (w 0x166c2d6873d0e86 0x174c41c85330a76 0xf0445b88550baa 0x16d439a842105b2) (w 0x1cbc39f87390ca6 0x21ea16cc0e30e8a 0x16a43a0874311ba 0x14fc2aa85d10a46)) (q (w 0xf0404288b70ee6 0x1cd439c86530796 0x1c5e1a383fa8b6b 0x1cd42da88530e86) (w 0x11c423387390ca6 0xf4420b859f08d6 0x1b122dac46d0e7a 0x1384398c48d0f96))) (q (q (w 0x14a41b5874100b6 0x1dcc04286e3073e 0xd5429c853f0dfe 0x9742ad855d0e86) (w 0x11ac23685b5078a 0x1ce432982d908e2 0x38c3a2872f0e7e 0x132c2b385ca81c7)) (q (w 0x212c238887685b3 0x1ce432980e30b6b 0x38e3a2872f0e7e 0xd4c1e288c30911) (w 0x16ac23684290fd2 0x137c28287308ee3 0x1bfc1c487410dc6 0x11c41d9884b0a46)))) (q (q (q (w 0x230c3b984890a72 0x1cbc3a2845708a2 0x1cec21a86530e72 0xece39f83c501c6) (w 0x23742ce853305b1 0x1dc439e8735068e 0x1cfc3978745098e 0x1cec1d986530e72)) (q (w 0x17543a242d981c6 0x119c2b483fa8dff 0x106c2ce82d90dfe 0x1cf41d98735068e) (w 0x38c39d84c70ee2 0x1ce439f872f0e8a 0x253c2e842d98ca6 0x1d0c2d4853b0e72))) (q (q (w 0x1cfc071873b05b2 0x120c2ea40e38e8a 0xb663ec853f0ab2 0xc2a1d9c1c109a1) (w 0x1cbc329873905b2 0x1ce432985b50a2e 0x1cfc3a280e30e5e 0x14ec2d485d081c7)) (q (w 0x15a62c9883e85b3 0x22ea2dac46d0b9d 0x57c3e0465389ea 0x1cc62ba85d08dff) (w 0x125c3ea823d11b1 0x1d060aa80848e73 0x135212ac25510d5 0x7c23a1c537093a))))) (q (q (q (q (w 0x23623b8c25f05a2 0x1d023b9c537093a 0x13d448a474182c6 0x8bc11584cc8f83) (w 0x46c0a38116845f 0x16a42a285d0822f 0x16cc21687f4828f 0x123c248454581f2)) (q (w 0xfb42b684ac891f 0x9b4057829087db 0x165c3f04491831e 0x20fe29288b88fc3) (w 0x372420c1870d85 0x202a06ec0110012 0x205a405c27d05a6 0x1dba40bc5950346))) (q (q (w 0x2640f946b18d62 0xa0418d409983e2 0x9e01383428edf 0xd0e08a80230231) (w 0x214e23585bf0ba5 0x17420a4c1490205 0xd3c1b648558a7e 0x206613d881890ef)) (q (w 0x22de0ce81a90c55 0x52245cc39f0ab9 0xa040e440a98152 0x72628785908293) (w 0x7c60f8802503e9 0xb02287c1cd0579 0x40a45dc03d007e 0x17042e848cb8506)))) (q (q (q (w 0xe6404e83ae91b3 0xd0204ec5550ab6 0xc8426048dd805e 0xc241268740922b) (w 0x1840f9424d860e 0x20c404240998132 0xd4602083509063 0x2222492c32106b5)) (q (w 0x13fc407858d0afe 0xd9c205480f83a2 0x16c440743678822 0x22264a083fe901f) (w 0xbb4050812d024d 0x18c00280250432 0x4c008862a800b 0x65c25840638f32))) (q (q (w 0x115c00940a1864e 0x7044af412788a2 0x65e04d805e825b 0x2572178c20705e1) (w 0x76a193c049008a 0x24031492d82ea 0x1041a940638f32 0xd56020835486a7)) (q (w 0x15f2377c6ef0ee9 0x13ec3b9457d893a 0x1ba6374887e8ee7 0xcc23bac4171089) (w 0x165448e43318a52 0x220624b8880908b 0x143a2dac5ab0b69 0x138c43d450f8b5a)))))) (q (q (q (q (q (w 0x1ce627b873890f7 0x9522e4c5a90b91 0x10544ac42558a5a 0xdfe142837e923b) (w 0x24da23dc5b308f5 0x13d449349378b26 0x2506165824c924f 0x2222407c2cb101d)) (q (w 0xcc19348898b46 0xc9e2b685628067 0xc9a0a6c5ad0299 0x162c25d4315862a) (w 0x14dc28a43278b26 0xad22b1c2070a4a 0x252e13385a50382 0x127c410814703b1))) (q (q (w 0x16a426b84d30b0a 0x254627287ca929f 0x12f23fec3df0ff9 0x170c34449598a46) (w 0xa4e05682928d13 0x2576229845b11c1 0x19724afc5850ba5 0x14ec2ea465d84f6)) (q (w 0x258e17b85ca92c3 0x20ea4b2c7bd0e4d 0x212c396883b8a72 0x1c84393895d12ca) (w 0x14e42ea47218c9e 0x25960d182a492bb 0x259e192842107d9 0x15524b4c1b10fc1)))) (q (q (q (w 0x21521ccc55b0732 0x162442a496b8b82 0x25be0bd829c92db 0x21e245ac0b11169) (w 0x2e41f54879816e 0x17141c5883492e3 0x14bc009438b824a 0x14bc43748358a4e)) (q (w 0xdfa437c1a10a5f 0x34003838b00d6 0x15bc2b082b086ff 0x25d6236835092e7) (w 0xaba4bbc0530ea1 0xa72157c2b70aca 0x149400942b7819a 0x25e600680070716))) (q (q (w 0x4844bc824b0449 0x80c1bf80130d12 0x1e00680070716 0xba4090824b0bfd) (w 0x1c006820306fe 0x9cc07082b4800f 0xdfe1da87988407 0x1dc21c5c17b1025)) (q (w 0xad21dac5030356 0x63c0f345ff814a 0x1e662cb88ee8d13 0x694312497981b2) (w 0x2b40bd862492f7 0x25fe0e082ae92fb 0x22ae2ca81b11155 0x14602885eb0bc1))))) (q (q (q (q (w 0x17ae13b82c90541 0xa724c0c5870821 0xf6c18e4983819e 0x17aa4c2c1a3036a) (w 0x165444145eb819a 0x430481989107 0x6662f2861e8003 0x158e24e85c30ac5)) (q (w 0x21da304c2f90df5 0x21202ac0550666 0xdfc3ec408586fe 0x1f661bf87e68667) (w 0x92a3f3c37f1095 0xdfc224424b86fe 0x212e1bf88c28893 0x4a124c37f0491))) (q (q (w 0xdfc12b401386fe 0x21de1bf888e84af 0x22008c37f0021 0xdfc47b400986fe) (w 0x93e1bf824e911f 0x5323a0c37f0e81 0xdfc4a0414d86fe 0x20c61bf88309187)) (q (w 0x93206ec37f01b9 0xdfc093424d86fe 0x20d61bf8834824f 0x1a02bc37f00ad) (w 0x14ec26a400786fe 0x23de0b981d886ff 0x1eba4a0c1410219 0xb0a43dc7ad10f6)))) (q (q (q (w 0x2124c3c03d007e 0x174c2e884770a7e 0xf4020840c9313 0x17d600985f49317) (w 0x263629d84fb0aa5 0x1e824c7c1d50579 0x116435349918a76 0x16d24c9c75512ee)) (q (w 0x13ec4a749958a76 0xfd24a7c34f0a76 0x2082472c7f511ca 0x2431a49978a82) (w 0x20824ccc0110026 0x4c18c48218a76 0xcf419d838f0022 0x1ebc41087268677))) (q (q (w 0x266e3d885a10b3a 0x1304332817b0525 0x1e9439f84f5124e 0x17042bb85850b3e) (w 0x266c2de85bf0676 0xa4e2ce87af0f62 0x63c332c2f50519 0x26761db8558924f)) (q (w 0x15943d689270e7d 0xa4c3d8899b0b82 0x253c3d242938f3a 0x17041c049278f5e) (w 0xa4c3d880b91336 0x2400980148527 0x4c31b43818022 0x122231bc0090022))))))))) (q (q (q (q (q (q (q (q (w 0x14c3d1499b885e 0x267c22c86bc933f 0x3741fa49a18526 0x265e2de899681bb) (w 0x1ea44cb84570c6d 0x16742cd885308ca 0x11b44b049978b3e 0x167c4cb879a92c3)) (q (w 0x4418d87e8932f 0x115c21481270012 0x17542de8991024f 0x214c4cb846d1072) (w 0x2684029859d0b36 0x258436b82938526 0x16742cf86db0daa 0x1dba149c2930dba))) (q (q (w 0x25c03046db8506 0x13f412f81f503e2 0x203c16581d1020a 0x21cc43f82930eb6) (w 0xb12030c59f0f56 0x4941c0409784fe 0xaf42c4882083e3 0xa4c2cd81d10596)) (q (w 0x1c8639086a28edf 0x16843aa80610ede 0x16742cf87a88edf 0x203e12f83068f53) (w 0x168439589918596 0xa4c3aa876f0b3a 0x1704486872e8edf 0xc31a490d8512)))) (q (q (q (w 0x167c3a946358016 0x1d6c4868839132f 0x168438c48398ede 0x1fb63f685b4921b) (w 0x166c26a858505b1 0x135a4d0c53b09fe 0xd4426bc4fd0a76 0x114409349a19342)) (q (w 0x166c27e84d5093a 0x14ec3b7829303a2 0x7443b789a108da 0x1e6a093c75b0526) (w 0x12762cf8565109a 0x24123f6c4fd0fd9 0x1fb424e4905884a 0x14ec2cd82930ede))) (q (q (w 0x1d6c093829303a2 0x1c8a093c90d1072 0x21343d0449d909a 0x93c22883888f43) (w 0xd4c07f8505078a 0xf643f4898b0816 0x11b4149859b0852 0x1cac3b788730f52)) (q (w 0x1e84093859d0b42 0x159441c81270b3a 0xb2c3df85d2824f 0x11c446547a183a2) (w 0xb2c3d082c3057a 0xccc45e47bf83a2 0x1af2199c50f1062 0x11923f6c6771186))))) (q (q (q (q (w 0x1a8a3dfc59b0f7e 0x94c3de483988b2 0x1e8417c86e10d46 0x1e8441c47bd88da) (w 0x1dbc08287bf08da 0x166c149812700c2 0x1e843de849d0b42 0x15942cd87bf08da)) (q (w 0x1842d08293020a 0xcca24ec1270ede 0x174c0a485890c6a 0x1ea4395846d0596) (w 0x16742d08061093a 0x166c149876f024e 0x14cc23385d480c3 0x154c04f8554824f))) (q (q (w 0x5262de833a813f 0x26241e2816b0911 0xe1c1a9840b0b0e 0xa4e07c843108da) (w 0x18c2199c4550675 0x127600480110026 0x15962df84730b9d 0x5a60b481590109)) (q (w 0x1022318c4770109 0x3d441544098b7a 0x3d641087e70b12 0xb02068c33d01a1) (w 0x151406186db0dd2 0x1eac43f80f90b36 0xd0c08a899f0b3e 0x1eac3ad80f9059a)))) (q (q (q (w 0x21fc030869b0b3e 0xd0c21887b08687 0x18434d859f0f56 0x5a40eb82c28687) (w 0xd0c3ad8169859a 0x19dc2cf87ab01f2 0xd0e43f80610d36 0x34231ac0610d09)) (q (w 0x161c4ca40d18b26 0x1b6e23680f91022 0x1ba62de85bf0025 0x1d543a986db0e31) (w 0xd0c2d0859f0c6a 0x1d5421886848c6b 0x18d60308635132e 0x1c8236dc02f0981))) (q (q (w 0xc223b7c6350b42 0xb344c380f902d2 0x1e9403086950c6a 0x5a62d087270b3e) (w 0x261c0b680f50619 0x258434940f5859a 0x18d40b4876f01ea 0x3d61a1859f00c2)) (q (w 0xa4a0b4c6310ba5 0x3e423683870082 0x1ea421885a10e56 0x21cc2cd80610d32) (w 0x10607a859d0f5e 0x191a030c3a911b5 0x6d432c40cb8196 0x8e40ed40f58346)))))) (q (q (q (q (q (w 0x8a2149c2c505d6 0x5d417543438496 0xd1c3564631858a 0xa4e31882928c6b) (w 0xd0a11cc2391259 0x68c00a43438a56 0x6a400a4631836a 0x9fc14941a9833a)) (q (w 0xcd428083688527 0x1a6624689508c8f 0xa92025c04b06c1 0x188207ac59501ea) (w 0x1baa310c1b50346 0x12c2395c6f7064a 0x5ec258432b8656 0x134c0b9823c8edf))) (q (q (w 0x17ec05d423d89b2 0x6641a540bb898a 0x6460c8832a8333 0x250a195c1c111bd) (w 0x13a426885f7068a 0xbc400844d98382 0xe1a178c2870246 0x33c47545fb81ee)) (q (w 0x1ea6270888c8f43 0x1ef616a81a5056d 0xd2a3dfc1a90539 0x18aa408c8c10c32) (w 0xfd2410c0c1019e 0xcd44538839930a 0xcd441c87f290e7 0x22dc4c1862a9073)))) (q (q (q (w 0x223616a8819101a 0x229e06781b50539 0xb8a45ec4990979 0x13cc0f542e383f2) (w 0x3f420548cb809a 0x2dc47448db87be 0xae0158340816f 0x18821a0c1a31079)) (q (w 0x105438b46218356 0xc5c265441587a2 0x2fc065483d8626 0xb60168098817f) (w 0x26617885c30021 0x982065c04d03d1 0x9042aa42618b8a 0x4400485f485e3))) (q (q (w 0x17d628b85528b8b 0xa3a46fc59511d9 0x2ce059826d84da 0xada32ec2770cb9) (w 0x16a420442b785a6 0x25e2d680968813 0xd022b2c5ab0ac9 0x16cc46d43418b2a)) (q (w 0x2fe06680be91b7 0x182437c49b10dd 0x168c20a40398072 0x15627f805480c3) (w 0xcaa140c281131d 0x16b44c4432b89ca 0xc5e18b848e882b 0x12247c5931071))))) (q (q (q (q (w 0x164c437400580fa 0xa062d8828080fb 0x225a195c5a50655 0x169426c483989da) (w 0x161c1800489b3 0x157a1c1c3d30889 0x128a1e9c2a50db6 0x12b20bbc51302ee)) (q (w 0x13843c144458a3a 0xc943eb44a389ce 0x33c0da82a28a27 0x117422a80988db7) (w 0x225e24c895890df 0x31e06380d70029 0x1eba06bc52d0ab9 0x1e043d28727025a))) (q (q (w 0x36c064801491d3 0x178c31383ba91db 0x170e2e187048777 0xdf6290851b06f9) (w 0x1f8228dc27712d1 0x4b435d452184f2 0x24c22f1c6b50d46 0x26c02f80250046)) (q (w 0x9619a836d06d2 0x26e00580030c75 0x12f2313c5050ab5 0xe8401540318062) (w 0x12c44ad84ac8057 0xe0a18bc909062e 0x199c3fb43838b72 0x6d415243a18ed2)))) (q (q (q (w 0x199e2dc85728c77 0x2512382c44f0ff1 0x25143c647698b3e 0x1e341d047f78752) (w 0x1fe61d587f68743 0x35e1e1825b01ad 0x52e0a5844f08f1 0x96e0c584ef03c9)) (q (w 0x243629485010aa5 0x266a496c46700c1 0x1c2a498c3c508da 0x11d42e949438b7a) (w 0x16e02d836a88eb 0xd9e208836706a5 0xe3a1b5c76f0549 0x18aa3b7c45b08a6))) (q (q (w 0x24ba4a8c0d5018a 0x11cc19d492f8852 0x117422a838092b3 0x7460e884d692b7) (w 0xfd226bc5271179 0x14a42ae43338666 0x4f609e89408a4f 0x167c1a384e7099d)) (q (w 0x6ac28181f6917b 0x24fe2de893e83ef 0x1fcc0d181b50635 0x25862cb82a49283) (w 0x25a60da81a30639 0x1b1a4c1c5a90479 0x26163ab86e50316 0x1dd41fd80eb0331))))))) (q (q (q (q (q (q (w 0xdfa075c41707a2 0xdfe27e81998b52 0x892177c2ef0e81 0x22724c4c20704ae) (w 0x4b43cd498b830e 0x22240938400825b 0x13ac065412781d2 0x1244aa86188197)) (q (w 0x6f40a280390696 0xad444881b90382 0x3a41e883ff0cc2 0x6f620183508073) (w 0x1d5a1ffc5bb0ae5 0x100e36387590f9a 0x17422a1c5bd0a85 0x3ba0e4c5bd0392))) (q (q (w 0x3be15a82b10282 0x1032158c397075d 0x4a2206c3df01e6 0x125c4384129889e) (w 0x17427f81f2889f 0x13fe20b876883e7 0x24fa136c0af04d9 0x14042b448718b52)) (q (w 0x85410b88ca8ad3 0x139c1a38126842b 0x114406e41278b3a 0x85e41a88e281bb) (w 0x20d629185290011 0xafa332c2690cc9 0x2246164827701e2 0x258a4aac0db0539)))) (q (q (q (w 0x94418349638b76 0x265e2d585d0931f 0x257a425c84b1261 0x5141fe457f8afe) (w 0xf1421a864692bf 0x116c41d89989337 0x59c18587e708a6 0x19ce3da86bb0ce6)) (q (w 0x1eba355c2790d55 0x20e2339c7590ce6 0x99c3ee46bb8a3e 0x1ebe13482e08eb3) (w 0xbbc0ff812b0449 0x16ac0b4412b8e82 0x1ed616b830682d3 0x20ee184898f0e81))) (q (q (w 0xbb24c7c25f0615 0x3e00782850e0a 0xbac17482870e09 0x17442e9800f0412) (w 0x227c3ef400f8b82 0x4c10542098a3e 0x1e4404b8676850b 0xfc03f807b0102)) (q (w 0xb0a143c64f007a 0xb1c45d42c3859a 0xbae32780030cba 0x1976006884d0135) (w 0xfe01f803d0585 0x61c338852f0c35 0xe3c146817b031e 0x16342bd86430a72))))) (q (q (q (q (w 0x20a442982cb1092 0x201c336862b130e 0x9a417a803f0cba 0x2c32b82eb0c96) (w 0x1fc03d800d0006 0xfe143864f0102 0x193c01f85ad0ced 0x1ee30882fa807f)) (q (w 0x79a03fc04d118d 0x442040c1e50112 0xf432580bf05a6 0xee0af803b001a) (w 0x257201ec5df00f5 0x19a401f866108ce 0x26c2de85390b6a 0x116431f80530076))) (q (q (w 0x195c006800b0c56 0x2c00a80030ede 0x34319800d0006 0x265a001c0030016) (w 0x13d4339400b8b82 0xee2638352801b 0x19ca01fc4c706a9 0x14ec339407b892e)) (q (w 0x2fe26986728137 0x19ca088c4d50ce5 0x131c0ed428789ba 0x77626381dc83b7) (w 0x19ca161c4fb0ce5 0x16c433942eb89ee 0xd4e263850685f7 0x19ca1aac4f90ce5)))) (q (q (q (w 0x16bc339438f89fa 0x134e2d48672892f 0x19ca24fc49f0ce5 0x150433944d58a6e) (w 0x13d629e867289bb 0x19ca1a7c34f0ce5 0x72c33941d583aa 0x73e0e786728397)) (q (w 0x19ca0ebc1d70ce5 0x1fcc33944f78faa 0x13ee457867289f3 0x1e1212ec25d0ce5) (w 0x234433944fd898e 0x14be42b86728a0f 0x19ca29bc57d0ce5 0x1604339453b905a))) (q (q (w 0x150632986728a7b 0x19ca16cc2d90ce5 0x1d0c339457d9102 0x16a63b986728b03) (w 0x19ca2d7c7390ce5 0x1f0433945b18b92 0x51e0a386728b6b 0x8e22b1c5630ce5)) (q (w 0x1543394239898e 0x17264ca867280ab 0x19ca308c94f0ce5 0x20bc3394633931a) (w 0x102620486728c87 0x19ca325c4c710f5 0x8f433942818502 0xa4e2638292847b)))))) (q (q (q (q (q (w 0x19ca247c48f0ce5 0x131c2f1464f90a2 0x194e26388e88bc7 0xd9a0e8c1d10ce5) (w 0x6643394367898e 0x195e49f86728333 0x19ca1bfc37f0ce5 0x7cc339465d9282)) (q (w 0x100e263840283e7 0x19ca334c8710ce5 0x260c339444f889e 0x5de26381768cdb) (w 0x16e28283c900b5 0x2121e4c7210e31 0x7fc17382e5000a 0x48443b83a50452))) (q (q (w 0xc1cb83a300d2 0xb961a488f0800b 0xad401c85f11136 0x79c12180330bc2) (w 0x169427481c103ca 0xe960c5883885cf 0x2120ecc23703b1 0xc40240858006)) (q (w 0x169600187d8898f 0x92a338c0030fcd 0xc224424b8006 0x92600182488893) (w 0x95a339c0030e35 0xc18e42578006 0xc7e001831e863b 0x21da18cc0030631)))) (q (q (q (w 0xc49b46778006 0x93e001824e8e0b 0x1d0238dc0030f91 0xc0a647398006) (w 0x1d0600188c2829b 0x9323a1c0031061 0xc02b424d8006 0x1056001841480af)) (q (w 0xd0a226c0030899 0xc43943438006 0x123e001848e8edf 0x25a2177c00305dd) (w 0xc4c447738006 0x1e46001884a8f0b 0x5a2095c0030255 0xc41d41698006))) (q (q (w 0x79c10881e88007 0x8b404480508423 0x1c940a0885f0d12 0x7041338041056a) (w 0x1c9c3a086b680a3 0x1a2600380c68113 0x255223ac4750109 0x6a61e680150352)) (q (w 0x173a1e6c7eb0f7d 0x9dc36d47258136 0x33c31d46db8592 0x1c4406c86b6819f) (w 0xc1c0ac86708c77 0x1974064848e82b3 0x9ec13e80148cbb 0xbdc47586f48f7f))))) (q (q (q (q (w 0x1f2640188ec8f83 0x7ee13781fb1255 0x1f5629e83990a61 0x6623ecc45d0701) (w 0x1eb23f3c00d00f6 0xe641c047f38fba 0x1bd2401c5430a7e 0x99c3f948059316)) (q (w 0x213434a47f38dea 0x97c17c86b70dfe 0x1ada403c2670eaa 0x5ec44b882992b6) (w 0x1e742818593113a 0x20143f986d7100e 0x1d5404487f38dea 0x201639c84488113))) (q (q (w 0xbcc39f896b0d6e 0x1b5c3aa87b10b5a 0x1fcc39386f50112 0x1fce16988be8113) (w 0x201e3aa80890e22 0x14f425e823711ed 0xb6211bc7e700f6 0xcc41c0882d8b7e)) (q (w 0x15941a8482f80f6 0x20bc29483811063 0x26c27d82370a46 0x1ada27dc00d00f6) (w 0x9bc1ff4807900e 0x165c47682a287ff 0x20ac20285d4905f 0x1c9c04d8277058e)))) (q (q (q (w 0x16843d885410f4a 0x224388859d0b3e 0x3a42b582b4880b 0x1dbc21587a50b96) (w 0x1a540bd807f0f02 0x13a40e08597100e 0x1c422b5c0890e22 0x13023b7c08912c2)) (q (w 0x174419e84c30a8e 0x16342c185890f7e 0x1b5c27d856b0ede 0x2243888597080a) (w 0x6b43df44058e4e 0x140c168882f0b1a 0x6b604487110356 0x23b42cb88ef0809))) (q (q (w 0x6b60d680890e22 0x101c2ea803b0135 0x67416882a2880b 0x161c2e8456b84f6) (w 0x127c0e5837e8edf 0x72c1c7877086ff 0x1404412482b833a 0x79c10980ca904b)) (q (w 0x13a437a8781009a 0x84e0e088070d2a 0x135424b843f0665 0xedc1a28557047a) (w 0xc8425c836106ba 0x256a11ec00d00f6 0x90411e84b9909e 0x1d24279804d1196)))))))) (q (q (q (q (q (q (q (w 0x165c40386950f02 0x5ec00686d701b2 0x224388863107b6 0x8f419a84b8847b) (w 0x3404487110b2e 0x130419e87be847b 0x1ec006823d0fc2 0x8f604487110b2e)) (q (w 0xbdc10981ad0f61 0x163413d873f104a 0x8f437a87e10a42 0x24e436b89790792) (w 0x22438886b701b2 0x15a403f8780835b 0x11543ec85230932 0x5ec27488070d2a))) (q (q (w 0x24e436b823d035a 0x1adc4bc83c901b2 0xe2a0d6c0890e22 0x6b43d686f50a3e) (w 0x18943e686d68427 0x1c4435b80d90426 0x6b43d6851f0112 0xb643d842138dea)) (q (w 0x1adc3f08589047b 0xe2e10980890e22 0xa5c39f87c110c5 0xa5e0bd82790f7e) (w 0x26c3b7865712b5 0xa5c109859709a6 0x1bd428f838b060a 0x1adc06c81ad0f5a)))) (q (q (q (w 0x6b63d880890e22 0x6b4168856b0351 0x1c442cb86b701b2 0xb441e640d98112) (w 0x6a604487110d6e 0x6b613b82c70545 0xe943c08039124d 0xc1428f818b0bba)) (q (w 0x1db433584fb0f5a 0x3643ce84250dea 0x168440386950dae 0xa5e3d882138e4e) (w 0x22438888ef0352 0x14cc00587b08547 0xacc072873f0bee 0x201c34a84e90382))) (q (q (w 0x201400743058b42 0x1242f0438b92d6 0xb9a1e6c86d03d2 0x2dc15d817d03f6) (w 0x904122830b02a2 0x21a415a80e1079a 0xe2c39f82f704de 0x1e3c3b6866b0b56)) (q (w 0x109427481c10dea 0x201c34a80d90f3a 0x7ee3d883050b42 0x1c9c0d486d70546) (w 0xaee044871111de 0x14cc173c5d50f61 0x198407484670bee 0x13a40e082bb0f4a))))) (q (q (q (q (w 0x1b5c47787270546 0x1c4406c879d0352 0x6a640386950112 0x1b5c168896f1025) (w 0x16543d6851f0f9a 0x22438886f50352 0x6a42bb823c8547 0x140448a41a98546)) (q (w 0x126c3d28653102a 0x2b447d81a311f2 0x1a643d685950352 0x201c34a80d90f3a) (w 0x7ec04487110dea 0x23ec0d188f90e4e 0x1a643d685950352 0x1b5c04487110dea))) (q (q (w 0x8f60db877083f7 0x23ec0e387390611 0x7ec16881a90d6e 0x1e020e3c0890e22) (w 0x1e743b885050c96 0x1bd428f81fb01b2 0x36604487110f5a 0x71c06c819d11f5)) (q (w 0x7ec0d480890e22 0x221401187be81b3 0xb4412f81a903ee 0x364044871103f6) (w 0x67641588fa81b3 0x22438881d511f5 0xb620e3c0d90352 0x7de06c82130aee)))) (q (q (q (w 0x1c440e387b1033a 0x67606c81a90112 0x97c1c785810fa9 0x26c26987e703ee) (w 0x71e0ce80d90f62 0x71c13b82fb0579 0x3640448711033a 0x3641688296833b)) (q (w 0x6a40ce82c70536 0x2263aa80890e22 0x224003886f0029 0x1d5412986fe81b3) (w 0x8ec2aa419d8112 0x69c29585030442 0x1e9423983808353 0x95411083f90a4a))) (q (q (w 0x7b42b984cf056a 0x8fc270848d036e 0x168413785bb0a0e 0x1f443a08727049a) (w 0x6a43d687b10a7e 0x1d54129830b0e72 0x7bc12a41a98112 0x16ac23983811006)) (q (w 0x70c02c41c78112 0xad405a80af028e 0x3a43e384410b7e 0x1ebc0e387a508f2) (w 0xacc0d481f90402 0x67434a876d0cd6 0x16840aa826f0b76 0x1c4417a87410e4e)))))) (q (q (q (q (q (w 0x1ce43e8824d05a2 0x1d5404482530616 0x14940f840af8f62 0x22409582ef0a5a) (w 0x55422487b082ab 0x2243aa8253033b 0x11d2057c0af0e7e 0xe6c1d741a98b7e)) (q (w 0x2be05786b6838f 0xc1a04ac095038d 0x130a0e3c25905a6 0xc842ca81b10a56) (w 0x25c41f487ad0e22 0x224245856d091a 0x150c230838083db 0x19843d285ab0aca))) (q (q (w 0x1ce429987d108ce 0x1adc0e087db099a 0x13a42ce808904b2 0x1a543aa80af0dae) (w 0x55439f41ef8f3a 0x1c443ed80b90f9e 0x1d540448259058e 0x1c9c0f681ee82ab)) (q (w 0x96435b830702aa 0x1a5422f80890eaa 0x1ada0aac7b10f3a 0x1d520cec259033a) (w 0x1eb20f6c0890fb6 0x342ac878105fe 0x200c29684df0586 0x51c2a185bf0702)))) (q (q (q (w 0x96405786d709a6 0x1ec427a80890eaa 0x1adc22f81ed0e72 0x5543ce86950eaa) (w 0x1d540af8248828f 0x1fcc35b41558112 0x7b4029871083db 0x51e3aa81470f3a)) (q (w 0x1ada0f6c21904ad 0x2bc14482db0006 0xa840d787be83df 0x51c2cb8089053a) (w 0xff423382e683e3 0xad42fb85710a66 0x13943d2876701d2 0x2bc36b81c10b3a))) (q (q (w 0x1efc1b541f78d2a 0x165c1fa8321066e 0x123405786d709ca 0x1c9c0fb842b07b2) (w 0x1d520fdc1470f5a 0x7be0fd871103de 0x208c40f801f00a1 0x1cfa028c18f09ca)) (q (w 0x19ac02841fb8cca 0x2bc36b83570f1e 0xb4c0f84051820a 0x7bc02887110eaa) (w 0xc1a028c7ad0e4e 0x2243aa8259059a 0x6760ce808883df 0x2bc36b818f0cc9))))) (q (q (q (q (w 0x1c443aa819d0e7e 0x51c02887550f32 0x1a2439f40518f5a 0x51c04482f50d6e) (w 0x7c60c7819d852a 0x1eb405786d70e22 0x1f22109c051015a 0x51c0448597058e)) (q (w 0x2262109c0510426 0x86605786d7015a 0x251c11dc5ab0f61 0x2bc36b88d7068a) (w 0x1c9c10c871101a6 0x7dc215814707b2 0x1c9c10c871101a6 0x1443d681470426))) (q (q (w 0x7c436b40518eaa 0x2b43d680af03e3 0xc2a0fbc1470c76 0x14cc3aa8241013a) (w 0x1c9c0e0832b0196 0x1e0405786d70f5a 0x1e643aa409d80a2 0xd4c0fb8695013a)) (q (w 0x2760a38051015e 0x22404e81c70ea9 0x21741ac88d6813b 0x1340f7869483ef) (w 0x123425881f70e4e 0x274388818f09ca 0x1b5c3d680510f02 0xf0c1c041ef815e)))) (q (q (q (w 0x1ec42e08539082a 0x1a5424887c50882 0x132c1a387a50a8a 0x6ec2aa855d0a66) (w 0x7bc0f581e70482 0x147428c81f70e4e 0x284258873f0a2e 0x1c440c78665115a)) (q (w 0x19ac2ce8353013a 0x13940a3878f0eda 0x1eb424680af0dae 0x146028803b0f02) (w 0x27619a8439098d 0x51c044886f0d6d 0x6cc00a86650e7e 0x180c24d871102f6))) (q (q (w 0x140419a85691252 0x2860a380890a56 0xeec29980e71111 0x904115808f0ab2) (w 0xd1c27488cb03ce 0x1ada073c3b7009a 0x1b2c471858b018e 0xe4419080e702f6)) (q (w 0x10fc026835f06ba 0x14ac3c7866b0d2a 0x1edc0a385930112 0x13a40508781068e) (w 0x1441fb80af0dae 0x39e12c8754818f 0xc841ad83b70ab2 0x134424585330d96))))))) (q (q (q (q (q (q (w 0x2242958147117a 0x2843c083470f6e 0xfdc05786d709d2 0x2220f7c5a300a2) (w 0x18b423440e781ce 0x50c1dd85e706ea 0x132c444856d0e2e 0x15620a1c5a3068e)) (q (w 0xedc0a1853301ce 0x224295878f0cd6 0x13a405087810f6e 0x1b5c0df805107ee) (w 0x2541144143815e 0x132c04ac5330ab2 0x14ac36580e70916 0x1e041a381470112))) (q (q (w 0x168c02884e90142 0x50a073c0af0dae 0x39c190835b0116 0x1e041a387b703de) (w 0x2bc36b84e90142 0x1ada045c05107ee 0x1b5c0e0872702aa 0x2f414840e7815e)) (q (w 0x79c2b78495008e 0x28c39f80e7117a 0x68438880150cca 0x22c0bd88f50366) (w 0x2843c080c7020a 0x8343b6866b09d2 0xf9405786d70112 0x22e02884a5028e)))) (q (q (q (w 0x16ac05588470ce5 0x103407980c30b06 0xcea050c42d07b2 0x238c2b286e90a22) (w 0x1f603e81a10b26 0x1f43f4853912b1 0x14ac2c988e30b56 0x543d8849b0342)) (q (w 0x22421680d10142 0x22c3d283d900a2 0x267203ec03b028e 0x32c1af85330482) (w 0x144295874909a2 0x1f434a804d0112 0x28605786d706ae 0x1e042b4848b099d))) (q (q (w 0x22429581470142 0x272050c0510b3a 0xdb401283270046 0x8e28083350ad2) (w 0xf642c988d311c9 0x51c11d87f4813b 0x16440a4847a8157 0x1c9c2d9871b059e)) (q (w 0x15bc05580df056a 0x157429984b7099a 0xcf41b083b70ab2 0x9040bd809d0642) (w 0x1d2402680cb03ce 0x8c3c0807d0d2a 0xf642c980890a56 0xd142ce81470f4a))))) (q (q (q (q (w 0x14404584e90142 0x1b2a011c0af0dae 0x224295848b07e2 0x14427481e702f6) (w 0x1b5c2168695009a 0x8c2158781015e 0x1f604587a5028e 0x14ac03e80950999)) (q (w 0x5ec06582410112 0x144274859d03ce 0x1e042168695009a 0x1e940a380230856) (w 0x8e05786d70116 0x256a03ec3f1028d 0x19940bd86cb0932 0x2560a380890a56))) (q (q (w 0x1cfc13f85c312b5 0xf6435b807d012a 0x1e9439385b3028e 0x3e4085869480fb) (w 0x1cfc3d8809701be 0xf641fa80ad0f9e 0x47c1994095828e 0x1adc05681a10936)) (q (w 0x37c07e810b002a 0xec2a287f50d2a 0x22419e83350e36 0x6dc0a383d90b26) (w 0x1f43d287270b66 0x2bc36b80230382 0x1f404a80510116 0x6dc0a387a50b26)))) (q (q (q (w 0x22c01181c10e4e 0x1f605786d700a2 0x1f4388851b0d6d 0x70439381470112) (w 0x2bc36b80510046 0x1e04026869480fb 0x2bc36b842b085a 0x6743884095828e)) (q (w 0xcd41938929015a 0x22429581470a02 0x1342a28694812f 0x25404b87810076) (w 0x1e940a3807d03c2 0x70439380510116 0x1f605786d70046 0x25601d85450e91))) (q (q (w 0x126c00a80a70589 0x15a4193893b0b1a 0x104c04a8501066a 0x70439385b300fa) (w 0x22c3d28023036e 0x1b5c04480510a56 0x7ea00ac147015e 0x15f42da871102f6)) (q (w 0x2242c980150a56 0x15f40d980d9028e 0x51c2c980150a56 0x1eb2011c6b70112) (w 0x2bc01180ad03e2 0x2322028c1470c76 0x51c044895b0562 0x5439c816309ea)))))) (q (q (q (q (q (w 0x2243ed808904b2 0x20a203ec7550d6e 0x22e332873f0ac6 0x9741b2836307e9) (w 0x26c269876f0b62 0xb0c3aa82590f62 0x540a3808900fa 0x22c044405180a2)) (q (w 0x165c388818f002a 0x8c3d6814700a2 0x132a00ac0af0dae 0x1c5a011c3a9075a) (w 0x109c43040518836 0x104274802280fb 0xf6422c80dc8113 0x266c21a884f007e))) (q (q (w 0x22e22b8593066a 0xf1442185a51261 0xf141b7803f0f2e 0x256281843b00ba) (w 0x1fe404bc7910e99 0x1a340458789084a 0xa243cb8015012a 0x139c3bd85030082)) (q (w 0x22436780410046 0x1e4c27080228113 0x1122044c0410112 0xbd43a6873702ce) (w 0x17a4027408b8d5e 0xd7c00e85db03c2 0x1344147884d0166 0x24bc3c48421051a)))) (q (q (q (w 0x139c028878d0b56 0xe9c020803b0ef6 0x197c1d583ad0752 0x15b42b7876100e2) (w 0x2243cb808b092a 0x2760e2874c809f 0x1a3404a87df0d9d 0x1bb4045856f109a)) (q (w 0x1e4c3cb804f013a 0xfa045c089091a 0x22c3c4899b012e 0x2242468793009e) (w 0x8a027c0150f2e 0x22e1fd80898ada 0xea41d384e31145 0x25e49e832e812b))) (q (q (w 0x101203ec4f300f9 0x1e341ec849708da 0x1e243cb809d809e 0x104c20d8421002a) (w 0x44c3a640a186ae 0x25a053c291015a 0x37c053818f02fe 0xfec200857107ae)) (q (w 0x1e5c00a8437013a 0x197c1d583a907ca 0x25e020876106e6 0x1c7a04ec5870b91) (w 0x19cc06f80f91152 0x13c02081e1013a 0x172204ec46d0862 0x27433287370b82))))) (q (q (q (q (w 0x1fe400a804f0f2e 0x10c02380970f12 0x1a34050835f06b6 0xe9c02084f300fa) (w 0x228a023c3570752 0x25d42ea409789da 0xe3c3cb809b0b62 0x11c3678357009e)) (q (w 0x97c3da4047802a 0x4400483b0813b 0x2c0a540a18026 0x21542c182ed0a7e) (w 0x59c39c87d10b82 0x10d400a400b8892 0x2ae0b38014814f 0x52057c4370029))) (q (q (w 0x59400a40b388fa 0x31e22c80148187 0x52068c3bd0029 0x115c00a40d988b6) (w 0x39e1e0801481bb 0x52079c46d0029 0x11c400a40f988d6 0x44e237801481fb)) (q (w 0x5208fc47f0029 0xf1400a41438902 0x5261e38014828f 0x520a5c4830029) (w 0x121c00a41558796 0x59621d801482c7 0x520b3c42f0029 0x10a400a419d8862)))) (q (q (q (w 0x5b60b68014837f 0x520e2c4510029 0x57400a41e188a6 0x56e0ad801482bb) (w 0x520abc1570029 0x5ac00a416f82de 0x56244801482d7 0x24320f7c503081d)) (q (w 0x168c38b41f1877e 0x566166815883ef 0x14203fc4eb00fd 0x107409340518b46) (w 0x7ee0068236824f 0x1e32075c5a701d5 0x8660b382138ed2 0x8ae1d583a909fd))) (q (q (w 0x8de1d483a7012d 0x23e43a6423b8842 0x92607983a0847f 0x168c1d5808903ed) (w 0x139c3c6841b0113 0x9360a3855c83ef 0x168c1d583a90115 0x94e0a183088117)) (q (w 0x222115c22b0f11 0x105c1fd408989ce 0x3cc488425587a2 0x19a2147c5ab04af) (w 0x7141d880a104f6 0xfd406d80c901ba 0x6d406981968523 0x123c1b683690356)))))))))) (q (w 0x29c32e833509f2 0xc84148419785d6 0x2242a087968523 0xa56276808a8113) (w 0xd6c1e782910f2d 0xeac1d483a707f6 0x106c02387090b2e 0x523)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338767792904755849467804898082820),(1,12953518237),(2,61964569540730445702062213),(3,102815948365981),(4,128657491853445),(5,140200686084253),(6,15638241382),(7,1148553157460459676),(8,128657491853459),(9,128657491853475),(10,122060287901856),(13,468400752277372933),(17,531481937547378767),(18,574473397201542202150809305240),(19,1026937276964839561),(21,116561655931021),(22,574464631308560197744541761685),(24,604186074354943536047022768328),(25,1582191373794627758048966672064521),(27,10846928735012546469922),(28,160627900459416695916788569122126245863430),(29,13423403111),(30,1338790080057146108346921614622724),(31,14362927207),(32,974901),(35,5302198325),(37,31435318297265438351237137),(39,6912860213),(40,463922444504809545),(41,696373),(42,65289927282490106413359206),(43,106114751733918),(44,222849155601905810708910620676),(45,905332389907341457),(47,756688309946753156),(48,463922444504834121),(49,139653681987788),(54,85771571798148),(60,14942214005766452543494),(61,15369789542),(62,360328107062009881),(63,3800358072196287201305),(64,468396903785332753),(66,11678236816),(68,8449500546869544738889),(69,468430992001654863),(74,3800484191130748575817),(75,3726638666391151517766),(76,8043699253277296402579),(77,17114718310),(78,12953395353),(79,130857723297937),(80,128657491853391),(83,14564368585),(84,117658147291287),(85,12953329821),(87,14564368537),(89,1827033),(91,3247009785483343634437),(93,163423802475811881415342080004),(94,207993875130454222513822023684),(95,9076870068534930620518),(97,10805813393),(99,1745053),(101,3800358068347996520473),(103,9003042531802677977221),(104,14027432137),(107,127557107556497),(108,1679517),(110,1745101),(113,12482740282),(115,1712333),(117,16949563708187679802494784191038799876),(119,688330328327437770552456183826),(121,17114587351),(122,8449473576405178679442),(124,17114587355),(126,17114587295),(128,819742003801809042),(129,963857191877664914),(136,9076870068534930358374),(137,14967038111),(139,7969822189595405746312),(143,1827025),(147,9408303396187145691161),(148,122608030015634),(149,71333744642745472147267741),(150,529902413682989954691817087001),(153,46732801245209),(157,4501271293853754990623),(158,396351403905458184),(161,1826977),(163,1712329),(164,14027399313),(165,14966988961),(166,9408888922420270260401),(170,1712273),(171,10805829789),(172,106115154321561),(173,10805829785),(174,12953329823),(176,10805813401),(177,1712289),(178,14564270233),(179,14564384969),(180,1148555358362779792),(181,10805780625),(182,12953329817),(183,12953329809),(187,125359560679527),(200,3837377684775725506565),(203,1031441426146566246),(204,1148545463496261734),(206,14564384921),(212,1148553159607959696),(214,9002880403315805683860),(222,122610110759111),(223,14564384981),(226,1794261),(227,106115020202137),(228,9408947497256395358386),(229,92919941062758),(231,96218610196582),(232,1148526768912932966),(234,100616522457190),(235,100617059360870),(236,819752450236145826),(237,783718705347706983),(238,100067035111527),(240,1794205),(246,7121285482900595450013),(247,125907236135081),(248,130857253314761),(249,60755311598653848641806438),(251,117654657032265),(253,77078024074515998504714342),(257,531454995149824019),(260,454896551270391849),(264,3837197511650619736072),(265,7895629850296877441094),(266,4021719004379605180441),(267,73752924587170621149184163),(268,65591641728598013156909126),(277,14227791951),(279,4353900032388126613551),(283,454911946580942921),(284,94019519832167),(285,55531042103369),(286,8560158544446459510823),(287,1098978926540390479),(292,5172566602228552258781447419314192),(293,11879686302),(294,129757942980784),(295,11879653534),(297,14966857912),(298,531476438915391558),(299,140204243247319),(301,454889953663721510),(302,1148532267679088742),(304,120409073885331),(310,32988905807891),(314,4501537032622934810643),(320,101167352012902),(322,8634058123377506631851),(323,9076870065234516426854),(327,17114685655),(328,534854476625078789597607616585),(329,75566940366272335426273383),(330,3800484191130882793545),(334,101167217803412),(339,463904850171019305),(343,34088551759894),(345,531457195313979417),(347,869294244891959449),(353,15638012006),(364,17114808422),(369,6309335946452026146842),(370,807172572763133256171920867363),(372,12550750362),(373,128108474212454),(375,7121285480700766822554),(376,130857723297841),(377,32439150157865),(381,16577388646),(382,1582191373794258791633498526580740),(394,2109625640120602663034315274764292),(395,1159776239023060614091099775593485391796158468),(396,108312768168068),(397,109412279795844),(398,116009349562500),(399,124805442584708),(405,495452590638030889),(406,11953940561512800755716),(407,11953940565911115702276),(408,1099004218328064201),(413,1053968221517553861),(415,1026937276964864197),(416,1062977070777671843),(417,1031419433430794380),(420,179226167279687),(421,179227241021511),(422,179227241136199),(423,118210990497894),(424,14362935495),(425,1049464070926041191),(426,128108473950310),(435,74357535088955371765809255),(446,15053034105989635784749),(447,140199075274854),(449,51683154108442),(451,999917878962077846),(452,8560271153681214808240),(455,15637749862),(460,130857454641328),(464,529870376669163829950157144080),(466,3984951630217771065385),(472,89070240825423),(473,35667370430758767548620841),(474,1031430429688012966),(484,1490998),(486,9500630461557295945894812017448293116049902157830),(489,4949482416688578056022603790172324),(497,981902380739747986),(502,32644834507274265884655636),(511,531478637602889783),(513,8412580081106236006445),(516,17114685542),(546,468429893161033796),(550,8080516172533596397716),(551,9003074083387744747622),(560,15973589168),(561,2877899259225504350214),(562,14362787959),(564,192420910940190),(578,106115154313369),(585,255045572327589054522597621764),(587,16577650790),(590,1053967671761666148),(591,15235047526),(593,125357748199527),(607,1062977070777794724),(610,14794586003383372529668),(617,17114783846),(618,16040943718),(619,9003069581441411424420),(620,67103352950386161659338793),(621,1026913084486623269),(622,140203773485158),(635,1031442525658071142),(638,109962437927015),(647,9408668240540568248489),(649,55531176370249),(659,1044961021591658672),(663,134701919838310),(666,13503516619795125837860),(667,1148547113166618726),(669,40878588658308655252281199112474664996),(670,1148547662922252390),(672,140203102093414),(687,604184865318429938479321612420),(690,140203706245335),(692,1062975421309165769),(702,1099008066819752038),(703,17114620126),(724,129207046316134),(727,69218936178212807294337126),(728,140203303420006),(738,1053962173263970376),(739,140204511682743),(746,17114710238),(747,32989040255012),(748,14351864145614343290884),(749,14499438098204019703812),(750,486445941139071012),(751,14647012050793696116740),(752,14610172612439680614406),(753,64684246666843662741479449),(754,15089733908562725355524),(755,15089787958356128956422),(757,1098978926540333209),(758,14499618272979467206722),(759,14462598659850004201478),(760,3252551),(761,14794640053176776130566),(762,130857454665837),(763,4058752127205888016406),(764,454896551404675113),(765,8191327264457341788313),(767,4353679326865300561939),(769,1044961020786090148),(772,139649519951925),(775,1819481190579929104),(776,1148536115969720422),(781,774708206148550700),(782,3285319),(784,1031423831544315944),(785,14610298737421724516418),(787,1071971074013790377),(789,139648849559684),(793,1148547661311844454),(794,900805694293991495),(795,1053962173935091798),(799,954852191243370580),(801,9003074085041038983270),(803,8449581680390435315910),(806,100063477383175),(807,1108014716520284262),(812,105563989098628),(816,423386199433338905),(817,1053962173800874068),(818,3959857188),(819,531478638207057970),(822,631419546071901722800456769638),(823,564532698138107373520033136656),(824,12953460894),(827,106114751766686),(839,270246217769132073),(844,56631627194409),(853,140200283381930),(856,128657491853468),(861,454910296507916324),(872,1053962173263708200),(877,9003042532902390931589),(887,1053962173263740972),(892,12282331180),(898,69218973125745250625945748),(901,1053962173263806516),(912,12953501750),(914,1148555360443547750),(917,8412616112100734443564),(920,140204511764718),(921,65289410679062857581273236),(924,106114550341789),(929,7932928714643804110992),(935,128657491853504),(940,55529028624429),(943,117661167190105),(945,139651399745625),(949,3837170490052855488520),(952,8560158544446459527332),(953,1031440325292630162),(954,51682885672982),(956,30528623955072464741277704),(962,71335294196275308827746444),(965,1107991623487627430),(970,17114775771),(976,828761848849571973),(980,531485236082286662),(986,106114684625049),(988,4058752127206357917737),(989,8191327264457341984921),(990,815246651652546713),(993,15905800252),(994,2150158270771006118228631549427716),(995,32989040254996),(997,468429893160771625),(998,486445391383207977),(999,3959857172),(1000,17114579119),(1001,1044961022799421613),(1003,5839167556),(1005,12953428128),(1006,55528894382125),(1007,270245118056177705),(1009,4949492321115697447237826419957798),(1010,604186980938614244832480403494),(1012,9076798002144061595846),(1013,1098979476296147091),(1014,139650930237609),(1015,35667370430758769427669033),(1016,12953452577),(1017,106115020071065),(1018,9076770979996407218326),(1019,7895737939986670592079),(1020,963835197349601359),(1021,101716973527080),(1022,9076798002144061104275),(1023,1049449226176331828),(1024,125355131347044),(1028,11879653420),(1029,1098984424098439315),(1030,1098979476296114323),(1031,12953518249),(1032,970580657874948922719985008662),(1033,59380540940324),(1035,125906430894243),(1036,1098979476296245411),(1037,3837377677628765667349),(1038,869295345141883030),(1040,1144013822027309205),(1043,680108418610380838),(1046,17114554470),(1048,1148548761561661639),(1049,8560118008751278309512),(1050,130307497607301),(1051,117657945448533),(1052,486444290798067748),(1054,531485236149411907),(1055,1058442681066487971),(1056,6715371477258046119973),(1058,1031425481885515820),(1063,1099007517265797316),(1066,140204511772847),(1068,382838957232390169),(1069,102816619397273),(1071,3800484172986323378212),(1074,328785314464317460),(1075,119859250946199),(1076,531457195314110505),(1077,8707786537483153735837),(1082,3246955742287815188500),(1084,31435797948646747076239365),(1086,48384350789700),(1087,17047142519),(1089,1031423832416952468),(1091,5839167508),(1092,33249297426088779860983830),(1093,8707786535833684967581),(1094,1144048457918783641),(1095,584378428746742609997659922589),(1096,1107986125795041427),(1097,752158315597078536),(1098,48384216293396),(1101,1582191373794443236556237485244420),(1104,1130504673822130342),(1105,31435797948646749693878342),(1106,65289853454972069885542548),(1107,1031425481885556869),(1109,1031427131153162388),(1112,7342335617775384059986),(1113,3246874668697624141832),(1114,48384216080403),(1115,1144013822497169554),(1116,1044949476518174896),(1118,463924643527991334),(1120,4353827965997123420182),(1122,106114214789273),(1125,328789163828871193),(1126,1148547111555825837),(1127,119792354467904463218360025467838519214084),(1130,4353823444802960932889),(1132,140204243271867),(1133,999917878961954963),(1134,954875284611965077),(1135,69218087537905727257641108),(1136,1053962173263822902),(1139,50033685340180),(1145,3837251552646923583513),(1150,382838957635182617),(1151,3837125451857222836232),(1152,1148524020133961894),(1153,106115154485408),(1154,116561655046169),(1155,31435318265738591692202009),(1156,50033685340228),(1157,3246847647099859902472),(1159,55617266090219750353051716),(1160,140204243247326),(1161,499956736397221924),(1163,8781713156154645340357),(1164,7379512870086816972872),(1165,69217681669002059599462444),(1166,3800421139085892444185),(1167,1044961019779457187),(1168,54431731851332),(1169,3984965149813753159748),(1170,7268485587786690797638),(1174,1004359347591618633),(1177,14499438109751106387972),(1178,212947450041573385342862540804),(1180,1031430429688012948),(1185,9408970000958800429108),(1186,4353854988144777797702),(1188,6161744005855139651654),(1189,463901001746030614),(1190,3984965149811873849380),(1192,1144013822027341973),(1193,118780098020886115820675078),(1195,671084725137514504),(1199,35666558697446785321000982),(1201,7248240685),(1202,9003042531802678059156),(1203,3984965149813551734804),(1206,140204242788527),(1209,54429986775078),(1211,14228652085),(1213,869294245496037524),(1214,869294245226520597),(1215,463904850170945558),(1216,9261373532570748764310),(1218,1026926279700840485),(1221,30240126902313),(1223,12953395360),(1224,12953510057),(1225,1572917),(1227,140204511707351),(1231,17047388213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480546,get4 s2480546 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480546 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28426a85d50f2d 0x8a14bc0dd038a 0xa86270848d0b3a 0x28214bc793052e) (w 0xcd4280884f038a 0xa5e14b859301ba 0x244426985ab03ed 0x3743cb81c50142)) (q (w 0xec20fbc2970ef6 0x139c26842978346 0xec40db81cb0b3a 0x36c06980c9005a) (w 0xd5c1d683a90e0a 0xb602387090356 0x11c38482d10e99 0x6f4044878c8193))) (q (q (w 0x2261ab8413037e 0x22428180c90059 0x9243cb402d83ee 0x1dc03a80710b3e) (w 0x2261bd837906e6 0x3261d483a700f9 0xd4420d808b0a81 0xd5c3cb80f30f1a)) (q (w 0x7dc01686cf09e6 0x111c06e80a0805b 0xcd4280884f0117 0xb43bd40db8b26) (w 0xe22016c1f701b6 0x123401140db8ce2 0x1bb40c5853a8047 0x93c12585170d9e)))) (q (q (q (w 0x18cc269809b0482 0x3f401182c304ba 0xb43c981470f2e 0xa42124c1f70112) (w 0x1e4c124877b0542 0x1e340fb8089005a 0x1e5c0e8871e8493 0x324367840101d2)) (q (w 0x6f4346877b052a 0x92420980af014e 0x1e4c1d583a90f1a 0x2260fb8089005a) (w 0x2240dec0f30f2d 0x22c0fb408983ee 0x93c07e87968117 0x51c04584d50ab6))) (q (q (w 0x13b427086cf0ef6 0x1e4c04484df09de 0x8a016c1f7005a 0xb4115402389c2) (w 0xe840ef86108113 0x1d41b983790112 0x1e5c1bd807100ee 0xc7402a80a08117)) (q (w 0x3cc20383dd07be 0x72c0b387970a6e 0xe8424b834f09ee 0x1dc03a80710112) (w 0xbac1bd837906e6 0x20d202ac08b0d9e 0x1e5c04d85411062 0xd540d5855f097a))))) (q (q (q (q (w 0x1c242ca802d00f6 0x22602a877b008e 0x1302045c1b5052d 0x1ff404581b5801a) (w 0xd6c0ce80f30642 0x1e5c34684d30ff2 0xea41d385a10192 0xb43c4842100f6)) (q (w 0x13cc02387090b2a 0x1543bd80890d9e 0xbc0d6874c83a3 0x165401684c10abe) (w 0xbe3bd80470e12 0x10841d483a71249 0x1b3c279802d0f12 0x22602a877b0112))) (q (q (w 0xf842c885bf0f2d 0x213c25d85290142 0x34017808b0112 0x74438f82fb04ee) (w 0x1dec02387090b2a 0x1e22017c07b00aa 0xda2023c02d0476 0x1561a78167028e)) (q (w 0x2261a7816706d1 0x1fda0e8c0fd0ba9 0xb43c483ab0112 0xe82044c1470586) (w 0x1d4038841700aa 0xdec1bc837300ee 0x156161802d0f12 0x1e5c1d0834f0b61)))) (q (q (q (w 0x1dc03a80710b3e 0xb0c1bd837906e6 0x154c04d879683ef 0xd3c109422b873e) (w 0x1e241d583a906de 0xcfc0138219005a 0x1e241d583a90456 0x1dea109c02f005a)) (q (w 0x1e4c10982c3008e 0x228c3bd4047805e 0xea41d384df0586 0xbc3c9802d0f12) (w 0xc942fa84ac8427 0x1e5c3bd809b09da 0xb43c4856103ee 0x7de109802f0f26))) (q (q (w 0x1e4c01682370f11 0x2243bd4213805e 0x51c02381f70426 0x11c04b877a808f) (w 0xb43c483a9074e 0x9a023c02f0f26 0x51c02a836f073a 0xe843bd834f0586)) (q (w 0x11c20984170842 0xdcc03b807500e2 0xb43c4837b06f2 0x51c00a4027805e) (w 0x22c0118792805f 0x9c02787090b3a 0x11e15080268047 0x11c3378595047d)))))) (q (q (q (q (q (w 0x1dc03a80710046 0x1c241bd837906e6 0x59c46d8027009e 0x5240b780148047) (w 0x3440ae8014808f 0x16fc20580a10202 0x1e5c2e985870b7a 0x15a02ac02302ce)) (q (w 0x5b408c830d01ee 0x212044c16700ba 0x161c20580fb0a7e 0x16ac2e985d500aa) (w 0x1c2416880890f2e 0x59c0238027009e 0xea427483b280ab 0x226013859d075a))) (q (q (w 0x1c7c04480550d9d 0xed2011c74d0046 0x1c241d683a91292 0x25433784e7009e) (w 0x1e24013859d0842 0xdcc1bc8075005a 0x13e1bd807100ee 0x1a3438f819d0f75)) (q (w 0x13c36780c90112 0x8c3bd803b0e9a 0x212011c1bd004e 0x9543c6404f82ba) (w 0x1e241d583a90046 0x8e013859d005a 0x1d5a013c2d1101d 0xb626f84e1123e)))) (q (q (q (w 0x202ac503123d 0x204c1f682750042 0xdfc016848d0b3a 0x5c43a386550512) (w 0x1cbc2dd842503be 0x1d6c02a8757000e 0x31406a8659015a 0x606686850dca)) (q (w 0x67c40481350451 0x145c06280d50cb2 0x4a000c6e50002 0x127c0bb84a11116) (w 0x36414240218936 0x92c10f402d840a 0x30c04281fd00ab 0x35432c819f02ae))) (q (q (w 0x89a038c131018a 0xb60418007005a 0x44c016812f029d 0x20fc447407581fe) (w 0xae40e44077833e 0xf8c3a781790eb6 0xb403a806b0436 0x67c01080770496)) (q (w 0x31406a865904f6 0x14943a740218536 0x33416e80210a5a 0x861f281e100e2) (w 0xab402c82e302f1 0x42c0f480e1036e 0x233c231808d0092 0x21e4159886911ce))))) (q (q (q (q (w 0x16ec0b8826f0b42 0xb601184ef084a 0x37c04688930581 0x166024810b021e) (w 0x4e4042806500a9 0x123413a85db0bde 0x19540ba81d503a6 0x1cbc2dd81710e8e)) (q (w 0x10942778879000e 0x4ea02ac0230d0a 0x37c0848463112a 0x1540bc82c103f2) (w 0xb438c80590b76 0x19543a380070e5e 0x2b4342842509de 0x22d42ef40558046))) (q (q (w 0x37c08481530c0a 0x1a1432a80ad0582 0xfaa032c1710e8e 0x123411780cb062a) (w 0x1cc03281b703aa 0x1c640b8805900aa 0x1d1c003872f005a 0x109427788790caa)) (q (w 0xa0202ac0ad0d0a 0xb438c80550b3a 0x1a143a380070e5e 0x15e42ba80ad0caa) (w 0x8440b829f0eae 0x67c13d80010d8e 0x35406686e50cb2 0x152c0e84001818a)))) (q (q (q (w 0x1212010c30b0ce2 0x5cc0ed402d82b2 0x166011889a80ab 0x1782032c0230925) (w 0x8c311406b8046 0x1ce01182fc80e3 0x17ca03ac02300f1 0x8c2f340778046)) (q (w 0x22601185ec80f3 0x1f12019c0230065 0x8c1be408b8046 0x25e0118316812b) (w 0x1192011c0230799 0x2862cd887f04ae 0x14a41a885650021 0x7ec336809b0a46))) (q (q (w 0x134c39240c380f6 0x5bc131830a8193 0x38606386bc81a3 0x3de06e81c500c5) (w 0x240a07fc335109e 0xb4c08a41018156 0x3843d1410981a6 0x45620f879a821f)) (q (w 0x46629185290cc5 0x4be2d580f30ba5 0x198a098c5050499 0x52c46685590a5a) (w 0x21429f87d101f2 0x198a09cc25902ba 0x1f6a09dc52d0a4a 0x2ac18541498272))))))) (q (q (q (q (q (q (w 0x54e0af86b2829f 0xb6c18341578fb6 0xaa40ef825902ae 0x262c37841578512) (w 0x205c31f415782ae 0x9e4169880d019e 0x90c122805882b3 0x1fc065876b0312)) (q (w 0xc320afc1c1009a 0x5a20b9c2d302a6 0x98c12884771302 0x1e8c2d581730ce2) (w 0xc2c048814882d3 0x1bc429582290f46 0x32c0af817b0482 0x1d940b4869100fe))) (q (q (w 0xec3be81c109d2 0x2460ab870d01be 0x2b4152817b00fd 0x1cec0ac869110ca) (w 0x994133826f0e1a 0x7042ce8091056a 0x55c38640918efa 0x52048c0910b2a)) (q (w 0x15943d1414982aa 0x1bc412c85550276 0x13a419587cb0a66 0x1e7c24681df06a6) (w 0x1ce435940918122 0x5740b7808482af 0x5a6125855882b3 0x4e20b7c5770549)))) (q (q (q (w 0x1e8c12c830b01a2 0x3cc20341398ea2 0x141412f838882e7 0x1bc434c879e82eb) (w 0x97c3a841778272 0x1d4416883070da6 0x5ec11e41798da6 0x12342ce8813099a)) (q (w 0x5dc0bc41bd89c2 0x1f44027801482ef 0x11e0a380f3008e 0x13e0ae81130029) (w 0x54e16981530611 0x26c1cc84090a61 0x6dc245828682f3 0x62c02681e70f96))) (q (q (w 0xb0c369877d06a2 0x26c26984df071e 0x5e60bc853c8393 0x159448884610cc5) (w 0x1bc40bc81c901e6 0x26c26986910f3e 0x7240e886708393 0x54c0bb81390136)) (q (w 0x190a09cc7510f46 0x26c2a0800d122e 0x148c416866282a7 0x1ec2ca833102a6) (w 0xb1c3a141538272 0x7ec04f825104ee 0xd442b281190a7a 0x1e8c2a0809b02a6))))) (q (q (q (q (w 0x4e400685950ea2 0x15940a98350813f 0x4643d185410136 0x165404f81ab089e) (w 0x3e4064409f8272 0x54e0b0811a8193 0x76c0d481190681 0x97c1288263029a)) (q (w 0x1e2c163809f0272 0xb1c18387a30b5a 0xc1c12881568233 0x55e2bf87e2829b) (w 0x55a0a6c14d0611 0x19c412080fd0042 0x17542bf87e48043 0x1e8c2ca802082af))) (q (q (w 0x1b4c0e084e90272 0x464391809f05a2 0x2440964021829a 0x59c02340918efa) (w 0x1404010830a808f 0x1b4c16986910122 0x464391814d05a2 0x1e8a010c139013e)) (q (w 0xb4c3488091008e 0x46439182d10da6 0xca048c14d013e 0x4342b8823312be) (w 0x3a415a82af0bee 0x544048879b083e 0x1a4427481c10042 0x53416882d30da6)))) (q (q (q (w 0x1d942ce81190e46 0x154a010c751013e 0x18fa019c4bb072a 0x205c2ca880d114e) (w 0x27e2ca888c8123 0x1af208cc5971119 0x25f425a412d8f7a 0x4b437d851f12ce)) (q (w 0x27c3d984ed064a 0x4b63ad81190f46 0x1ecc3de851f0df5 0x243a09cc6bd013e) (w 0x33404f87b305aa 0x1eaa09cc1390d7a 0x20ca0a6c43310fa 0x30408b4167839e))) (q (q (w 0x7cc0fa88b7049e 0x138426f805d05aa 0x212060c09f0f66 0x208408b811b02d6) (w 0x13840b380c10396 0x17426f809f0f66 0x1e8c09c814d05aa 0x27e09687870232)) (q (w 0x30609681650f0d 0x45e282814706e1 0x45a08cc0cd02a5 0x17404f83210182) (w 0x1af204fc12d0f0e 0x17404f84130232 0x17616a812d0f0e 0x206445b89510539)))))) (q (q (q (q (q (w 0x12ca04fc2d10fd6 0x5ec37d851f1242 0xfbc056829d12f6 0x1af2060c75b05a2) (w 0x7740e54117813e 0x25ec282877112a2 0x1bec40481a50442 0x4663ad85170a3e)) (q (w 0x6f429981470ab5 0x1af208dc75b04be 0x1e1c282811b0232 0x1ce2060c0c1064a) (w 0xb4404f830f0a5e 0x3043ad86bd04be 0x1ecc2ca8116813f 0x1a6c212875b013e))) (q (q (w 0x165c08b405d80ba 0x17602e87a30eb6 0x17602e87ed0eb5 0x267a04fc455133d) (w 0x1c5404f806308ba 0x27e003813712a2 0x18a060c5250f09 0x1a4103862b04c2)) (q (w 0x1c43582290442 0x48c002862a822f 0x4ac04f4005800e 0x14031411983da) (w 0x87408c4005824a 0x45a08cc00505d2 0x27a08bc11904b2 0x113400282ef026a)))) (q (q (q (w 0xbbc08b83a300c6 0x1a40604005800a 0xe141c680990c56 0xb92002c007000a) (w 0x39403580590be2 0x1435e400781d2 0x1a617a86090e8a 0x154a04cc16d0619)) (q (w 0x594399409f828e 0xb4c0b683088183 0x962808024822f 0x4660b5815b0109) (w 0x6fc1ec85ab02e5 0xb2413b82be8237 0xb0c1a88286824b 0x52095c1990136))) (q (q (w 0x6fc3fa412d88ce 0x4e60ac830c826b 0x191a096c12d00c1 0x51c0538197007e) (w 0x54e0d1891a829b 0x132c2678231006d 0x59e063869e806f 0x171a0b5c5c105b1)) (q (w 0x19c418541738b7a 0x3f4338855882ef 0x57433841978b9a 0x23ca0ccc309060e) (w 0x13a43f741a989e6 0x9040f441bd8b42 0xa3c44386f28393 0x1bec06c81e10dde))))) (q (q (q (q (w 0x202418341cb8d3e 0x9c401e41cf85a2 0x1b84373864504de 0x73c372403d8df2) (w 0x74607986fa839f 0x5ec15285830822 0x704056810703ce 0x37c27486f90dc2)) (q (w 0x19f4169884483a7 0xad4379834503a6 0xf3c2b883d1099e 0x191448483e900ca) (w 0x70437281cb015a 0x16840e786bf09d2 0x1962ca86f90dc2 0x163c26081d106cd))) (q (q (w 0x5ec152858d0b06 0x3a408386f303ce 0x1b840e080ad01be 0x41e2ca84e90df2) (w 0x9bc371800b0df5 0x19f434f8107056a 0x194190884505a6 0x70437281cb015a)) (q (w 0x1b842d081cf0d7e 0x14d2005c6f70df2 0x176431786070336 0x15bc1388933037a) (w 0x13a414486e70c8a 0x1be437081cf0d7e 0x19f2032c00b06ee 0x2b4422810705a6)))) (q (q (q (w 0xee402541078642 0x17f430e80770692 0x8cc1a281d301de 0xf440de84cf0de6) (w 0x41c1f483cf0ada 0x19415382b50282 0x1b940e586450016 0x73c35f84e90382)) (q (w 0x165437c86e10b42 0x9cc2ff400b8dee 0x6400e81e68097 0x170439882a48033) (w 0x1b84132826f0dc6 0x16ec18040658df2 0xad42b981410466 0xf9c37d8065054e))) (q (q (w 0xcac299848d015a 0x6042ef861502f6 0x1b9c00c86450016 0x1afc0e084e90096) (w 0x1b842d081cb039e 0x111404b40658df2 0x224499866680ef 0x244c28c82470c1a)) (q (w 0x19442f88130102 0xcac03b83e70652 0x12c00c800b091a 0x1b9c32281c109d2) (w 0x73c35f81cb0b42 0x1bea005c6f90dc2 0x13bc0f282410a7a 0xb0c28b81cf0d7e)))))))) (q (q (q (q (q (q (q (w 0x19600584a50e56 0x230437d86110de5 0x16e41a585730556 0x19142f2808b0c3e) (w 0x6e400585a10dce 0x73c35f86f90dc2 0x19f43f9869e8113 0x129c03280890162)) (q (w 0x13bc40d86e50a32 0x72c00f81cf0d7e 0x129439583250652 0x226120853a80cb) (w 0x134c161809b02f2 0x2c39580650df6 0x73c35f84ef094a 0x13bc0e5881b07d2))) (q (q (w 0x1da032c1cf0d7e 0x19f204bc56d07aa 0x3be34f80b1056e 0x191404bc09707d1) (w 0x73c35f84ef0dce 0x41e0e58065003a 0x1c62db85b900e1 0x1c42b9803d0b95)) (q (w 0x12a425580ef0bbe 0x60408383e70652 0x1914032817b003a 0xa240e585a10dce) (w 0x1be437081cf0d7e 0x1ec0da401d8dca 0x1bec00680c2807b 0xf40a980658df2)))) (q (q (q (w 0x179430b832d06ae 0x2c0e786e70c8a 0xc8400e86f70b2a 0x1bca061c1cb003e) (w 0xd5c2d7867d0072 0x1b9c32280651016 0x5c42ca800b0dca 0x7437b815304e2)) (q (w 0x1b840e786bf0b42 0x3b423440658df2 0x1bcc2d088c101d6 0xc8c1a586eb0b5e) (w 0x30c314861f06ea 0x1b9c32285df0bca 0xf403281a3003e 0x1bdc2ca83210396))) (q (q (w 0x1b840e7800b003a 0xf40a980a30df2 0x7437b85950016 0xf3c1f440658642) (w 0x9f4032807b0b22 0x1bdc2ca800b09a6 0x36437740a3803a 0x1a7c05185bd0b7e)) (q (w 0x1bec00e86f702a6 0xd741a285408147 0xce437584f3009a 0x1940e786bf007a) (w 0xb4c33e86fb0016 0x9f430d86e5108a 0x72c05682a504f6 0x28c00e86f70b2a))))) (q (q (q (q (w 0x2c02986de8017 0x762d581348017 0x17542d880f306a1 0x2a01ec09b071e) (w 0xbac32140658842 0x19c418340a3866a 0x1943758147009e 0xb4c20b86f30826)) (q (w 0x1bc400584250cfa 0x1bc2005c6e502ce 0x2c36f816700a6 0x13e0df87e88017) (w 0x2a032c0d70015 0x21e404b40c384b2 0x25e2788423064a 0x5206bc6030015))) (q (q (w 0x69c00540eb8232 0x3be3e9800a81db 0x4c00480110635 0x4d61818224820f) (w 0x42a0a0c1a10015 0x2042085c0e90832 0x3aa0a9c0e912a6 0x16743d440eb828e)) (q (w 0x5c6295800a82cf 0x17520bcc1b10015 0x14a4019418181e6 0x1a420d0c00d0067) (w 0x52c0cb41a78236 0x52e0ac88550fa2 0x1a2c01d8421034d 0x53434841a7808e)))) (q (q (q (w 0x1a6a0d8c8370ebe 0xcac34b81b1034e 0x6c613d8964834f 0xfac00c804b0175) (w 0x15b414486390d0e 0x13a40e084950b42 0x6d605380248177 0xd1c349811b0d35)) (q (w 0x2ec34881b50d16 0x69c0de84d1068a 0x77c2d0832b0d2e 0x2ee34281c109d2) (w 0x64025c04b0179 0x6d64c5800a834f 0xb6c33c80030d09 0xe05d82a903be))) (q (q (w 0x24d205dc1990ead 0x260200dc0cb0036 0x1e9c09785ab01e6 0x134406f80e9068a) (w 0x15bc24687b3056a 0x6f40e084e90b42 0x1d430741b98006 0xcbc1c985ca80eb)) (q (w 0x181c0cd80b90516 0x642f285d90c2e 0x234047887506c2 0x1fc0af8075009a) (w 0x39401a81c109d2 0x644854075845a 0x187c2ed8079008a 0x39403a83490c32)))))) (q (q (q (q (q (w 0x70401a801b045a 0x14041b7401989d2 0x1d62098905028e 0x943af801d0ec5) (w 0x5c043805f00ea 0x186430f85db00f2 0x6420984270692 0x12541a2801b045a)) (q (w 0xd406f80e50ace 0x20f40de84d10f72 0x77c2d082030bee 0x6e425281c109d2) (w 0x3a42fb40178006 0xc00b81c109d2 0x5e02181c88007 0x34c452877307e9))) (q (q (w 0x2a00cc59305a6 0x84386401b842e 0x961a384d0803b 0x1f6a01ac70f0e0e) (w 0x5c2ae404382da 0x5940a3850106de 0x2c29580530efa 0x70401280031316)) (q (w 0x1e7a00bc5a109d2 0x6f4246801700a6 0x1d5c40087da802f 0x51c323832b0006) (w 0x1d2a02fc00302ca 0x13a40e080250086 0x5c02f80030b42 0x14042ae4017836a)))) (q (q (q (w 0x10c3a9405f828e 0x5c4c5800b0006 0x45c0014017807e 0x5c38787530087) (w 0x51c129801480eb 0xb4c195878302ca 0x13a40e08075004a 0x1e6001816d0b42)) (q (w 0x5c03c832b0e25 0xc843eb870c80f3 0x5940a383690c8e 0x129402180350ffe) (w 0x70427485a100f2 0x1d400b803f0006 0xd400b8700806b 0xc843eb8020802f))) (q (q (w 0x51c280814d06d2 0x5e00b8075007e 0x13a40e080250e95 0x59400b40258b42) (w 0xd403a8003004a 0x5c1958756802f 0x5b41854017806a 0x44c3388003004b)) (q (w 0x209c1c34035802e 0xd400a81470076 0x5c0ce81c10b42 0x264c001816d04ce) (w 0x4bc3ca8942806b 0x3cc00a83970b56 0x5b400b819d0e2a 0x45c01a87010006))))) (q (q (q (q (w 0x136201ac75b0006 0xd40798003033a 0x3a435a4035802e 0x19dc0a780438cf2) (w 0x1d62ea80f301fa 0x19940c6817f0095 0x9bc154864d0f9e 0x31c08486a08097)) (q (w 0x1e600e816d015e 0x21e3a880c70d4d 0xad406f804b00f2 0x2a025c10504de) (w 0xcf418c4079838e 0x24440588170032 0x1a43ad401985a6 0x2360ff800a80d3))) (q (q (w 0x16ec16f820f0b95 0x1142ed408f851a 0xd2c0a986190216 0xe4460827104e6) (w 0x2c4459403981d2 0x177c09e806a8123 0x6244bf82450486 0x1fc0af80cb0ed6)) (q (w 0xc02035c1c1009a 0x133c1a48661028a 0x184c30c856f04de 0x91401140b18466) (w 0x2c415a80e500b2 0x80c0c485db0466 0xd22011c17d0382 0x25cc15784cf01d2)))) (q (q (q (w 0x5f42ed86190046 0x8e0e082030312 0x25fc15a89330161 0x2044898045000e) (w 0x1094035802303ce 0x7042748203006a 0x12447f40078b42 0x1160d2800a8047)) (q (w 0x2a024c1b30015 0x67c0054059835e 0x206296800a80d7 0x2a058c5250015) (w 0x88400540d38452 0x19e033800a81bf 0x2a072c2230015 0x8340374109844e))) (q (q (w 0x42e106853080df 0x2a089c2010015 0x220c005413d8fb6 0x53e455800a828b) (w 0x2a0a9c3430015 0x135c005417d83de 0x63610689848313 0x2a007c20d001d)) (q (w 0x4ec005419b8f42 0x5a60b4800a8277 0x2a002c0050015 0x1d40054135826a) (w 0x600086a68017 0x1d635685e30cf1 0x15611c805501c9 0x9fc17680a90525))))))) (q (q (q (q (q (q (w 0x70c0dd86c28153 0x67e13383c881cb 0x3fe280859301fd 0x1cb20d2c8090261) (w 0x149a0d7c7c71322 0x2e40d741b381ce 0x2e607087a30eb6 0x1af40c380050e89)) (q (w 0x2e436e885911fa 0x1a407087a30eb6 0x19d4003813c8173 0x4f20d7c75b0eee) (w 0x6d63ad80ab05ee 0x13408680730421 0x16a4031407389e6 0xe43d580d903c2))) (q (q (w 0x10943bb86750f0e 0xe63ad80ab035e 0x1654006807b07a5 0xe9401187b302f6) (w 0x9e4002821500e6 0x2dc3bb81b50e8a 0xd5c05581af084a 0x21fc396803909e6)) (q (w 0x1e8c35e875b0202 0x2e438a805d0dba 0x1c43e186428047 0xe441908595001a) (w 0x1de403e835d0f66 0x177c2ed8619069a 0x13cc21287770cea 0x1c602e86dd009a)))) (q (q (q (w 0x8c038876b0279 0x134086809101d2 0x1cb40d7803909e6 0x1af408080ab10fe) (w 0x1e8c212875b016e 0x2e438a805d0dba 0x1e1a011c6bd018e 0x15f4051817b1196)) (q (w 0x1ce029810e80e3 0x3403884d505e1 0xb1c18640718a46 0x1b740bd807f0e5a) (w 0xa048c78700ba 0xedc39685590a66 0xc841f98361035a 0x148c0a880910986))) (q (q (w 0x1c4279804d0932 0x3fc3c381050ec6 0x165402e86dd01ee 0x8c3ad80730e2a) (w 0x130c1f981ac8007 0x7ac0e0817b0e5a 0x1c400182410196 0x148c24c804d09e6)) (q (w 0x165407f80f70f0e 0x1cc38a805d0dba 0xe439640038eb6 0x17436e810110fe) (w 0x1cc38a80398d7a 0x13600187a30eb6 0x12640d7800d0061 0x404031872d0a46))))) (q (q (q (q (w 0xd5c35e80d903c2 0x1b7400187a3009a 0x1cc38a805d0b2a 0xe01181510eb6) (w 0x263a00dc1410035 0x8e3ad802302a2 0x3843d180970071 0x1d6c3d987770cea)) (q (w 0xc600180230dba 0x147c3a280050d79 0x1a40c7894d0cca 0x13bc3ad80310e2a) (w 0xc3d980230dba 0x16006853c8007 0xbe4011c0c30049 0x14c08b86a0804b))) (q (q (w 0x14a407c86b08063 0xc3409c814b0fa2 0x19c407e81568073 0x1a6435c85950072) (w 0x6dc013869d09d2 0xb1c0b985ad1202 0x1a7201cc0530d42 0xe43518007004e)) (q (w 0x1aa431e80310cf2 0x1ad2018c0530d42 0x119c079800b0eea 0x56435187d10a7e) (w 0x30c0cc830b058e 0x14c350803100f2 0x9ac14640318d7a 0xc4353403982fe)))) (q (q (q (w 0x99c42d86a28063 0x17601286a6809b 0x19e402e804d0519 0x13633286a50266) (w 0x1af202ec1df09b6 0x5c401880c3000a 0x17402681870d4e 0x2040738168809b)) (q (w 0x17542df86b101fa 0x17604d82d90812 0xe62031c18b0d75 0x1ac433886ad0586) (w 0x147c2df80fd1072 0xb6420485d50316 0xc435e809b00ba 0x16fc358405d8d4e))) (q (q (w 0x684038c2d90812 0x165403d86bd0136 0x1a8402e86b90062 0xe64038404d809a) (w 0xe3c12f86bd0136 0x1a9c018804d0d3a 0x1360b8857c8063 0x1763e381c1034d)) (q (w 0x252a038c2770549 0xa403640738086 0x564046813501be 0x5c406180d1027a) (w 0x172014c6a70332 0x1a7435080250072 0x19e4057809d0032 0x1ab42a084e7024e)))))) (q (q (q (q (q (w 0x1a8c05086b506a2 0x148c0b9828f0ad2 0x1a9c354863d0932 0x1af401886b30b26) (w 0x67c01287de8073 0x6435286a10052 0x1a9c35480af0096 0xaa401886b30b26)) (q (w 0x1ca00cc1c10b42 0xd429986bd0302 0x46c023803a804b 0xa40a680748053) (w 0x7ec00c80250d42 0x1acc2c986a70552 0x660ef86bd0062 0x30c179800f0d49))) (q (q (w 0x52c163830b0d42 0x6435185ad0332 0x1ac2007c6bd0d4e 0xc43598529038a) (w 0x49c35a40198072 0x1ab433c86a30052 0x4c404e8991000a 0x1acc007869d04be)) (q (w 0x6435e86a70062 0x175434c809a800b 0x19c434e800f81fa 0x1435c80c304be) (w 0x136c33240198d4e 0xb2c16386a50d42 0x1f442e981390b82 0x642d686a7000a)))) (q (q (q (w 0xe60ac830a804b 0x4aa036c6a70032 0x145c04087cd03ae 0x1b442a8585032e) (w 0x3cc2d680050d72 0x9407c86b101ce 0x143a012c6a702e6 0x16b4165813912da)) (q (w 0x1b4012869c80db 0xb6200cc6a70032 0x9600286b90d32 0x14cc025800b0569) (w 0x4bc16c80170382 0xc4354826f004a 0x6435185a10d4e 0xb6c04686aa8017))) (q (q (w 0xc2c34c816d02b2 0x1435c816b0332 0x5e0ef80190d4e 0x16fc2de80dd0d61) (w 0x1acc00b86a50016 0x3c338400b8062 0x1435c800b0186 0x29c017400b8d4e)) (q (w 0x59c01486b50c6a 0x17540ac85330136 0x1ae401886b30fa2 0x5d2002c6a7000a) (w 0xf2007c0a7028e 0x107c200800f0c6a 0x3e407986b50086 0x1ed433c800508ce))))) (q (q (q (q (w 0x1a8c2d080310d66 0x2c34e825f0032 0x1b02002c6bd0d4e 0x1a6a005c2d70ff6) (w 0x40400240038006 0x5e0558004801f 0x143ad87f30005 0x962ca81b08033)) (q (w 0x1d6c396802d0005 0xbe0b080048053 0x1d6a018c0c70009 0x13201ec02f118a) (w 0x267c38a404380ba 0x164c021404b8032 0x1e1c279804b07ca 0x5c43ad80c300be))) (q (q (w 0xa343d9817b02fe 0x19d403485f90d1e 0x1c5413380410eee 0x1b7408280290032) (w 0x324001c003007a 0xa606680048033 0x26201ec9770e01 0x97c098400b8016)) (q (w 0x10e420828c8083 0x1452025c4250229 0xc4025404d8226 0x265a023c0470097) (w 0x171202ec5bd09ba 0xec02e81c501ba 0x12c02389050236 0x11e001874b084e)))) (q (q (q (w 0x12025c5eb0009 0x1fac002405d83c2 0x1b62c4816e80d3 0x2282039c8d90005) (w 0x3cc00140758b12 0x213c06e810680f3 0xcd40a385010c8e 0x2362c981c5014e)) (q (w 0x5ec0f189570549 0x25e04d80028123 0x22e204cc0d50009 0x3e4001409b81ce) (w 0x11e21380468143 0x33a051c5950db5 0x59407540ab8b2a 0x2de17c8208815f))) (q (q (w 0xa05cc4eb02bd 0x16b400140c78b82 0x3362d580028193 0xa067c5bd0005) (w 0x134c00140d18b7e 0x37629c800281ab 0xa06fc53f0005 0x175400140e181fa)) (q (w 0x3ce2e8800281d7 0xa07bc5d30005 0x48c00240038b9e 0x3f6090800481f3) (w 0x12062c0c50009 0x4dc00240d981b2 0x23e134808e800b 0x5a207fc813012d))))))))) (q (q (q (q (q (q (q (w 0x93c31341018162 0xb0c458864e821b 0x40428f810d0806 0x16543ab85130e96) (w 0x119c2ba803d023e 0xf4420b859f01c2 0xc43a880790ea6 0x24b43a9410181ba)) (q (w 0x25c079410f80f2 0x1442bb85750227 0x1d4c1e884670e96 0x456018875100f2) (w 0x93c282809b00b5 0x1d5c2ca803c80b7 0x1b1c01880650d32 0x45403c803f00b6))) (q (q (w 0x38405081010e9e 0xaf414c80d280cb 0x166434c806700aa 0x14042a3854d0eae) (w 0xc42ba857b00ca 0x16c36380350e32 0x1e401f80df010a 0x284080874f022a)) (q (w 0x15d4079853301c2 0x96c363403f8aee 0x20412081b70eae 0x156c08881f1021a) (w 0xfc16180970aa6 0x4043a780e7022a 0x15d42bc80a101c2 0x17406c874e807f)))) (q (q (q (w 0xc02dc0dd00ab 0xfe2ba8577007e 0x19604c80c50cb1 0x27a033c53301d5) (w 0x35407940818586 0xc2a04fc0970137 0x4c0ec80eb0286 0x25c04f80d1019e)) (q (w 0x40607080ea813f 0x27c23081118ce2 0x41c05f409f812e 0x161406880cf022b) (w 0x58c185411b81aa 0x48606480f6823f 0x1272091c0c90005 0x452093c0d1019e))) (q (q (w 0x45608d801901aa 0x1d3a095c017061d 0x4be28583a300ba 0x5422383890b89) (w 0x4ba098c4130842 0x4c2095c54b0256 0xd436841318232 0xe8c04b805d11c2)) (q (w 0xb44163850b0a66 0x452095c12b025e 0x26a08ac07b0a46 0x30c085812f8a1a) (w 0x1a2a099c12b0746 0x156a09ac9050842 0x4540958133023e 0x3ca08ac12b0746))))) (q (q (q (q (w 0x47e06a812b0a1a 0x4c008831f050d 0x62004c009020e 0x3c04f80090896) (w 0x4ac1d180d5023e 0x5da004c115071e 0x4ac075814301c2 0x14c01886628033)) (q (w 0x6429183a30e16 0x1e4066804e8033 0x1e40668002809f 0x10841928922813f) (w 0x17409d411589da 0x74099c195023f 0x4de28b8923096a 0x47e2b787dd023d))) (q (q (w 0x7408f8133095d 0x7628b8137064a 0x1e400a854901d5 0x1a443cd875102da) (w 0x104c023841b0842 0x171200ec031003a 0x4c208fc0d1019e 0x142c2a5854901be)) (q (w 0x4d43bf809f0a8e 0xe8c08f877d082e 0x4ce02e85c48263 0x4de00e83a30a16) (w 0x4ce00e83a30265 0xc2c185750549 0x4fc17b811c8007 0x16e41c186010b96)))) (q (q (q (w 0xff4052808b098a 0x5ec0c2800308ce 0x1dfc1e8865b0eba 0xca400f80ad013e) (w 0x204c004874a8007 0x21f444385170006 0x27c3bf859f0efa 0x74098811f026e)) (q (w 0xe8c09980b10a12 0x14c38340038062 0xc400e877d0006 0x25c08d809a8007) (w 0xc26f84a3003b 0x2438940038746 0x3aa004c75700a6 0x24030801f88ce))) (q (q (w 0x1e7c3c1809f0f4e 0xe8c00181270062 0x142c02e849c8013 0xe1d180030012) (w 0x148c1d180190e9d 0x7c02840038006 0xe02e80028013 0x3aa00cc07901d5)) (q (w 0x4418c83690166 0x140441a81070026 0xc0a383a30a46 0x156c061874e8023) (w 0xe8c3a74013828e 0x18600b830a803f 0x42c009854f003e 0x4e00880030746)))))) (q (q (q (q (q (w 0x1414201854f00c1 0x4400185170586 0x43200fc0130162 0xc0a386c70202) (w 0x77c28b84028117 0x444058808b025e 0x51c009801f0ab6 0x19c2008c0110006)) (q (w 0x174008401381c2 0x29c02986628023 0x51c1d183890e16 0x152c28585470006) (w 0xe02e80110256 0xd42008c3f311b9 0x3da00fc0bf013e 0x38402b408b80f2))) (q (q (w 0x67407085fa80af 0x4640a480848137 0x4e0098756814b 0x1004444846700cd) (w 0x761cc801c80cf 0x168446a40a7812e 0x3f400b8176815b 0x14cc01a80968163)) (q (w 0x3ac009830a8167 0xb4436c80b3002e 0x1d5c05d82c70e52 0x2ee06180608027) (w 0x1e7a05fc0a10241 0x14c38941078062 0x263a009c1070026 0x3840574107802e)))) (q (q (q (w 0x48403c8102815f 0x207415e80750506 0x3240ae8159039a 0x7203ac2cb005a) (w 0x1ac32c401d8586 0x4940cd829d01e2 0x1da035c2c90192 0xfa42b683d50322)) (q (w 0x1b1c27787470caa 0x1de3a58421064a 0xc07080b302d1 0x51c03580150e32) (w 0xc43a8807702ca 0x4c4c987010052 0x202035c6c7005e 0xc3a780dd0f9a))) (q (q (w 0x1aec3a5805d01b2 0x63404380130a3e 0x5a2035c6c700d6 0xc943a581470202) (w 0x37404f875310fa 0x364001874f019e 0x21c342842500ba 0x156a035c06b0026)) (q (w 0x1d2c0a382c30112 0x1f3406a809700c6 0x147c277818b0ea2 0x1b1c009806b0062) (w 0x1ae04180ae80c7 0x1de06780dd013d 0x302041c0c701ed 0x77c01780290ff6))))) (q (q (q (q (w 0x3dc000806c810f 0x1f5c3a980cd00f2 0x63a88325008a 0x43a580030349) (w 0xc40318013007a 0x4c28f81148003 0x21c0298700808b 0x18c00080450e96)) (q (w 0x248a022c0310ea2 0xc9427684250a3e 0x21e06e855280db 0x17406c80030e9e) (w 0x1b43a58505028e 0x402286850ea2 0x6018801300c6 0x31c13c80b105d9))) (q (q (w 0x18e05d8000808b 0x442036c0790d25 0x400b830b0166 0x45c3ac86c08113) (w 0x400980890cf6 0x45c37e408980c6 0x2be05b8012813f 0x2240578485013d)) (q (w 0x27e031800102da 0x5b404f84850d85 0x19ea04fc0890002 0x3c33f40af816e) (w 0x4c04f8681015e 0x22603180890002 0x6dc0d480ad0efd 0x3cc1a88585050e)))) (q (q (q (w 0x1f342ee80d5003a 0x62c277851f0166 0xa1c0db81a8813f 0x3cc1a8871d0b0a) (w 0x1f3406a8097003a 0x38403c8671013e 0x4c000818b0a3e 0x3ac3e68096803b)) (q (w 0x4c28f801d013f 0xa1c0eb8038803b 0x44c161858506a2 0x19c43e680a7012e) (w 0x428f80e100f2 0x18c00e80c90026 0x18c28f809f0112 0x114360401d8026))) (q (q (w 0x138405340398eb2 0x258c362408989be 0x4c28f80010072 0x19c4044894c8073) (w 0x3fc075408981c2 0x1b040ca82f90112 0x7401c86c3001e 0x400980630a3e)) (q (w 0x4c08380008027 0x4e066808a8003 0x7609080570619 0xc2c17680fd0ce1) (w 0x16404c82a48073 0x166252800080af 0x18e06880cf0e15 0x2044c0d1017d))))))) (q (q (q (q (q (q (w 0x1654000408b8b26 0x27e0d580008133 0x2053c5030001 0x3bc00040af82e2) (w 0x2de24c80008163 0x205fc49b0001 0x130c00040c1897e 0x3be25e800081a3)) (q (w 0x2078c3390001 0x68c00040f38a02 0x3f6291800081ef 0x202cc0590ffd) (w 0xcc400040d781ae 0x40649c800081ff 0x2081c14f0001 0x54c000410b8676))) (q (q (w 0x3d607a8000821b 0x2088c3410001 0x237c00041138c42 0x4660be8000822b) (w 0x208ec1890001 0x34000401b8036 0x1ee03d8000801b 0x2051c0a30001)) (q (w 0xcc00040ab8156 0x17e02f80008067 0x2092c1790001 0x3b40004127828a) (w 0x126024800081db 0x2095c1b30001 0x2340004025804a 0x10e0cf80428003)))) (q (q (q (w 0x1d7402384f3120d 0x34a046c3110626 0x10206bc0d70056 0x25c00f40418006) (w 0x46a00fc0d500f6 0x15dc03d80970066 0x2bc2ae401f803e 0x1c2a019c1470186)) (q (w 0x7a03dc05d01b2 0xc040400d801a 0x49a006c00d012e 0x6a00fc27d018a) (w 0x4602e80d90022 0x6e07880490181 0x12606380a90019 0x2062c2857701fd))) (q (q (w 0x192433f80070d81 0x25e00686fd0e06 0x444060801b0631 0x6e09280af01e6) (w 0x163405f8057063d 0x1b0202bc01f0132 0xc436940a98082 0xca020c0530082)) (q (w 0x104054403381e6 0x4ac07e870a8083 0x204031405380be 0x14c33880e10242) (w 0x438680970112 0x10401981df00b2 0x38c06380388003 0xa34132826900a7))))) (q (q (q (q (w 0x40c382f9002e 0x1b42000c0410066 0x364001805d010e 0x9e013814701e6) (w 0xd429980030aa5 0x340a380f30792 0x6000800f004e 0x51c079806b01b5)) (q (w 0x6000805d02ca 0x7603a82cb0039 0x9e02381350d21 0x1c2a019c08d0d0d) (w 0x1c32020c07700ba 0x104387891d0062 0x7437e80010e0e 0x4ac00686c100c6))) (q (q (w 0x1b0433f80a704be 0x1d7c0278026803b 0x662013c00d0076 0x1b12020c10705b6) (w 0x1e4369808311fa 0x34000803b009e 0x1260648048808f 0x83c028844305c1)) (q (w 0xdc2e5856d012a 0x60c2f285db0c16 0x16ec3e78665016a 0x190402486c504d2) (w 0xd1c154826d0d92 0x13f406480470daa 0x1b3417c867b0b3a 0x41c020800d0002)))) (q (q (q (w 0x1ea00ec01d0176 0x10f4096403780ee 0x1f41db80310e1a 0x5c01b870f068e) (w 0x3433f80010e0e 0x9940294037803a 0x2ec17c82f30fbe 0x5e01b801d002e)) (q (w 0x2e0ef825f0015 0x3445e856d0011 0x2400c870e8013 0x2c36081c10166) (w 0x3437e80010e0e 0x171405b804c8017 0x33c026401d823e 0x740048637016e))) (q (q (w 0x5a40aa80e7010a 0x28403c80e1015e 0x70401a853301d6 0x26c052401d801a) (w 0x2f43e74037833a 0x3941e883d70326 0x1b5400480510bae 0xbe4075846700f2)) (q (w 0x10600686c90c82 0x222426882ad011d 0xbe42ce83470836 0x1e401b4047801a) (w 0x14cc06f80470daa 0x20a01bc1050082 0x19c401c80e10b06 0x1b1201cc0c700c2)))))) (q (q (q (q (q (w 0x13f401d86cd006e 0x262c0b68039001a 0x2c04e80230002 0x27401182f90086) (w 0x5c01680170016 0x206403489188017 0x26400082d10202 0x5e00086cd0016)) (q (w 0xac06885850025 0x264000803b009e 0x19a011c00d0016 0x139c2ce834701d2) (w 0x8c069402d801a 0x3ba011c0af0186 0x3ac2c2854d0a96 0x26403080790026))) (q (q (w 0x3ec33840138016 0x44c1ef80610822 0x1b5403c80cd0026 0x5c083867b005a) (w 0x2c000803b004e 0x3340394013801a 0x2a00bc6830d26 0x643bf402d808a)) (q (w 0xb439a826f015a 0xd429981c10d16 0x24200cc00d0002 0x2c04c82790fe2) (w 0x1c011402d8482 0x194439e804f0042 0x1fc065817b005a 0x70400580010076)))) (q (q (q (w 0xd42998017001a 0x5e0068001004e 0x7407580b900d9 0x2400b826f056a) (w 0x70429980330032 0x16740008013006a 0x2a000c721001a 0x2c0078001022e)) (q (w 0x2602b80b08003 0x42a005c0650549 0x3b408c811d038a 0x35a007c08b014e) (w 0x3b4404800f034a 0xf2007c0af014e 0x4403240138002 0x494004811501e6))) (q (q (w 0xfc00780310026 0x1634005400f8002 0x27c04c80ef0222 0x29c00980030002) (w 0x16c2a9400b8062 0xc000814701e6 0x37406781228023 0x660008054802f)) (q (w 0x443a5810f002e 0x2c36380070e32 0x1a1400786550e8e 0x3400080310ea2) (w 0xc40008750800f 0x460188012801f 0x1cba009c0010d8d 0xec00640178002))))) (q (q (q (q (w 0x860008752803b 0x32011c59d0019 0x105c00740278992 0xce1e8800e805b) (w 0x3d201bc0010cb1 0x251400740018002 0xee44880068073 0x1a01ec0a3000d)) (q (w 0xc4015403f8156 0x3601a800c8057 0x1a017c02f000d 0xa4003403182b6) (w 0x3e43e800e8053 0x82003c04b000d 0x542088413001e 0x141c6812910ce))) (q (q (w 0x8d401885510416 0xc84084810d01a6 0x24068801d0056 0x9408180af0036) (w 0x163c2c18057003e 0x4940148099054a 0x24c2ac40098022 0x364299806f02aa)) (q (w 0x3e400680050006 0xfc00380010792 0xa4004809904f2 0xffa000c02f0022) (w 0x840198039004e 0x8c075846700f2 0x1dc00c40038a66 0x34001802d0042)))) (q (w 0xea000c001002e 0x1c407b80370192 0x4c00083c9007a 0x44014800b0132) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h56 h58 h60 h62 h64 h94 h95 h110 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480546 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1053,(R Z2195 u171 171),Z3446⟩,⟨(R u71 Z328 71),(R u121 Z1276 121),(R u110 Z2465 110),Z3943⟩,⟨Z540,(R (R Z1577 u32 32) u63 63),(R u120 Z2685 120),(R Z4019 u32 32)⟩,⟨Z868,(R u101 Z1890 101),(R u121 Z2937 121),(R Z4107 u48 48)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1124 u94 94),(R u60 Z2237 60),Z3663⟩,⟨Z386,(R Z1337 u94 94),(R u121 Z2532 121),(R Z3962 u14 14)⟩,⟨Z628,Z1712,(R u62 Z2773 62),Z4040⟩,⟨Z897,(R u101 Z1938 101),(R u60 (R u57 Z3003 57) 60),Z4135⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1182,Z2276,Z3899⟩,⟨Z469,Z1391,Z2591,Z3981⟩,⟨(R u7 Z722 7),Z1760,Z2843,Z4059⟩,⟨Z926,(R u120 Z2051 120),(R u121 Z3144 121),Z926⟩⟩,⟨⟨Z189,(R u120 Z1227 120),(R (R u110 Z2378 110) u126 126),Z3919⟩,⟨Z496,(R Z1472 u157 157),(R u60 Z2649 60),Z4000⟩,⟨Z797,(R Z1844 u164 164),(R u57 Z2920 57),Z4081⟩,⟨Z973,(R u121 Z2109 121),Z3323,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1072 u69 69),Z2218,Z3495⟩,⟨(R u7 Z340 7),Z1288,(R Z2486 u128 128),Z3947⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2700,Z4023⟩,⟨Z876,(R u101 Z1896 101),(R u121 Z2941 121),Z4114⟩⟩,⟨⟨(R u65 Z67 65),(R Z1128 u94 94),Z2250,Z3753⟩,⟨(R u65 Z424 65),Z1341,Z2551,(R Z3966 u14 14)⟩,⟨(R Z651 u69 69),Z1729,(R u120 Z2791 120),Z4044⟩,⟨Z904,(R u37 (R u7 Z1971 7) 37),(R u121 Z3036 121),Z4142⟩⟩,⟨⟨Z158,Z1210,(R u110 (R u101 Z2307 101) 110),Z3903⟩,⟨Z476,Z1423,Z2606,Z3985⟩,⟨(R u71 Z742 71),Z1787,(R u120 Z2888 120),(R Z4066 u32 32)⟩,⟨Z945,(R u120 Z2056 120),(R u64 (R u62 Z3173 62) 64),Z945⟩⟩,⟨⟨Z290,(R u57 Z1242 57),(R (R Z2406 u48 48) u63 63),Z3924⟩,⟨Z503,(R (R Z1494 u94 94) u95 95),(R u60 Z2656 60),Z4004⟩,⟨Z801,Z1865,(R u57 Z2924 57),Z4087⟩,⟨(R (R Z995 u28 28) u148 148),(R (R (R Z2138 u46 46) u58 58) u170 170),Z3352,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1087,Z2222,Z3601⟩,⟨(R u71 Z362 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2497 57),Z3951⟩,⟨Z593,(R u37 (R u1 Z1666 1) 37),(R u101 Z2742 101),(R Z4027 u48 48)⟩,⟨Z880,(R u37 Z1906 37),(R u121 Z2945 121),(R Z4119 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1148 7),Z2256,Z3823⟩,⟨Z444,(R (R Z1363 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),(R Z3970 u14 14)⟩,⟨Z689,Z1750,(R Z2804 u126 126),Z4051⟩,⟨Z908,(R u101 (R u71 Z1997 71) 101),(R u121 Z3040 121),(R (R Z4152 u48 48) u63 63)⟩⟩,⟨⟨Z163,(R u120 Z1217 120),(R u110 Z2356 110),Z3907⟩,⟨Z481,Z1431,(R Z2619 u179 179),Z3989⟩,⟨Z758,Z1813,(R u120 Z2904 120),(R Z4070 u32 32)⟩,⟨Z952,(R u57 Z2067 57),(R (R Z3259 u95 95) u128 128),Z952⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1250 57),Z2418,Z3928⟩,⟨Z522,(R Z1498 u94 94),Z2663,Z4008⟩,⟨Z811,Z1870,(R u57 Z2928 57),Z4091⟩,⟨Z1018,(R u110 Z2154 110),Z3385,Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1103,Z2227,Z3644⟩,⟨(R u71 Z366 71),Z1329,(R u121 Z2519 121),Z3955⟩,⟨Z597,(R u101 (R u65 Z1692 65) 101),(R u62 Z2758 62),(R Z4035 u32 32)⟩,⟨Z885,(R u101 Z1934 101),(R (R Z2998 u124 124) u126 126),(R Z4131 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1167 71),Z2264,Z3895⟩,⟨Z456,Z1376,Z2586,(R Z3974 u14 14)⟩,⟨Z705,Z1754,(R u120 Z2834 120),Z4055⟩,⟨Z919,Z2024,(R u62 (R u57 Z3111 57) 62),Z919⟩⟩,⟨⟨Z185,(R u120 Z1223 120),(R u110 Z2368 110),Z3914⟩,⟨Z485,(R Z1442 u124 124),Z2644,Z3993⟩,⟨Z790,Z1822,(R (R u120 Z2909 120) u128 128),(R Z4074 u32 32)⟩,⟨Z964,(R u121 Z2093 121),Z3317,Z964⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1268 121),Z2430,(R Z3939 u14 14)⟩,⟨Z529,(R u62 Z1518 62),Z2677,Z4012⟩,⟨Z859,(R u37 Z1879 37),(R u121 Z2932 121),(R Z4102 u63 63)⟩,⟨Z1023,Z2185,Z3412,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1054,Z2201,Z3469⟩,⟨(R u71 Z330 71),(R u121 Z1277 121),Z2470,Z3944⟩,⟨Z541,Z1649,(R u120 Z2686 120),Z4020⟩,⟨Z869,(R u101 Z1891 101),(R u121 Z2938 121),Z4108⟩⟩,⟨⟨(R u65 Z63 65),Z1125,Z2238,Z3665⟩,⟨Z387,Z1338,Z2537,(R Z3963 u14 14)⟩,⟨Z631,Z1723,(R u120 Z2780 120),Z4041⟩,⟨Z899,(R u110 (R u101 Z1939 101) 110),(R u57 Z3013 57),(R Z4139 u63 63)⟩⟩,⟨⟨Z141,Z1183,(R u37 Z2291 37),Z3900⟩,⟨Z470,(R Z1392 u95 95),Z2592,Z3982⟩,⟨(R u7 Z723 7),Z1763,Z2847,Z4060⟩,⟨Z932,(R u120 Z2053 120),(R u121 Z3149 121),Z932⟩⟩,⟨⟨Z285,(R u120 Z1228 120),(R (R u110 Z2380 110) u126 126),Z3920⟩,⟨Z497,(R Z1473 u157 157),Z2650,Z4001⟩,⟨Z798,Z1845,(R u57 Z2921 57),Z4083⟩,⟨Z982,Z2112,Z3325,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1075 u69 69),Z2219,Z3500⟩,⟨(R u7 Z341 7),Z1305,Z2488,Z3948⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u101 Z2729 101),Z4024⟩,⟨Z877,(R u101 Z1898 101),(R u121 Z2942 121),Z4115⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1135 7),Z2251,Z3756⟩,⟨Z436,Z1355,Z2560,(R Z3967 u14 14)⟩,⟨Z680,Z1732,(R u120 Z2792 120),Z4045⟩,⟨Z905,(R u37 (R u7 Z1973 7) 37),(R u121 Z3037 121),(R Z4146 u63 63)⟩⟩,⟨⟨Z160,(R u120 Z1212 120),(R u110 (R u101 Z2310 101) 110),Z3904⟩,⟨Z477,Z1425,(R Z2615 u179 179),Z3986⟩,⟨(R u71 Z746 71),Z1788,(R u120 Z2889 120),(R Z4067 u32 32)⟩,⟨Z947,(R u120 Z2057 120),(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190),Z947⟩⟩,⟨⟨Z293,(R u57 Z1244 57),Z2411,(R Z3925 u48 48)⟩,⟨Z509,(R (R Z1495 u94 94) u95 95),Z2657,Z4005⟩,⟨Z802,Z1867,(R u57 Z2925 57),Z4088⟩,⟨(R (R Z996 u28 28) u148 148),(R (R (R Z2140 u46 46) u58 58) u170 170),Z3353,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1089,Z2223,Z3608⟩,⟨(R u71 Z363 71),(R (R Z1313 u58 58) u154 154),(R u57 Z2499 57),Z3952⟩,⟨Z594,(R u37 (R u1 Z1672 1) 37),(R u101 Z2745 101),Z4028⟩,⟨Z881,(R u37 Z1911 37),(R u121 Z2980 121),Z4120⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1149 7),Z2258,Z3854⟩,⟨Z450,(R (R Z1364 u28 28) u155 155),(R (R Z2566 u58 58) u178 178),(R Z3971 u14 14)⟩,⟨(R u110 Z691 110),Z1751,Z2806,Z4052⟩,⟨Z909,(R u101 (R u71 Z1999 71) 101),(R u121 Z3041 121),(R Z4157 u63 63)⟩⟩,⟨⟨Z181,Z1219,(R u110 Z2359 110),Z3908⟩,⟨Z482,Z1432,Z2641,Z3990⟩,⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z1814,(R (R u120 Z2906 120) u128 128),(R Z4071 u32 32)⟩,⟨Z954,(R u57 Z2070 57),(R (R Z3260 u95 95) u128 128),Z954⟩⟩,⟨⟨(R u7 Z314 7),(R u57 Z1251 57),Z2420,Z3930⟩,⟨Z523,Z1505,(R u60 Z2667 60),Z4009⟩,⟨(R u65 Z840 65),(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4092⟩,⟨Z1020,(R u110 Z2161 110),Z3386,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1105,(R u60 Z2231 60),Z3645⟩,⟨(R u71 Z367 71),Z1330,(R u121 Z2523 121),(R Z3959 u63 63)⟩,⟨Z598,(R u101 (R u65 Z1698 65) 101),(R u62 Z2762 62),Z4037⟩,⟨Z889,(R u101 Z1935 101),Z2999,Z4132⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1171 71),Z2267,Z3896⟩,⟨(R Z461 u14 14),(R Z1388 u95 95),Z2588,(R Z3975 u14 14)⟩,⟨(R u7 Z707 7),Z1755,(R u120 Z2837 120),Z4056⟩,⟨Z921,(R (R Z2035 u48 48) u56 56),(R u62 (R u57 Z3112 57) 62),Z921⟩⟩,⟨⟨Z186,(R u120 Z1224 120),(R u110 Z2370 110),Z3915⟩,⟨Z486,(R Z1444 u124 124),Z2645,Z3994⟩,⟨Z791,(R Z1839 u164 164),(R (R u120 Z2910 120) u128 128),(R (R Z4078 u32 32) u63 63)⟩,⟨Z966,(R u121 Z2100 121),Z3319,Z966⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z1270 121),Z2432,Z3940⟩,⟨Z532,(R (R Z1521 u14 14) u32 32),(R u120 Z2679 120),(R Z4016 u63 63)⟩,⟨Z864,(R u37 Z1880 37),(R u121 Z2934 121),Z4103⟩,⟨Z1025,(R Z2191 u171 171),Z3417,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1056,Z2214,Z3471⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1279 121),(R u110 Z2472 110),(R Z3945 u32 32)⟩,⟨Z546,(R (R Z1653 u94 94) u95 95),(R u120 Z2692 120),Z4021⟩,⟨Z871,(R u101 Z1892 101),(R u121 Z2939 121),Z4109⟩⟩,⟨⟨(R u65 Z64 65),(R Z1126 u94 94),(R u60 Z2239 60),Z3670⟩,⟨(R u1 Z389 1),(R Z1339 u94 94),Z2541,(R Z3964 u14 14)⟩,⟨Z635,Z1726,(R u120 Z2783 120),Z4042⟩,⟨Z901,(R u110 (R u101 Z1940 101) 110),(R u57 Z3014 57),(R Z4140 u48 48)⟩⟩,⟨⟨Z155,Z1194,(R (R Z2299 u46 46) u173 173),Z3901⟩,⟨Z472,(R Z1393 u95 95),Z2593,Z3983⟩,⟨(R u7 Z725 7),Z1765,Z2850,(R Z4064 u63 63)⟩,⟨Z938,(R u120 Z2054 120),(R u121 Z3150 121),Z938⟩⟩,⟨⟨Z287,Z1235,(R (R u110 Z2381 110) u126 126),Z3922⟩,⟨Z499,Z1490,Z2651,(R Z4002 u32 32)⟩,⟨Z799,Z1849,(R u57 Z2922 57),Z4085⟩,⟨(R (R Z992 u28 28) u148 148),Z2117,Z3327,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,Z2220,Z3546⟩,⟨(R u7 Z342 7),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3949⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1657 u95 95) u128 128),(R u101 Z2734 101),Z4025⟩,⟨Z878,(R u101 Z1901 101),(R u121 Z2943 121),Z4116⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1137 7),Z2253,Z3757⟩,⟨Z440,Z1358,(R (R Z2562 u58 58) u178 178),(R Z3968 u14 14)⟩,⟨(R u110 Z682 110),Z1735,(R u120 Z2795 120),(R Z4049 u63 63)⟩,⟨Z906,(R u37 (R u7 Z1974 7) 37),(R u121 Z3038 121),(R Z4147 u48 48)⟩⟩,⟨⟨Z161,Z1213,(R u110 (R u101 Z2311 101) 110),Z3905⟩,⟨Z478,Z1426,(R Z2616 u179 179),Z3987⟩,⟨(R u71 Z749 71),Z1791,(R u120 Z2892 120),(R Z4068 u32 32)⟩,⟨Z948,Z2059,Z3251,Z948⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1245 57),Z2414,(R Z3926 u48 48)⟩,⟨Z512,(R (R Z1496 u94 94) u95 95),(R u60 Z2661 60),Z4006⟩,⟨Z803,Z1868,(R u57 Z2926 57),(R Z4089 u48 48)⟩,⟨Z998,(R (R Z2141 u58 58) u170 170),Z3382,Z998⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1091,Z2225,Z3609⟩,⟨(R u71 Z364 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2503 57),(R Z3953 u48 48)⟩,⟨Z595,(R u37 (R u1 Z1677 1) 37),Z2748,(R Z4033 u63 63)⟩,⟨Z882,(R u101 Z1932 101),(R u121 Z2981 121),Z4121⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1158 71),Z2260,Z3866⟩,⟨Z454,(R (R Z1365 u28 28) u155 155),(R (R Z2567 u58 58) u178 178),(R Z3972 u14 14)⟩,⟨(R u110 Z696 110),Z1752,(R (R Z2830 u56 56) u63 63),Z4053⟩,⟨Z910,(R u101 (R u71 Z2000 71) 101),Z3105,(R Z4161 u63 63)⟩⟩,⟨⟨Z183,(R u120 Z1221 120),(R u110 Z2362 110),(R Z3909 u32 32)⟩,⟨Z483,Z1434,Z2642,Z3991⟩,⟨Z787,Z1817,(R (R u120 Z2907 120) u128 128),(R (R Z4072 u32 32) u48 48)⟩,⟨Z958,(R u57 Z2074 57),(R (R Z3261 u95 95) u128 128),Z958⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1254 57),Z2424,(R Z3937 u63 63)⟩,⟨Z525,(R u62 Z1507 62),(R u120 Z2674 120),(R Z4010 u48 48)⟩,⟨(R u65 Z849 65),(R u37 Z1875 37),(R u121 Z2930 121),Z4094⟩,⟨Z1021,Z2167,Z3388,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1108,Z2232,Z3647⟩,⟨(R u71 Z369 71),(R Z1335 u94 94),(R u121 Z2525 121),(R Z3960 u14 14)⟩,⟨(R (R Z620 u5 5) u14 14),(R u101 (R u65 Z1703 65) 101),(R u62 Z2770 62),Z4038⟩,⟨Z892,(R u110 (R u101 Z1936 101) 110),(R u60 (R u57 Z3001 57) 60),(R Z4133 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1174 71),(R Z2273 u124 124),(R Z3897 u14 14)⟩,⟨(R Z462 u14 14),(R Z1389 u95 95),Z2589,(R (R Z3979 u14 14) u63 63)⟩,⟨(R u7 Z713 7),Z1758,(R u120 Z2839 120),Z4057⟩,⟨Z922,Z2048,(R u121 Z3142 121),Z922⟩⟩,⟨⟨Z187,Z1225,(R u110 Z2373 110),Z3916⟩,⟨Z487,(R Z1445 u124 124),Z2646,(R Z3998 u63 63)⟩,⟨Z794,(R Z1842 u164 164),(R (R u120 Z2911 120) u128 128),Z4079⟩,⟨Z969,(R u121 Z2102 121),Z3321,Z969⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1271 121),(R u110 Z2462 110),Z3941⟩,⟨Z535,Z1564,(R u120 Z2680 120),Z4017⟩,⟨Z865,(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z4105⟩,⟨Z1050,(R Z2193 u171 171),Z3427,Z1050⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1058,Z2217,Z3488⟩,⟨Z334,(R u121 Z1280 121),(R u110 Z2476 110),Z3946⟩,⟨Z548,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2697 u124 124),Z4022⟩,⟨Z875,(R u101 Z1895 101),(R u121 Z2940 121),(R Z4113 u63 63)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1127 u94 94),(R u60 Z2243 60),Z3689⟩,⟨(R u65 Z415 65),(R Z1340 u94 94),Z2547,(R (R Z3965 u14 14) u32 32)⟩,⟨(R Z647 u69 69),Z1728,Z2786,(R Z4043 u48 48)⟩,⟨Z903,(R u37 (R u7 Z1962 7) 37),(R u57 Z3015 57),Z4141⟩⟩,⟨⟨Z157,(R (R Z1206 u32 32) u56 56),(R u110 (R u101 Z2304 101) 110),Z3902⟩,⟨Z473,Z1421,Z2594,(R Z3984 u32 32)⟩,⟨(R u71 Z736 71),Z1773,(R u120 Z2886 120),(R Z4065 u32 32)⟩,⟨Z944,Z2055,(R u64 (R u62 Z3162 62) 64),Z944⟩⟩,⟨⟨Z289,(R u57 Z1239 57),Z2382,Z3923⟩,⟨Z500,Z1493,(R u60 Z2655 60),Z4003⟩,⟨Z800,Z1852,(R u57 Z2923 57),Z4086⟩,⟨(R (R Z994 u28 28) u148 148),Z2126,Z3328,(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1083,Z2221,Z3550⟩,⟨(R u7 Z344 7),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2493 57),Z3950⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1658 u94 94) u128 128),(R u101 Z2738 101),Z4026⟩,⟨Z879,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),(R Z4118 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1139 7),Z2254,Z3820⟩,⟨Z443,(R (R Z1362 u28 28) u155 155),(R (R Z2563 u58 58) u178 178),(R Z3969 u14 14)⟩,⟨Z683,Z1737,Z2798,(R Z4050 u32 32)⟩,⟨Z907,(R u101 (R u71 Z1988 71) 101),(R u121 Z3039 121),(R Z4148 u48 48)⟩⟩,⟨⟨Z162,(R u120 Z1215 120),(R u101 Z2317 101),Z3906⟩,⟨Z480,Z1428,(R Z2618 u179 179),Z3988⟩,⟨(R Z754 u95 95),Z1799,(R u120 Z2898 120),(R Z4069 u32 32)⟩,⟨Z950,Z2064,(R Z3258 u128 128),Z950⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1248 57),Z2415,Z3927⟩,⟨Z515,(R (R Z1497 u94 94) u95 95),(R u60 Z2662 60),Z4007⟩,⟨Z804,Z1869,(R u57 Z2927 57),(R Z4090 u48 48)⟩,⟨Z1011,(R (R (R Z2143 u46 46) u58 58) u170 170),Z3384,Z1011⟩⟩⟩,⟨⟨⟨Z35,Z1094,(R u60 Z2226 60),Z3641⟩,⟨(R u71 Z365 71),Z1316,(R u121 Z2516 121),Z3954⟩,⟨Z596,(R u37 (R u1 Z1678 1) 37),Z2753,Z4034⟩,⟨Z884,(R u110 (R u101 Z1933 101) 110),(R u121 Z2982 121),(R Z4130 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1161 71),Z2262,Z3868⟩,⟨Z455,(R (R Z1366 u28 28) u155 155),Z2570,(R (R Z3973 u14 14) u48 48)⟩,⟨(R Z699 u94 94),Z1753,(R u120 Z2833 120),Z4054⟩,⟨Z917,Z2011,(R u62 (R u57 Z3110 57) 62),Z917⟩⟩,⟨⟨Z184,Z1222,(R u110 Z2366 110),(R Z3910 u32 32)⟩,⟨Z484,Z1437,Z2643,(R Z3992 u48 48)⟩,⟨Z788,Z1818,(R u120 Z2908 120),(R Z4073 u32 32)⟩,⟨Z961,(R u57 Z2080 57),(R (R Z3262 u95 95) u128 128),Z961⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1265 121),Z2427,(R Z3938 u63 63)⟩,⟨Z526,(R u62 Z1509 62),Z2676,Z4011⟩,⟨(R u65 Z856 65),(R u37 Z1876 37),(R u121 Z2931 121),(R Z4101 u63 63)⟩,⟨Z1022,Z2170,Z3390,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1123 u94 94),(R u60 Z2233 60),Z3651⟩,⟨(R u71 Z370 71),(R Z1336 u94 94),(R u121 Z2529 121),(R Z3961 u14 14)⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 (R u65 Z1704 65) 101),(R u62 Z2771 62),Z4039⟩,⟨Z895,(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60),Z4134⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1177 u95 95),(R Z2274 u124 124),(R Z3898 u14 14)⟩,⟨Z467,(R Z1390 u95 95),Z2590,Z3980⟩,⟨(R u7 Z716 7),Z1759,(R u120 Z2841 120),(R Z4058 u48 48)⟩,⟨Z924,(R u120 Z2049 120),(R u121 Z3143 121),Z924⟩⟩,⟨⟨Z188,(R u120 Z1226 120),(R (R u110 Z2376 110) u126 126),Z3917⟩,⟨Z493,(R Z1469 u157 157),Z2647,Z3999⟩,⟨Z796,(R Z1843 u164 164),(R u57 Z2919 57),Z4080⟩,⟨Z970,(R u121 Z2106 121),Z3322,Z970⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1274 121),(R u110 Z2463 110),Z3942⟩,⟨Z538,Z1565,Z2683,Z4018⟩,⟨Z866,(R u101 Z1889 101),(R u121 Z2936 121),Z4106⟩,⟨Z1051,(R Z2194 u171 171),Z3445,Z1051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
