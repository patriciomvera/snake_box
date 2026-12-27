import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2186160 : Store4 := (node (node (node (node (node (lf 286725) (lf 35737416605713) (lf 131407076245678) (lf 123157785346106)) (node (lf 11879587985) (lf 1564735) (lf 3522845) (lf 11879587985)) (node (lf 121506840682651) (lf 119860593524930) (lf 3408241) (lf 121506840682651)) (node (lf 88255274378863047984037892) (lf 68725718605909) (lf 10469531676) (lf 88255274378863047984037892))) (node (node (lf 2483134469) (lf 3959873587) (lf 1777849) (lf 688195)) (node (lf 29138736029701) (lf 140200686117039) (lf 3522869) (lf 29138736029701)) (node (lf 12819112095) (lf 663631) (lf 3383707) (lf 12819112095)) (node (lf 6715398561535624495238) (lf 1843297) (lf 11274936360) (lf 6715398561535624495238))) (node (node (lf 40134926082057) (lf 105015777091735) (lf 3162371) (lf 13422788680)) (node (lf 118207768879251) (lf 869299194305118384) (lf 3547567) (lf 118207768879251)) (node (lf 87046200935750735069642768) (lf 51132995624981) (lf 15033171975) (lf 87046200935750735069642768)) (node (lf 1417261) (lf 6778560549) (lf 11543740460) (lf 1417261))) (node (node (lf 385041) (lf 1531963) (lf 3244301) (lf 123159664394326)) (node (lf 88520954912905) (lf 56630687899719) (lf 3359063) (lf 88520954912905)) (node (lf 2885984291) (lf 123709622509769) (lf 10201096216) (lf 2885984291)) (node (lf 4228243495) (lf 598057) (lf 13087719478) (lf 4228243495)))) (node (node (node (lf 1106053) (lf 4362477585) (lf 974931) (lf 13087801408)) (node (lf 1812111379) (lf 35738356211759) (lf 3178789) (lf 1812111379)) (node (lf 8117414157133615939724) (lf 7315497029) (lf 3539315) (lf 8117414157133615939724)) (node (lf 1368103) (lf 68725987057741) (lf 10469802012) (lf 1368103))) (node (node (lf 13221666949) (lf 169328347856916) (lf 8389615675) (lf 15033983072)) (node (lf 46732801187861) (lf 140200551866543) (lf 3506487) (lf 46732801187861)) (node (lf 1318945) (lf 1695943) (lf 11274616839) (lf 1318945)) (node (lf 6789194545579406164104) (lf 1585320401457250336) (lf 11275108392) (lf 6789194545579406164104))) (node (node (lf 92918464454789) (lf 101167352037526) (lf 3252619) (lf 14362001487)) (node (lf 118209782210711) (lf 565315) (lf 3195211) (lf 118209782210711)) (node (lf 123705863954589) (lf 12544200348022960848916) (lf 15436144742) (lf 123705863954589)) (node (lf 11068532859376786243596) (lf 15973802182) (lf 548916) (lf 11068532859376786243596))) (node (node (lf 1433735) (lf 105015911211163) (lf 3260687) (lf 17047404630)) (node (lf 7969822190145161576584) (lf 8486430125394151096454) (lf 3211615) (lf 7969822190145161576584)) (node (lf 11476983971) (lf 14564384921) (lf 10201235480) (lf 11476983971)) (node (lf 11745452199) (lf 8389501035) (lf 123157516910646) (lf 11745452199)))) (node (node (node (lf 1335431) (lf 106114751766697) (lf 1007667) (lf 12885590080)) (node (lf 10403111059) (lf 11732412989545260630046) (lf 3309867) (lf 10403111059)) (node (lf 4228128799) (lf 7315496973) (lf 3219847) (lf 4228128799)) (node (lf 88859811084653856798556166) (lf 68725718491165) (lf 94569274638376) (lf 88859811084653856798556166))) (node (node (lf 188423) (lf 1499191) (lf 208915598884956) (lf 1597564)) (node (lf 85771907383428) (lf 7084410014100092207262) (lf 3440955) (lf 85771907383428)) (node (lf 53330676293663) (lf 6510223433) (lf 12214919222) (lf 53330676293663)) (node (lf 828759099802157192) (lf 123709823844512) (lf 11543150636) (lf 828759099802157192))) (node (node (lf 92919001391241) (lf 101717107875993) (lf 3416479) (lf 2080847)) (node (lf 18143619768341) (lf 1614019) (lf 3342667) (lf 18143619768341)) (node (lf 123705863938201) (lf 12618104422856248672278) (lf 2080903) (lf 123705863938201)) (node (lf 6936768500368374268044) (lf 843877) (lf 14362001460) (lf 6936768500368374268044))) (node (node (lf 2214731785) (lf 103366643761306) (lf 3375385) (lf 17047486560)) (node (lf 10404369013426501156891) (lf 119310502125705) (lf 3375457) (lf 10404369013426501156891)) (node (lf 29140078338083) (lf 14564270233) (lf 126454038577176) (lf 29140078338083)) (node (lf 16040452263) (lf 8389501005) (lf 17047142454) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 3691421747) (lf 13651140118577370775602) (lf 126456722931776)) (node (lf 29139004465171) (lf 140200686117051) (lf 3391797) (lf 29139004465171)) (node (lf 4228112407) (lf 15906480325) (lf 3441021) (lf 4228112407)) (node (lf 127005338443943) (lf 53332690034775) (lf 105564391079976) (lf 127005338443943))) (node (node (lf 1368199) (lf 11437512784544503578646) (lf 2089198) (lf 117661166649416)) (node (lf 47832447000599) (lf 175926223028256) (lf 3408193) (lf 47832447000599)) (node (lf 35736342700049) (lf 5839167571) (lf 12886007872) (lf 35736342700049)) (node (lf 10994736881380318601250) (lf 6778806307) (lf 11543412780) (lf 10994736881380318601250))) (node (node (lf 95117487743109) (lf 12953526441) (lf 3178761) (lf 819284)) (node (lf 1261021641035644936) (lf 55531042021381) (lf 3424597) (lf 1261021641035644936)) (node (lf 106113677861009) (lf 14497276054) (lf 10200973336) (lf 106113677861009)) (node (lf 3288719403) (lf 843817) (lf 1015860) (lf 3288719403))) (node (node (lf 5436088337) (lf 103916399599773) (lf 3522841) (lf 15436054630)) (node (lf 981871590655615122) (lf 12175328519692063703106) (lf 3539297) (lf 981871590655615122)) (node (lf 55528894308389) (lf 14765744282) (lf 10469408796) (lf 55528894308389)) (node (lf 35737416622121) (lf 68726792233005) (lf 12482895930) (lf 35737416622121))))) (node (node (node (node (lf 548869) (lf 4362477613) (lf 139654017433774) (lf 12483067962)) (node (lf 14027071633) (lf 35738356244535) (lf 3178785) (lf 14027071633)) (node (lf 121506572230797) (lf 6241787981) (lf 3457393) (lf 121506572230797)) (node (lf 95119098552483) (lf 68725718605853) (lf 109961632350236) (lf 95119098552483))) (node (node (lf 2483200005) (lf 3691405347) (lf 1769656) (lf 1597524)) (node (lf 46730922074117) (lf 140200686117023) (lf 3359031) (lf 46730922074117)) (node (lf 10671579287) (lf 647239) (lf 10200743943) (lf 10671579287)) (node (lf 1384489) (lf 53332690051105) (lf 11274977320) (lf 1384489))) (node (node (lf 79791760533807327459983364) (lf 101717107859607) (lf 3187075) (lf 17047289928)) (node (lf 100615985504407) (lf 869299194305118368) (lf 3178821) (lf 100615985504407)) (node (lf 87046201075363972919820304) (lf 1531274456545771588) (lf 15033491552) (lf 87046201075363972919820304)) (node (lf 11068262641749675245580) (lf 59930162274341) (lf 12214255668) (lf 11068262641749675245580))) (node (node (lf 9961593105864873607174) (lf 11585104751532957909034) (lf 3162383) (lf 14362116182)) (node (lf 6789122479188201341064) (lf 98531217785703672605851654) (lf 3408215) (lf 6789122479188201341064)) (node (lf 6644080675) (lf 15101272279) (lf 13087473688) (lf 6644080675)) (node (lf 7449600047) (lf 7315742763) (lf 109963377180726) (lf 7449600047)))) (node (node (node (lf 1204357) (lf 97318524526761) (lf 974899) (lf 109964048269376)) (node (lf 1812127763) (lf 35738356211743) (lf 3309863) (lf 1812127763)) (node (lf 8117414157133615890572) (lf 5167947789) (lf 3252619) (lf 8117414157133615890572)) (node (lf 56627600613411) (lf 68725987057693) (lf 126454307012636) (lf 56627600613411))) (node (node (lf 13221798021) (lf 1387137825643986964) (lf 8255266875) (lf 819267)) (node (lf 46732801122309) (lf 140200551866527) (lf 3522871) (lf 46732801122309)) (node (lf 35736342749213) (lf 1958095) (lf 11275395112) (lf 35736342749213)) (node (lf 828759099802173604) (lf 1585320401323032608) (lf 126455112319016) (lf 828759099802173604))) (node (node (lf 92919001325701) (lf 106115288719529) (lf 3285391) (lf 15033172047)) (node (lf 7895918115861830975622) (lf 581699) (lf 3244363) (lf 7895918115861830975622)) (node (lf 106113677910169) (lf 1531274456545656852) (lf 1015815) (lf 106113677910169)) (node (lf 97318390292645) (lf 15973802150) (lf 13422362676) (lf 97318390292645))) (node (node (lf 927837191354318982) (lf 104466222637226) (lf 3293455) (lf 15033204832)) (node (lf 7969822190145161560200) (lf 8486466157489704943750) (lf 3277151) (lf 7969822190145161560200)) (node (lf 93469629776035) (lf 15101272265) (lf 117657945423896) (lf 93469629776035)) (node (lf 12819226795) (lf 68726792478765) (lf 12214632502) (lf 12819226795)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 811091) (lf 117660629778496)) (node (lf 1220629) (lf 106115691405495) (lf 3457325) (lf 1220629)) (node (lf 6375612447) (lf 14027432133) (lf 3375485) (lf 6375612447)) (node (lf 100616656707747) (lf 123709890977949) (lf 11274715176) (lf 100616656707747))) (node (node (lf 319495) (lf 65425170161687) (lf 1711436586065690716) (lf 2080835)) (node (lf 1237015) (lf 1581121) (lf 3277119) (lf 1237015)) (node (lf 53328528777241) (lf 6510223377) (lf 12482723847) (lf 53328528777241)) (node (lf 1400875) (lf 123709555343520) (lf 100067101294636) (lf 1400875))) (node (node (lf 110511187435657) (lf 12416639145) (lf 3449251) (lf 2080975)) (node (lf 13745439023113) (lf 1630403) (lf 3244369) (lf 13745439023113)) (node (lf 106113677893777) (lf 12618104419007622332438) (lf 85772107743256) (lf 106113677893777)) (node (lf 8707709976289488486540) (lf 6913040457) (lf 15033172020) (lf 8707709976289488486540))) (node (node (lf 3288473609) (lf 104466155389082) (lf 3408153) (lf 15435874404)) (node (lf 102815008792731) (lf 972888033719779464) (lf 3408225) (lf 102815008792731)) (node (lf 55528894275619) (lf 6241869851) (lf 10201563160) (lf 55528894275619)) (node (lf 16040583343) (lf 8389500973) (lf 105565599039546) (lf 16040583343)))) (node (node (node (lf 872488965) (lf 3959857203) (lf 7986798679) (lf 12885917760)) (node (lf 46732801122323) (lf 106115691372719) (lf 3424565) (lf 46732801122323)) (node (lf 6375596055) (lf 15906611405) (lf 3473789) (lf 6375596055)) (node (lf 127005875314855) (lf 53332690001951) (lf 11274838056) (lf 127005875314855))) (node (node (lf 1630343) (lf 11437512780695877238806) (lf 17114710206) (lf 123158724870216)) (node (lf 47832446984211) (lf 1441187619047604256) (lf 3440961) (lf 47832446984211)) (node (lf 53330676293657) (lf 6107603027) (lf 688135) (lf 53330676293657)) (node (lf 102816082665643) (lf 6778806341) (lf 117659287601196) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 12953526425) (lf 3211529) (lf 15435874388)) (node (lf 1261025489527685128) (lf 97926681079912863791333380) (lf 3473749) (lf 1261025489527685128)) (node (lf 123705863905425) (lf 118761685827734) (lf 100065759117336) (lf 123705863905425)) (node (lf 3288719399) (lf 827465) (lf 2080820) (lf 3288719399))) (node (node (lf 5436219409) (lf 106115557073053) (lf 3244315) (lf 17047535718)) (node (lf 1286173) (lf 1679555) (lf 3457381) (lf 1286173)) (node (lf 29140078338053) (lf 1810525) (lf 100066027552796) (lf 29140078338053)) (node (lf 4362477615) (lf 1957999) (lf 13893058618) (lf 4362477615))))) (node (node (node (node (lf 548899) (lf 35737416572945) (lf 1657385143260282928) (lf 12483264570)) (node (lf 7674638256168252833928) (lf 35738356244527) (lf 3244321) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 7315529805) (lf 3482023) (lf 6936696433977169445004)) (node (lf 95119098552453) (lf 68725987057749) (lf 10469670940) (lf 95119098552453))) (node (node (lf 11074084997) (lf 3959840803) (lf 8389615723) (lf 14362001475)) (node (lf 46732801155093) (lf 105015911309487) (lf 3408183) (lf 46732801155093)) (node (lf 12819095707) (lf 778319) (lf 10201653272) (lf 12819095707)) (node (lf 22542605918217) (lf 1585320401457348688) (lf 117659019165736) (lf 22542605918217))) (node (node (lf 79791760605864921497911300) (lf 104465954168998) (lf 3195139) (lf 688207)) (node (lf 118208171548823) (lf 869299194036617376) (lf 3227975) (lf 118208171548823)) (node (lf 88521357631641) (lf 1531274456545771540) (lf 819207) (lf 88521357631641)) (node (lf 11068532859376786292772) (lf 13134568224772871192612) (lf 12482723892) (lf 11068532859376786292772))) (node (node (lf 1302673) (lf 11585104751532957909018) (lf 3211535) (lf 126458199326806)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 3490135) (lf 7969822190145161576596)) (node (lf 6644129827) (lf 14564384969) (lf 109961363914776) (lf 6644129827)) (node (lf 12819243183) (lf 7181459499) (lf 12214501430) (lf 12819243183)))) (node (node (node (lf 1335429) (lf 106114751783085) (lf 1007715) (lf 12885549120)) (node (lf 82814444134824463330082835) (lf 34638576148527) (lf 3522857) (lf 82814444134824463330082835)) (node (lf 2214846491) (lf 7315628109) (lf 3449251) (lf 2214846491)) (node (lf 56628540153895) (lf 68725718556749) (lf 10469998620) (lf 56628540153895))) (node (node (lf 7231862348606289805445) (lf 1387137825643986964) (lf 1711436586065690716) (lf 1597540)) (node (lf 86321931657363) (lf 140200551833775) (lf 3359035) (lf 86321931657363)) (node (lf 35736342749209) (lf 1712209) (lf 11543085063) (lf 35736342749209)) (node (lf 828755251310133384) (lf 123709823844560) (lf 11275305000) (lf 828755251310133384))) (node (node (lf 110511187370117) (lf 106115288719513) (lf 3326211) (lf 819279)) (node (lf 7896026205551422750854) (lf 680003) (lf 3260747) (lf 7896026205551422750854)) (node (lf 88521223381137) (lf 1761367) (lf 1106044) (lf 88521223381137)) (node (lf 103915460059301) (lf 15503769766) (lf 647220) (lf 103915460059301))) (node (node (lf 1187857) (lf 104466222637210) (lf 3326223) (lf 126458870415456)) (node (lf 1269787) (lf 5436416069) (lf 3318163) (lf 1269787)) (node (lf 1351717) (lf 123709622395033) (lf 123155503644696) (lf 1351717)) (node (lf 16040452267) (lf 8389501029) (lf 126456051843126) (lf 16040452267)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 811059) (lf 123158187999296)) (node (lf 29138736029715) (lf 106115691405487) (lf 3522861) (lf 29138736029715)) (node (lf 2080595991) (lf 14832771277) (lf 3391869) (lf 2080595991)) (node (lf 127004935774371) (lf 123709890863261) (lf 100066832859176) (lf 127004935774371))) (node (node (lf 581639) (lf 11437260579116744491030) (lf 1711436586065690716) (lf 13422420040)) (node (lf 47830433718291) (lf 35738356162593) (lf 3350935) (lf 47830433718291)) (node (lf 35736342732817) (lf 101553310987325458780586000) (lf 12483354682) (lf 35736342732817)) (node (lf 32438747504683) (lf 6913040483) (lf 105564659515436) (lf 32438747504683))) (node (node (lf 110512261243017) (lf 12416639129) (lf 3514795) (lf 14362001492)) (node (lf 10330320810210796666888) (lf 55531042054213) (lf 3375445) (lf 10330320810210796666888)) (node (lf 123705863938193) (lf 119311441649815) (lf 92369177608216) (lf 123705863938193)) (node (lf 8707709974640019669132) (lf 6913040425) (lf 819252) (lf 8707709974640019669132))) (node (node (lf 5435957257) (lf 106115557187757) (lf 3424537) (lf 1015908)) (node (lf 102814874558611) (lf 972891882211819656) (lf 3490145) (lf 102814874558611)) (node (lf 29140078370853) (lf 6376087579) (lf 17046896664) (lf 29140078370853)) (node (lf 1450033) (lf 68726792429645) (lf 12482797626) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 3557187619) (lf 7986798647) (lf 17047224384)) (node (lf 29139004497941) (lf 106115691372703) (lf 3473717) (lf 29139004497941)) (node (lf 6375858207) (lf 14832738445) (lf 3506557) (lf 6375858207)) (node (lf 127005338427555) (lf 12913153249393756454942) (lf 13087604776) (lf 127005338427555))) (node (node (lf 40133852209157) (lf 11437512784544503480342) (lf 2089150) (lf 13422592072)) (node (lf 47832447049751) (lf 175926222913568) (lf 3506497) (lf 47832447049751)) (node (lf 53330676293649) (lf 5704933395) (lf 1106004) (lf 53330676293649)) (node (lf 102815948431523) (lf 7315693637) (lf 123156845821996) (lf 102815948431523))) (node (node (lf 95118293049477) (lf 12416524441) (lf 3178765) (lf 1015892)) (node (lf 1261025489527668744) (lf 112163408068740) (lf 3490133) (lf 1261025489527668744)) (node (lf 123708011454609) (lf 118761685827734) (lf 102264782405656) (lf 123708011454609)) (node (lf 4228259887) (lf 827433) (lf 102266795671606) (lf 4228259887))) (node (node (lf 10805715081) (lf 105565801365676) (lf 3277083) (lf 2080892)) (node (lf 51129237069845) (lf 1794253) (lf 3285391) (lf 51129237069845)) (node (lf 55528894341157) (lf 53332555817045) (lf 102265050841116) (lf 55528894341157)) (node (lf 35737416605737) (lf 13503516619794991923246) (lf 12482936890) (lf 35737416605737))))) (node (node (node (node (lf 9518817198302440767492) (lf 4362477609) (lf 1007735) (lf 17047175226)) (node (lf 1543675923) (lf 35738356244511) (lf 3277089) (lf 1543675923)) (node (lf 8117414157133615939732) (lf 6241755205) (lf 3359091) (lf 8117414157133615939732)) (node (lf 94569074278532) (lf 53332555767837) (lf 123155772080156) (lf 94569074278532))) (node (node (lf 11074183301) (lf 169328347856932) (lf 8389615707) (lf 15033172035)) (node (lf 29139004465157) (lf 140200551866551) (lf 3424567) (lf 29139004465157)) (node (lf 12819095703) (lf 909391) (lf 10469212167) (lf 12819095703)) (node (lf 10920688686960707141640) (lf 1585320401457348640) (lf 123156577386536) (lf 10920688686960707141640))) (node (node (lf 84122371432581) (lf 104465954168982) (lf 3227907) (lf 1695828)) (node (lf 118209782161559) (lf 869298094524989600) (lf 3162443) (lf 118209782161559)) (node (lf 106113677910173) (lf 1531270608053633044) (lf 1106020) (lf 106113677910173)) (node (lf 11068532859376786292748) (lf 1892455) (lf 12885426228) (lf 11068532859376786292748))) (node (node (lf 1433745) (lf 11585104749883086422042) (lf 3244303) (lf 14362312790)) (node (lf 7969822186296669536392) (lf 7896134315035445444742) (lf 3539287) (lf 7969822186296669536392)) (node (lf 11208532131) (lf 119311441666201) (lf 10201194520) (lf 11208532131)) (node (lf 16040468655) (lf 1941613) (lf 117659958689846) (lf 16040468655)))) (node (node (node (lf 1597573) (lf 106114751783081) (lf 1007699) (lf 13893107776)) (node (lf 10134659219) (lf 34638576148511) (lf 3195179) (lf 10134659219)) (node (lf 2214846487) (lf 6241755149) (lf 3187075) (lf 2214846487)) (node (lf 56628540137507) (lf 68725718556701) (lf 17046929436) (lf 56628540137507))) (node (node (lf 73735) (lf 169328347742228) (lf 208915598884972) (lf 1015875)) (node (lf 86321931657349) (lf 140200551833759) (lf 3391803) (lf 86321931657349)) (node (lf 53328528793625) (lf 6510223437) (lf 425991) (lf 53328528793625)) (node (lf 828759099802173576) (lf 1013430876934635680) (lf 17047027752) (lf 828759099802173576))) (node (node (lf 110512261111941) (lf 12953526455) (lf 3350935) (lf 1015887)) (node (lf 1253401) (lf 811075) (lf 3293515) (lf 1253401)) (node (lf 106113677893785) (lf 12618104422856248672326) (lf 2080775) (lf 106113677893785)) (node (lf 130303739125925) (lf 130857387475110) (lf 688180) (lf 130303739125925))) (node (node (lf 2214731789) (lf 855787295844155546) (lf 3358995) (lf 15033401440)) (node (lf 10404368998033204142098) (lf 44535120437257) (lf 3342687) (lf 10404368998033204142098)) (node (lf 29139809902627) (lf 15101272217) (lf 10201366552) (lf 29139809902627)) (node (lf 12819226791) (lf 7315693613) (lf 12214829110) (lf 12819226791)))) (node (node (node (lf 1597603) (lf 106114751733905) (lf 679987) (lf 12885721152)) (node (lf 46730922074131) (lf 106115691405471) (lf 3375413) (lf 46730922074131)) (node (lf 6375596059) (lf 14832738501) (lf 3416479) (lf 6375596059)) (node (lf 100617059377319) (lf 123160135155916) (lf 102265856147496) (lf 100617059377319))) (node (node (lf 1237127) (lf 11437512784544503578662) (lf 208915598770268) (lf 13422461000)) (node (lf 30238650343447) (lf 175926223028272) (lf 3375425) (lf 30238650343447)) (node (lf 53330676293661) (lf 123709085524113) (lf 12885426183) (lf 53330676293661)) (node (lf 10994736874783114616866) (lf 7181475939) (lf 109962706092076) (lf 10994736874783114616866))) (node (node (lf 9887797112474236461060) (lf 106115288604825) (lf 3547567) (lf 15033172052)) (node (lf 1261025489527685140) (lf 55531042086981) (lf 3391829) (lf 1261025489527685140)) (node (lf 123708011454621) (lf 14497276102) (lf 94568200896536) (lf 123708011454621)) (node (lf 8707709976289488437388) (lf 843849) (lf 15435874356) (lf 8707709976289488437388))) (node (node (lf 3288604689) (lf 106115557187741) (lf 3490073) (lf 2080868)) (node (lf 120409073885339) (lf 630851) (lf 3514795) (lf 120409073885339)) (node (lf 29139809902597) (lf 6107586587) (lf 92369446043676) (lf 29139809902597)) (node (lf 35737416622125) (lf 68726792429613) (lf 109963645616186) (lf 35737416622125)))) (node (node (node (lf 2483101701) (lf 3557187603) (lf 7986667575) (lf 13422362691)) (node (lf 46731190542357) (lf 140200686117047) (lf 3506485) (lf 46731190542357)) (node (lf 10805829783) (lf 8707854109071898083468) (lf 3539325) (lf 10805829783)) (node (lf 127005875298467) (lf 12913148743045081579550) (lf 109962437656616) (lf 127005875298467))) (node (node (lf 40133852274697) (lf 93696104730988573316399126) (lf 17114710206) (lf 126457259802696)) (node (lf 100615582834835) (lf 106115691389089) (lf 3522881) (lf 100615582834835)) (node (lf 87045020344130017658339344) (lf 6107619411) (lf 14362001415) (lf 87045020344130017658339344)) (node (lf 95669055742114) (lf 7315693605) (lf 11543543852) (lf 95669055742114))) (node (node (lf 112711552966797) (lf 864792845495894168) (lf 3195149) (lf 2080852)) (node (lf 101715094462601) (lf 1630279) (lf 3539285) (lf 101715094462601)) (node (lf 2617548835) (lf 14430027926) (lf 105563317338136) (lf 2617548835)) (node (lf 4228243499) (lf 6778593321) (lf 105565330604086) (lf 4228243499))) (node (node (lf 11879456905) (lf 103916332482716) (lf 3326235) (lf 11879456905)) (node (lf 10478164982626875818004) (lf 1794243) (lf 3309935) (lf 10478164982626875818004)) (node (lf 55528894275589) (lf 68725987057755) (lf 105563585773596) (lf 55528894275589)) (node (lf 3288703017) (lf 140203773452463) (lf 117660227125306) (lf 3288703017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd4a33fc203056d 0x1a0e20f86818172 0x5260aa814900d5 0x10ba342c5170931) (w 0x114c24d46878852 0x111c28584ca8d13 0xac2345c00705f2 0x135a158c06500ce)) (q (w 0x115c25f44d78a2e 0x1a3610c8228897f 0x13ea347c21b044d 0x1a4624e84fb8a0a) (w 0x1c223c449088d 0x111428884648893 0x128a349c00700c6 0x1a5625b84a38a42))) (q (q (w 0x12e434bc5170a29 0x1a6e15c84310d33 0x1a6a34ec6990571 0x86c114469b8276) (w 0x1a8622a84dc8d3f 0x8a4351c6890a31 0x18e2352c21b086a 0x5f411346a786d2)) (q (w 0x1aae0ba82268d53 0x113e031844f08d9 0x1162236c05b03ad 0x18c02284630a1e) (w 0x11662838418808b 0xd0c356c6a1093d 0x10441df83bd044e 0xd0a1dec431086e)))) (q (q (q (w 0x126c26c82270782 0xef61de851908a6 0x141c1dfc5210a25 0x10f21e0c4190862) (w 0x145c2394507853e 0x1ac606c86af8932 0x129a250c4570941 0x4dc1d344a78a1a)) (q (w 0x115c25546b3870e 0x1ad634b85008957 0x13ca35bc4b90579 0x1ae61d385150a2e) (w 0x12f427ac4f709e9 0x1af634c82bc8d77 0x32a35fc2810879 0x1b061228249024e))) (q (q (w 0xbe423285110991 0x188c00c46c380c6 0x123e288848e8c47 0xf32362c6850971) (w 0xe3c21b46c785ca 0x114427983aa8d93 0x1b3619c83468d97 0xbd4179831305b9)) (q (w 0xc4e14c843c85bb 0x61a367c6770c06 0x1b460d881af02ce 0x124a369c20f00d5) (w 0x115c24044938a0a 0x64e0c982488903 0x79436ac12100d5 0x1b5e27b851c83cb))))) (q (q (q (q (w 0x8da14bc29700d5 0xb4c17946d98432 0x1b6e00c82d185a2 0x10c236ec3710845) (w 0x1b861a486df881e 0xe3c371c4290861 0x1b9e172835a8dcb 0x114624c84510d6d)) (q (w 0x7ac0354499845e 0x1ade356822c83d7 0x1aa374c6ad068d 0xe141d546eb832e) (w 0x6bc0b381b08ddb 0xa84151806a8ddf 0x7241f181b88de3 0x97436e46f38386))) (q (q (w 0x1bde154826a8deb 0x18fa37cc2a7048d 0x82c03546fb876a 0x9c409081ea8dfb) (w 0x83c160412184da 0x83e14a829683d7 0x9c214ac1bd04e1 0xaac035429781e6)) (q (w 0x86c11646ff8552 0x1c0e152826a8e03 0x1c16110828304c9 0x1c0a264c4c905f1) (w 0x104421847038376 0x1c260de826a8e0f 0x115428c84dd0dc1 0x114e24d849f08a6)))) (q (q (q (w 0x146422ac50d09b1 0x7cc0f6826a89b3 0x143428c44038806 0x1c2e351842e8dc3) (w 0xbe2386c21b045a 0xd5a221c443098e 0x66c1e644c785ca 0x1c4625185128e1f)) (q (w 0x12ca1dfc3bf0959 0x18c148846909fa 0x85c12b82c48523 0x1484270446982b2) (w 0x1386052822e8967 0x13f609d86bd085d 0x8ea206c40d085d 0xada389c0310066))) (q (q (w 0x10a4141842f0d32 0x1c5e10183f30e2b 0x63620e818d046d 0x1aaa38cc0c70491) (w 0x13dc23b471b8436 0xbe422584cc8e3b 0x133605283468897 0x1c7e0638251048d)) (q (w 0x1b32390c2d50695 0xe1c390472385aa 0x35a392c0a90e43 0xe8c06b47278276) (w 0x1ca6063835a8747 0xeaa265c4cb05f1 0x66c122472b8662 0x119623280628e5b)))))) (q (q (q (q (q (w 0x11d222bc45708f1 0xfb421744758a1a 0x854106806a88f3 0x2e420f82388e5f) (w 0x1cce26c83448e63 0x105c1a24735886a 0x89a39cc22b0e6f 0x103c1a2473b8432)) (q (w 0x1cfe1b584228e7b 0xd123a0c6950e61 0x1541794743870a 0x136421842f386e2) (w 0x7bc36a47458e86 0x8a20f7c249048e 0x11de23b84f7093e 0x37236ac2190475))) (q (q (w 0xf7433b447788ee 0x1cf421847478b5e 0x13dc28c84dd0e93 0x143624d849f0a1a) (w 0xae23a5c0a508ed 0x1abc06a474d8d2a 0x93c12340d58452 0x134626882f88e9f)) (q (w 0x8a43a8c6ad0689 0x1d561b183588ea7 0x17c228ac6cb0a29 0x1662365c669083e) (w 0xe1421b475787ba 0x143c22080068eb3 0xcfc1cc834e8eb7 0x1d7e0de816a8ebb)))) (q (q (q (w 0x1d860c181bd03a1 0x10c23b1c2a70879 0x126e114849b0dc2 0x1b8620584090ea5) (w 0x10c23b2c19b0d8d 0xffc1e54767880e 0xce41a943ff8332 0x10c4207834286a7)) (q (w 0x137436b84368ed3 0x1b5e1f9843689bb 0x1aa3b5c0930451 0x1b4a157c2ad055e) (w 0x86435546d3842e 0x5f40ba85a88d57 0xa7414d806a8edb 0x2c601380b08537))) (q (q (w 0x91c12280c30dd5 0xcac19483ce8187 0x1bae19c8344879f 0x632060c0c106b1) (w 0x194c107418d8432 0x2a424d476f8532 0x118c28784828937 0x4fe031813f0907)) (q (w 0x163a241c48300c5 0x194c14d47718626 0x10c214dc29f0aa2 0xc740e947338e66) (w 0x1cdc11441d38636 0x3260648246863b 0xeba123c1f300d5 0x111c23d43af866e))))) (q (q (q (q (w 0x9aa223c0ef000e 0x148422c447b8376 0x1cde07a826c88b3 0x604220850f0911) (w 0x2040f24441800e 0x79629084ac8103 0x1122222c445000d 0x12b610f821d02ee)) (q (w 0xd4224dc38f0935 0xba23b9c3390172 0xb4c17342e985a6 0xbae16982ea85cf) (w 0x10020d0c0390341 0xdc06644018656 0x32e01b80ca819b 0xb8a19ac3210669))) (q (q (w 0xbc02142e3806a 0xe76192839c8087 0xff21cfc325073d 0xb2416d4327864e) (w 0x646019819085b7 0xb72022c02f0089 0xcac20142d185a2 0x30e12880c285bb)) (q (w 0x18a003c44d000d 0x118c03143fd88ce 0x18e23580628807 0xbe2046c46f0119) (w 0x142420c42f9899e 0x236290808c8833 0x1392226c5050a05 0x145c257446389ee)))) (q (q (q (w 0x11ae260849488cf 0x100a237c4c10919 0x144422f44038a1e 0x1116288844488bf) (w 0x1312246c5110991 0x13b403144958a16 0xbe627682f880c7 0x1a23fc4b508fd)) (q (w 0xbec00c4007896a 0xb4e169801885f7 0x6217fc2ff0031 0x18b400c44af8b3a) (w 0x13063048018896b 0x62262c5e10031 0x18c400c44c98ac6 0x663148018899f))) (q (q (w 0xc0200ac0150601 0x5c180400f801e 0xc8c16582e2802f 0xb8e19482e88597) (w 0xbaa173c32905cd 0xec16942e98652 0xbae29584ae85a7 0x188a180c5470969)) (q (w 0x14e426043298a7a 0x12d629884c4895f 0x133a260c5250991 0x150c00c44c58a9a) (w 0x132620f87728033 0x12ba267c4290e19 0x3c30781bd002a 0xfd40c044e58c1e))))))) (q (q (q (q (q (q (w 0x1d6c22484890996 0x3c00a83288303 0x8e21fac647037a 0x3cc13744898432) (w 0x16a2107c20f00d6 0xee422c426f87da 0x13de1db845889db 0x9d41068215041d)) (q (w 0x140e153826a841b 0x141610e821f0891 0x8a4284c6850949 0x13ba285c2190912) (w 0x9e4236450f889e 0x7ec1f486c288db 0x9e402d81d08a23 0x48c04880cc8a2f))) (q (q (w 0x16842cd86928a43 0x14ae35f87308a4b 0xada29cc3650c81 0x294114453d840e) (w 0x167619e83448ac7 0xd122f0c3630761 0x8d21d1c4c90746 0xf341ad81890166)) (q (w 0xe8a304c2e506ca 0x127c259871d0d42 0xe8e05c8339092e 0x11c2307c3650845) (w 0x114434f44718966 0xc401780d88c47 0x18b61aa82488c53 0xb1c161829d0e5d)))) (q (q (q (w 0x1b141134631849e 0x1c3610d85628c8f 0x1d6e16682cf08b1 0xada0a1c4830285) (w 0xd1a3b9c1f9050a 0xc1e2468345060e 0xd1e19083250751 0x130c11284ed05b5)) (q (w 0x8962688443000e 0xae216dc5050995 0xa3c11c44438276 0x130e09c83fc851f) (w 0x193431585450d85 0xb34164834289db 0xe341f8842c859b 0x45608a82648eeb))) (q (q (w 0x4be09780b701b5 0x11123bbc1390579 0xf2a3bcc46502de 0xee4224477b833e) (w 0x2dc14743b98996 0x434132428f8442 0x1dfe34b86e28efb 0x1df6143877d0571)) (q (w 0x12a234dc3850d35 0x11fc268478188c6 0x98c13283e301de 0x682077c2650116) (w 0x6861e683c903e2 0x89a0f8c6a30dc5 0x5e41e4c42f0d46 0x12842b1447f87da))))) (q (q (q (q (w 0x2943a1878389be 0x1af635e84368f0b 0xdec3c3c1290761 0x1de60bb87788f13) (w 0x6fa3c5c36306ad 0x1e0426441bf82d2 0x5fc11547818e62 0x6fe0f481be8f1b)) (q (w 0x7a615c86c50e19 0x1e123a5c13b0e95 0x4c415c47858432 0x10123c8c28b0f1f) (w 0x35a219c4330d6a 0x116424b46b58266 0x1e56052850a8f27 0x10f421c81f30801))) (q (q (w 0x1e6626b84e28f2f 0x1e6e19c8345069e 0x100210bc217058d 0x1e7621e84390542) (w 0xd123cfc4bf0579 0xce41a747a189ae 0x100c22e80568f47 0x117635d83a88807)) (q (w 0xea235dc79f09f1 0x1044216479f8662 0x1e863d084f28f4b 0x1d0a35cc6b90861) (w 0x1d123d3c339014a 0x8a23a2c339070a 0x10ba256c22f095a 0x144436187a9884a)))) (q (q (q (w 0xfa43d447ab83f6 0x1eb61ee86028f53 0x108c12987af8b2e 0xe141b186008f63) (w 0x1814366834b0bfe 0x17fc1b285f68d9b 0x103c3a847b385aa 0x29438384310ac6)) (q (w 0x128422a831c8ea3 0x2943a8851f0a32 0x1e9c1c284dc863b 0xdac2ff855d0c02) (w 0xf6c2fb836506e2 0x180c3d8860507da 0x141404a82288ea3 0x1e9e23283fd088a))) (q (q (w 0x1d462e287510bf9 0xe661cd83990d85 0x816102813d0579 0x1b0a3d8c3db0c05) (w 0xaf43c88289027a 0xdfc26547b5856e 0xc36218842f061a 0x1eaa3dbc4270861)) (q (w 0xdbc21147b98712 0x1ef61b484228f77 0x15743d886f50bed 0x1044217455d8f5e) (w 0x25c05184448bef 0x1ebe1c283a6812f 0x8642e247b18276 0x1f061b284c68f7f)))))) (q (q (q (q (q (w 0x12323e1c1a501b1 0xe723e2c37f0712 0x96421147c789d2 0x35405285fc8f93) (w 0x1d442ee85c50432 0xfc428840d58aba 0x158a3e5c2090a23 0x2e410c80a50d62)) (q (w 0x17743e6c5c50d63 0x1f3e2fe855d0ea2 0x135c1c286df0e85 0xe1418e46df8d2e) (w 0x15742e286050e87 0xdec3b347d18bfa 0x4a415a83b10472 0x17cc1ac80b301aa))) (q (q (w 0x1eb42cb86050f92 0x1a2428c84970946 0x1d442ee82190ac6 0xd8c2fe855d0b8a) (w 0x1f3c2ff87d10c02 0x17fc3e685fc81ab 0x1d442ee87c906c6 0x1d9e3d685970aba)) (q (w 0x1d9e3b387d10c01 0x109c22584eb073d 0x1af42188305084a 0xe143d7812f0756) (w 0x12ec23a84b90d2e 0x4ec15e84bd09ea 0x17cc300834d0bfa 0x17742ae80d50ece)))) (q (q (q (w 0x17e42fa86050ea2 0x17fc05c80da825f 0xaf425d8475025e 0x1d442ee86010276) (w 0x1d9c2f980d50aba 0xac4093824681ab 0x4be21e843906b2 0x1f3c2ff83630c0e)) (q (w 0x17ec29a876701aa 0xd8c09740d58ea2 0x125c251852b0bfe 0x14d42e282190ac6) (w 0x15743a885dd0bf6 0x4ec15e412f8566 0x4be09785fc848f 0x157412382b18c02))) (q (q (w 0xa2c1778044860b 0x8e403a83430512 0x28c0698407081e 0x1b7c21887070756) (w 0x180409d85fd070a 0x135c34b84f5025e 0x12dc25c84bd0946 0x177430285f9060a)) (q (w 0x3543d6855d0ea2 0x157405285c480eb 0x10dc21385108147 0xfac21740d38862) (w 0xdfc3dc412f884a 0x17f2069c28b01a6 0x34c15c40a38146 0x12e436f85fc85df))))) (q (q (q (q (w 0x18142ae813b0572 0x128411485c4860b 0x28c18280d30a3e 0x177403a80d500e6) (w 0x17d429986050ea2 0x1d442ee87bf0bf2 0x1ecc30140738562 0x1a8421186cd0a56)) (q (w 0x158c24b849f0946 0x165c12c855d014a 0x86403985f30f5a 0x17142fe87510bba) (w 0x145421b40738c0e 0x28e10c852a80eb 0x3560a9814700d5 0x8a2158c1730891))) (q (q (w 0x5fc28284450132 0x4741fe409982e6 0x7741d583a700f6 0x3ac08f80e680f7) (w 0xc1610482bc823f 0xee21c1c3830f6d 0x1cf421643b9876e 0x14563e1823a8a23)) (q (w 0x1a1434b87a5044d 0xbc617882e68a57 0x15a2299c38b0d71 0x61a29ac0a9013a) (w 0x6bc00580130426 0xd5417886c1035a 0x108c0c3c03b0492 0xec124812700d6)))) (q (q (q (w 0x9141e581f3079e 0x6b2178c19b0e1e 0x3aa0d6c1ab00fe 0x6bc1b880810162) (w 0x2fc063805105ce 0x49c03581ad05e2 0x924122803b03e6 0x66c1e7870f0796)) (q (w 0x28401e80dc8163 0x32e09180ca807b 0x98c0b081d90d25 0x6c206ec13d056a) (w 0x1e841d3412380aa 0x1a8428c851083b3 0x185c10185be85e3 0x184410185b886ab))) (q (q (w 0xe3c26e8344879f 0xe1c0ec4345813e 0x66c0c341d9826e 0x24604880ca830f) (w 0x10a411f87110859 0x6140d840cb8442 0xdc01c824889bb 0x135c34b8768806f)) (q (w 0xe2c09b80748493 0x1576157843c80eb 0x1ca2fac17d0459 0x17ee21485f98ec6) (w 0x1cd22fec4010871 0x27e19c838f013e 0xb1c16082a101a9 0xec31682e681ab)))))))) (q (q (q (q (q (q (q (w 0x9122ffc70f0336 0xb9a0cbc197054a 0x128427c42a58076 0xa4e149824485cf) (w 0x1e603c80770809 0x21418f810101f1 0x7340e581cf04da 0x164005802b004a)) (q (w 0x40635184368057 0x142a0e5c74d0db1 0x12ac20c41cd8506 0x4f41fe41cf8e62) (w 0xc7e15b82bd050a 0xba2171c03b05c5 0x97409142e98076 0x2c612980b08247))) (q (q (w 0x14920f7c03703dd 0x9dc10744198a52 0xe661928398841f 0x1eaa03dc34700f5) (w 0xb2411243478412 0x19e0338400844b 0x13e612b805101c5 0x1d4a292c0f706f1)) (q (w 0xe1c05486078672 0x1ae60c1875e8c5b 0x1122241c4830281 0x10da0b7c17702de) (w 0x3dc13646c18712 0x1b7e0dd81d08d9b 0x10a438086a30869 0x1cf61fb817d0e23)))) (q (q (q (w 0x1cf239cc4d70e71 0xa64135473d870a 0x9e407b82948e9b 0x29e0538504852b) (w 0x1a1434b87070451 0x1d7e203842e8ea3 0x1d9e1b483710549 0x5a40ce8517041d)) (q (w 0xf8431e416782ce 0xf6c2d4416987ba 0x5a4107c59f033b 0x1e8613c87088ed3) (w 0x1e962d483d10b55 0xf661ee83d90ce5 0xa5400b47ab8f4a 0xa5402f80168f5b))) (q (q (w 0x1ebe10c8730852b 0x1bf20cec1690339 0x1bf600887610426 0x19d20cac1950d71) (w 0x1ece2d686b987ba 0x1a02384c2810e11 0xc6c08446818672 0x16b414b86fc8f6f)) (q (w 0x9e40de82950d72 0xf2e16e83ca852f 0xf2a357c6af01ad 0x4410681670e9a) (w 0x1dea0b3c1bd04f2 0x9e40de850305ba 0xb761c084ec841b 0x128c34b875f046d))))) (q (q (q (q (w 0x62415b84b70972 0x5ae0e8816b03ea 0xe34244810f0d85 0x1ea43af81fb084e) (w 0xadc15c842f086e 0x1a2425184bb0a32 0x5ac0b68227092e 0x9ac14086ff00da)) (q (w 0x6f4008826f0b5e 0x654294859b0b42 0x168c2cc85950432 0x83413c8295052e) (w 0x185a0e8c167032a 0x7440b383cb87ba 0x140e1ee81d089db 0x1a2425d87090a79))) (q (q (w 0x140c2f58219044e 0x744106827909da 0x864384816a89db 0x75430b85eb07ce) (w 0x744276816d02f2 0xa5c13c81bd052a 0x17540b3c20d02ce 0x102c11a416b87ba)) (q (w 0x1d843d241d1847a 0x8d6362868c841b 0x1bf40ea80f30f6d 0x83404087ab0306) (w 0x6f414a83d90f42 0x463d682790022 0x75632c80a50add 0x42106c11901ad)))) (q (q (q (w 0x6540b3859302d6 0xe1435e40118022 0xdac1b182a482cf 0x656153867c82d7) (w 0x8f619584390ca5 0x71214ac2530355 0xd7a14bc1fd02ea 0x4f4227432b818e)) (q (w 0xf660ba822e86bf 0xf9e186809502dd 0xfb41a184d90859 0x29c117442d85aa) (w 0xfc41c88436814f 0x13661f884368723 0x1a4a276c3f10d81 0xb841a7450382be))) (q (q (w 0x194e05c8794869f 0x1332182c13d0609 0x17fc21144cd85aa 0xc0c1d445ff84a6) (w 0x102c23f4303874e 0x191c15e43a9880e 0x90c37346478816 0x90e1b186c70846)) (q (w 0x1a4e31c83df0cc5 0x158a292c3930a49 0x1ab4266445188a2 0x1c2605287268dfb) (w 0x199a393c6fd0ac5 0x17aa3a6c5ef083e 0x10b23afc59507ba 0x10b62048407070a)))))) (q (q (q (q (q (w 0x1aa0a4c23d0291 0x8f4090406b847a 0x7be11e81ee8243 0x1bc2061c23d0185) (w 0x8f437f46f1847a 0xabe11e82ae8dff 0x5a040c23d0101 0x8f43974017847a)) (q (w 0x5611e80148e5f 0x18c2007c23d001d 0x8f42ae4631847a 0x35611e80d48abb) (w 0x42369c23d0da5 0xea433b4011847a 0x34c01f80da847b 0x146412382b90466))) (q (q (w 0x127c344871d0976 0x81c22840d38276 0xf9c11440db8cba 0xfa425c86850d2e) (w 0x188427e82470c8e 0x1d0c10386450a76 0x101c205813b01b6 0x8ce3a185a281b7)) (q (w 0x19aa06dc0db0b5a 0xf9e33785a70752 0x15143158791068d 0xfc41bf85eb0c9a) (w 0x91c217843107da 0x114620384bb0a32 0xbbe18282ef048d 0x179a323c41b0cf1)))) (q (q (q (w 0x191c333477b8836 0x17b420f86648c8f 0x1dee20e877a8f43 0x117609d845d0571) (w 0x1e96331841b0ce5 0x1eb6336841b0cc1 0x1ede21e82410ea9 0x1ee62f5841f0cc5)) (q (w 0x1efe2f1841f0c71 0x1f0e31f841b0c71 0x1694127841f0b29 0x93c3dc47cd8b32) (w 0x1dec3d047cf8c2e 0x19cc20e85ea8ef7 0x1f4620e85948f43 0x1f4e2f2841d0cb5))) (q (q (w 0x1f5633c841d0bdd 0x101c205847f0cb1 0xd941b587ac8faf 0x196c20d86548fb3) (w 0x1f7610182468fb7 0xf74335836b02d1 0x102c0528753070a 0x10742f441698812)) (q (w 0x107431f47df8cda 0x246048826c8c7f 0x143a334c41b0cd1 0x91c08d839f03f6) (w 0x13d425d87090f3e 0x127c344837d0e3a 0x1d2c1148753007e 0x4ec05284090816))))) (q (q (q (q (w 0x46e334867a807f 0x1974327854b007d 0xdf61e8865a807f 0xfe01f87430cb2) (w 0x143e32b84cd0cd5 0x1f6431d83630f85 0x195c3c1850e8cd3 0x1e92287c4090816)) (q (w 0x16ba38ec7db0e4e 0x19da11ec67d047a 0x1e0e2d7874b87be 0x186630b83d30c31) (w 0x2943cfc3850dc1 0x1f863ed86470fb3 0xd9432087d90c6d 0x1f6430847e18fc2))) (q (q (w 0x1f643e947e38c36 0x18f23ecc5070faa 0xf7c33a47e587ba 0x195420f85e48fcf) (w 0x1f8e06d87e28fd3 0x1f343e783a90e99 0x1f8e3f182b3049e 0xaf23f5c3cb0f99)) (q (w 0x143425d837b0f0e 0x75432c82290d12 0x33c20583a9040e 0x1fb60a483b08f0f) (w 0x1e1e21087870d71 0x16b4137870b0ac5 0x101c20587870b46 0x1e1e3f587e307ce)))) (q (q (q (w 0xacc3e683dd0f9d 0xf7433547878f0e 0x19023e7c0db0f9b 0x108a3f1c7e70e7e) (w 0x1f8c1d4865902d2 0x169a0b4c7870f9e 0x5a410780db0e7e 0xf2c2cc41698f0e)) (q (w 0x198a0b4c1690797 0xea40ea86590e8a 0x33c35c87cd080e 0x107c283875e8d73) (w 0x5a435c873f0d26 0x169a0b4c7870e8e 0x16b439f80a50e8a 0x5a42d2820f0b46))) (q (q (w 0x11e20b4c4070f0e 0x1a2428c8693880e 0x1ee43f486b98ac6 0x102c129874d0f0f) (w 0x5ac33847cf82d2 0x197c36587430e1e 0x5a43e784230cfa 0x15740c3870e82d7)) (q (w 0x108c2a6874d030f 0x108c01b81868a9b 0x5ac2a68787030f 0x1f3c0b480cf0816) (w 0x190c121867082d3 0x19f432f87830e86 0xf2c06d83e682d7 0x33c12f816b0f6e))))))) (q (q (q (q (q (q (w 0x1f9c32040db82d2 0x1e24335416b8b5a 0xf7c3c284770dc2 0x1f9402087d7014a) (w 0x1024205875f041e 0x36c12784c702d6 0x10621181690842 0x5a402083650ed1)) (q (w 0x19dc35c865e8083 0x190206dc40b0cfa 0x102c33a865d0e4e 0x1e443d3416b8812) (w 0x82425f803d02e6 0x147c23a822703f6 0x4ec22880d309fa 0x195c31b83ed0d26))) (q (q (w 0x188429d86590bca 0x5ac203840b0c8a 0x34e287863a807b 0x34c0b587430079) (w 0x18443c285de807b 0x5ac20480d3007a 0x90e1ed8636807b 0x7ec16e425f8cb2)) (q (w 0x1dd421887a9025a 0x101c34982b9056e 0x158c34484bb0a32 0xb760b5840b04be) (w 0x184430b87270c15 0x49c035806d05ba 0x1e2c140803b0eaa 0x1024205803d087a)))) (q (q (q (w 0x94c26380db07fe 0x108c0b480410842 0x17fc1b1803c85bb 0x10416e816906ca) (w 0x108c1b2816a807b 0x1040b4803d04b2 0x5a41b2825e85bb 0x10401e82590846)) (q (w 0x2943cf80d284bf 0xd941b182dd04be 0x10401e82590846 0x1063d5803d82d2) (w 0x1eb20b4c7430f59 0x191c12987430e7e 0x10401e877b0fb6 0xb76129842284bf))) (q (q (w 0xd94020803d0faa 0x1ae43d043e784be 0x102c21182530fa6 0x97c1b28041007a) (w 0x115c384404187ce 0x133433780b309be 0x1974320878b06b6 0x102433a86470c36)) (q (w 0x97e01e804105c6 0x5a601e81690fb5 0x34c3a1803f0c6d 0x1864305403f807a) (w 0xf40b4834d007e 0x1f0a01fc25f0082 0xfc0b4c78b0e3a 0x10417184090816))))) (q (q (q (q (w 0x1040b5403f807a 0x19641e9865a82d7 0xf406987430fc2 0xd8c38e866884bf) (w 0x1024205825f0742 0x10401f816b007a 0x5ae1ee85a6807f 0x34a12fc7d10b55)) (q (w 0x36c01e87d90082 0x1041718169007e 0xf601e84090816 0xfe0b787a90995) (w 0xf12020c361098d 0x26c0b740d38d22 0x5a601e857481b7 0xb741f3c7670e1d))) (q (q (w 0x46e08d85750813 0xf408d87bd02d1 0x178a08dc23d04a6 0x102e2f5816987b6) (w 0x8f4210c25d0845 0x1b2c01e857506d2 0xea42b7411b8236 0x8f601e85550ae6)) (q (w 0x167c31e83a90c81 0x534075419d833a 0x37609880dc88a3 0x1b72228c05308a1) (w 0x11de0ce823d04aa 0x131e2b5841b0ae1 0x61e2048253030d 0x102601b82af0185)))) (q (q (q (w 0x1f6c3e1842d0c8d 0x131c3d686f50f4a 0x131c3dd803d030e 0x61e129803d030e) (w 0x32603582af0191 0xd942b6842d0ac9 0x15a4211857306c6 0x94c01e856f007a)) (q (w 0x94c0c387bd030e 0x102208dc11b08ee 0x9c0d8418784a2 0x165420f85a4804f) (w 0x11de20f86608813 0x10243a683a90f71 0x3406f82d08813 0xda421181a106b6))) (q (q (w 0x46c11e840905ca 0x1e841d487d4801b 0x67408d800d04be 0x37e31f85e2801b) (w 0x15aa0cec25d0f79 0x1bd40d0c55b083e 0x11dc205423d807a 0x108c3dc836f085a)) (q (w 0x1d3411e87bf0fd2 0x68601e81a104ba 0x7ec15b423d8f82 0x1afc33f425f8512) (w 0xea600a84c086b7 0x15bc204c3db0ac9 0x6840ce823d007a 0x15c20d0c00d0236)))))) (q (q (q (q (q (w 0x1f7a11ec55b083a 0xb8c06f878b085a 0x1e8437a87d30faa 0x340d0877b047a) (w 0x3aa006c11b007a 0x52c035403d80a6 0x7d4219405382b2 0xe1437140df87f6)) (q (w 0x3c00b83a88237 0xa7c2348186801f 0x6860b98444802f 0x190a077c11501dd) (w 0xf9c1b885af0e96 0x29e0538226822b 0xc401a83530a7d 0x236078808c806b))) (q (q (w 0x1baa078c1850651 0x14ca11ec3870152 0x10443a243a9826e 0x621f3c0a90c5a) (w 0x190a00cc0af015a 0x45433d837107ae 0x39403e81ee822b 0xd4203ec0c701ce)) (q (w 0xa416840e58232 0x39e3b987788053 0x108a08cc17d045d 0x45608a81ef84aa) (w 0x742168c7c508c9 0xd7a018c0310066 0x2a4346435f8262 0xcf619e8752883b)))) (q (q (q (w 0x167207cc12501f1 0x3e413841258136 0x5c411340f984d6 0x82c36f442d8a0a) (w 0x6140c184b48867 0x11a6055878c8307 0xd2a19ec09b0679 0x2ac16c84690d5a)) (q (w 0xb64374846888ef 0x57c0c844c18156 0x126e10c849a8323 0x11941fe8099014d) (w 0x76c28140998256 0xadc15c86d900ee 0x8e0118489010e 0x1de35483f70201))) (q (q (w 0xe14218840f0779 0x1ec15e40878432 0x112414483fd027a 0x1cec34681730046) (w 0x147425184a109ea 0x1e4404385130a3e 0xcf432886330a9e 0x8e10c838508ee)) (q (w 0x92439d83c3086d 0x8c25c86850d2e 0x187408a85f10cee 0x19f432f8671070a) (w 0x141411340238bb6 0x21e10f833c80f7 0xa52053c6850e71 0xe0416d41158336))))) (q (q (q (q (w 0xa5634287510452 0x1ca16dc75108e5 0x4e4232433d8442 0x11de1c084308787) (w 0xa5634b87a90529 0x131e1c983950029 0x36e34680db0e75 0x140e07a84c7020d)) (q (w 0x1382287c1490211 0x130a299c53d0d8a 0x9a408244c3825a 0x8240fd809884d3) (w 0x12fc25082b70572 0x153610c85628133 0xaea1e1c12d0785 0x1aa15dc1390412))) (q (q (w 0x4d415e455d8416 0x26c10f8228826b 0x122600684888ae3 0x1e5227cc15909f1) (w 0x340e6459d801a 0x16ae20f8652839b 0x142a281c2790a05 0xb3c1dc450b801a)) (q (w 0x72e00681ca8773 0xaa0e7c41f039d 0x125a015c2fd00ca 0x9a428b40658eb6) (w 0x17c287426980b6 0xe0419d873285fb 0xfe41f584d08a1f 0x1cc2268c37f07d7)))) (q (q (q (w 0x1bf438646198442 0x5e4117463f8672 0x105620a83c48c8f 0x1122329c0a9045d) (w 0x5ec117442d885a 0x1a4621686698156 0x1a4e10d87930d3d 0x136223bc42708ed)) (q (w 0xc2422544d9871a 0x10dc12482cd084a 0x1a5c23b84d70862 0xb361cf83028493) (w 0xc0e23b84d9068d 0xcd2184c3f9086d 0x1840f1840505da 0x714010805685db))) (q (q (w 0xe341844021838e 0x1b0c1a387768613 0xfe63d484d9066b 0x1ae619187a30c91) (w 0x12cc264854d0ba1 0x132628f84a10a26 0x2942a680b90d5d 0x109c21283348d5f)) (q (w 0x170c3a185e8866b 0x1b2e1ee85d48d8b 0x83236cc4770d15 0x14641a3420d8222) (w 0x12ec28c83f88dbf 0xf6c31c43f988ee 0x94c39f86630dc3 0x94c39f85fe8dd3))))))))) (q (q (q (q (q (q (q (q (w 0xd423886288dfb 0xc9435c4471869a 0x1a5c26c82948c53 0xfe235cc4b902ee) (w 0x153434483f98a32 0x153c2f882890516 0x1afc2ed86330ca2 0x19dc1e8867a8e3b)) (q (w 0x1d1c14082530e5a 0x100238ec6bf0e3a 0xa0c2f741ed83da 0xcce19983aa8e4f) (w 0x1cce30082830bd1 0x1ce624b84a30145 0x1cfc33c83d70c81 0xeba33cc6fd04a6))) (q (q (w 0x86c3a943af86d6 0x1c7435f867c8e97 0x1ec405b839e8e3b 0x92427a823909d6) (w 0x12dc25c84bd0946 0xae42088407084e 0x1c7409d83850d36 0x13bc287839c8493)) (q (w 0x76c1e1844f012e 0xae415b8223025a 0x128c25f873103a2 0x2e438e85130a3e) (w 0xae4208874083a3 0x76e38e813b0d36 0x147c0e884bf0575 0xc1a0e8c1db0e3a)))) (q (q (q (w 0x5941ce84e9012e 0x25e1ba811707ca 0x25a08bc69d085d 0x118c1318265006a) (w 0xc94167846709ae 0x1e040e784a50952 0xd3405c82210472 0x91204bc4290672)) (q (w 0xc9422e41cf854e 0x88e38e82490642 0x17b204bc41f012d 0x88a124c5d70b56) (w 0x97c1fc41db83b6 0xe7421381d08447 0x113c18184ef0992 0x74638e825f056e))) (q (q (w 0x2dc34484bb0445 0x1504167c59d0a9a 0x76c2e986270c96 0x1a6a181c71d0d8a) (w 0xc1e38e85d30bf6 0x1ca190c4290d25 0x17720f4c71d03d2 0x7321cec2190436)) (q (w 0xf6c33543c38166 0x16ac33043e58c76 0x174c0ed85d887f3 0xfe42e941db8b86) (w 0x926124866487f3 0xc1a1fcc3f90bd1 0x104423c44078e86 0x12e425186970472))))) (q (q (q (q (w 0x1a6421b445d896e 0x1752264c3850572 0x172a275c66b0e86 0x102a287c5d507b6) (w 0x90428780a50a16 0x1ac03380410846 0xec21c80b303e6 0x1e2c1b18755024e)) (q (w 0x19b2020c71d087a 0x1d942ff406787a2 0x101c1ee85a700ce 0x49e02084eb0606) (w 0x19ba120c0b30ea9 0x2cc37c43038886 0x19bc2d6870904a6 0x1c342fc85ee880f))) (q (q (w 0xc0c25c86850a9a 0x49c38e85d90082 0x49e18381da8083 0xae415d812d03a1) (w 0x1c7405c841f08ba 0x76e1e885d483a3 0x1bf415dc6cb0b25 0x7442e181db0bae)) (q (w 0x14bc2e685c90baa 0x49c02083a10ba2 0x16ac2f541278bb2 0x189416741d18cc6) (w 0x1c742f3853f0c92 0x7441e8824883b7 0x1fb41ff871d0082 0xdec1ed85e306d6)))) (q (q (q (w 0xc7429885950af6 0x76c19c85ab068a 0x1c740e883ed07ba 0x16920e8c1270082) (w 0x76e33183dd0dd2 0x5241d783d70c79 0x151c21e82ad055e 0xc741c7858906f6)) (q (w 0x12e40bb82948493 0x1bf42d4853d0a66 0xc741c682490ce6 0x11c438e862b0c9a) (w 0x34052804103b6 0x18fc37d832082ef 0x1cfc21e82a700e6 0xce4052800d04a6))) (q (q (w 0xa561ee859e8493 0x191c2b1826f0bed 0xb3e05284970a26 0xdac2a487ed0b15) (w 0xa541da837b071e 0x1cc31f83210e96 0x92421e82ad054e 0x29402081db0672)) (q (w 0xd4a124c177001a 0x132c05a84950596 0xedc1c0838d0772 0xc843a5875b0982) (w 0xa9c03984290436 0x12cc31483db087a 0x9241e386fd059e 0x76c19c847102ee)))))) (q (q (q (q (q (w 0x294006804103a2 0x19c27540b5824e 0x5b426741778e86 0xa9c15781ad00e6) (w 0x94c0bb872d0336 0x13ac1f683dd0b4e 0x1d0c05a83f90a86 0x49c05280410e3a)) (q (w 0x17bc2d58666816b 0x19e41ee85ac82ef 0x1c7409381770cea 0x101a0e8c0b50082) (w 0x1a1423a81e90c8e 0x19bc25c84bb0276 0x19d40bb81d10606 0x1c7409380a5016a))) (q (q (w 0xf1c20040418082 0x49e3a185da816b 0x153c11141778cfa 0x2dc02086330ca2) (w 0x1a2425d871d0b3a 0x1ae429941d18a9a 0x19442a7871d0a7a 0x76e05280410c66)) (q (w 0x94c1ed873f0c85 0x7440ed85f10b5e 0x19f42ed86770ce2 0xb2020c04102ee) (w 0xbf2024c049030a 0x131c39b80150552 0x84c134401581ea 0xac20a4c06b0292)))) (q (q (q (w 0x1a54244417782fe 0x19620edc2b903a3 0xaf425c86850d52 0x16e42e783cf0432) (w 0x76a0f4c0410566 0x1792111c0b90d7e 0x19720f4c04103d2 0x7dc26142498e2e)) (q (w 0x9a625b842d056e 0x1e9a0e8c1d10cfd 0x9a214ac73b02f6 0x128c04a80a10d0a) (w 0x2e43d7850b094a 0xdec03b865884d3 0x86413486550bc2 0x191429d86210b9e))) (q (q (w 0x1de35f81290082 0x9a639d81710529 0x71c0e481610371 0x10dc2178335061e) (w 0x12ec28c812f07e6 0x9a424e86890926 0xa2415a8465091e 0x192c3138139025a)) (q (w 0x34411a41398a82 0x174c09c81d10cfe 0x1042dc826100ee 0x10432e80410bca) (w 0x16e4020824880ef 0x1dc03985e50082 0x1af203bc1e90082 0x109c1f5868b0712))))) (q (q (q (q (w 0x2542248007061a 0x1a34097817102f6 0x12e434286970e76 0xa52003c13b048e) (w 0x2dc0b8820103ee 0x173c244873b000e 0x1a1402086450c42 0x12dc25180310972)) (q (w 0x1e35f813b0572 0x1dc00380410cb9 0xc60af8440800f 0x1c03bc0410b71) (w 0x4e602085e4800f 0x13f434284110d51 0xfdc3ee82030972 0x1e003813882e3))) (q (q (w 0xdf209cc17d0e75 0x173a0bdc6590dfa 0x19640bd865702e2 0x10432e80070082) (w 0x5c602085a2800f 0x1a7a003c077000e 0x6aa03bc6e30d46 0x1a320bdc1ad0aba)) (q (w 0xdd41a841ab813a 0x2840c041ad86ee 0x5841f1808906e6 0x1a7c34786e3085e) (w 0x1a1434b826304ca 0xae425b84b903ca 0x1b7a044c21b0852 0x188c344838906fe)))) (q (q (q (w 0x6da0c0c69f00ee 0xdcc190826702ca 0x10bc24887cb067e 0x79428c80630f52) (w 0x188c24b86890412 0x10a4006869f00ee 0x59614282870436 0x142a0dbc0410b9d)) (q (w 0x179432b86bf0482 0x6e409d82ee8373 0x12ec310853b0c8a 0x179434686890a32) (w 0x1a320dcc041036e 0x17940dc86550e72 0x6e6020865d036e 0x1bf43c5873f05c5))) (q (q (w 0xa1c0c041d184a6 0x7043b180730112 0x6dc310853b0c8a 0x74432b813b000e) (w 0x2220c0c0410b46 0x9e4048416582ca 0x1962048c2a70df2 0x1cfc32d863707a6)) (q (w 0x94c0e8c6570dfa 0xb6a0f4c0410b46 0x2cc2c280d70716 0x59403986f90122) (w 0x60432a81e90276 0x33c0db81b904a6 0x14ec32280070382 0x10432e85a30c42))))))) (q (q (q (q (q (q (w 0x52400a80f082cb 0xec29282a90556 0x9e4008878b087a 0x145c18c83f4802b) (w 0x126109846d0092 0xc3421382cd0d15 0x57c222844909d2 0x1a5c27a873b0f52)) (q (w 0x12e425e80b70d0a 0x1afc22181db0396 0xd34310853b0c8a 0x5432b80950142) (w 0x24c0db85350b0a 0x12205bc041019e 0x1792024c05d030a 0x195a05bc041016e))) (q (q (w 0x161400a80b70276 0x33c04981b70a6a 0xdec3bf40158082 0x195c11c85e1094a) (w 0x224094813b01a2 0x86400a80730506 0x1c0e081b7001a 0x168c310853b0c8a)) (q (w 0x1042f281650cba 0x1041118654802b 0x6140a440b7836e 0xaa415583290012) (w 0x4ec32b843d0a06 0x4413c80b70252 0xa0c04440098082 0x4b40d68446816f)))) (q (q (q (w 0x98c1328161016e 0x1a1423384630e76 0xa0c3d784a50952 0x161400480730852) (w 0x14d405080950432 0x19543f480b9036e 0x70406785e5002a 0x188429d8645000e)) (q (w 0x24c020865d0b46 0x124194400982ca 0xdc36680c90e6e 0x65c048801104f2) (w 0x4ec0e84015854e 0x14ec32281c10112 0x161400a80730c42 0x14d421e828104a6))) (q (q (w 0x33c00385a30b9e 0x59400480410126 0x13e2003c0410cba 0x1042ba4009819a) (w 0x4dc15e40158cbe 0xae40958346806f 0x120a024c383056e 0x1d22044c20903f6)) (q (w 0x1be2048c4d70d2e 0x64204ac255018e 0x22415c40a1834a 0x79425f80990efa) (w 0x1c5423c85130a3e 0x4d205bc2190852 0xe0c1c886c3068e 0x5643b740c98f52))))) (q (q (q (q (w 0x1b5a066c2c70582 0x122c05040d18716 0x1c4022806305c2 0x8340f08515003e) (w 0xd4c11580d901ae 0x128422b87af0476 0x135426f84a30966 0x2e40528219001a)) (q (w 0xc2423b84ca803f 0x15c436c4045825e 0xd0c19c86e080c7 0x10ba050c24309ae) (w 0x47a06bc43109a2 0x3661b8825d00aa 0x3c613283bf085d 0x212095c7970cf5))) (q (q (w 0x8140734025804a 0xb0c10a876e81cf 0x81c01b412d858e 0xa1416886e2826b) (w 0x1aec395413b850e 0xec01c83cc8293 0xe603485510bfa 0xba201dc3c705c5)) (q (w 0xf340954069878e 0x57e0cd812a82b3 0x4aa0b0c2e50255 0x6640954165833e) (w 0x646373812a8303 0x4aa0cbc6c70255 0x182409541998e1e 0x67e1e3879c8337)))) (q (q (q (w 0x4aa058c0b10255 0x45409541a58bfe 0x4ae396812a822b 0x7b2033c3c700cd) (w 0x105c39a41ad878e 0x1a2417841b98822 0x2a40dc822d093e 0x27435a41d1871e)) (q (w 0x2a41c7860683b7 0x1ae01c806a83c3 0x30a090c0390241 0xe437840c38072) (w 0x7b601c86fe83d3 0xbea040c0390101 0xe436d41f78072 0x81e01c82fe8403))) (q (q (w 0x18c2106c0390e5d 0xe406a42238072 0x8ae01c86d281ab 0x5ea029c03900a5) (w 0xe4066417b8072 0xe601c812c819b 0x4c0de801101f1 0x3340a5820c8027)) (q (w 0x13842b640398072 0x141c05185e8819b 0x19c421183650cc2 0x5aa051c0410c2a) (w 0x125c25180a304b2 0xf9402080cd0c2a 0x116a051c56d02fa 0x10e021805708be)))))) (q (q (q (q (q (w 0x19c402bc1a3000d 0xdc41ed863a819b 0x3e612e866b0846 0x3e4096c7cd0b4d) (w 0x19ac051865681f3 0x1a2051c5bd01f2 0x28c2e940f9869a 0x5ae02881b08147)) (q (w 0x19ba0d8c16106ad 0x784330423588f2 0x1a2428c823483c3 0x5b42e9866b0d1e) (w 0x8d633786010852 0x19ac10980670229 0x15b411a80a3030e 0x2da08ac0cd0ce2))) (q (q (w 0x43404440b787da 0x10a438a80f1022e 0x150405b866a821b 0x19bc066864b0c4e) (w 0x1ccc2f486010ba6 0xfb433540b7822a 0x7b423d41158cde 0xdc406c845100d6)) (q (w 0x641f2827904ba 0x8c05b80a30022 0x3415980cd0ada 0x19c33540198ba6) (w 0x10742f481cf02be 0x161c364851f0942 0x195c12e81150032 0x15b4011866f016e)))) (q (q (q (w 0x174c00682b3019a 0x96406a86708033 0x1854051827b0422 0xa6433840238032) (w 0x9d410882590582 0x19e00c86150146 0x108c32b836503c1 0x96401185870cde)) (q (w 0x174c10d80190c2a 0x1a7a00cc0670c02 0x2a416a834b0d5a 0x161c3378657071e) (w 0x174c03386010046 0x6600c863b0cd6 0x8e109820b00d5 0x4b2033c29b0581))) (q (q (w 0x2ac03d40198032 0xfa03dc4ad02de 0x15c439d847709b2 0xe201fc6850d2e) (w 0x183c324403984ea 0x341c280a50f36 0x1b72051c3250646 0xe1405040b784b6)) (q (w 0xb54314801909c6 0x108c0ce863506de 0x1934322800d0dea 0x28c1ed86348143) (w 0x18a43cc87228147 0xdac1b186350c92 0x191405280a30032 0x2842b3864d0846))))) (q (q (q (q (w 0x1c32840a1801a 0x97412c85670c1a 0x28632781a30142 0x193405083dd0b41) (w 0x28e1b580188143 0x1532066c3650361 0x55c00c40d58942 0x45e1b18018822b)) (q (w 0x62096c36f0031 0x54400c415582aa 0x55e1ca801882a3 0x620b7c3370031) (w 0xd8400c418786da 0x6c61c980188347 0x620aec15d0031 0xeb400c415b82b6))) (q (q (w 0x7861d88018839f 0xe5a00cc3b30031 0x106c1a7420b8742 0x8ee214847e846b) (w 0xbb2078c42901e1 0x7cc05a424183ba 0x78404181ce816b 0x28605085cc8107)) (q (w 0x73e0b7815d0031 0x9262ab80410b69 0xb0c163829d0419 0x99e050829084c3) (w 0xff2134c0a10f95 0x28426542918142 0xa6e0508464852b 0x123214ec0a1089d)))) (q (q (q (w 0x28422542af8142 0xad605082f88563 0x50a112c0a10449 0x28407741438142) (w 0xb3605087b481df 0xd1a167c0a10805 0x28406e42d18142 0xb6e050831e81bb)) (q (w 0xd7a09fc0a1027d 0x28404c42e18142 0xb8e050868a8133 0x122172c0a107d5) (w 0x28406440498142 0x11605080448193 0x7a044c0a10111 0x284031401f8142))) (q (q (w 0x39e05080e680c7 0x35a09dc0a10275 0x28408640d78142 0xfe050803e821b) (w 0x1ac414680710285 0xa3c1d187310d5e 0x86c11484970946 0x11c0164071801a)) (q (w 0x28c08b82a4805b 0x2860968422808f 0x13ec28c840d0789 0x50e39d849d0d12) (w 0x10f2146c4290d49 0xa1c3c741ed83da 0xa3e0518422850f 0x1b020b5c16b00d5)))))))) (q (q (q (q (q (q (q (w 0xa2415b42e585ca 0x1e44102829103f2 0xba62b8869083f3 0xa4a176c00d0da9) (w 0xbb2125c24b02be 0x65c0c881890166 0x56c0b78018832f 0x1a5c17480448033)) (q (w 0x56e1c78090808b 0x1bd432183db0ced 0xdc43534017802e 0x12e02584dc8527) (w 0xf44174c6f50349 0xec39442ef8cc6 0x1c7c17742f182be 0x154178871885f3))) (q (q (w 0xbbc063825101d2 0xbe4040802685e3 0x944178807d01c2 0x304169402785de) (w 0xbbc12880c70326 0x9e1778729004e 0x1c6203ec32b05dd 0xd9c03e803b02be)) (q (w 0xee12882ef004e 0x78203ec2af0f8d 0x2a435b408186f6 0xf6c2db40c1847a) (w 0xa6a063c5bf0dea 0x1cec2b884690342 0x128412f8791060a 0x38610c851f097e)))) (q (q (q (w 0xf742c84193886e 0x31e2df8557018e 0x16e20d0c1370e55 0x92606380cf0492) (w 0x9642c883dd0b7d 0xf7c2db42498492 0x662128c5bf0146 0x28c2db804707a6)) (q (w 0x16c400f84cc808f 0x9442c880470b66 0x16dc063852d0b7e 0x16ec2dc83390146) (w 0x11e1248423022e 0x16e206ac0d509bd 0x170402385b10e86 0x61c00c4047818e))) (q (q (w 0x109421382948033 0x13643d48062818f 0x4f609e833280c7 0xbb20c3c28b0471) (w 0x92605c81590312 0xb0c16382a30455 0x153437a855284a3 0x160c058857b0b0a)) (q (w 0x147c1ed83d10942 0x16342bc83ed0d0e 0xa840f542af8b12 0x14e12b825100a6) (w 0xaea0f5c3db0ba9 0xaea128c42304b2 0x1042ac85cb0dea 0x94612885c70b9e))))) (q (q (q (q (w 0xaee1c581370d79 0x9462ea83db04a1 0x171a13ac275008d 0x67e0cf81b7836e) (w 0xa6411c82210b89 0x141c0db42218502 0xa6406585c485a7 0x5640c4843d0502)) (q (w 0xe1420f80b9036e 0x173c2ea85d907da 0x88421e40cb8b86 0x170c20f80b9036e) (w 0xb7c34184e70956 0x67c16985c30196 0xd942e785d10672 0x143a05cc1eb0b96))) (q (q (w 0x2e612880b90146 0x156412883710a1d 0x39205cc5db0172 0x81c10540cb8736) (w 0x1c2aa40e583ee 0x56610d862c800f 0x19520cbc365032d 0x10a0cfc56b0082)) (q (w 0x70c0e2801b0622 0x1bcc097813a8087 0x127434484930a32 0x400e801b045e) (w 0x4ea000c02f0006 0x1a3c214821b00ca 0xb3c3794003801a 0xa6c247800505ee)))) (q (q (q (w 0x109c17282cc800b 0xc133800501ae 0x41708037025e 0x4c4017829b091e) (w 0x99a001c2b7057a 0xadc24e873b0d1e 0xaf4098802f02ea 0xa00dc20503fa)) (q (w 0x89c001c6890a32 0x123c00080050a0a 0x6c14d82910926 0x81415b803702ea) (w 0xbc0fe82bd0262 0x124c1f080428003 0x1884171400582ea 0x1c1c1bf8389070a))) (q (q (w 0x89c00e821f043a 0x146c24e812f07b2 0xdc0ba81df000a 0x7f41238205056e) (w 0xc3474005805e 0x1400d80010926 0x6102817503fa 0x1aac0d3803304cd)) (q (w 0x128438d81750002 0x4c410282b708de 0x60fe84bf057a 0x1a3a001c0410add) (w 0x40439d400583e2 0xfcc1e4401b87e6 0x13c42598234803b 0x4dc1d483a7081e)))))) (q (q (q (q (q (w 0x7ec148402f8716 0x23c075403385b6 0xe4023404381d2 0x1960dd80468073) (w 0x9f2047c4290935 0x9e402340d78382 0x4be13d80468203 0x11a09dc215008d)) (q (w 0x61402341a78426 0x6de0e0827e830b 0x11a0ddc1d7008d 0x844023405f80be) (w 0x6f60de80468387 0x11a02ec05d008d 0x16c023405980b2 0x75e0e086d080b7))) (q (q (w 0x11a0f5c703008d 0x74c02341f18ec2 0x7de106804683a7 0x11a0fec4e5008d) (w 0x7040df42058446 0x7060e08354837f 0x11a015c02b008d 0x60c02340118022)) (q (w 0x5ee0bd80468307 0x11a103c433008d 0x8c023420d84c2 0x4e00980468047) (w 0x185a023c04b008d 0x18da001c6590006 0x1a3a025c5650082 0x26c25f84a101ce)))) (q (q (q (w 0xe1408d80770a3e 0x63c0c5859481cf 0x63e01d85e68317 0x3421483850781) (w 0x77c14b42118436 0x2f605e81868427 0x17d20c3c0a500e1 0x136c25084fb082a)) (q (w 0x8560be83f709be 0x105c20980d30be9 0x2940be8215099a 0xd2a069c3f705aa) (w 0x356052838f01aa 0x85615787710af9 0x163c02b80a10aa5 0x162210ec2150afe))) (q (q (w 0x5dc148421f87a2 0x2e2110c73b0ae2 0x16341f683850326 0x87c058857b0b0a) (w 0x149c10a857f043a 0x163a0c9c5890b02 0x9642a9857f00ae 0x15da0c9c19304ba)) (q (w 0x64e2c4819307ba 0xa5210ac42b09ed 0x11dc26c87a900f6 0xa74277407b8ae2) (w 0x87e13a826c843b 0x15cc33386190c09 0x45608a81928447 0x7203dc69700f5))))) (q (q (q (q (w 0x8a200ec21b0852 0x8a620b840f0e16 0xa420eec1dd04cd 0x440c9422f8f22) (w 0x8d609781928023 0xe44064828b0091 0x12625d851904be 0xf6c32186f50e8d)) (q (w 0x28c3e440c98cee 0x54093861d048f 0xf6c32180c90aea 0x19f43a3865f0cee) (w 0x56c11e8666802b 0x64a064c0a909ae 0x96c01c412782a2 0x56e054811882a3))) (q (q (w 0x81a128c6f90029 0xf442d44185830a 0x7b60f68014840f 0x79c130c43b0029) (w 0x9d621e801483cf 0xc041ee842105d5 0x6e43a94279825a 0xada0dcc0a50672)) (q (w 0x12e423580010426 0xe1421b852b0a3e 0x60ba83f30406 0xa022c6850089) (w 0x18403c832707a2 0xe1424384ff0282 0x11dc36482b1056a 0xfcc3d4843709b2)))) (q (q (q (w 0xadc15e81110a02 0x148c2b080450972 0x5f400140618406 0xaf41f9806f0392) (w 0x11ac10180450972 0x18428f85610a46 0x71c185824080df 0x14d40ef82290692)) (q (w 0x1bc0a08291071e 0xaf4088850107e6 0x80c02284b9056e 0x121428c845508d6) (w 0x148c2b8842d09a6 0x147c25086690ac2 0xcbc202406f80c2 0xa440ef81e30042))) (q (q (w 0x1bc15d83050043 0x19a42b8842d08c2 0x18428f84a108d6 0x140415b82bd0222) (w 0x158429180450972 0x1862b983f30406 0x892037c1710b31 0x44616a82d705b2)) (q (w 0x147a08cc0930231 0xa0c343810d0132 0x1afc00a41418432 0x64c097810682e3) (w 0x5d61ee856e825f 0x52085c10b0325 0xc4c00a41c7854e 0x10fc06f82c48393))))))) (q (q (q (q (q (q (w 0x5206fc3ab0252 0x6d409f405380a6 0xa040f4826300da 0x6dc21480fb01be) (w 0xe9408983130c06 0x14740f284f50dda 0xe1419884370a26 0x5437a86590c7a)) (q (w 0x33c2a282b307e6 0x17ac2ea821904ae 0xbd2029c053002e 0x9c058805501f2) (w 0x4d42f585a906e2 0xcb42ea80fb083a 0x143425c84f30dda 0xc32c838b0122))) (q (q (w 0x9a2001c617026e 0x10c4343808906fe 0x12dc28982b9056e 0x86c3ad40278852) (w 0x1a036c00d0852 0x54067805707ba 0x10e400a40078cb2 0x18dc37a85a280af)) (q (w 0x15a432c83db07ba 0x19437b4007800e 0x2461ee85a28113 0x2c61ed86f50c6d) (w 0x5206fc1010325 0xa0c11b40898112 0xe7c09e821c81f3 0x40619d83390682)))) (q (q (q (w 0x44e34281390c55 0x5408984b906b5 0x4d60b8867e8227 0x4e408980450ce9) (w 0x4d400384b90d0a 0x141c00a41138172 0x4f60208006826b 0xe1c20e82e70341)) (q (w 0x68612f822e827f 0x13b43d482d10599 0x1ea0dac79108ee 0x404108407b8d0a) (w 0x110415b8163050a 0x1407380ab01ba 0x794214821b00ee 0x147c25f851300da))) (q (q (w 0x11540928331074a 0x13d439581310a32 0x1b61c2811b0a3a 0x86400687130225) (w 0x114c164804881bb 0xe3c054841d0d12 0x3e438b80308093 0xdcc1f880ee8063)) (q (w 0x1438286870472 0x86400682830852 0x146424b81e50946 0x1c1207cc73b0d12) (w 0x79401882390116 0xa0c10c800d0946 0x129c11c40318852 0xae43be810f0962))))) (q (q (q (q (w 0x10a401884b7004e 0x86409e800d0506 0xc60038610804f 0x2f2045c0950029) (w 0x86c11d4095883e 0x4060208186817b 0x1c2087c28705b5 0xa7c00a40718082)) (q (w 0x4c614c80148227 0x520b1c2ad0029 0xa8c00a41878542 0x78e155801483bf) (w 0x64a00ac2a90029 0x3cc0c940f581ea 0x40e081819281e7 0x64a07bc0f70325))) (q (q (w 0x2b40c9405f80be 0x7a613b8192815b 0x64a0a7c14f0325 0x54c0c9414d829a) (w 0x2be057819282a7 0x64a02ec05d0325 0x51c0c9405b80b6 0x5160a28192828f)) (q (w 0x64a0d8c1b10325 0x5540c9415782ae 0x41e083819282ab 0x64a084c1090325) (w 0x3ec0db4105820a 0x4860aa812081f7 0x58e061816300d5 0xb7c0b086810c25)))) (q (q (q (w 0x15c05a827482c3 0x64e0d88378816b 0x2120dbc1710e61 0x614035815502de) (w 0x4c257804f00ba 0x3cc07a80f70046 0x484084401381be 0x64c0fe805f02ae)) (q (w 0x4e06f801304e2 0x1bd42af81610491 0x128c25981970c26 0x5f411383d1092e) (w 0x171c10c8617001a 0x184c1e88196809f 0x125c2af84a30372 0x2a4346838f0dea))) (q (q (w 0x185c30d83ed0b8e 0x128c05a819680bf 0x153403884970c26 0x14dc37a855f014a) (w 0x13c02f80130be6 0x94c14740138b8e 0x1aa009c0130bbe 0x1d0c2af404f829a)) (q (w 0x171c009861b0dea 0x17e08b84228027 0x5ec011818102d5 0x182a038c16d02fa) (w 0x4e30b801307b6 0x13602680af01d5 0x2161fd828104c1 0x4e30b80130ead)))))) (q (q (q (q (q (w 0xc2084c3390685 0x71c13040138026 0x4840d6826a8243 0x1adc3904121838e) (w 0xa920aac17d0152 0x61c035416186b2 0x92c2f7416b83be 0x5be10d82190c0a)) (q (w 0xc6c18a80250375 0x1c9c302402580b2 0x47c0a6816280b3 0x3cc136411f81d6) (w 0x9120b1c1e301be 0x57410b417b837e 0x4ee09d816a830b 0x51c0a981f700cd))) (q (q (w 0x1741804067841a 0x7e00f86ea80bb 0x9d20c3c1c900e5 0x29400f419382d6) (w 0x6b60e48616803f 0x6e629e803f0971 0x3ac02180af04f1 0x974011805103e2)) (q (w 0x1ac02d81b90b52 0x151414081e3002a 0x49c06f86750c56 0x175409e856f025a) (w 0x49e0d6800704ea 0x49c0ddc1ef0bd5 0x6b409e856f025a 0x6440b0835c824f)))) (q (q (q (w 0x2cc2518117031a 0x4042ce84970cc6 0x9642b785a90e1a 0x77c0fb82c704b6) (w 0x8142f585d50a8a 0x19641408235022a 0x3ba0b0c60304ea 0x1dc24b838103ca)) (q (w 0xfc4055869f039a 0x6e407c810d004e 0x9e09e84290436 0x1ee29e807b0971) (w 0x1c0dd8283004d 0x4b433a862b0a8a 0x185c2ea813d0ade 0x9e093860302c2))) (q (q (w 0x41c08580f500b9 0x4ec161405d81be 0x53c12d82c70157 0x1d0c2b740ef846a) (w 0x9c32c85d501de 0x39207cc6170cea 0x82c0e98025037a 0x42c08280f701ea)) (q (w 0x93c033402580b6 0x128406d4067846a 0x12e40fc81b50a3e 0x9742f585a9007e) (w 0x19d4315854504aa 0xfe2ea813d0ade 0x1ac2d481a70049 0xa040f1801500f6))))) (q (q (q (q (w 0x9c33a862b0a8a 0x37c07c80070baa 0x38c1b48520802b 0x94082807f01d6) (w 0x74a03fc0df00b6 0x3cc105806b00ca 0x9b2032c0df01ee 0x79c03540db81be)) (q (w 0x36c079807f00ca 0x1ac015802c80cb 0xc5403281eb04d6 0x40c1058301062e) (w 0x36c07b80f501e6 0x4f42b7801500ba 0x9c07c8007007e 0xc0200ac01101be))) (q (q (w 0x4400a80af015a 0x5607c813d0ade 0x1df402a80e70b51 0xdc40f284bf01d6) (w 0x18f4289851f0126 0x10a4036811b00ee 0xfc00a86030436 0x18ac2a28007070a)) (q (w 0x4f42b780270cea 0x222003c5d501f2 0x5340a2806b01be 0x4f42b78007002b) (w 0x48c2d4402b81f2 0x1df415e80e703ea 0x147c0b681e5097e 0x46c002863d0a26)))) (q (q (q (w 0x18ac2a2838500da 0x3e409e856f004e 0x175410d80070252 0x19d401586030852) (w 0x37c09040078cb2 0x185c12d80a0804f 0x14c3b6801a8057 0x19d4003802b070a)) (q (w 0x19642f586170baa 0x11425280dc8037 0x17ac33a862b0a8a 0x1c00d86590baa) (w 0x4c40f4826a8037 0x180c040828c8057 0x18f40d980a30056 0x1db40ff83e1038a))) (q (q (w 0x4f430b81150b52 0x158c24e849303aa 0x15bc2ea82190cb2 0xae33a800707e6) (w 0x4c4016c1e90585 0x45c0f0403f822a 0xfc30181010cc6 0xac12c851106f6)) (q (w 0x185c08a854507e6 0x127c35081d5027a 0x19642b186890a32 0x175433a80070432) (w 0x1d0c32c402b8ade 0x6c2b7802b007f 0x6e2f585d50cea 0x15bc00d812d03dd)))))))))) (q (w 0x6c09a8617027a 0x4c0a7802c8057 0x180c0e382550002 0xe143a180050ade) (w 0x16a4015801b0cea 0x196400385d50eda 0x3 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11275108380),(1,60755606548364356009304084),(2,563000534916046884),(3,6711246876),(4,4340913555048982131126227812106385),(6,974901),(7,119860458881048),(8,102815276302364),(9,1572928),(10,842261651272335388),(11,106115154387097),(12,110511187435616),(13,12214632476),(14,562982392571469860),(15,27808503967441504933453830),(16,36176269269439748493924609624036497089239648960518),(17,97318121750572),(18,3813556048259846459684632211587100),(19,842273742544797724),(20,7969898772232500584584),(21,6711672860),(23,309516143240291881924310867997),(24,1572948),(25,980545228758551464767121391622),(26,1540348728224423943),(27,1441205211434975261),(28,869297544768987180),(29,100616656592982),(30,65289410679057909309145233),(31,563004935512694809),(32,5704785945),(33,7969822190145161552008),(34,126035128763685774618370054),(35,6789194545578533494828),(36,37782068102213908239196166),(37,109961363914817),(38,65289410679057909309022236),(39,783714856452956188),(41,58336906485022240684122157),(43,238),(44,837769594571071551),(45,79724055724060),(47,14429913184),(48,58034047534542314101121048),(49,7708078258233902662065700428890116),(51,106115153362972),(52,14362927207),(53,11678236816),(55,105564390883353),(56,455613017402758893362586492965),(57,1523770),(58,4612172460518827106333),(60,1657385143259897873),(61,309510701930274865388601024518),(62,32040076422541273087885342),(65,120960775757920),(66,909375),(67,50583239565331),(68,103366643802156),(69,118210050842777),(70,562193327265861663952377045139369488449555),(71,4612068856834998837277),(72,11275116628),(74,11437373174605322534943),(75,309514027251132128707582812185),(76,1072086601833347573243160272902),(79,37783433354947741056475161),(80,12349284448),(83,15384998935372285378580),(85,7121289990348781912108),(86,84122639949852),(87,84122639835164),(88,92919001030740),(90,103),(91,13490462873),(92,52),(94,563005482718371881),(96,29319661241958691688972317),(97,855784545856987280),(99,1783494180170465346),(100,15385548381126041968669),(101,103367511445549188005748767),(102,14430052454),(104,1711436584387452957),(105,37782658488106155097038873),(106,37782068115724707121307673),(107,105565801365549),(108,905316444505579668),(110,1396151622304178221),(111,103916398542876),(112,7727848152198809447760033699241990),(119,106113140097052),(120,4612172441275964211226),(125,103916331442205),(128,215427258686286506518579978246),(130,6936696432327499284508),(132,1531274456680013892),(135,119695462494940364351602694),(136,4605269960899894220033884055410376224876412934),(137,12953575607),(139,14564384864),(140,1387190605624811565),(143,534845714311256075135752405020),(144,103366643867751),(145,905320293467455641),(146,1531274456545533971),(149,855785096552456294),(150,14563876960),(151,66498041242677669202853916),(152,12953575611),(154,1581239),(156,1387164214258737197),(158,532505),(159,29319587400945798727770141),(160,170159130087173402502007377056232668069894),(161,37782916814578032423903268),(162,88521357598748),(163,106113677910044),(164,3579082721601907982368),(166,88520954880028),(167,106113677860892),(168,106115422691372),(169,106113677795356),(170,250093207523047754730945486877),(171,121509792972828),(172,3579060210200438284317),(173,11363649259700249534493),(174,106113677795424),(175,100616656707686),(177,102815007866908),(178,100616522457190),(179,37782916796572980434305056),(180,109963377418294),(181,12953575568),(183,7121204388965478998067),(184,63),(186,10200883224),(187,119989614136321549866778630),(189,855785096552472621),(192,96218610196582),(193,6715376041886810030124),(194,7121289990348244918368),(195,1581114),(197,819747498070695971),(199,963863239258193974),(201,1581200),(202,105015911309436),(203,11437949710127570804789),(204,108863933456486),(205,93699684025365060502609970),(206,14429790361),(207,117657945423937),(208,119695462494940364082905094),(209,119311441666144),(210,109963445084262),(213,1387138925356883993),(216,121510732496924),(219,1396163716932059161),(224,105559827554349),(225,106114751733804),(227,12819325111),(228,1581243),(229,2398355982999265525792),(231,972888033383817312),(232,4612172453919945162781),(235,6789194545577392635949),(236,29319919496391667547873300),(237,10330613559580208341014),(238,19042721724464279735894022),(239,12953575583),(241,12819325087),(246,1532048),(247,14497013913),(251,106114751643692),(256,7969898752437868626052),(259,11275132968),(263,13423149096),(264,37782547861691507384213557),(266,124825944788752548711850034),(271,869299194237763628),(272,51177326571558985909428242786489073670),(273,93699647064350410624450615),(277,106114751733918),(281,6198669012049701699609),(282,106115556016156),(286,12544222867120810532893),(289,13422600276),(291,110513871986784),(296,102816686727318),(303,175926222970927),(307,19042721724462630468452358),(311,92367366234152),(314,190),(323,1441205211435065375),(326,4612172457768638652436),(327,13490389088),(328,1783450743219552262),(329,119307279974472),(344,1806001730732261442),(349,4612172460517820334109),(357,179227241021511),(366,14497013929),(369,262470491963644302907209203716),(372,100616656592998),(373,756693807639068712),(377,905332389907341465),(386,175928370536465),(414,12482699315),(460,2150175607069896720337866078683142),(462,102266795630643),(478,37782658519637951504621618),(481,5571209476675348111380),(485,12886278208),(499,4612122915425703338013),(516,109961364152344),(524,415961757322706005379592093700),(526,1387155418165714973),(534,983017480915911197966488092676),(550,3481969),(554,3449173),(556,15237560108916392214578),(563,3416379),(564,11363649259700249575429),(565,3547437),(568,4353823461293957480455),(571,208915598630997),(576,3547421),(586,3252551),(588,2398315446753187594260),(592,3547445),(593,3383607),(601,3383639),(602,819744202422255670),(607,3547457),(610,89070240825468),(612,37782916796572980434419744),(615,4612172439626294001684),(620,208915598581837),(634,3514721),(644,2548021),(666,83566440718357),(668,119311441035336),(696,169330495365139),(790,3579060210200035606557),(809,1387155418031357981),(820,1387155418031431685),(831,175926223028269),(834,3416373),(835,208915598770235),(836,3449141),(838,169328482099220),(839,169328750534692),(843,3416445),(847,169328750534676),(848,3514709),(852,1387164214124494893),(853,1387138925357015081),(857,12986944728738130567197),(862,4612172457769041264672),(868,1711436585125978141),(871,12952830010),(882,1711436583582261277),(887,828759099802149000),(890,13490266265),(896,1387141124380196884),(904,37782916774040687840886804),(905,1396180759362289671),(914,102762421346442267177951261),(920,11437373172956055093273),(925,169328482099236),(926,309515538777341526818572050452),(929,563003285439946777),(930,4612235510914080219156),(935,106115624263830),(940,1711436585126076501),(942,12618104424505784590406),(948,1638568),(949,169334790332466),(968,1441205211435032607),(977,12618104422856248696902),(980,25502392427),(985,1376380),(1011,8322097193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2186160,get4 s2186160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2186160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x19a421684610041 0x147c06584a108d6 0x10dc33f8305010e 0x185c19c83f30382) (w 0x14042b780170076 0x1143a184b909c6 0x343158545070a 0x6c2ea8675000e)) (q (w 0x632c80010056 0x151432c817100f5 0x185c2ea86750c56 0x23c30140078b52) (w 0x19d42ea81510cb2 0x1b94367401b8002 0x19d40d586890a32 0x15bc32c85d50002))) (q (q (w 0x862f580070036 0x1a2428c86c90cb1 0x19d401086ab07e6 0x17542f585a90002) (w 0xae0e781928043 0x1e0108135000d 0x17542a280490cb1 0x15ba010c0010cea)) (q (w 0x17c331801f0142 0x185c12c8659071e 0x175433a85450042 0x862f580070002) (w 0xa3c31e83d70349 0x86010800704a6 0x1962016c1c70489 0x17540108001027e)))) (q (q (q (w 0xe6401740458c7a 0xfc41f4820903f6 0xec03a8149034a 0x18ac2a280450bd6) (w 0x409b86750716 0xcc430b813d0ade 0xbe01080070c7a 0xbc32c80a90005)) (q (w 0x175401086750002 0x19d4029801a8003 0x15ba001c0070042 0x1754001801b807e) (w 0xe00080210cea 0xc2f580170035 0x1c33a80210baa 0xb2c3d140018002))) (q (q (w 0x1094063807d092a 0x12cc22c8095084e 0xf4416b83bb0946 0x3439d8143092e) (w 0xe19c83ed0432 0xaf415b808500f1 0x25412f82910412 0x146c25184bf089a)) (q (w 0x5dc03185130a3e 0x5cc1f682190ae2 0x2ec046400782fe 0xac4171847d0136) (w 0x25423b84d90f52 0x125c34484a30a32 0xc0b9817f000e 0x1aa001c2190672))))) (q (q (q (q (w 0x9d400c81f303c6 0x14a40a0859700ae 0x33c1ee83ed0b36 0x1652003c0010ed2) (w 0x4003801987ba 0x2e4009812d03de 0x2240b1806a800f 0x861ee80008037)) (q (w 0x1552003c0070f65 0x1e003802100de 0xbe0e3817b04e5 0x6a01fc25d0141) (w 0xf6c001401b81be 0xfb405c81410092 0x156c29185610ae6 0xe0cf80310082))) (q (q (w 0x94c14783db0095 0x1a001c03f0006 0x55c0074045807e 0x1cc0f680830362) (w 0x15842ad81410092 0x15cc1f681170a46 0xb7405c80310082 0x40038003022e)) (q (w 0x3bc001c0450026 0x1c1ee8554800f 0x11c408040078002 0x1692007c00d014a) (w 0x1cc048800f07ba 0x405c80030392 0x1da40d1802a801f 0x1e0038003001e)))) (q (q (q (w 0xc00380670031 0x2dc00140078002 0x3c0ba8554801f 0xf6c320400f8ed2) (w 0x3340db85a48033 0x125c25183dd040e 0x400382190d52 0x3e05c800f0ed2)) (q (w 0x15542ca824d0141 0x3c00083dd0006 0x93c147859e8057 0x16b42d1859501a6) (w 0xc000802b0042 0x1e05c800f000e 0xe3c054828d030d 0xc01085a304de))) (q (q (w 0x1e00387b30172 0xa04098833d0e61 0x3f41bd812e801f 0x99421a809301da) (w 0x1a1423386970d3e 0x35411a402b8852 0x61431c80b905aa 0x179c12c82470caa)) (q (w 0x129439885e4808b 0x8d41ce802b013e 0x9641f681850172 0x10a40b5815d0502) (w 0x5a2015c13100e6 0x142439d4049812e 0x17942e7800f02fa 0x1cc14082470092)))))) (q (q (q (q (q (w 0xfc204400f8262 0x34c31c403f848e 0x8d400780b90caa 0x5ac0c2805f048e) (w 0x112007c03f04b2 0x5ac12c805f0056 0x61400780fb007e 0x9d4098825902d6)) (q (w 0x1c0008003026a 0x41238018801f 0xe001800f000e 0xe1410c83390779) (w 0xf742d685950b4a 0x62c20c40078002 0x97c18284690ae2 0x128411b819b0f22))) (q (q (w 0x144c28f84a3097e 0x9bc2ca87590432 0x41ee820f0b5a 0x5c405c8007001a) (w 0xc1411040078006 0xa2c28f84bf0942 0x9bc2ca87590512 0x42cd85290b5a)) (q (w 0xc40038012801f 0x13400882ea800f 0x9442d280bf07ce 0xdc412a80b90116) (w 0x10640fd810e8057 0xa1c234817302ee 0x14a42cd821b0d1e 0xbaa01fc571060a)))) (q (q (q (w 0x56c1e88165009a 0x9440158245017e 0x128401f8597038e 0xdc421b851f097e) (w 0x2e412a820f04de 0xc2d683850002 0xf2c01880210aaa 0x3c2644007800e)) (q (w 0x16b401880b904de 0x3e00181290b32 0x99c08e86b30029 0xae410181fb0b2e) (w 0x4a435e803f060a 0x12fc11883850a52 0x147427a851f0942 0x405c826f0eb2))) (q (q (w 0x155400785ad0006 0xc400380210b32 0x5401e801a800f 0xae0208030801f) (w 0x178a003c0070026 0x2b425a403d8246 0x178c1b8800f015e 0x9c095400f8022)) (q (w 0xca007c00f038e 0x13a013c28702ee 0x2b4021818101b2 0xf40d7818307a2) (w 0xce2f1837100aa 0x24c0628745031d 0x8c0a280d901d2 0x178c02a83710066))))) (q (q (q (q (w 0xb7c0cc403387b6 0x85408883b50eba 0x42409280350422 0xcc01d834d0672) (w 0x144c2598385001a 0xfb43ac851908aa 0x187a019c4290436 0x1c40bb809301b2)) (q (w 0x1cec38981a10d1a 0x144c251800d0432 0x12842b884bf060a 0x9741f687590a3e) (w 0x3c0198072806b 0x2e4018825d006a 0xec0b6803c801f 0xc411e841d0ca6))) (q (q (w 0x147c28c84a108aa 0xe2c15d843703ea 0xc05c83ed001e 0xf441ed8013000e) (w 0x3843ac400f8002 0x9c002403387da 0x94c0af802d00e6 0xc142b880330ab6)) (q (w 0x1d6428f84bf0942 0x148c2b083ed070a 0x2e41e8800f0062 0x4c00380030002) (w 0x54012801a801f 0x4406f84c5015a 0x10c09481ca8023 0x44100818900b2)))) (q (q (q (w 0x8c402386ef035e 0xf0c039401180aa 0x5140b1809301d2 0xdc4008802301b2) (w 0x47a008c25d00aa 0x1541b882f30052 0xba403483d30c82 0xec1a6825d0002)) (q (w 0x56003800f0ae6 0x26418281dd006d 0x76426f84b90736 0x2a411e81590192) (w 0xec1a68339002a 0x15cc317854b0bde 0x2e40008003000e 0x560188013001e))) (q (q (w 0x125c33384a3032d 0x1904008841d0c5a 0x5410c83db07a2 0x1c2b980030062) (w 0x4c00780b90002 0x372007c0130056 0x4c09c84970946 0x53407540118002)) (q (w 0x654061805506e2 0x12642f786410126 0x46200ac25d02ce 0xdc428f80eb0942) (w 0x17bc2f1875900aa 0x6e12e83db07de 0x6c0e381210255 0x80c1f780150252))))))) (q (q (q (q (q (w 0x8e12e83db02fa 0xf4400e82e90bdd 0x1840be802300e6 0xc40008013027a) (w 0xc00780b90022 0xf440954023800e 0x54094801b038e 0xf6c0be820307de)) (q (w 0xc4030825d0002 0x2e40088013027a 0x8c06b80070006 0x62411f4007801e) (w 0x4dc05484988023 0x1c10180b902fa 0xc400780010006 0x2cc00840078026))) (q (q (w 0xb1c0a9816a801f 0x96400340118582 0x2c05780088027 0x5ac115805103ae) (w 0x9d4003801703be 0xe140024009833a 0x14e411140058ae6 0xa0408985ef07b6)) (q (w 0x1cf424b84a304ea 0x5f400280a5045a 0x1972002c21b0846 0x1cc0048005003a) (w 0x1c00180130392 0x1600080b902fa 0x1c12d82330aa9 0x2dc10740098006)))) (q (q (q (w 0x74039400b800e 0x1c00285ad0392 0x1600080b902fa 0x5f40aa81d10c81) (w 0x5a410c8243002b 0x400b86f507de 0x199a00dc0070006 0x5bc00a80c106ca)) (q (w 0x61a00ac17d03a2 0x5432e838b0e22 0x6c21183ef0a6a 0x2d400380030026) (w 0x1400080b902fa 0x1654076802e8027 0x1c440d580ff00e6 0x4cc04e84a10902))) (q (q (w 0x3442aa80090a3e 0x16b400583ef0716 0x5f400180050026 0x1601080010172) (w 0x16b40e182590021 0x260038005046a 0x22009c0cd0ccd 0x1bd400c40098042)) (q (w 0x1c9405b8640802b 0x5e4380849f0d42 0x54403980150b5a 0x6200ac5d90152) (w 0x17bc00f866706ca 0x4d42b983870a96 0x4a00cc2590846 0x152c2f783d5003e))))) (q (q (q (q (w 0x1d3a009c5ad0ae6 0x76c05980130226 0x1f9c053864108e6 0x400c85ad02f2) (w 0x15cc1c380a9000e 0x197400a865d0006 0xc00080090bb2 0x2aa004c005000e)) (q (w 0x1552009c011029e 0x155200ac25b04b2 0x8d400980110386 0x4e0028007002a) (w 0x1440d4800f01d1 0x3e162828102d6 0x3c0a583d100e1 0x1d14149821b001a))) (q (q (w 0x1d6428984a30852 0x5b400b83db007a 0x70c05483ed099e 0x400280070016) (w 0x1ca005c0090006 0x14003800b0072 0xf9c1b2856a8017 0x2c1ed85650846)) (q (w 0x5400480030002 0x2c4000400b800e 0x2c2b4800b0b46 0x61a005c0130172) (w 0x40048007017a 0x412005c0b90016 0x147c07684a10ed6 0xe7402d868701e2)))) (q (q (w 0x44c0b582bf00e6 0x9d411a82810262 0x1c000800907da 0x7dc008400d800a) (w 0xb02007c23503be 0x3c161814703ee 0x14003800d046a 0x1cc098821e801b)) (q (w 0x120407f80ed051a 0xe2c1f684370a3e 0x4006809d0266 0x2400280070006) (w 0xb90016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h63 h64 h111 h117 h120 h122 h123 h124 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2186160 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1196,(R (R Z2855 u117 117) u120 120),Z4058⟩,⟨(R u71 Z368 71),Z1553,Z3458,(R u71 Z368 71)⟩,⟨Z682,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3827,Z682⟩,⟨Z887,Z2335,Z3966,Z887⟩⟩,⟨⟨(R u1 Z41 1),(R u57 Z1248 57),(R u124 (R u122 Z3094 122) 124),(R Z4085 u106 106)⟩,⟨Z454,Z1588,Z3570,Z454⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1962 7) 37),Z3881,(R u71 Z739 71)⟩,⟨Z964,Z2435,Z3988,Z964⟩⟩,⟨⟨Z161,Z1373,Z3317,(R Z4112 u126 126)⟩,⟨Z523,(R Z1654 u128 128),Z3620,Z523⟩,⟨Z780,Z2124,Z3925,Z780⟩,⟨Z1076,(R u52 Z2557 52),(R Z4015 u126 126),Z1076⟩⟩,⟨⟨(R u7 Z305 7),Z1447,Z3375,Z4140⟩,⟨Z583,Z1773,Z3716,Z583⟩,⟨(R u1 Z817 1),Z2254,Z3946,(R u1 Z817 1)⟩,⟨(R u7 Z1146 7),(R u56 (R u52 Z2666 52) 56),Z4037,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u56 Z1202 56),(R u57 Z2921 57),Z4066⟩,⟨(R u1 Z392 1),Z1558,Z3488,(R u1 Z392 1)⟩,⟨Z702,(R u37 Z1911 37),Z3841,Z702⟩,⟨Z917,Z2343,(R Z3974 u114 114),Z917⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z3112 57),Z4090⟩,⟨Z459,Z1594,Z3578,Z459⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),Z3899,Z758⟩,⟨Z1017,(R (R Z2460 u44 44) u64 64),(R Z3993 u114 114),Z1017⟩⟩,⟨⟨Z179,(R (R Z1391 u89 89) u123 123),Z3322,Z4116⟩,⟨Z538,(R u37 (R u1 Z1666 1) 37),Z3663,Z538⟩,⟨Z788,(R Z2142 u58 58),Z3930,Z788⟩,⟨(R Z1102 u30 30),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z4020 u90 90),(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 Z328 71),Z1487,Z3386,(R Z4146 u63 63)⟩,⟨Z597,Z1814,Z3752,Z597⟩,⟨(R u65 Z849 65),(R u124 Z2259 124),(R Z3951 u106 106),(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),(R u56 Z2755 56),Z4043,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1219,(R u57 Z2925 57),(R Z4070 u106 106)⟩,⟨(R u65 Z424 65),(R Z1579 u63 63),Z3524,(R u65 Z424 65)⟩,⟨(R u7 Z713 7),(R u37 Z1915 37),Z3868,(R u7 Z713 7)⟩,⟨Z940,Z2349,Z3980,Z940⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1341,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4100 u126 126)⟩,⟨(R (R Z491 u90 90) u106 106),Z1600,Z3593,(R (R Z491 u90 90) u106 106)⟩,⟨Z768,(R u56 Z2028 56),Z3906,Z768⟩,⟨(R Z1022 u116 116),(R (R Z2484 u111 111) u128 128),(R Z3999 u90 90),(R Z1022 u116 116)⟩⟩,⟨⟨Z184,Z1428,Z3331,(R Z4130 u63 63)⟩,⟨Z547,(R u101 (R u65 Z1692 65) 101),Z3670,Z547⟩,⟨Z797,(R Z2193 u44 44),(R Z3938 u63 63),Z797⟩,⟨Z1123,(R u56 (R u52 Z2648 52) 56),(R Z4026 u90 90),Z1123⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1498 u89 89) u125 125),Z3432,(R Z4152 u63 63)⟩,⟨(R Z623 u5 5),Z1853,Z3758,(R Z623 u5 5)⟩,⟨Z869,(R u124 Z2269 124),Z3955,Z869⟩,⟨(R u71 Z1174 71),(R u56 Z2767 56),(R Z4049 u63 63),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1239 57),(R (R u57 Z2929 57) u58 58),Z4074⟩,⟨Z446,Z1583,Z3564,Z446⟩,⟨(R u7 Z722 7),(R u101 Z1937 101),Z3876,(R u7 Z722 7)⟩,⟨Z950,Z2383,Z3984,Z950⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1364 u28 28),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4106⟩,⟨Z503,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3615,Z503⟩,⟨Z775,(R u57 Z2067 57),Z3910,Z775⟩,⟨(R Z1049 u5 5),(R u57 Z2497 57),(R Z4008 u106 106),(R Z1049 u5 5)⟩⟩,⟨⟨Z285,(R u124 Z1438 124),Z3351,(R (R Z4134 u106 106) u114 114)⟩,⟨(R (R Z570 u28 28) u44 44),Z1732,Z3710,(R (R Z570 u28 28) u44 44)⟩,⟨Z801,(R (R (R Z2219 u105 105) u111 111) u123 123),(R Z3942 u90 90),Z801⟩,⟨(R u7 Z1132 7),(R u56 (R u52 Z2654 52) 56),(R (R Z4032 u90 90) u126 126),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1534,Z3439,(R Z4160 u126 126)⟩,⟨(R Z647 u69 69),(R u37 (R Z1888 u5 5) 37),Z3764,(R Z647 u69 69)⟩,⟨Z879,(R (R (R Z2325 u105 105) u111 111) u125 125),(R Z3962 u90 90),Z879⟩,⟨Z1187,Z2773,Z4054,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u56 Z1197 56),(R (R Z2856 u117 117) u120 120),(R Z4059 u114 114)⟩,⟨(R u71 Z369 71),Z1554,Z3469,(R u71 Z369 71)⟩,⟨Z687,(R u37 Z1907 37),Z3829,Z687⟩,⟨Z891,Z2339,Z3968,Z891⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1250 57),(R (R u124 (R (R Z3103 u116 116) u123 123) 124) u128 128),(R Z4086 u106 106)⟩,⟨Z455,Z1589,Z3572,Z455⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),Z3895,(R u71 Z742 71)⟩,⟨Z970,Z2439,(R Z3990 u106 106),Z970⟩⟩,⟨⟨Z163,Z1375,Z3318,(R Z4113 u63 63)⟩,⟨Z525,(R Z1655 u128 128),Z3632,Z525⟩,⟨Z782,(R (R Z2138 u44 44) u58 58),Z3926,Z782⟩,⟨(R Z1097 u30 30),Z2560,(R Z4017 u90 90),(R Z1097 u30 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1469 u30 30),Z3382,(R Z4141 u114 114)⟩,⟨Z593,Z1788,Z3718,Z593⟩,⟨(R u1 Z821 1),(R u124 Z2255 124),Z3947,(R u1 Z821 1)⟩,⟨(R u7 Z1149 7),(R u37 Z2710 37),Z4038,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1209,(R u57 Z2922 57),Z4067⟩,⟨(R u1 Z398 1),Z1559,Z3505,(R u1 Z398 1)⟩,⟨Z704,(R u37 Z1912 37),Z3854,Z704⟩,⟨Z921,Z2345,Z3975,Z921⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1312 u28 28) u58 58),(R u57 Z3123 57),(R Z4091 u114 114)⟩,⟨Z460,Z1595,Z3579,Z460⟩,⟨Z761,(R u101 (R u71 Z2000 71) 101),Z3900,Z761⟩,⟨(R Z1018 u116 116),(R (R Z2461 u44 44) u64 64),Z3994,(R Z1018 u116 116)⟩⟩,⟨⟨Z181,Z1425,Z3324,Z4118⟩,⟨Z541,(R u37 (R u1 Z1672 1) 37),Z3665,Z541⟩,⟨Z790,(R (R Z2143 u44 44) u58 58),(R Z3935 u126 126),Z790⟩,⟨Z1103,(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z4022 u90 90),Z1103⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1495 u89 89) u125 125),Z3388,(R Z4147 u114 114)⟩,⟨Z598,Z1817,Z3754,Z598⟩,⟨(R (R Z859 u89 89) u113 113),(R u124 Z2266 124),Z3952,(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1169 71),Z2762,(R Z4044 u114 114),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,(R u57 Z2926 57),Z4071⟩,⟨Z440,Z1580,Z3531,Z440⟩,⟨(R u7 Z714 7),(R u101 Z1932 101),Z3873,(R u7 Z714 7)⟩,⟨Z945,Z2359,(R Z3981 u90 90),Z945⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1360,(R (R Z3182 u30 30) u64 64),(R Z4101 u63 63)⟩,⟨Z493,Z1606,Z3610,Z493⟩,⟨Z771,(R u56 Z2031 56),Z3907,Z771⟩,⟨Z1023,(R (R Z2486 u111 111) u128 128),Z4000,Z1023⟩⟩,⟨⟨Z185,(R u124 Z1429 124),Z3333,(R Z4131 u63 63)⟩,⟨Z548,(R u101 (R u65 Z1698 65) 101),Z3691,Z548⟩,⟨Z798,(R Z2194 u44 44),Z3939,Z798⟩,⟨Z1126,(R u52 Z2650 52),(R Z4027 u90 90),Z1126⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1499 u89 89) u125 125),Z3433,(R Z4153 u114 114)⟩,⟨Z628,(R Z1868 u116 116),Z3759,Z628⟩,⟨Z873,(R u37 Z2285 37),(R Z3958 u126 126),Z873⟩,⟨(R u71 Z1175 71),(R u56 Z2768 56),Z4050,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1242 57),(R u57 Z3013 57),(R Z4077 u126 126)⟩,⟨Z450,Z1584,Z3566,Z450⟩,⟨(R u7 Z723 7),(R u101 Z1939 101),Z3877,(R u7 Z723 7)⟩,⟨Z952,Z2389,Z3985,Z952⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1365 u28 28),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4107⟩,⟨Z509,(R (R Z1631 u28 28) u64 64),Z3616,Z509⟩,⟨Z777,(R u57 Z2070 57),(R Z3921 u106 106),Z777⟩,⟨Z1051,(R u52 Z2544 52),Z4009,Z1051⟩⟩,⟨⟨Z287,(R u124 Z1439 124),Z3352,(R Z4135 u106 106)⟩,⟨(R (R Z571 u28 28) u44 44),Z1735,Z3712,(R (R Z571 u28 28) u44 44)⟩,⟨Z802,(R (R Z2220 u105 105) u123 123),Z3943,Z802⟩,⟨(R u7 Z1135 7),(R u56 (R u52 Z2659 52) 56),(R (R Z4033 u63 63) u90 90),(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1540,Z3445,(R Z4161 u63 63)⟩,⟨Z652,(R u101 Z1890 101),Z3780,Z652⟩,⟨Z881,Z2329,Z3963,Z881⟩,⟨(R u56 Z1191 56),Z2806,Z4055,(R u56 Z1191 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1199,(R (R u56 Z2883 56) u64 64),(R Z4063 u126 126)⟩,⟨Z386,Z1555,Z3471,Z386⟩,⟨Z699,(R u37 Z1908 37),Z3830,Z699⟩,⟨Z902,Z2341,(R Z3971 u106 106),Z902⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1253 57),(R u57 Z3110 57),Z4087⟩,⟨Z456,Z1590,Z3574,Z456⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),Z3896,(R u71 Z745 71)⟩,⟨Z973,(R (R Z2456 u44 44) u64 64),Z3991,Z973⟩⟩,⟨⟨Z164,(R (R Z1389 u89 89) u123 123),Z3319,(R Z4114 u106 106)⟩,⟨Z526,(R Z1657 u128 128),Z3645,Z526⟩,⟨Z785,(R (R Z2140 u44 44) u58 58),(R Z3927 u114 114),Z785⟩,⟨(R Z1098 u30 30),(R Z2566 u58 58),(R Z4018 u90 90),(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1470 u30 30),Z3384,Z4142⟩,⟨Z595,Z1799,Z3722,Z595⟩,⟨(R u1 Z830 1),(R u124 Z2257 124),Z3948,(R u1 Z830 1)⟩,⟨(R u71 Z1163 71),(R u37 Z2719 37),(R Z4041 u106 106),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1210,(R u57 Z2923 57),Z4068⟩,⟨Z410,Z1564,Z3515,Z410⟩,⟨(R u7 Z707 7),(R u37 Z1913 37),Z3861,(R u7 Z707 7)⟩,⟨Z926,Z2346,(R Z3978 u126 126),Z926⟩⟩,⟨⟨Z87,(R (R Z1313 u30 30) u58 58),(R (R Z3179 u58 58) u64 64),(R Z4092 u114 114)⟩,⟨Z467,Z1597,Z3589,Z467⟩,⟨Z764,Z2011,Z3901,Z764⟩,⟨(R Z1020 u116 116),(R (R Z2482 u111 111) u128 128),(R Z3997 u126 126),(R Z1020 u116 116)⟩⟩,⟨⟨Z182,Z1426,Z3327,(R Z4120 u114 114)⟩,⟨Z545,(R u37 (R u1 Z1677 1) 37),Z3666,Z545⟩,⟨Z795,Z2170,(R Z3936 u126 126),Z795⟩,⟨Z1107,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z4023 u90 90),Z1107⟩⟩,⟨⟨Z334,(R (R Z1496 u89 89) u125 125),Z3390,Z4148⟩,⟨Z599,(R u52 Z1830 52),Z3756,Z599⟩,⟨Z864,Z2267,Z3953,Z864⟩,⟨(R u71 Z1171 71),(R u56 Z2764 56),Z4045,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,(R u57 Z2927 57),Z4072⟩,⟨Z443,Z1581,Z3534,Z443⟩,⟨(R u7 Z716 7),(R u101 Z1933 101),Z3874,(R u7 Z716 7)⟩,⟨Z947,Z2370,Z3982,Z947⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1362 u28 28),(R (R Z3183 u30 30) u58 58),Z4103⟩,⟨Z497,Z1614,Z3613,Z497⟩,⟨Z772,Z2033,Z3908,Z772⟩,⟨Z1025,(R u57 Z2490 57),Z4002,Z1025⟩⟩,⟨⟨Z187,(R u124 Z1430 124),Z3337,(R Z4132 u106 106)⟩,⟨(R Z567 u28 28),Z1726,Z3707,(R Z567 u28 28)⟩,⟨Z799,Z2205,Z3940,Z799⟩,⟨Z1127,(R u52 Z2651 52),(R (R Z4028 u90 90) u114 114),Z1127⟩⟩,⟨⟨(R u7 Z341 7),Z1528,Z3434,(R (R Z4156 u114 114) u126 126)⟩,⟨Z631,(R Z1869 u116 116),Z3762,Z631⟩,⟨Z875,(R u37 Z2291 37),(R Z3959 u63 63),Z875⟩,⟨Z1182,Z2770,Z4051,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1244 57),(R u57 Z3014 57),(R Z4078 u63 63)⟩,⟨Z452,Z1585,Z3568,Z452⟩,⟨(R u7 Z725 7),(R u101 Z1940 101),Z3878,(R u7 Z725 7)⟩,⟨Z956,(R Z2406 u63 63),Z3986,Z956⟩⟩,⟨⟨Z156,(R Z1366 u28 28),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4108 u114 114)⟩,⟨Z512,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3618,Z512⟩,⟨Z778,(R u57 Z2074 57),(R Z3922 u106 106),Z778⟩,⟨Z1054,(R u52 Z2553 52),Z4010,Z1054⟩⟩,⟨⟨Z290,(R u124 Z1440 124),Z3372,(R (R Z4138 u106 106) u126 126)⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z1763 u106 106) u114 114),Z3713,(R (R Z572 u28 28) u44 44)⟩,⟨Z804,(R (R Z2221 u111 111) u123 123),Z3944,Z804⟩,⟨(R u7 Z1137 7),(R u56 (R u52 Z2660 52) 56),Z4034,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1548 u90 90) u126 126),Z3446,(R (R Z4167 u63 63) u126 126)⟩,⟨Z659,(R u101 Z1891 101),Z3823,Z659⟩,⟨Z882,Z2330,Z3964,Z882⟩,⟨Z1193,(R Z2832 u63 63),(R Z4056 u106 106),Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z1200 56),(R u57 Z2919 57),(R Z4064 u63 63)⟩,⟨(R u1 Z389 1),Z1556,Z3472,(R u1 Z389 1)⟩,⟨Z701,(R u37 Z1910 37),Z3833,Z701⟩,⟨(R (R Z915 u90 90) u114 114),Z2342,Z3973,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z3111 57),Z4089⟩,⟨Z457,Z1592,Z3575,Z457⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1974 7) 37),Z3897,(R u71 Z748 71)⟩,⟨(R Z991 u28 28),(R (R Z2458 u44 44) u64 64),Z3992,(R Z991 u28 28)⟩⟩,⟨⟨Z178,(R (R Z1390 u89 89) u123 123),Z3321,(R Z4115 u106 106)⟩,⟨Z529,(R Z1658 u128 128),Z3661,Z529⟩,⟨Z787,(R (R Z2141 u44 44) u58 58),(R Z3928 u114 114),Z787⟩,⟨(R Z1100 u30 30),Z2594,(R Z4019 u90 90),(R Z1100 u30 30)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1472 u30 30),Z3385,(R Z4145 u126 126)⟩,⟨Z596,Z1813,Z3724,Z596⟩,⟨(R u65 Z840 65),Z2258,Z3949,(R u65 Z840 65)⟩,⟨(R u71 Z1165 71),Z2753,Z4042,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1213,(R u57 Z2924 57),Z4069⟩,⟨(R u65 Z415 65),Z1565,Z3519,(R u65 Z415 65)⟩,⟨(R u7 Z710 7),(R u37 Z1914 37),Z3866,(R u7 Z710 7)⟩,⟨Z932,Z2348,(R Z3979 u63 63),Z932⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4099 u126 126)⟩,⟨Z477,Z1598,Z3591,Z477⟩,⟨Z765,(R u56 Z2025 56),(R Z3903 u90 90),Z765⟩,⟨(R Z1021 u116 116),(R Z2483 u111 111),(R Z3998 u63 63),(R Z1021 u116 116)⟩⟩,⟨⟨Z183,(R u124 Z1427 124),Z3328,(R Z4128 u126 126)⟩,⟨Z546,(R u37 (R u1 Z1678 1) 37),Z3668,Z546⟩,⟨Z796,(R Z2191 u44 44),(R Z3937 u63 63),Z796⟩,⟨Z1109,(R (R Z2645 u116 116) u123 123),(R (R Z4025 u90 90) u106 106),Z1109⟩⟩,⟨⟨(R u7 Z336 7),(R Z1497 u125 125),Z3401,(R Z4151 u126 126)⟩,⟨(R Z621 u5 5),Z1831,Z3757,(R Z621 u5 5)⟩,⟨Z866,(R u124 Z2268 124),(R Z3954 u114 114),Z866⟩,⟨(R u71 Z1172 71),(R u56 Z2766 56),(R Z4048 u126 126),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1225,(R u57 Z2928 57),(R Z4073 u114 114)⟩,⟨Z444,Z1582,Z3563,Z444⟩,⟨(R u7 Z720 7),(R u101 Z1936 101),Z3875,(R u7 Z720 7)⟩,⟨Z948,(R (R Z2376 u106 106) u126 126),Z3983,Z948⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1363 u28 28),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4105 u106 106)⟩,⟨Z499,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3614,Z499⟩,⟨Z774,Z2055,Z3909,Z774⟩,⟨(R Z1046 u5 5),(R u57 Z2493 57),Z4005,(R Z1046 u5 5)⟩⟩,⟨⟨(R Z269 u5 5),Z1437,Z3339,(R Z4133 u106 106)⟩,⟨(R (R Z569 u28 28) u44 44),Z1729,Z3708,(R (R Z569 u28 28) u44 44)⟩,⟨Z800,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3941,Z800⟩,⟨Z1128,(R u56 (R u52 Z2653 52) 56),(R Z4029 u90 90),Z1128⟩⟩,⟨⟨(R u7 Z342 7),Z1529,Z3437,(R (R Z4157 u63 63) u114 114)⟩,⟨Z635,(R u37 Z1874 37),Z3763,Z635⟩,⟨Z878,(R u37 Z2294 37),Z3960,Z878⟩,⟨Z1184,Z2771,Z4053,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1245 57),(R u57 Z3015 57),Z4079⟩,⟨Z453,Z1586,Z3569,Z453⟩,⟨(R u71 Z736 71),Z1957,Z3879,(R u71 Z736 71)⟩,⟨Z958,(R Z2408 u63 63),Z3987,Z958⟩⟩,⟨⟨Z159,Z1367,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4109⟩,⟨Z522,Z1638,Z3619,Z522⟩,⟨Z779,(R u57 Z2076 57),Z3923,Z779⟩,⟨(R (R Z1072 u69 69) u117 117),(R u52 Z2554 52),(R Z4011 u114 114),(R (R Z1072 u69 69) u117 117)⟩⟩,⟨⟨Z293,(R Z1441 u90 90),Z3373,(R (R Z4139 u63 63) u106 106)⟩,⟨Z580,Z1765,Z3715,Z580⟩,⟨(R u1 Z814 1),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3945,(R u1 Z814 1)⟩,⟨(R u7 Z1143 7),(R u52 Z2663 52),Z4035,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1551 u90 90) u126 126),Z3449,(R u71 Z366 71)⟩,⟨(R Z675 u30 30),(R u101 Z1898 101),Z3824,(R Z675 u30 30)⟩,⟨Z884,Z2332,Z3965,Z884⟩,⟨(R u56 Z1195 56),Z2850,Z4057,(R u56 Z1195 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
