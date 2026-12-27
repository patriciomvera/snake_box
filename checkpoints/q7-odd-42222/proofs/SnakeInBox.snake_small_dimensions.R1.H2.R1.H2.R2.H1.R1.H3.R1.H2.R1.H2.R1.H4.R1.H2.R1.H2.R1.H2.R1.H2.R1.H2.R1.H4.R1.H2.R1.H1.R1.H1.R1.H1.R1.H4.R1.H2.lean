import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (lf 3984712917445207425036) (lf 909391) (lf 68727060930605)) (node (node (lf 14026940557) (lf 13892780056) (lf 14026940557) (lf 14026940557)) (lf 3557187605) (lf 123709622509781) (lf 1007699)) (node (node (lf 10404369013426501148690) (lf 102266661453876) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11658900736126495326236) (lf 123709890928797) (lf 69826975096895)) (node (node (lf 123708011454621) (lf 14362001475) (lf 123708011454621) (lf 123708011454621)) (lf 125908377247941) (lf 468429893160960036) (lf 3277079))) (node (node (node (lf 1237127) (lf 10469212167) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 29138736029715) (lf 109961632350236) (lf 29138736029715) (lf 29138736029715)) (lf 16711688375) (lf 136904298930377) (lf 8121147479)) (node (node (lf 720662262378037388) (lf 12886392896) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691405471) (lf 69825364451415) (lf 9445881518900173848766)) (node (node (lf 24741763391493) (lf 123158724870216) (lf 24741763391493) (lf 24741763391493)) (lf 44535120437257) (lf 4353900032388126785574) (lf 3309863))) (node (node (node (lf 110511187435657) (lf 1597575) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 14698586323) (lf 110620845065368920025317422)) (node (node (lf 117110136348821) (lf 11274838056) (lf 117110136348821) (lf 117110136348821)) (lf 1116998272785121432) (lf 14967087323) (lf 2056315)) (node (node (lf 14966579355) (lf 13087752250) (lf 14966579355) (lf 14966579355)) (lf 4362592289) (lf 53332555735073) (lf 141304224686273)) (node (node (lf 10847144907794593103878) (lf 117661971955796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 745549) (lf 57731273269289) (lf 3309887))) (node (node (node (lf 9961593105864873607174) (lf 16107044871) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751733905) (lf 990910679573217428) (lf 508967238012370992)) (node (node (lf 1253401) (lf 102266124582956) (lf 1253401) (lf 1253401)) (lf 3959857181) (lf 68725987057749) (lf 17114816699)) (node (node (lf 35736342700049) (lf 116561118134336) (lf 35736342700049) (lf 35736342700049)) (lf 1613893) (lf 9445746397715736690848) (lf 3326211)) (node (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (lf 6241755205) (lf 7449960491) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (lf 129754184655018) (lf 1958095) (lf 59930162339885)) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (lf 12282388647) (lf 123709622509769) (lf 679987)) (node (node (lf 119859250970779) (lf 109963242962996) (lf 119859250970779) (lf 119859250970779)) (lf 35738356244527) (lf 139103053717709) (lf 572024230804963390)) (node (node (lf 8265006124671624773784) (lf 15301640259) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1630279) (lf 1933541) (lf 3244315))) (node (node (node (lf 13745036271621) (lf 11543085063) (lf 13745036271621) (lf 13745036271621)) (lf 26941189365801) (lf 123709085524113) (lf 9298240007368016167116)) (node (node (lf 15944596496389) (lf 123155772080156) (lf 15944596496389) (lf 15944596496389)) (lf 12953493673) (lf 9150593986187843240136) (lf 17114800375)) (node (node (lf 990879889489035404) (lf 1491023) (lf 990879889489035404) (lf 990879889489035404)) (lf 140200686117047) (lf 123710025195735) (lf 141304359002337)) (node (node (lf 55528088969221) (lf 136352864600136) (lf 55528088969221) (lf 55528088969221)) (lf 468414498119122952) (lf 130857387475110) (lf 3309867))) (node (node (node (lf 900812294115631238) (lf 1105999) (lf 900812294115631238) (lf 900812294115631238)) (lf 91882494582086001678942224) (lf 51132995624981) (lf 132507192058031)) (node (node (lf 1237015) (lf 13892911144) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 14967070931) (lf 8389615675)) (node (node (lf 8191210140627843104918) (lf 116560715481146) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17248559295) (lf 53332488618016) (lf 141303956119745)) (node (node (lf 1035923583082487942) (lf 131955623329876) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 12175328519692063703106) (lf 66527500738633) (lf 3195205))) (node (node (node (lf 1433735) (lf 16912539772) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 1761367) (lf 132507191877809)) (node (node (lf 13745371906056) (lf 109962706092076) (lf 13745371906056) (lf 13745371906056)) (lf 8389091357) (lf 68725987057693) (lf 8389501021)) (node (node (lf 87046200935750735069642768) (lf 126456722931776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55531042054213) (lf 6778806307) (lf 3227913)) (node (node (lf 58827831877675) (lf 131956697071716) (lf 58827831877675) (lf 58827831877675)) (lf 14027432133) (lf 15906726059) (lf 3342673)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 1812111379) (lf 92369446043676) (lf 1812111379) (lf 1812111379)) (lf 16577388695) (lf 119311441666201) (lf 2023603)) (node (node (lf 6241394717) (lf 123157382692916) (lf 6241394717) (lf 6241394717)) (lf 69823350956063) (lf 9298167940976811344076) (lf 141304358887615)) (node (node (lf 6644080675) (lf 16107724912) (lf 6644080675) (lf 6644080675)) (lf 98531217821735768159698950) (lf 15839568068) (lf 3244321))) (node (node (node (lf 40133852209157) (lf 1490951) (lf 40133852209157) (lf 40133852209157)) (lf 62125695688745) (lf 1728595) (lf 69826572574827)) (node (node (lf 46730922074117) (lf 136349911810076) (lf 46730922074117) (lf 46730922074117)) (lf 16711590057) (lf 9150593986187843141784) (lf 17114783975)) (node (node (lf 6375612447) (lf 15302312036) (lf 6375612447) (lf 6375612447)) (lf 105015911309471) (lf 140202699579551) (lf 141304358969537)) (node (node (lf 88255274378863047984037892) (lf 14362001487) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 110514274869385) (lf 66527500755045) (lf 3309873))) (node (node (node (lf 95118293082253) (lf 14362001415) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 50583239802900) (lf 8855513644349823500462)) (node (node (lf 10256524826167014998022) (lf 125355600674856) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1126004372998078618) (lf 9224371956933029675162) (lf 8255266875)) (node (node (lf 35736342749209) (lf 126456320278586) (lf 35736342749209) (lf 35736342749209)) (lf 1597507) (lf 141302345490593) (lf 9482770504547611443392)) (node (node (lf 26940786647049) (lf 123159664394326) (lf 26940786647049) (lf 26940786647049)) (lf 1925315) (lf 66528037642281) (lf 3211591))) (node (node (node (lf 1140957193) (lf 92369177608216) (lf 1140957193) (lf 1140957193)) (lf 3959840803) (lf 531472590289027094) (lf 9445818464107209818288)) (node (node (lf 119307280507029) (lf 123156845821996) (lf 119307280507029) (lf 119307280507029)) (lf 4362444829) (lf 105180088500219139439820828) (lf 140754468946140)) (node (node (lf 123705863954589) (lf 139650862661696) (lf 123705863954589) (lf 123705863954589)) (lf 46734412128261) (lf 106993846205060452603936802) (lf 3162383)) (node (node (lf 10994736881380318601250) (lf 131956831289446) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 13758931085) (lf 68727060930667) (lf 3244381)))) (node (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (lf 7449468967) (lf 62127843385361) (lf 139104127639725)) (node (node (lf 5570224147) (lf 102265050841116) (lf 5570224147) (lf 5570224147)) (lf 12282405017) (lf 123709622493337) (lf 137455463973042)) (node (node (lf 86322065875085) (lf 136351522422836) (lf 86322065875085) (lf 86322065875085)) (lf 11732696719620923834398) (lf 69825498701915) (lf 9445881521099734106334)) (node (node (lf 29139809902627) (lf 16913031292) (lf 29139809902627) (lf 29139809902627)) (lf 8486466157489704943750) (lf 56631493189671) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 12885426183) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672361) (lf 6107619411) (lf 69826572574767)) (node (node (lf 46732801122309) (lf 98967321215016) (lf 46732801122309) (lf 46732801122309)) (lf 16711688345) (lf 6241869851) (lf 16577781943)) (node (node (lf 6375858207) (lf 16912924796) (lf 6375858207) (lf 6375858207)) (lf 140200551833775) (lf 1843297) (lf 141304224751857)) (node (node (lf 56627600613411) (lf 16107823216) (lf 56627600613411) (lf 56627600613411)) (lf 936859236700815496) (lf 62129454243913) (lf 3277117))) (node (node (node (lf 385041) (lf 15301640199) (lf 385041) (lf 385041)) (lf 132503030833321) (lf 121510599237843) (lf 62129856946225)) (node (node (lf 118209782210711) (lf 138549740404776) (lf 118209782210711) (lf 118209782210711)) (lf 4362559533) (lf 53332555816989) (lf 16980599003)) (node (node (lf 35736342732825) (lf 12885450816) (lf 35736342732825) (lf 35736342732825)) (lf 811075) (lf 141302345474209) (lf 3227907)) (node (node (lf 3837138962656239321096) (lf 136353804124246) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 5436448837) (lf 7449976939) (lf 3195211))) (node (node (node (lf 5435957257) (lf 102264782405656) (lf 5435957257) (lf 5435957257)) (lf 12550856883) (lf 9076798002144061571222) (lf 974947)) (node (node (lf 1269787) (lf 136350985551916) (lf 1269787) (lf 1269787)) (lf 8389042221) (lf 123709890977949) (lf 69827243663455)) (node (node (lf 106113677893785) (lf 1597519) (lf 106113677893785) (lf 106113677893785)) (lf 97926681115943859833552900) (lf 55531981545509) (lf 3293455)) (node (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (lf 1695823) (lf 68727060930661) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3228003) (lf 286739) (lf 286739)) (lf 97318390292621) (lf 1712335) (lf 62129722466349)) (node (node (lf 10805715081) (lf 116558433779736) (lf 10805715081) (lf 10805715081)) (lf 3557072917) (lf 119311441764553) (lf 1007667)) (node (node (lf 102815008792731) (lf 105565196386356) (lf 102815008792731) (lf 102815008792731)) (lf 11658900732827557789724) (lf 139103322218701) (lf 69826438225983)) (node (node (lf 123705863905425) (lf 14362894422) (lf 123705863905425) (lf 123705863905425)) (lf 954875284611965122) (lf 486444291670442020) (lf 3326231))) (node (node (node (lf 1368199) (lf 10470088732) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 132505178579145) (lf 132507057627309)) (node (node (lf 46730922074131) (lf 10469629980) (lf 46730922074131) (lf 46730922074131)) (lf 12282306713) (lf 123709622395033) (lf 8523800679)) (node (node (lf 990879889489084564) (lf 1491011) (lf 990879889489084564) (lf 990879889489084564)) (lf 140200686117051) (lf 69825364418591) (lf 9408965512754617893054)) (node (node (lf 55528357437477) (lf 125357748158536) (lf 55528357437477) (lf 55528357437477)) (lf 57729796874249) (lf 4353927054535982366758) (lf 3326247))) (node (node (node (lf 110512261177481) (lf 13422362631) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446953) (lf 14698602707) (lf 110621361574202983892762670)) (node (node (lf 98966516727957) (lf 13087604776) (lf 98966516727957) (lf 98966516727957)) (lf 1531963) (lf 14832853203) (lf 8523849851)) (node (node (lf 12819095703) (lf 109963645616186) (lf 12819095703) (lf 12819095703)) (lf 4362477601) (lf 53332622934096) (lf 141304224555201)) (node (node (lf 127005875314855) (lf 123159530176596) (lf 127005875314855) (lf 127005875314855)) (lf 876621) (lf 66528037642341) (lf 3326271))) (node (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (lf 132504104607913) (lf 972894631594852500) (lf 508966138500743216)) (node (node (lf 18143619768341) (lf 105564659515436) (lf 18143619768341) (lf 18143619768341)) (lf 8389091381) (lf 53332555767837) (lf 16846250171)) (node (node (lf 53328528744465) (lf 117660629778496) (lf 53328528744465) (lf 53328528744465)) (lf 46734412161093) (lf 9445746396616225063072) (lf 3350935)) (node (node (lf 32438747504683) (lf 138553498501216) (lf 32438747504683) (lf 32438747504683)) (lf 7315497029) (lf 7181459499) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (lf 1062946280693907596) (lf 1712209) (lf 110016382146554406048989228)) (node (node (lf 14027202705) (lf 131951596797976) (lf 14027202705) (lf 14027202705)) (lf 12819292327) (lf 136904298930391) (lf 549504032302579762)) (node (node (lf 1286173) (lf 12080242740) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 121510330736797) (lf 572024230268092478)) (node (node (lf 8265006124671490523280) (lf 15302418532) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 56630687899719) (lf 15839568068) (lf 3277083))) (node (node (node (lf 22541129293829) (lf 11543830572) (lf 22541129293829) (lf 22541129293829)) (lf 35737416622125) (lf 132505178546321) (lf 8855504637150434525356)) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (lf 12953493657) (lf 8265118743802991411352) (lf 16712130791)) (node (node (lf 1302559) (lf 14228570196) (lf 1302559) (lf 1302559)) (lf 140200686117039) (lf 140202833862875) (lf 141304359002305)) (node (node (lf 55528894341157) (lf 138551887888456) (lf 55528894341157) (lf 55528894341157)) (lf 468418346611163144) (lf 135255433986214) (lf 3178801))) (node (node (node (lf 1155085) (lf 1695879) (lf 1155085) (lf 1155085)) (lf 91882494649641645491191824) (lf 46734814781461) (lf 140203907735727)) (node (node (lf 17044108140563) (lf 116559507521576) (lf 17044108140563) (lf 17044108140563)) (lf 138001528610987) (lf 14967070875) (lf 8523833451)) (node (node (lf 1318945) (lf 117660227125306) (lf 1318945) (lf 1318945)) (lf 12953460897) (lf 123710025212121) (lf 141303419248833)) (node (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 1679555) (lf 66527500738601) (lf 3227973))) (node (node (node (lf 1433759) (lf 17046683655) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 52232641372183) (lf 1153054011731837136)) (node (node (lf 17593863946248) (lf 11543371820) (lf 17593863946248) (lf 17593863946248)) (lf 4362510381) (lf 68725718556749) (lf 68727664902236)) (node (node (lf 87046201075363972919820304) (lf 131954281152576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 46734143692805) (lf 7181492323) (lf 3326217)) (node (node (lf 58827831861283) (lf 136354743648356) (lf 58827831861283) (lf 58827831861283)) (lf 14832771277) (lf 16040943787) (lf 3277139)))) (node (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 53331750395921) (lf 139104396091627)) (node (node (lf 3422724115) (lf 94568469331996) (lf 3422724115) (lf 3422724115)) (lf 9076653868811560468630) (lf 136903762043033) (lf 2056403)) (node (node (lf 6241361941) (lf 125356405981236) (lf 6241361941) (lf 6241361941)) (lf 69823216705583) (lf 8265136760400524181660) (lf 140204578693311)) (node (node (lf 2886000675) (lf 16643981379) (lf 2886000675) (lf 2886000675)) (lf 127008023060679) (lf 1892455) (lf 3277089))) (node (node (node (lf 22541666230281) (lf 1491079) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 5839167571) (lf 62129856929839)) (node (node (lf 46732801155093) (lf 138548935098396) (lf 46732801155093) (lf 46732801155093)) (lf 16711590041) (lf 9150593986187708924056) (lf 17114783959)) (node (node (lf 2080595991) (lf 15436529766) (lf 2080595991) (lf 2080595991)) (lf 140200551866551) (lf 8265145767599913156766) (lf 141304358904033)) (node (node (lf 88255274414894044026257412) (lf 15033172047) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 114912455598217) (lf 57731273498697) (lf 3178813))) (node (node (node (lf 112711552966797) (lf 14362402902) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849705) (lf 46734747664404) (lf 9372026984762365821102)) (node (node (lf 10256777031044682629126) (lf 126455112319016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1126004372998013082) (lf 1810525) (lf 8255135803)) (node (node (lf 53328528793625) (lf 131953878499386) (lf 53328528793625) (lf 53328528793625)) (lf 565315) (lf 123709890961617) (lf 3162371)) (node (node (lf 57727649128457) (lf 125358687682646) (lf 57727649128457) (lf 57727649128457)) (lf 1925339) (lf 62129453998121) (lf 3227975))) (node (node (node (lf 5435957261) (lf 94568200896536) (lf 5435957261) (lf 5435957261)) (lf 3959840787) (lf 531476438915268630) (lf 1153054011731607728)) (node (node (lf 14563877013) (lf 125355869110316) (lf 14563877013) (lf 14563877013)) (lf 8389140525) (lf 105181121531399715726917660) (lf 139105000063196)) (node (node (lf 123705863954585) (lf 13422362691) (lf 123705863954585) (lf 123705863954585)) (lf 55531042021381) (lf 1876069) (lf 3211535)) (node (node (lf 102816082665643) (lf 136354877866086) (lf 102816082665643) (lf 102816082665643)) (lf 15906611405) (lf 62129722712109) (lf 3277149)))) (node (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (lf 7449600047) (lf 62128917192721) (lf 139104396091621)) (node (node (lf 3025491222364862709779) (lf 105563585773596) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16711606453) (lf 136903762026697) (lf 2023543)) (node (node (lf 121506572230805) (lf 138550545711156) (lf 121506572230805) (lf 121506572230805)) (lf 11732696719070832476190) (lf 69825498701911) (lf 9445881521099734106302)) (node (node (lf 55528088969251) (lf 17047249022) (lf 55528088969251) (lf 55528088969251)) (lf 1646665) (lf 61029808136231) (lf 3309861))) (node (node (node (lf 79790579942186610048679940) (lf 12886007872) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416605713) (lf 5839151123) (lf 69826438324327)) (node (node (lf 99516339658901) (lf 12215189544) (lf 99516339658901) (lf 99516339658901)) (lf 864791196094234776) (lf 8255168603) (lf 16577650871)) (node (node (lf 10805829783) (lf 17047142526) (lf 10805829783) (lf 10805829783)) (lf 140200551833759) (lf 53332690051153) (lf 141304224751841)) (node (node (lf 56628003282983) (lf 16912449615) (lf 56628003282983) (lf 56628003282983)) (lf 972888033719779464) (lf 62129454243881) (lf 3309885))) (node (node (node (lf 253959) (lf 15301927012) (lf 253959) (lf 253959)) (lf 106114751766673) (lf 121510599237829) (lf 62129856716849)) (node (node (lf 819742003801809030) (lf 139649252048936) (lf 819742003801809030) (lf 819742003801809030)) (lf 4362559517) (lf 68725718605909) (lf 16980598971)) (node (node (lf 53328528777241) (lf 13087801408) (lf 53328528777241) (lf 53328528777241)) (lf 1614019) (lf 9445746397716005191888) (lf 3252619)) (node (node (lf 468396903785332744) (lf 138552827412566) (lf 468396903785332744) (lf 468396903785332744)) (lf 6241787981) (lf 7315742819) (lf 3244363))) (node (node (node (lf 3288604689) (lf 105563317338136) (lf 3288604689) (lf 3288604689)) (lf 102266796671155) (lf 9076770979996205891734) (lf 974931)) (node (node (lf 50031738724379) (lf 138550008840236) (lf 50031738724379) (lf 50031738724379)) (lf 8389042205) (lf 139103053766869) (lf 69827243663423)) (node (node (lf 123705863938201) (lf 1695939) (lf 123705863938201) (lf 123705863938201)) (lf 117111747322053) (lf 59930162274341) (lf 3326223)) (node (node (lf 3288703013) (lf 139654083887216) (lf 3288703013) (lf 3288703013)) (lf 663631) (lf 62129722662989) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260771) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130303739125901) (lf 1695943) (lf 68726792429645)) (node (node (lf 11879456905) (lf 117657945423896) (lf 11879456905) (lf 11879456905)) (lf 29140413874196) (lf 136903762043093) (lf 811091)) (node (node (lf 120409073885339) (lf 12080144436) (lf 120409073885339) (lf 120409073885339)) (lf 11658900736126092673052) (lf 123709890863261) (lf 572024230805094494)) (node (node (lf 123708011454617) (lf 15033172035) (lf 123708011454617) (lf 123708011454617)) (lf 1026932878649893058) (lf 486445941139210276) (lf 3162395))) (node (node (node (lf 1630343) (lf 11274616839) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 123709085556881) (lf 139104127590573)) (node (node (lf 46731190509587) (lf 116558702215196) (lf 46731190509587) (lf 46731190509587)) (lf 16711606441) (lf 136904298930329) (lf 8523800663)) (node (node (lf 990879889489084556) (lf 1597622) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115691372719) (lf 105784551419033653416149022) (lf 141304359002361)) (node (node (lf 29139809902597) (lf 126457259802696) (lf 29139809902597) (lf 29139809902597)) (lf 468418346611163204) (lf 135255904018630) (lf 3195179))) (node (node (node (lf 110512261243017) (lf 13422878792) (lf 110512261243017) (lf 110512261243017)) (lf 62125695639569) (lf 981902380739748034) (lf 132507192090855)) (node (node (lf 116558702772373) (lf 109962437656616) (lf 116558702772373) (lf 116558702772373)) (lf 8254906427) (lf 16846135515) (lf 8389615723)) (node (node (lf 14966579351) (lf 12482895930) (lf 14966579351) (lf 14966579351)) (lf 35738289045536) (lf 53332622934048) (lf 141303956250849)) (node (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (lf 876611) (lf 62129454227529) (lf 3350935))) (node (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 990909030104334484) (lf 141303419363565)) (node (node (lf 18143619751945) (lf 11543273516) (lf 18143619751945) (lf 18143619751945)) (lf 3959791645) (lf 68725987057741) (lf 16846119099)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (lf 55530505183301) (lf 6913040483) (lf 3178761)) (node (node (lf 32438613270563) (lf 139653010145376) (lf 32438613270563) (lf 32438613270563)) (lf 5167947789) (lf 4501501009324950700074) (lf 3211601)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 129754184654988) (lf 53331750395977) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252833928) (lf 136349643374616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16577454263) (lf 123709622509721) (lf 2056439)) (node (node (lf 18143888236565) (lf 116560312827956) (lf 18143888236565) (lf 18143888236565)) (lf 69823350956091) (lf 139103053717661) (lf 572022031244836926)) (node (node (lf 2617548835) (lf 15436636262) (lf 2617548835) (lf 2617548835)) (lf 98530627489893313900199942) (lf 1876164) (lf 3326235))) (node (node (node (lf 40133315338245) (lf 12080021511) (lf 40133315338245) (lf 40133315338245)) (lf 62125695688749) (lf 132506252353681) (lf 1957999)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (lf 16711688373) (lf 9150593986187843240088) (lf 16712130775)) (node (node (lf 2214846487) (lf 14362787926) (lf 2214846487) (lf 2214846487)) (lf 140200686117023) (lf 140202833862871) (lf 141304358969585)) (node (node (lf 55528894275589) (lf 139651399532616) (lf 55528894275589) (lf 55528894275589)) (lf 468418346611146760) (lf 1108016365720617126) (lf 3211569))) (node (node (node (lf 9887797112474236461060) (lf 14227767303) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783085) (lf 51132995510293) (lf 140203773485287)) (node (node (lf 47830433718291) (lf 117659019165736) (lf 47830433718291) (lf 47830433718291)) (lf 855786745484361882) (lf 14698569883) (lf 8523833435)) (node (node (lf 18144022470681) (lf 123157785346106) (lf 18144022470681) (lf 18144022470681)) (lf 17248559281) (lf 123710025212065) (lf 9482770506747171700928)) (node (node (lf 26940786663433) (lf 138552693194836) (lf 26940786663433) (lf 26940786663433)) (lf 1794253) (lf 57731139051561) (lf 3293509))) (node (node (node (lf 927837191354318982) (lf 17046757502) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187619) (lf 531476438915366982) (lf 1153054011731837104)) (node (node (lf 17593863929864) (lf 116559775957036) (lf 17593863929864) (lf 17593863929864)) (lf 4362510365) (lf 51132995575837) (lf 1153060609606910172)) (node (node (lf 88521357631641) (lf 136352327729216) (lf 88521357631641) (lf 88521357631641)) (lf 55530236715013) (lf 6913024035) (lf 3178765)) (node (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14832738501) (lf 1941613) (lf 3178845)))) (node (node (node (node (lf 1105927) (lf 3342703) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (lf 12953510069) (lf 123709622493385) (lf 2056371)) (node (node (lf 3394345040695296950284) (lf 126455917625396) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 69823216705567) (lf 1826911) (lf 140204310257855)) (node (node (lf 3615787041520735256611) (lf 16644595832) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 7896134315035445444742) (lf 61029808365639) (lf 3178789))) (node (node (node (lf 40133852274697) (lf 12482723847) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605737) (lf 6107603027) (lf 69826572574823)) (node (node (lf 46731190509573) (lf 139648446742556) (lf 46731190509573) (lf 46731190509573)) (lf 12953395353) (lf 6376104027) (lf 17114783927)) (node (node (lf 4228112407) (lf 16107618416) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 9371954918371161129118) (lf 141304358904001)) (node (node (lf 1368103) (lf 15301640271) (lf 1368103) (lf 1368103)) (lf 972891882211819716) (lf 57731273498665) (lf 3195197))) (node (node (node (lf 139271) (lf 15033171975) (lf 139271) (lf 139271)) (lf 132504104607919) (lf 414377900465750036) (lf 1974385)) (node (node (lf 100615985504407) (lf 131952670539816) (lf 100615985504407) (lf 100615985504407)) (lf 1126002723126591642) (lf 53332555817045) (lf 17114833147)) (node (node (lf 53330676293663) (lf 138550948364346) (lf 53330676293663) (lf 53330676293663)) (lf 581699) (lf 141302345474265) (lf 3187075)) (node (node (lf 216195324652584968) (lf 126458199326806) (lf 216195324652584968) (lf 216195324652584968)) (lf 1053962173398220994) (lf 66527500509225) (lf 3342663))) (node (node (node (lf 2214731785) (lf 98966247473176) (lf 2214731785) (lf 2214731785)) (lf 12282405043) (lf 9076798002144061571270) (lf 1153054011597390000)) (node (node (lf 14563942553) (lf 126455380754476) (lf 14563942553) (lf 14563942553)) (lf 8389140509) (lf 123709890978005) (lf 140754468831452)) (node (node (lf 123708011454623) (lf 13423370312) (lf 123708011454623) (lf 123708011454623)) (lf 97926090784102505085681668) (lf 59930162520133) (lf 3244303)) (node (node (lf 129205167038635) (lf 138553901154406) (lf 129205167038635) (lf 129205167038635)) (lf 14832738445) (lf 68726792478821) (lf 3211615)))) (node (node (node (node (lf 581639) (lf 10200743943) (lf 581639) (lf 581639)) (lf 11879702699) (lf 101553310987325458780586000) (lf 132507057823917)) (node (node (lf 1220629) (lf 10469531676) (lf 1220629) (lf 1220629)) (lf 12953510057) (lf 119311307448473) (lf 8523817079)) (node (node (lf 121506572230797) (lf 139650057355316) (lf 121506572230797) (lf 121506572230797)) (lf 106115691405495) (lf 53332690001951) (lf 9445881521099733975230)) (node (node (lf 55528894275619) (lf 116561655005256) (lf 55528894275619) (lf 55528894275619)) (lf 40136939708425) (lf 4353927054535982596166) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 1597447) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446957) (lf 102157552558725185994768402) (lf 69826438324271)) (node (node (lf 117108525703317) (lf 102265856147496) (lf 117108525703317) (lf 117108525703317)) (lf 1116992775226982552) (lf 6376087579) (lf 2039929)) (node (node (lf 14966595743) (lf 105565599039546) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 53332690051105) (lf 141304224751809)) (node (node (lf 10846892702916925472774) (lf 17046683727) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 972891882211819656) (lf 66527500755017) (lf 3326269))) (node (node (node (lf 385031) (lf 15435874311) (lf 385031) (lf 385031)) (lf 132504104607917) (lf 121510599237781) (lf 508967238281003088)) (node (node (lf 963857191877664902) (lf 98967589650476) (lf 963857191877664902) (lf 963857191877664902)) (lf 8389140539) (lf 51133398294557) (lf 17114816747)) (node (node (lf 53328528777233) (lf 109964048269376) (lf 53328528777233) (lf 53328528777233)) (lf 1630403) (lf 9445746397716005191840) (lf 3285391)) (node (node (lf 468400752277372936) (lf 125359358771296) (lf 468400752277372936) (lf 468400752277372936)) (lf 7315529805) (lf 7315742763) (lf 3260747))) (node (node (node (lf 5436088337) (lf 10201096216) (lf 5436088337) (lf 5436088337)) (lf 1482805) (lf 9076798002144061472918) (lf 974899)) (node (node (lf 10404224882845128286226) (lf 139649520484396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8388976669) (lf 139103053766813) (lf 69827243532351)) (node (node (lf 106113677893777) (lf 14227767363) (lf 106113677893777) (lf 106113677893777)) (lf 125907840344261) (lf 486445941139456068) (lf 3211543)) (node (node (lf 7315267629) (lf 138555109113976) (lf 7315267629) (lf 7315267629)) (lf 647239) (lf 62129722662957) (lf 3342687))))) (node (node (node (node (node (lf 1589382) (lf 3178861) (lf 1589382) (lf 1589382)) (lf 96768634470540) (lf 1827023) (lf 68726792429613)) (node (node (lf 14026940553) (lf 123155503644696) (lf 14026940553) (lf 14026940553)) (lf 12148162708) (lf 119311441764505) (lf 811059)) (node (node (lf 119857371906203) (lf 13087703092) (lf 119857371906203) (lf 119857371906203)) (lf 1564735) (lf 139103322218653) (lf 572024230805094462)) (node (node (lf 123708011454609) (lf 15033983072) (lf 123708011454609) (lf 123708011454609)) (lf 1026937276964839618) (lf 15839568068) (lf 3195163))) (node (node (node (lf 1122313) (lf 11275395112) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 132506252353737) (lf 139104127393965)) (node (node (lf 46732801122323) (lf 117658213859356) (lf 46732801122323) (lf 46732801122323)) (lf 16711606425) (lf 136903761928345) (lf 7986798679)) (node (node (lf 990878240020267148) (lf 13423263816) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115691372703) (lf 105785658223678075989245982) (lf 141304359002353)) (node (node (lf 55528894308389) (lf 131954818023496) (lf 55528894308389) (lf 55528894308389)) (lf 360328107062231048) (lf 135255904018598) (lf 3260715))) (node (node (node (lf 756688309946753158) (lf 1695751) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446929) (lf 1744981) (lf 140203907735783)) (node (node (lf 116560313385109) (lf 11274936360) (lf 116560313385109) (lf 116560313385109)) (lf 4501284809600976371738) (lf 14832853147) (lf 8389615707)) (node (node (lf 14966841503) (lf 13893058618) (lf 14966841503) (lf 14966841503)) (lf 12953575585) (lf 53332622835744) (lf 141303956250817)) (node (node (lf 819750800968704134) (lf 126458065109076) (lf 819750800968704134) (lf 819750800968704134)) (lf 876635) (lf 62129454227497) (lf 3178821))) (node (node (node (lf 1302663) (lf 16912449543) (lf 1302663) (lf 1302663)) (lf 132504104607889) (lf 990910679573102740) (lf 132507192107185)) (node (node (lf 17593863946260) (lf 13087637548) (lf 17593863946260) (lf 17593863946260)) (lf 8389091373) (lf 53332555702301) (lf 2072701)) (node (node (lf 53330676293649) (lf 125357211287616) (lf 53330676293649) (lf 53330676293649)) (lf 42336097181701) (lf 7181475939) (lf 3211529)) (node (node (lf 58826892337187) (lf 126459138850916) (lf 58826892337187) (lf 58826892337187)) (lf 7315628109) (lf 16040960235) (lf 3244369)))) (node (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 62127843418185) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 12282290327) (lf 136903762043081) (lf 2023635)) (node (node (lf 2214830101) (lf 117659824472116) (lf 2214830101) (lf 2214830101)) (lf 69823350956079) (lf 139103053652125) (lf 141304358887647)) (node (node (lf 2885984291) (lf 16107044931) (lf 2885984291) (lf 2885984291)) (lf 98531217785703672605851654) (lf 15839568068) (lf 3178785))) (node (node (node (lf 22541666164741) (lf 12080701492) (lf 22541666164741) (lf 22541666164741)) (lf 35737416622121) (lf 8265082710607389065360) (lf 62129856929895)) (node (node (lf 29138736029701) (lf 131951865233436) (lf 29138736029701) (lf 29138736029701)) (lf 12148088985) (lf 9150562459341049888920) (lf 16712130743)) (node (node (lf 4228128799) (lf 15033876576) (lf 4228128799) (lf 4228128799)) (lf 105015911309487) (lf 140202833862815) (lf 141304358969569)) (node (node (lf 88253503491431971867082756) (lf 14228774996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 119310502125765) (lf 62129454243941) (lf 3244337))) (node (node (node (lf 9887797121270329483268) (lf 14228185172) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849709) (lf 50583239802948) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 123156577386536) (lf 47830836387863) (lf 47830836387863)) (lf 1126004372998078634) (lf 16846119067) (lf 8523833403)) (node (node (lf 53328528793629) (lf 125356808634426) (lf 53328528793629) (lf 53328528793629)) (lf 1153027620231053472) (lf 141302345490641) (lf 9482770506747171569856)) (node (node (lf 57727112241161) (lf 139652204838996) (lf 57727112241161) (lf 57727112241161)) (lf 1794243) (lf 66528037642313) (lf 3342661))) (node (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 531476438915366934) (lf 1085498367919390896)) (node (node (lf 10268893333) (lf 117659287601196) (lf 10268893333) (lf 10268893333)) (lf 8389140533) (lf 68725718556701) (lf 140754468946156)) (node (node (lf 106113677910173) (lf 138551351017536) (lf 106113677910173) (lf 106113677910173)) (lf 55531042086981) (lf 7181459491) (lf 3326221)) (node (node (lf 10994736874783114616866) (lf 139653278580836) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15906480325) (lf 62129722712165) (lf 3195229)))) (node (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (lf 4228243495) (lf 53331750363153) (lf 139104127639781)) (node (node (lf 3422740499) (lf 12215091228) (lf 3422740499) (lf 3422740499)) (lf 12282405033) (lf 136904298930389) (lf 1728691)) (node (node (lf 88521223397517) (lf 131953475846196) (lf 88521223397517) (lf 88521223397517)) (lf 11732417495893935505438) (lf 53332690034775) (lf 140203773386943)) (node (node (lf 24741763391523) (lf 16912449603) (lf 24741763391523) (lf 24741763391523)) (lf 8486430125394151096454) (lf 61029808365607) (lf 3195173))) (node (node (node (lf 40134926016521) (lf 12483354682) (lf 40134926016521) (lf 40134926016521)) (lf 26941055115281) (lf 5704933395) (lf 62129856897071)) (node (node (lf 46732801187861) (lf 94569274638376) (lf 46732801187861) (lf 46732801187861)) (lf 16711688361) (lf 6241869907) (lf 16577781975)) (node (node (lf 6375596055) (lf 16644489336) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 9371950412022486253726) (lf 141304358772929)) (node (node (lf 25841275035683) (lf 16107044943) (lf 25841275035683) (lf 25841275035683)) (lf 7969930299079227113608) (lf 66528037642343) (lf 3244349))) (node (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (lf 106114751766697) (lf 50583239688212) (lf 62129856946257)) (node (node (lf 118209782161559) (lf 136350717116456) (lf 118209782161559) (lf 118209782161559)) (lf 4362559541) (lf 68725987057755) (lf 16980599019)) (node (node (lf 18143888220177) (lf 139650460008506) (lf 18143888220177) (lf 18143888220177)) (lf 680003) (lf 141302345474257) (lf 3195139)) (node (node (lf 468400752277372964) (lf 131955757547606) (lf 468400752277372964) (lf 468400752277372964)) (lf 1679437) (lf 1925227) (lf 3162443))) (node (node (node (lf 3288473609) (lf 12215058456) (lf 3288473609) (lf 3288473609)) (lf 12550840499) (lf 8191327264458147414166) (lf 1007735)) (node (node (lf 7969714099905612644488) (lf 131952938975276) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557138461) (lf 139103322218715) (lf 2089087)) (node (node (lf 88521223381137) (lf 1695811) (lf 88521223381137) (lf 88521223381137)) (lf 97926681079912863791333380) (lf 59930162520101) (lf 3260687)) (node (node (lf 128654538801323) (lf 136355548954736) (lf 128654538801323) (lf 128654538801323)) (lf 8707854109071898083468) (lf 59930565189677) (lf 3244383)))) (node (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 15944596496403) (lf 13087506460) (lf 15944596496403) (lf 15944596496403)) (lf 12953510041) (lf 136903762026649) (lf 8121147495)) (node (node (lf 121506572181645) (lf 12483739706) (lf 121506572181645) (lf 121506572181645)) (lf 106115691405487) (lf 69825498701855) (lf 9445881521099197104318)) (node (node (lf 29140078370853) (lf 117661166649416) (lf 29140078370853) (lf 29140078370853)) (lf 44535120453641) (lf 4353927054535982596134) (lf 3227943))) (node (node (node (lf 79791760605864921497911300) (lf 1105987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62125695672337) (lf 14430150867) (lf 69826438291503)) (node (node (lf 117110136316053) (lf 105564391079976) (lf 117110136316053) (lf 117110136316053)) (lf 1116998272919339160) (lf 4501428942933745877018) (lf 140754200477912)) (node (node (lf 10671579287) (lf 12482797626) (lf 10671579287) (lf 10671579287)) (lf 4362592305) (lf 53332689952801) (lf 141304224686305)) (node (node (lf 10847144907794660253702) (lf 17047347326) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 630851) (lf 66527500754985) (lf 3277119))) (node (node (node (lf 647199) (lf 15436144742) (lf 647199) (lf 647199)) (lf 132503030833297) (lf 990910679573217476) (lf 508967238281003056)) (node (node (lf 963870386419851398) (lf 12215222316) (lf 963870386419851398) (lf 963870386419851398)) (lf 3959857197) (lf 53332555767885) (lf 17114816731)) (node (node (lf 53330676293661) (lf 12885549120) (lf 53330676293661) (lf 53330676293661)) (lf 1728707) (lf 9445746397716005126304) (lf 3293443)) (node (node (lf 468400752277356552) (lf 126458870415456) (lf 468400752277356552) (lf 468400752277356552)) (lf 5436448781) (lf 7449960547) (lf 3293515))) (node (node (node (lf 5436219409) (lf 13087473688) (lf 5436219409) (lf 5436219409)) (lf 3557187621) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 12215287860) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11658630516849915559964) (lf 139103322218709) (lf 69826975227967)) (node (node (lf 123705863938193) (lf 14228676692) (lf 123705863938193) (lf 123705863938193)) (lf 125908377215173) (lf 486445941139456036) (lf 3227927)) (node (node (lf 7315234853) (lf 139654889193596) (lf 7315234853) (lf 7315234853)) (lf 778319) (lf 68727060930637) (lf 3162467))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x280649885c31269 0x280e2e185b113e1 0x280c4f385b713d1 0x28161bf845e9407) (w 0x139e20884e70a91 0x1b2503c181069d 0xf52504c17f02e2 0x1eaa505c6dd0dbe)) (q (w 0x18412487711032 0x143b18760941b 0x283e2f685888ec3 0xf243ac88170fb5) (w 0x2741434a11800a 0x285630d85889427 0x143acc75b0eb1 0x1d5c40d87728eb7))) (q (q (w 0x1a50bc00500c2 0x2324bac84512ea 0x1a2a50cc0ed004e 0x18742c44a1b8866) (w 0x287e1b08452943b 0x28860ba818700d9 0x1512511c0510119 0x1d8c3bd4a2589d2)) (q (w 0x1dee3ea876380c2 0xa1a513c0510419 0x20643b24a298182 0x28ae030803f0ee2) (w 0xf52516c43f08e9 0x1bba517c50509f2 0x110434c4a318bda 0x28d60e185aa9467)))) (q (q (q (w 0x189451bc50d0de5 0x28ee28d85449473 0x90c51ec6350cbd 0x290636d8698947f) (w 0x138c521c15f0a89 0x291e2f385a4948b 0x1bba524c43f08f5 0x14343784a4b8daa)) (q (w 0x293e1f786f4949b 0x1afa528c50108c1 0x125c35f4a538d1e 0x1dcc40d87d894ab) (w 0x1e9a52bc0610792 0x1ca44b247a79022 0x250441b800694b3 0x213c4d7806c94b7))) (q (q (w 0x129c24e89ca935f 0x230c413800694bb 0x2986312858894bf 0x1e92531c37f0b19) (w 0x189437747a59036 0x1a533c6db14cb 0x1a4cac865132a 0x1e1a534c8631322)) (q (w 0x138c22b47879036 0x29b61c985aa94d7 0x256e41d895b000d 0x114a537c6b308f1) (w 0x18843774a718866 0x29d61ad858c94e7 0x239e41588e7000d 0x169a128c25100d9))))) (q (q (q (q (w 0xc840364a778d56 0xd6c1ae83ba8643 0x1ad438d4a79800e 0x16c42c04a7b8652) (w 0x1b6c1684a7d8aca 0x207c43f800694ff 0x2a0e34682d09503 0x1a53aca75000d)) (q (w 0x1adc23d4907920e 0x191c38d4a858726 0xfbc1f686ec950f 0x96431086749513) (w 0x2a3631086f49517 0x1afa547c61b0b21 0x161a548c6a90e5a 0xbbc4fe4a938c4a))) (q (q (w 0xbac17788fa952b 0x213e4278006952f 0x223a54cc2ef1165 0x1c9435f4a9b85de) (w 0xb5c4704a9d8d52 0x208c0034a9f85d6 0x2a8628386f09047 0x5ec21384a30ac5)) (q (w 0x20bc4834aa38a0e 0x208e44f8822920f 0xf52427c97f109d 0x25fe36b889f8db2) (w 0x2a9642b8987000d 0xdfc2334aa782f6 0x2aae05e80f69553 0x208c556c2ed120d)))) (q (q (q (w 0x2ac628d8708955f 0x1a190c31f0641 0x29c44964ab39282 0x2ad6248849d1256) (w 0x2ade36d86e113fd 0x118255cc10507a9 0x2f455dc50d087e 0x24964928006957b)) (q (w 0xa8c55a883314f1 0x2ad6013800f0016 0x1c7255fc4e108ad 0x1a560c52d0d66) (w 0xcdc036497b92f6 0x178c1634ac3866a 0xb455a89748bc7 0x2ad639286f0805b))) (q (q (w 0xb3a562c52f0e39 0xb45404ac7865e 0x1f641e440298052 0x2b260628286805b) (w 0x1972525c72b1495 0xa452f4acb8c6a 0x7cc56340298056 0x40c19882d08057)) (q (w 0x2b36015806d158f 0x1c22567c73f14e5 0x1c2a568c67d0d06 0xe92385c70d0cee) (w 0x11ba1d2c3a900f2 0x132c29a470d8866 0x177c2be4ad38282 0x1d41a24ad58bb2)))))) (q (q (q (q (q (w 0xd6c2c74ad780ee 0x624032818a95b3 0x184c30f889e8313 0xb3a0c5c6f50de2) (w 0x179c32982250442 0x2b6e20d8662913f 0x206c3ab4add848e 0x2b862b2857e95bf)) (q (w 0x2b8e31a851b0e15 0x2b9606b839308f5 0x1d563aa87d70791 0x956133825500d9) (w 0x1692543c6d5150d 0x70c2d34ae78726 0x94e129806c95d3 0x119230bc6170b11))) (q (q (w 0x20443df4aeb8882 0x18418d87bf8eee 0x2bbe263810695db 0x2bc61f985e907a9) (w 0x2bce13c831d05a1 0x1db2575c4fb15d5 0xf2402687d71032 0x25fa3ebc4110836)) (q (w 0x62e0c586ef07da 0x29b24bfc6ab14d9 0x10541d54af58d6e 0x15fa57cc5d315ef) (w 0x18742c54afb8cfe 0x2bf601c80e88b17 0x2bfe4cd886d000d 0x1d761e4875d0fb9)))) (q (q (q (w 0x189c37a47dd8fe6 0x2c0e36a8afe9603 0x3b2582c0b308a5 0x128435f4b078072) (w 0x2c2e0ad8b069613 0x1afa586c36908ad 0x1a142294b0f891e 0x138c5864b118b02)) (q (w 0x2c560b280e69627 0x2c5e1b485c50b09 0x1a3458cc0d708f5 0xfd41064b1b8d26) (w 0x2c762b2857c87eb 0x2c7e121803903bd 0x15223edc7db0791 0x2b45854b21882a))) (q (q (w 0x2c9621984509647 0x1843f188190ee1 0x2ca639d86be964f 0x1192595c1410211) (w 0x2cb6349845f01e6 0x1672597c49f0d7d 0x2cce1c58b318aca 0x1b23b9c77300c1)) (q (w 0x168259ac25b049a 0x1a242284b378372 0x10541d64b39850a 0x2c761b48b1c9677) (w 0x114259ec68108a1 0x1141dd4b3f89c2 0x2d0e05980ec9683 0x1bca5a2c697050d))))) (q (q (q (q (w 0x6d41494b478bda 0x69c2e381de9693 0x2d3613b82869697 0x25c23f0c7e10791) (w 0x110c29a4b4f85de 0x16925a8c47b08fa 0x2bea5a9c6b10c8e 0x1da25aac6eb0506)) (q (w 0x205c3e54769902e 0x20643a980048f97 0x1440bb81288ea7 0x2d66361870896af) (w 0x145e21c851708d9 0x1b25adc5eb03ed 0x70c57a4b5d906e 0x2d8620a866296bf))) (q (q (w 0x14424c1c983000d 0x11c2288c3cb079e 0x1a042274b638866 0x1024201867296cb) (w 0x1846308858896cf 0x1c7a5b4c0b71649 0x1b238fc7210d1a 0x94219cc3390676)) (q (w 0x1754422425184c2 0x16fc4d24261904e 0xd741da433b918a 0x16f4469472186b6) (w 0x224219dc33b0baa 0x1b2461c8c3145e 0x2b9a192c327064a 0x130423a4b6b8d6e)))) (q (q (q (w 0x1a7457f4b6d8986 0xfcc2f383d496df 0x1a5b8c6730cea 0x1444003498d931a) (w 0x2dce41989248a23 0x11e25bac3610b19 0x112c2c04b7781ae 0x2bd44b4444b8d0a)) (q (w 0x2dee219844e96f3 0x11425bec0270779 0x2e062198b7f8166 0x2e0e4a08a2f1131) (w 0xe1a1e7c3cf000d 0x1c845b8438786b6 0x288e2158a228e43 0x25344ab851b1295))) (q (q (w 0x2e16350892c96e3 0x131e26284c705a1 0x2e1e37384470a21 0xb325c4c1a711e5) (w 0x253a166c2d30d2a 0xb4e2f6857b0b22 0x1dda5c5c39316a5 0x1efc03047779022)) (q (w 0x2e3601380f68f7f 0x2e3e35b839308f9 0x1e5e3ce881b0f2d 0x11f25c8c2fb1045) (w 0x262a23bc4770d1e 0xb24103447d95b2 0x80c063812095b3 0x1b41908103059a))))))) (q (q (q (q (q (q (w 0x2e4e12d824d0302 0x10dc21a85ff1421 0x115c37580130332 0x2e563618b3908a2) (w 0x111c373883b0a21 0x1dc440c878e8a23 0x6d42d34b9780c2 0x2e6e1c48af89733)) (q (w 0x295a5cec44b089d 0x2842291c5230a42 0x6940cc8437086a 0x77a5cfcb3908a2) (w 0xc8c57f4b8d971a 0x2e8e0d389e89743 0x2e7a5d2c0b31671 0x214a5cfc5ff0be2))) (q (q (w 0xa7c35d881f1702 0x20dc13c831d0526 0x2e1c010802305c6 0x14465b9851109a6) (w 0xb3a5c3c6c30dd5 0x2e9e13c86e303ea 0x81a574c6b915d1 0xc94028820d15e2)) (q (w 0x13e44a388371282 0x28ba5d4c2e3063a 0x26444a98bab974e 0x21e443f8baa9323) (w 0x2bc45c3899a975b 0x134c10682070bda 0x8140d3847c9337 0x2e9c1668a2f1186)))) (q (q (q (w 0x2e5223ec11d0216 0x255c45e8b830bae 0x134c49f8835128a 0x2ce44cd847d106b) (w 0x134c4c88bad0166 0x2e1a23ec4f90216 0x220446480b3173e 0x211c4bb89b9137e)) (q (w 0xb8c23e43f987f2 0x1d2c14e829f07f2 0x134c5d48a070e6e 0x211e4a38b5c88fb) (w 0xc9e18e832705c6 0x20d435a8a0b1589 0x9f40368b931282 0x2644282810b088e))) (q (q (w 0xa7c5d680b3069a 0x95c126825b064e 0x20da1a6c47d04ba 0xc9c1a688411756) (w 0xd3623e824d04b6 0x1cdc35a86e10e35 0x10244a3829f07f2 0x93412d8327069a)) (q (w 0x134c23e825d04ae 0x2dcc288895b05c6 0x21b435a8292864f 0x1c721a6c0210046) (w 0x2e421fcc4c50982 0xc9e17c88e7064e 0x11f60288ad90249 0x19043ec881b1019))))) (q (q (q (q (w 0x1d643c444c58792 0x113a288c0ff000a 0x104511475986c2 0x203637182ce8fb3) (w 0x93e12f824f00d9 0x2ce241ac6870509 0x11f4190483789c2 0x22061b4858488fb)) (q (w 0x138437548c38b96 0x250628a87229193 0x295a4a3c2e31565 0x19743318631048a) (w 0x172c2e889e892ef 0x256c14f89249323 0x266e36188c8924b 0x1a0410485ed1191))) (q (q (w 0x144081806d03e6 0x2cc094812308a2 0x261c43f80c709c2 0x21fe223827d000e) (w 0x1a041b082d31191 0x138441b8b3f08ae 0xb8c43c894d0166 0xb4e492832710fe)) (q (w 0x7cc104858d0c51 0x48c028810300da 0xf2c1e880c70252 0x2494373800706b6) (w 0x1d2c13e8447064e 0x256c193847d069e 0x1d5c00240c785a6 0x25ec063894685a7)))) (q (q (q (w 0xc5e3df8316818f 0x1c1432f8139048a 0x1d5e21b868a88fb 0x1c1c32f823108f9) (w 0x1ad4370872288fb 0x1456f877c8f7f 0x1dde3bb8060906f 0x2d0243fc5d90e09)) (q (w 0x31c41149258726 0x14b42ae40c785f6 0x262c00349478e6e 0x18d42b2859e930f) (w 0xc745d38ab89317 0x2b4a4dcc84b1082 0x8845ad49bf880e 0xe5e1ae8396940f))) (q (q (w 0xe621cac35d0729 0x101c299439986ba 0x14de20385368a67 0xe12329c4090ca5) (w 0xd7c222438586b6 0x101e2038534888b 0x19420e3c023038d 0x8c0e445358812)) (q (w 0x36e01080da8393 0x37206fc02101bd 0x100c21740dd8042 0x11e00f80468807) (w 0xe0a024c01f0091 0xccc3df438386b6 0x34e00c80d2885f 0xe3220ec3fb0839)))))) (q (q (q (q (q (w 0x741c7438d803a 0xe4600e8390871f 0xf201dc0170075 0x5c01f403d802e) (w 0xdd61a98374807f 0x14921bcc35306f1 0xffc293452587fe 0x190e20086428a4f)) (q (w 0xdda320c4010c81 0xfec20f437786a6 0x15c61ac8570883f 0x6fa21ec3570879) (w 0x6406841bf8036 0x6f600d81bc81a3 0xaa0e0c01b0381 0x16c4570402b84f2))) (q (q (w 0x1efe00b8a2a8ca3 0x62a204c409113d 0x1004262418b86b6 0x227e13c8acc898b) (w 0x2c7a3ebc3fb0fad 0x2d9c3904a0b8ba6 0x179c33286528e43 0x1d7c00247118e22)) (q (w 0x1d7e3ba8060800b 0x1823b8c77100c1 0x1f7c1e440618ef2 0x10f63f5843c8793) (w 0x15c23bac8010ae1 0x1ffc2b84779900a 0x15c640185708fbf 0x1dc23c2c8190f09)))) (q (q (q (w 0x20643ef47719032 0x1ed640d87b48fbf 0x1fba3e4c81b0f91 0x206c40447eb9036) (w 0xb4e40d82d28fdf 0x1dd2016c81b0059 0x205c3e947759036 0x1dfe40b877e8fa7)) (q (w 0x1e7a3ccc8170f31 0x205c2b8479f902e 0x1de640887788ae3 0x123e6c7fb0f99) (w 0x1fec03040058ff6 0xf263fd83c880c3 0x1dba3b5c7c50ed5 0x1f143c1476f8f8a))) (q (q (w 0x1e363e2878c8f07 0x1ef23d1c7c50f45 0x1f143e147bd8f8a 0xd6e1ad80068f87) (w 0x1a1e5c3cb000d 0xf44003435f86be 0xd461a8800687a3 0x1a1aec35d000d)) (q (w 0x25e400347c5907a 0x1e4cc80068ff7 0xe321eac84107a9 0xd541c7438d86aa) (w 0xe461aa8390871f 0xe3a1c6c3fd0719 0xff41c8438f87fa 0x1ffe425897a8723))))) (q (q (q (q (w 0xe521cbc405072d 0x10141cc4395880a 0x89611287108733 0xd721a8c83f06a1) (w 0x543e2435d804a 0x1c4642487fa880b 0x261a1eac84b07a9 0x217c4c647c590b6)) (q (w 0x200642989828ff7 0x28d2003c869000d 0x1ffc03648038d72 0x1192404c1f3100b) (w 0x69c455481186b6 0x1a5c23248179122 0x1b408182cc9033 0x15a4345481b8642))) (q (q (w 0x1d7421e8761107b 0x10f628c851b0fc2 0x206a420c6911505 0xb32126c24d04b6) (w 0x1d6a40dc1030662 0x2bca425c26d04de 0x13424bcc1050dca 0x1ae40e444d18dca)) (q (w 0x260e349846092f7 0x233a06fc13f01bd 0x1afa4c3c9dd0b96 0x2666355898d8e72) (w 0x288e16d82f111c1 0x16342c483ef0705 0x224c16c889887df 0x8f43314a239446)))) (q (q (q (w 0x28be1af84789457 0x2a0e1fe877b0721 0x2be2559c2390cc5 0xb6c4114ab98072) (w 0x2402566ca5b158b 0x239a569c8dd05b2 0x2a9256cca5b05b2 0x90c1a24adf8abe)) (q (w 0x272457cc16515e3 0x941af4b1f9386 0x295a5a0c47708f2 0x204c3204b5b8822) (w 0x8542f08b5d80c2 0x2d9e3678707058e 0x1c3e23b870f0b49 0x296a5c1c5fd162d))) (q (q (w 0x122c35f4b9185ae 0xc143da87729727 0x2e560ad815302c6 0xa1a573cae712d1) (w 0x2ea63788b9f8d2a 0x259a5d5c1a70509 0x10dc2284bad94c2 0x2ec616f88e6975f)) (q (w 0x76a5d9cb030de1 0x174c0ef4bb5805e 0x58c0764bb78072 0x147c52b4bb98066) (w 0x1ab45c94bbb8a32 0x17341b48b109727 0x2efe0598284977b 0x2f063af87d3071d)))))))) (q (q (q (q (q (q (q (w 0x2f0e35186350e0d 0x1a62558c6a51561 0x18c40164bc586be 0x105c2068bba978f) (w 0x2f2e205855e9793 0x13545e6c4df0fc1 0x2f461b48580979f 0x2f4e05380b91421)) (q (w 0x194a5eac3610b01 0x2f5e2d285ab0446 0x8c0e283d10ca5 0x7161c98af50b4a) (w 0x11ea5ecc1651549 0x2f6e34985ab051e 0x11425eec6cf1561 0x11d25efc0ad09c6))) (q (q (w 0x2c3a06cc0d9080e 0x5941a24b0f8d5a 0x5940ac88a897c3 0x2f960d1857e97c7) (w 0x2f9e367830d1561 0x2fa65b9829b120d 0x1f8a5f5c29b16e5 0x15fa5f6c41f0eaa)) (q (w 0x1d7a5f7c5650b6a 0x34a5f8c30f0622 0xe3c2364bf38a3e 0x2fde5d5896697eb) (w 0x3a206cc0d908f5 0x2e225fcc019002e 0x18845344b89833e 0x2ff61508b7297f7)))) (q (q (q (w 0x3241494bff92b6 0x2ffa601c1b51803 0x11a602cbe91722 0x2e640eb4c0780a2) (w 0x302622186989733 0x197a18ac3150e11 0x1142605c6310bde 0x39a606c43509aa)) (q (w 0x159c2bf4c0f8192 0x196c3854c118bde 0x1a8c3824c138a8e 0x30144ca4c158c6a) (w 0x305e3cf81c0980b 0x11a60cc5fb0fb5 0x21e1dd83b5010e 0x216460dc639142d))) (q (q (w 0x20a460d4c1d93d2 0x30742c7862511ee 0x11441b08353086e 0x1c1c1ff853d08ae) (w 0x137c1bb4c1b8e12 0x10dc2288453183b 0x1dcc3e482d3183f 0x21644da89891843)) (q (w 0x23ac4148c209847 0x308c2c4862511ca 0x2eb447148298736 0x2eb61898c1b0e82) (w 0x306e4788a6113b9 0x1614611c36f0059 0x15e42294c259822 0x6a416984370d16))))) (q (q (q (q (w 0x308c5884c278336 0xb4a611cc271822 0x9cc614c45306e6 0x308e611868904e2) (w 0x1b3c18986390e0d 0x197c2088bc69857 0x180c0164bc78cc6 0x180e11c8bc70be6)) (q (w 0x66c2b4844b0d15 0x1b3c28f8314985b 0x1e0460f80d2985f 0x1dcc3bb87c91846) (w 0x3b46068bb9005e 0x9c46164c1f81ce 0xb43188704985b 0x10dc22884df0a7a))) (q (q (w 0x30c6606877305a6 0x30ce00c8afd1085 0x30d61ab83590d15 0x30de20083ff0e09) (w 0x30ac4148c331861 0x6940cc82df186e 0x9ac61a8285034e 0x1a745dc8c2f0d9e)) (q (w 0x15ac01648298166 0x11440e084df1863 0x92c21b81dd0d16 0x1e8416985d50072) (w 0x1843b98c210f56 0x2eb46068c350ee2 0xb7c3678c371052 0xa140d381a50332)))) (q (q (q (w 0x2ee46178bf904d6 0x1442414c0b30d3a 0x18fc5b38511812a 0x30841898c2b0e0e) (w 0x2ee44148b0701ce 0xb8461b8c2f181a 0xa140d381a50332 0x2fe4367826b186a)) (q (w 0x5aa414c69d0166 0x4c43844bad972e 0x1de43454131825e 0x1c1c21b863f0c7a) (w 0x1e443c983130eb6 0x30dc098816b175a 0xdda3bcc6cf186a 0x1144229879387c2))) (q (q (w 0x1dcc3e382d3086e 0x4dc18a4c218ee2 0x12f428843158d9e 0x1c24383863f16ce) (w 0xc5461083131856 0x30dc3bc8b0701ce 0x12f65fc86cf186a 0x1c142df859703b9)) (q (w 0x13cc1e384b50fbe 0xddc3e387cb0fe2 0x1a2c228845307c2 0x20dc06945118d3a) (w 0x1de621984370b2f 0x1fac3ba83c709e5 0x7742cc81c10f3a 0x14441f085d50756)))))) (q (q (q (q (q (w 0x1de4345845108a6 0x3a4076807b00fa 0x12f402c80570066 0x69c61a8bf91052) (w 0xa141708199034a 0x1a7436780b304d6 0x14460cb8304897b 0x10d426a8519097d)) (q (w 0x301425e89068b33 0x1f7e6068c22897b 0x28c0588c2d05a5 0x146c06947eb8fbe) (w 0x1a2c2b28b668fe3 0x9cc21b80951842 0x1ddc3c080d30006 0xd1432a802f045e))) (q (q (w 0x2c543a88b0701da 0x1bdc29c816517ce 0xc3419e86cf186e 0x10d425a84509053) (w 0x2c941f08a70906f 0x30b601687f90a4a 0x30ce0a8813701cd 0x30e612081610689)) (q (w 0x12f461dc2d7120d 0x4c418a80e6897b 0x3fc5b343158d9e 0x24843a1892e987b) (w 0x31063fa8524987f 0xd8c1c88c310d15 0xeb41d58437019a 0x1f4c01c8afd082a)))) (q (q (q (w 0x1dcc3af8c2105a6 0x17446068c3517f2 0x30c631286f286c7 0x259a47ec8fd13de) (w 0x23f439588e31862 0x9ac16f8285034e 0x2474395890293df 0x1cac3a089fa9887)) (q (w 0x25c4393896a988b 0x27bc6214c45988a 0x310e06980e893df 0xddc0008c47805e) (w 0x1dc43bb87c70f02 0x30ec4f74c4997f2 0x2cc48349ef9606 0x12f625e89ef1897))) (q (q (w 0xd4c4bb887f0059 0x114c26f85410a7a 0x21fe6068c3708a2 0xd5c4bbc6030609) (w 0x174413e815b10fe 0x30ac3b987710f66 0x2fe418a86cf186e 0x29c24f7c69d181a)) (q (w 0x1f7c60f8b25183a 0x1dcc2e886cf0d3a 0x2c1c5fc87710f8e 0x114a60ec0ed005e) (w 0x3072626c35706a6 0xc543678c3713de 0x313e34e8c2b189a 0x308c2b484350d15))))) (q (q (q (q (w 0x20dc2924c51989a 0x315614a8c3e98a7 0x1a2c276856f0059 0x2b9a62bcc4d08a2) (w 0x1c144ae862d0c6a 0x34c29286bb15fa 0x30dc62b843312c6 0x12fa573c9210d3a)) (q (w 0x10d407d84dd106e 0x10dc088845081f7 0x34c0888b24897f 0x2b9c169802f01d2) (w 0x313407d8315097e 0x12fe34e86cf17f2 0x704382846b0b39 0x31240ed80e90c62))) (q (q (w 0x4c1b5802f005a 0x114422982d309da 0x1a1c344827104e6 0x315407d8c23097e) (w 0x1dcc2e88c4d02d6 0x1843d087710f1e 0x30ac3bb87810ff2 0xc543678c3717f2)) (q (w 0x153c23b416b8d3a 0x12244b48393076e 0x1a2c4b183610aca 0x10dc0668c2108a6) (w 0x25740648c4d0006 0x29c4628879288d7 0x11ac06982d3164a 0x313435e82950ea2)))) (q (q (q (w 0x1f1c3b985d10caa 0x30fc3bb87810ee2 0x9c413982d288d7 0x9c017846b097f) (w 0x5ac0738b0701da 0x1bdc6158773189e 0xc545fc86cf186e 0x1c120b5c69d189a)) (q (w 0x137c29e802d0bbe 0x313461b84510d16 0xa5449a446b981a 0x92c0eb454f8e82) (w 0x2de20c9c1e50326 0x64c0ca81b50372 0x79447141938a22 0x73c4b3819514c2))) (q (q (w 0x25744b181930b96 0xbc16985110a9e 0x10dc0698afd01d2 0x9f423586850866) (w 0x1ecc3d5815b189a 0x1ddc3c087730ee2 0xc543678c3717f2 0x18ec5fa40e98d3a)) (q (w 0xdcc0168c490e0a 0xb4c26f853d06d6 0x9c4139845108a6 0x1d7c3e980e90d12) (w 0x2fe43678c370ee6 0x1a746068c4d062a 0x1d6c0cb820081d3 0xdc41f283e3060a))))))) (q (q (q (q (q (q (w 0x1e2c3c2875d0f66 0x10dc5b380ff0f12 0x84c22b84510d12 0x14f431f82150c7a) (w 0x3a418987090e0e 0x1b3c61b827d02b6 0x3034626831517f2 0x159c01640e98d3a)) (q (w 0x3084229868b06de 0x1dcc6268003086e 0x1c142ca838e8327 0x10cc28d846d0d16) (w 0x1e04606819301a6 0x30dc3af87d30eee 0x1b3c61b8773097e 0xf642a44193989a))) (q (q (w 0xb407f84df14d6 0x254069877d0f0e 0x2f3204acc0d189a 0x9cc22881978ec2) (w 0x254163868904e2 0x1c1c5ee82150c7a 0x3b401781930626 0x30340748b0701ce)) (q (w 0xc545fc86cf186e 0x2782074c69d189a 0x25aa0c9c7430e82 0x64e0c989650e7e) (w 0x1e72074c16b01d2 0x1a2c0e0857b0eea 0x5ae0c6843708a6 0x183a0e7c79d0381)))) (q (q (q (w 0x4c0d0845707ce 0x73c3f78c2705a6 0x63462686cf02d6 0x4c169879c82d7) (w 0x1a2413984530382 0x176431a818d02d6 0x198c0ee866103be 0x1646268bf90ba2)) (q (w 0xcc076807d00f6 0x2ee40c9816b8d3a 0x14e461640e981d2 0x18c43a887730eee) (w 0x1bdc35e86551856 0x64e34e86cf186e 0x313418a8bf91051 0x13ca0d0c30d1872))) (q (q (w 0x10cc538845107c2 0x1ddc3f687f90a4a 0x13ca1b8c8370ee2 0xf841f2c75d0fe6) (w 0x31342198a7108a2 0x11441f0845288d7 0x1a2421b8c3c897f 0x1fd43c3802d097e)) (q (w 0x18fc31e846b0a4a 0x20dc0c981a106e2 0x1c243838c3905b6 0x3134074833d061a) (w 0x1b3c61b8bf9062a 0xd8a074c6bd0d3a 0x64e001800104e6 0x197c0d0c2390609))))) (q (q (q (q (w 0x12fc01685df0bb6 0x30346268bdf0d16 0x104426f854286c7 0x3fc18c82c688d7) (w 0x2c8c1bb8a6a8633 0x313416981eb0632 0x311c3c38bf9181a 0x10cc293846b005a)) (q (w 0x17443ef8c0d06c6 0x77a18ccbf9189a 0xb4c009802f0342 0x1a24138845317be) (w 0x31343ef81930632 0x1dc43e387b30ba2 0x1fe43b980610f82 0x6865fc87770f02))) (q (q (w 0x1b4418cc4bf0059 0x31343b981a10d02 0x257a0d0cbf9181a 0x75a1b1c9bd0e56) (w 0x18dc10c85710af2 0x15d41bb45718462 0x15c4330865f082a 0x8c43aa87db0f8e)) (q (w 0x177c2ed865e8ae3 0x9cc34585718ae2 0x15d611880030002 0x1dd60db819103ad) (w 0x1e16017801303bd 0x15c611887750ae1 0x197c20a85ef06ed 0x1f6c3e386330cc2)))) (q (q (q (w 0x1a2c138875b0ea6 0x12fc2ba87850ae2 0x2fe46068c4d08a6 0x29ac28845718462) (w 0x75c01c819b06ee 0x31343b081b703ba 0x1f843aa87c70f7a 0x197a288cc0d189a)) (q (w 0x1dd63198575968e 0x310c235802f0a21 0x15c421984370a4e 0x8c42e88bf9181a) (w 0xc12235c7f50efa 0x8640eb85118346 0xddc3f087bd17be 0x114c2e882310f0a))) (q (q (w 0x313425f87550f8e 0x17f41824571981a 0xddc2b8865f0f13 0x8c4229878517be) (w 0x1f1c3f087bd0ba2 0x303462684bf0eaa 0x77410c86608ae3 0x1e3e1188039082a)) (q (w 0x1e3c23586810ae1 0xf8c22b446b8ba2 0xb420884df0cc6 0x684118877508d6) (w 0x9f41b18c450ba2 0x6866068c4d1606 0x1f7c235c37714e1 0x1dc43b98c1f0f8e)))))) (q (q (q (q (q (w 0x197c33184010822 0xd1416286f30bda 0x2fe462685d10486 0x594076802f160e) (w 0x334138875a858b 0x151c2b385270d16 0x12fc016841f06ee 0x15c66068c4d08a6)) (q (w 0x1e4e219843701a5 0x12fc2b886d10059 0x1f8c3fc87810f26 0x1dcc3bb875f0f8e) (w 0x5946068c4d0ee2 0xfec1ff85468ae3 0x2c0c16285708f57 0xbc5838b1517f2))) (q (q (w 0xb160b287ab01da 0x15c611783090689 0x6860d08165058a 0xb16138883d06ed) (w 0x1f843aa87610f8e 0x178e2f1868a8f83 0xddc288c5111821 0x1d6c3a987b70f8e)) (q (w 0x114c3e085e304e2 0x79418245e3989a 0x1eea0f2c7bd0ec2 0x7ac18287bb800a) (w 0xb1c0f287e103d2 0x7a662685e30d12 0xddc0cd87890afd 0x1d543de87610f8e)))) (q (q (q (w 0x1a0436884530fc2 0x31142e881e90cfe 0x7ac16341e9989a 0x1d6c01682710da2) (w 0x90c20f87e70fca 0x138c26f81e9068a 0x4cc01785470a8a 0x3b409a81370196)) (q (w 0x17c0a98b0701ce 0x313413e8bf90342 0x15ec0eb405f981a 0x8c433086630432) (w 0x75c2bd865e8343 0x7a611882170436 0x7a416381e30609 0x6842a080e7012a))) (q (q (w 0x1ef43e3878f06ee 0xb43f087550ee6 0x17445fc8c0d189a 0xddc01c8af6812b) (w 0x2a0c3d987c70a22 0x1dd20d0cbf90ee2 0x9f404a81a10462 0x312204ac5d11606)) (q (w 0x1e141b9836b0462 0x19f462285d1012a 0x114434f86a10cee 0x19ec25f8bdf08a6) (w 0xd345e2409580be 0x1a6c5b982750343 0x2c0c1218345060e 0x107c293854683d7))))) (q (q (q (q (w 0x1dc43bb87e30ff2 0xdae0b28b070ae2 0x1446435872710c1 0xdaa293c02f01d9) (w 0x2540b281eb0a22 0x19ec25f86a1181a 0x5943d5409580be 0x1f2c1bb41eb86c6)) (q (w 0x107c2f687e70afe 0x7440e985470de6 0xd1458380ed1866 0xc2c5788b0302a6) (w 0x18944f4436382a6 0x23f439388f706d7 0xd8c1b982d90de6 0x54c581830b15e2))) (q (q (w 0x30440e8865e86c7 0x1f3c3f083770bc2 0xbc37981e50bda 0x4cc1638b0701da) (w 0x174407381350196 0x16c0a98363188a 0x114c5ef84bf012a 0x19f433b86790cf6)) (q (w 0x9f46268c0d00be 0x198a02dc1eb1606 0x1bcc3f185ed083a 0x2bc4184877100bf) (w 0x17445fc8243160e 0x1ddc319875c812b 0x90c2ba84f30fe6 0x7ae5a3866283cb)))) (q (q (q (w 0x190c0ee81b90365 0x204c01c8369176e 0x1dc4030879500be 0xd8e3c28b0304fa) (w 0x9cc01c875300bd 0x86416381dd04e2 0x17b432f8363042a 0x12e41a082d90de6)) (q (w 0x1e140f283c70da6 0x3134581845108a6 0x2bf20f2c1590486 0x1ddc02f87810f26) (w 0x90c2e88bf90ee2 0xb1c3c680fe80bf 0x197c31982150fc2 0x17c18486f30bda))) (q (q (w 0x1a243408435086e 0x2c0c04a815903ca 0x17445fc8243189a 0xf6c1ec845680bf) (w 0x1bcc2f68663012b 0x17441218b0300be 0xc2c0a88af080bf 0xfec200866083cb)) (q (w 0x90c0f2805f042b 0x1c9c4f0405f8ba2 0x1cfc4f241e58e52 0x25c20f2c1e513f6) (w 0x1d0c4f2430994b2 0x17c184430b8e56 0x16e02d81e50616 0xc2402fc16101d9))))))))) (q (q (q (q (q (q (q (q (w 0x16c0198bb90616 0x16e25e8c0501d2 0x3a61438275057d 0x79604e833d0d7a) (w 0x3a4184c72b15fd 0x3aa185c09d0d7a 0x16821b1c019002e 0x30dc1388b670ada)) (q (w 0x168432044b98d9e 0x12e41698359078a 0x3ac01c81cd071a 0x1c1c05880a301a6) (w 0x1e0403088130ee6 0xd8c3af87d30eee 0x3aa25cc6cf186e 0x12e40e984f381a6))) (q (q (w 0x1ddc3c3878101fe 0x146411783630ee6 0x1c2461c8af1068a 0x2b4186816517ce) (w 0x1b3c61b8c2f0146 0x13542a241d38d3a 0x3e42cc89768973 0x225c3b981230f6a)) (q (w 0x30dc617827d1062 0x1b3c14a89231856 0x146431881968a23 0x151c3308549031a) (w 0x91420d81df03ba 0x144402a803302c6 0x17443a882951246 0x1bdc29c86bd0caa)))) (q (q (q (w 0x65e34e86cf186e 0x1c1a288c03903b5 0x153c07445418426 0x74c0cb809d0d7a) (w 0x28c056809d0616 0x315407441978162 0x74e04e86bd03ca 0x7960ef80e50689)) (q (w 0x12f402d819703a5 0x12fc1f2405b980a 0x74e41b8451032f 0x198c5e3841b0ee5) (w 0xf960ae85488617 0x3a202dc05b1501 0xcc02f44bd813a 0x153e09a80e680bf))) (q (q (w 0x296a2b8c19b0afd 0x90c471405b80b6 0x9ac5d545758472 0x2ec22f0c90312ce) (w 0x17862f089030c4a 0x313460e816513dd 0xc543678c3702d6 0x2eb22f1c69d1856)) (q (w 0x18c4583802d01f6 0x198c32f8095083a 0x1fa43b98c4d0d9e 0xc6207dcbf90ec6) (w 0x20dc29286310866 0x313461b87090e0e 0x89c1a7895a8633 0xc3437a85ed01f6))))) (q (q (q (q (w 0x1dcc2f18319060e 0x30ac0b587630ffa 0x1b3c61b831517f2 0x2e922f1c69d0ba2) (w 0x18c45ca81ef0332 0x1c2438382c70a7a 0x3fc0b286030f4a 0x56c3c387eb0326)) (q (w 0x307443f8689181a 0x30dc0b58773189a 0xc543678bf91856 0x17820c9c69d0ba2) (w 0x17b45e38227069e 0x5940c983070dea 0x1dcc6268c0d183a 0xc543678c3702d6))) (q (q (w 0x174434e8c2b17f2 0x3ec113834e8327 0xc3437a85ed0bc2 0x178c0c98319060e) (w 0xc543b987630ffa 0x30dc615816b17f2 0x3ee34e85d10d9e 0x2cc483809d1751)) (q (w 0x3ee5d980fb02d7 0x64e47b861b11e5 0x1c320f7c4270abd 0x18841b543198d42) (w 0x245c30d891286d7 0x78c02682008bc3 0x1f843b9876f0452 0x2fe426a8bb9005a)))) (q (q (q (w 0x70411b81d683c7 0x203c40a879f0ec6 0x1c1438483130c82 0x159c22881e303a6) (w 0xdbc1b986850ad2 0x68c58886510afe 0x2fe418a86cf186e 0x29a20f1c69d189a)) (q (w 0x78c47343158c36 0xc543e285ed17f6 0xb9447341e38dea 0x78e37a81e317f6) (w 0x55e019815701d9 0x78a11bc23703bd 0xc543e2416b82d6 0x5ac2e586f503c7))) (q (q (w 0x1bb207dc0fb1766 0x3ec52d416b8c36 0x213c540805b180a 0x3ee593841c80b7) (w 0xc5632f86630432 0x114a02dc05b000d 0x1f843b084370146 0x178e2fd85ef0af6)) (q (w 0x180e05180cb01cd 0x304461285fb0059 0x1c3660181dc8ddb 0xfda319c6330cbd) (w 0x7040ee43f780a6 0x1dd610c81dc8edf 0x6360ef818d03b9 0x1b4436984bf0fc1)))))) (q (q (q (q (q (w 0x6a40ef46d18d02 0x1c3407546d3805e 0x1e260b0875e8e1b 0x2c123c6c7950365) (w 0x22da3c9c67b16ea 0x16c52f479594c2 0x262442c8a568f4b 0x313452b47b3936a)) (q (w 0x15a42b847cf97f2 0x1e163c283768ae3 0x1f7e1ab8353089d 0x1fae1fd83ff0a85) (w 0x1baa3f6c29516e5 0x256a3f7c4eb0bfe 0x1f7427847f38fda 0x1f76318870689e3))) (q (q (w 0x1fca3fac2270cbd 0x1c1a3fec7a505ba 0x1f9420f463d8c7a 0x21ae21a844e9053) (w 0x202a43fc74b1549 0x182e305880b8792 0x23f616e82e31205 0x6324afc2e3120d)) (q (w 0x18416987b10496 0x1ff44af49778ee6 0x7040ec47fd8f4a 0xdcc0d48b1092bf) (w 0x1ff63fe8a5a936b 0x26f63ed85690eb5 0x1e32319c2310c65 0x159c2be478d8ea6)))) (q (q (q (w 0x27be10984c493cb 0x27ee10c821303ad 0x20f23abc2730ead 0x4dc2a24a5984e2) (w 0x1440944137825a 0x2bde2b38be495cf 0x238a593c43708a5 0x1ccc5524b75943a)) (q (w 0x2de628a8b588e67 0x15125cac35d16a5 0x146c59f846f01c6 0x38e27084330d4a) (w 0x194a5d4c5f91191 0x16ac06c822307a6 0x2c22329c3930b4a 0x2cfa5d6c6a90e5e))) (q (q (w 0x1d245844b3f813a 0x2b40ac8b069763 0x109c2508562976f 0x1a142274bc78e8a) (w 0x181c5f24bcd8afa 0x1a9428d870497bb 0x301612e834e97eb 0x30761ba87c90ecd)) (q (w 0x285e06780cd142d 0x307e21c843b1421 0x3b257bc5f715ed 0x117a054c02f0152) (w 0x2f42304c23870a 0x1dec1c64c258a02 0x1dee2cf859d0376 0x1f6a613c1a70b01))))) (q (q (q (q (w 0x30e61c68c2d8fa6 0x309e0d38835184d 0xa12129c26504a5 0x87c0fb4265835a) (w 0x30fe3e8838c987b 0x310e35684851459 0x311e49e829b11f9 0x2402624c2dd14b5)) (q (w 0x24e2627c2ef05ba 0x1622628c91f0d92 0x2a241c24a47948e 0x13fc39d86f09513) (w 0x186c0c5858698ab 0x315e0ad80e68317 0x316635486d50d31 0x2c1a62dc73b1725))) (q (q (w 0x2cc6134c5d82ca 0x317e24286be984f 0x1afa630c6d70ddd 0x31963558c638936) (w 0x1982633c5fd0cbd 0x2f4a634c4150ba6 0x3b25e9c4d509be 0x69c5f74c6b83a2)) (q (w 0x31b60558b0a97df 0x1c125adc41b16b5 0x1a142ce4c6f8d9a 0x31ce3668a5698e3) (w 0x2f0c38586cb1775 0x10fc22f4c758c6a 0x31e604b80d098ef 0xd1260cc5ef1831)))) (q (q (q (w 0x11b263dc30f0466 0x1b2c6394c7d8866 0x1dc43b6804c98e7 0x185e30b8bd698ff) (w 0xc2c5ad83e70a85 0x18e431886cd14ae 0x1c2c558815502ce 0x1b2c3834c81868a)) (q (w 0x1672641c65b16b6 0x36a642cbc30cfe 0x321e23d8475028a 0x1baa644c4150a8d) (w 0x63460b4c8b8cfe 0x18d45994c1783ba 0x16bc4c54b338d4a 0x16e41c583aa9317))) (q (q (w 0x323e04780d0991b 0xde01b84191919 0x295a20cc15b1449 0x295a512c6390c62) (w 0x1c12646c30f0622 0x148629086a50c6a 0x32462e381a703ad 0x15f2613c369184d)) (q (w 0x69c5704c939916 0x2c41694c958bf2 0x1cbc5c94c978146 0x326604e80ec8e5f) (w 0x284264dc0c114a1 0x101a64ec5f50336 0x1ab46434c9f8982 0x1c82650c43f090a))))))) (q (q (q (q (q (q (w 0x2145e385610982 0x109c1de80470106 0x1c3a041c4a10e8a 0x10fc643470f8726) (w 0x2e4e3a48b928e8b 0x3aa5e3c74914a9 0x12142304ca382c6 0x9643364ca5887e)) (q (w 0x1e403a8546994f 0x1dc03c86629953 0x406080811480ef 0x1b208ac61318c1) (w 0x19142d3406d82de 0x1b60be806c8c8b 0x1d6a630c1a70b09 0x1cfc5454cab833a))) (q (q (w 0x1c9c3588a86995b 0x32be3cf875e950f 0x16042bf83e306e9 0x1d4c3e383749963) (w 0x27441a85809967 0x20d622f846106c2 0x43e08781130a91 0x2922089c4d30de9)) (q (w 0x32d606b86bb090e 0x26f265bc69308c9 0x10542a149bd8ace 0x136428c85449973) (w 0x32ee343857e89b3 0x15ec2f1843508a5 0x32fe342857c997b 0x2841424cc188a6)))) (q (q (q (w 0x1baa661c1a704de 0x9ec5e24cc5967a 0x1acc604427b87aa 0x1b6c0034c098dbe) (w 0x25ee4bd81c6998f 0x10fc24084ff1845 0x167433f87049993 0x332e1c586a50a36)) (q (w 0x1aac523ca4717ad 0x333e13b82d0999b 0x25ba51ac35d1469 0x309a668c2fb05da) (w 0x4fc06e4c278b9a 0x15942d7859e81bb 0x334e351898a827f 0x33562b285af0afd))) (q (q (w 0x1c6a66bc51f0e11 0x117a66cc32b0c96 0x1ce44b74cdb86b6 0x1cf44fc4cdd92d6) (w 0x272266eccdd0e8e 0x333a66fc9cd0e72 0x18fc3834ce18db6 0x1a62671c6a3061e)) (q (w 0x1b0c3824ce5888a 0x2ac4340846c99cf 0xdb45084ce98a36 0x105c2a3436586ca) (w 0x105c0b3854899d7 0x33be13b8a5a99db 0x33c62dc86351995 0x6ac66ac5fd19a9))))) (q (q (q (q (w 0x33d628786f499e7 0xe5267bc27914b5 0x8c53a4395804a 0x32f60ce8cbc99f3) (w 0x1baa67dc5ed0cb9 0x197a67ec6c30bf2 0x1bca116c5fd045a 0x146461c4cff8d82)) (q (w 0xda42294c398a36 0xe2c63884709a03 0x132420344718b72 0x186437a44c9828e) (w 0x272c21f89d898e3 0x30963478c249a07 0x1602682c6a915fd 0x1bba1b6c36d035a))) (q (q (w 0x7d416a4d078c32 0x342e39c8a729a13 0x16ec686c24303ad 0xe5e01283969a1f) (w 0x2a321ccc0250731 0xdac0c94d118e82 0xdae05d8a808327 0x3092689c0c1109d)) (q (w 0x2fec4734c258932 0x2a0e00e8a829a2b 0x311a2ccc6cd0b31 0x1aec58c4c479892) (w 0x336639a8cd89633 0x296a2d9c5b31639 0x16bc5994b1d85ce 0x2b962488ae49667)))) (q (q (q (w 0x3625edc6bb17b5 0x72c02d40d98d76 0x1de600c877880b7 0x148260fc357183d) (w 0x1ac438745218d9a 0x32ce1a98cb28e1f 0x30e264ac5bb1929 0xffc5dd4c3987fe)) (q (w 0x1e3e2e9878e9777 0x285a291c3ff0a45 0xfec5ad4a178032 0x28962008a2496b7) (w 0x2f22674c6a519d1 0xd4c1b24bc987fe 0x7a62e381e886cb 0x194a0e2c6b90389))) (q (q (w 0xffc0e946538d76 0xdc61ff837083a7 0x308218ac2150629 0x30dc23e4c21989a) (w 0x1f061a987c088fb 0x10f2640c51b1901 0x942d4443d87fe 0x1b8452d4d178046)) (q (w 0x346e35c8a349a33 0x1de2572c6bb15c9 0xd5461c477986ae 0x74e62681d29873) (w 0xc52651c0331945 0xfec64143158036 0x347613a8b729907 0x134221ecc350879)))))) (q (q (q (q (q (w 0x2745a644d1820a 0x2e5e5cb8168986b 0xe3c01e876b0fa9 0x347e28d846d1952) (w 0x34860d281990eb5 0x271a691c03901d5 0x349632a85bb038a 0x10fc06c86e51465)) (q (w 0x34a519c2790d76 0x34a693c7770f02 0x9dc514408f811e 0x20362f4880c9a53) (w 0x34ae372810505a1 0x317a696c2f911bd 0x309c4984c5f8d5a 0x34c667782869a5f))) (q (q (w 0x34ce384821b0e09 0x49269ac819050d 0xda46604d37820a 0x10fc6114d398b92) (w 0x34f661c859c9a77 0x2eca3ebc7d70401 0xc7c1664bb38a0e 0x73e16981ce863f)) (q (w 0x26a65bccb70de5 0x195c2a1409b819a 0x34fe36685190e0a 0x350612282311775) (w 0x26d26a1c0a3175d 0x32f41424d458162 0xa1265ec0b304ca 0x1b643794d479976)))) (q (q (q (w 0x12407b4d498c4a 0x235467888da8093 0x1bbc1f986f09a97 0x353e39286d51a9b) (w 0x2bd40e2828f0e1d 0x29d26a8cb0f091e 0x33e435585ab004a 0x354e2fc858499f3)) (q (w 0x35564f485cd134d 0x35542e385d31345 0x117c08d84628ba7 0x23542d788d29aab) (w 0x171c4f845af91a2 0x16ec4f44d578b6a 0x16be2d78d5713ce 0x23144668d4b11a5))) (q (q (w 0x2a6c43a4d4b919e 0x2ac26abc34502ca 0x90c45c4d598d86 0x1b6c5264d5b922e) (w 0x23545d189169abb 0x357e17789209747 0x35863ef80a705a5 0x25826b1c6a5121d)) (q (w 0x28f446a4d65864e 0xe52469c8db11a6 0x2a826b3c4a10916 0x141c2af4aa18e76) (w 0x16926b4c7430302 0x4a44114d6b8d56 0x35be1838d589adb 0x76a6b8c1a703b5))))) (q (q (q (q (w 0x59c3b14d73841e 0xa1422685809aeb 0x146c5588ad10cfe 0x35de28386f495a3) (w 0x16426bcc0bd1045 0x146c5224d7b8706 0x348669087da9afb 0x32226bfc5710381)) (q (w 0x1b6c3794d8182ca 0x36163408c149b07 0x41a657ccaf0381 0x69c6a34d878216) (w 0x362e2f682009b13 0x6ba6c6c38b08d9 0x11fa002c0050f36 0x1d843ea41af81b6))) (q (q (w 0x1e6e60784768ec3 0xf92607c7bd0601 0x1ae42d643e58836 0x36461b48b049b1f) (w 0x27f44588d5d14b5 0x364e17782ed05ae 0x1bca658c6791961 0x27326cac6db0326)) (q (w 0x1bca6cbc9db194a 0x23e44fb86db0c42 0x32944eb4d9993fa 0x1b6c3788cdf0e72) (w 0x208a6cccd991b2e 0x29cc4e44d9b8a1a 0x366c539ccdf11da 0x1c6cd89cb0db6)))) (q (q (q (w 0x2cc6cccd9919bf 0x1a7452d86a5013a 0xbbc17682d7050a 0x367612182350cfa) (w 0x367e2a283db0a8d 0xa126d0cd95000d 0x14344fe4da38cfa 0x26aa6d2c9cb1162)) (q (w 0x276c4fa8939038a 0x26a424186529b4f 0x276449b8d031396 0x34944ce465393e6) (w 0x126c5544d03994a 0x2aa64e0899f13a6 0x2aa46528d031255 0x195450581d70ca6))) (q (q (w 0x276457a89a88ca7 0x7144954d0393e6 0x32944e38d25933a 0x194c0da8d031552) (w 0x2672329ca0b0caa 0x29b665289c714da 0x16ac554c02514f1 0x27544e0899f0936)) (q (w 0x1d446c94a6d94da 0x9c0da8a6d1396 0x1a6c3298b4b1922 0x1a94351869d0dee) (w 0x282c32a8539067a 0x271c69289c08ca7 0x22b46a8889694db 0x29b428688a1114e)))))))) (q (q (q (q (q (q (q (w 0x282c3298da51b4e 0x1a94351869d0dee 0x368c05580b3013a 0x194e32a8d9d05de) (w 0x24e4495850d112d 0x1bbc39c88ae9417 0x3662681c1930a1a 0x296c17782eb0ca6)) (q (w 0x27405980ab05ae 0x194e352869d1b46 0x1a7416b8cdf14b5 0x228266fc653033e) (w 0x143445388ad038a 0xa0c62e8da714da 0x1bdc66f8a0b0caa 0xbbc32986a50d46))) (q (q (w 0x19ec26982ed16fe 0x21440e288429417 0x106c610885d1062 0x27b2421c65518d2) (w 0x365447d89f90b16 0x19ec58283611086 0x2cc35286a30dee 0x67c0d387ab0a8e)) (q (w 0x282c3298199034a 0x1bfc16b8a5b05de 0xd143808311061e 0x5940598c6b02ca) (w 0xbbc6d0458b8ca6 0x282c12182d714b6 0x210e32981a7033e 0x23e44fb8a1d13d5)))) (q (q (q (w 0x23ec30e89f890bb 0x27462e4a6d8326 0x195437b8d971b4e 0x349631288e699bf) (w 0x69c2c48a6d19be 0x9e45204589833e 0xb5c6a8ca5b19bf 0x274c4e28d93887e)) (q (w 0x1a6c2c4893113da 0x194c0d386a50d46 0xd122c4c58b1416 0x298c4d48d810e02) (w 0x1a744e589eb10ba 0x194c0cf81a702ca 0x16222c5c8430b16 0x28ca2c4c58b05de))) (q (q (w 0x336a2c5cb7306ba 0x306a329c0d90982 0x2722380cc2705d6 0x1a744ca4843984e) (w 0x282e17688a690bb 0x123c4e187011341 0x1b6c6184701890a 0x293e5278cc89467)) (q (w 0x306e2c48c5b1549 0x1a6c60d8b2913a1 0x3332594c5890d4a 0x267c61389d30316) (w 0x125c250873b1382 0x1a9437b89d11ace 0x122c38049d18ffe 0x1c062c48b2913a2))))) (q (q (q (q (w 0x1c044ea8c5b13bd 0x162435286a310ba 0xe4c0414589800e 0x162617785888107) (w 0x2f12380ccf913b9 0xe4c5ed80230512 0x31da144c48b12fe 0x171c2bf497f86b6)) (q (w 0x2ca6150892c93a3 0x269a5edc73d161e 0x34ba421c9e91086 0x24d4493892b0316) (w 0x1ffc39e8bdb0542 0x306e150893297b7 0x309c4988a1d1a59 0x1d1c587892b124e))) (q (q (w 0x1d1e49c892d126a 0x33260d3867d177d 0x21745ed82a10e8d 0x19f45d547478d4a) (w 0x2dd617c8b7497b7 0x26644b78cc912ce 0x62c4b74cf992d6 0x309c4b38b7519ba)) (q (w 0x25ac67c848f12ba 0x1d1c4b4896312c2 0x21742c486a50d46 0xe45cd47478ffe) (w 0x19540e2895d199a 0x259414483ee838b 0x1bca0e2c69b038a 0x7145fb428989a6)))) (q (q (q (w 0x24844b189610166 0x1a8c37b867d12d2 0x1d1c42e85890d4a 0x69c1508930838b) (w 0x71442e867d050a 0xa8449343ef8166 0x15cc5d8870096eb 0x2ec61718a5a8e03)) (q (w 0x21740e282a1125d 0x1c0466683951726 0x1d1c32a86f70d36 0x1c0642e83ef038a) (w 0x33341c48ab916e9 0x1d1c0e286550dee 0x1c061f7885d0e02 0x291c35283931651))) (q (q (w 0x1bdc34d83ef0e02 0x7143a3865510ba 0x19e42fc857e87df 0xfbc4274701834e) (w 0x1a8c42e81c51836 0x121439e86be838b 0xfbe150892d1272 0x2f1c171858b14b5)) (q (w 0xfbc37b892d090a 0xa8434d86a5038a 0x292414785aa838b 0x16240e2895a87df) (w 0x28120e2c69d132a 0x60406145898906 0x1d1e15089388b17 0x281627f8a4f08bd)))))) (q (q (q (q (q (w 0x25da1f7c39307dd 0x25de65180eb02a6 0x297a523c393190d 0x7165b982a5038a) (w 0x2652527ca8908bd 0x2c520e2c69d038a 0x2adc5e24a898166 0xd3437382d714b6)) (q (w 0x2ca616b8a5b04f2 0xccc5bac1c515fd 0xb5c52d869b1652 0xb8452d4b29838a) (w 0x208a5e3c89b1727 0x2ca44ad4bf79542 0xf545e24b298542 0x2dca66ec4c71837))) (q (q (w 0x2d3c4ff4b299652 0x22cc177889a969f 0xbbc0034cf999a2 0x1b8419981a09a5b) (w 0x7145a7869b04f2 0x25ba5a7cb290542 0x311e52d8c4705ae 0x2a5c4b782f911c5)) (q (w 0xa845a78c469a5f 0x19343fd4b299652 0x2ca65948b728c9b 0x22ec4988cc91255) (w 0x311e3708afe969f 0x256a664cd5f1271 0x23f44b74d5f85de 0x239a6b3ca5b05ae)))) (q (q (q (w 0x1ffc5044d9585d6 0xc863ff83209413 0x288244fc7ff113d 0x1ffc12a4a218ffe) (w 0x2d463ff8b5084ab 0x2b0a127c7ff049d 0x1ffc19c4ac38ffe 0xc963ff83248673)) (q (w 0x2cd2126c7ff0499 0x1ffc1294b358ffe 0x62e3ff818a84a7 0x942036c7ff00d9) (w 0x10fc2c442518ffe 0x1ffe1a6835e8b13 0x293222dc45b0b21 0x78c2c34d978daa))) (q (q (w 0x205c6cb89ec9b33 0x134c2334d97834e 0x293e27f8a4e9b3b 0x367604e83611b39) (w 0x29326d0c13501d5 0x309c4e64da39606 0x192c4024da593da 0xce438e871b0a62)) (q (w 0x84012847a8673 0x369e59489948a63 0x2f526d4c50d0185 0x2aec23188ab102e) (w 0x19e4073809d0156 0xbb44544bd5887e 0x36b617688ac9b57 0x36be2ea85d1134d))))) (q (q (q (q (w 0x30c42f68b6111d1 0xb5c4a14b618de6 0x22f26d8c9270666 0x9e434c4db385ae) (w 0x33244aa8ab71b6b 0x36d255bc2ef05ae 0x23f449e4cc98dc2 0x36d65a9899091fb)) (q (w 0x25aa6dbc0c901d5 0x33724b5cc450316 0x9e4199850f174e 0x23c44a68c31188b) (w 0xbb417582d71152 0x30c2314db98daa 0x36ee35088008187 0x384594827d0581))) (q (q (w 0x169c53d81c69b7b 0x36fe66c87350c8e 0x2a0a600c2791801 0x37065dc8b0702a6) (w 0xde426983e30dd5 0x274057846506f3 0xd843e887c91b82 0x1e3c55c83ad0722)) (q (w 0x1a8434f8677082a 0x29326e1c0390baa 0x371e0038dc58e56 0x37264538c6d133d) (w 0xb844938cc91285 0x10fc41180ab1616 0x298c350869b1b92 0x36f46e38da7154a)))) (q (q (q (w 0x2ac5ed4dc796ea 0x372635088a713a6 0x37245ea815b1045 0x26440648dbd1b8a) (w 0x10fc2418b8b150a 0x1fec6de8dc51b92 0x17b45254bd58d3e 0x19e46cb88ab0afe)) (q (w 0x268a6cbcdbd0e56 0x365c0558bdb1616 0xca45434d978ba2 0x269a6e4c8af112e) (w 0x247a6e5c0ab1616 0x2a1c53d832305c2 0x1cac6e48dcb0c8e 0x31b44564dc99b7a))) (q (q (w 0x2f546cb8dc9134a 0x26966de8dc50d3e 0x22a44ee80ab1755 0x36f433e8dc5134a) (w 0x191c53d467d9b4e 0x19f400349a58e6a 0x2ae233ecb751b8e 0x33223c7c78f1b82)) (q (w 0x1e3c4cf8943087e 0x1f241bc478f85c6 0xe441b087d108ce 0xe420a8ab9075a) (w 0x38433b899f0962 0x10fc6e1897486f3 0x1e3c04e80af06f2 0x1a8434f8b290d36))))))) (q (q (q (q (q (q (w 0x370a1bcc5d10ae6 0xde45c28927087e 0x19f42b98b7514c6 0x36fc53443799b4e) (w 0xd6a3c7cdbd0d36 0x29ee1c0899f87aa 0x1a7c1bc878f0ff5 0xde65528b751b4e)) (q (w 0x369c2e887010f89 0x275a3c7c67d06f2 0x275e3508b85134a 0x1f945d5c41f0a85) (w 0x15fc3e486050dd2 0x2f6c0578ca31962 0x27a45d180c90a2a 0x2e2c5428a2d1322))) (q (q (w 0x1a6c1cd84830726 0x2e2e21f827d0cf2 0x83c4a98c0112ed 0x77c0ed82e3036a) (w 0x2f6c01c80af0142 0x26dc4c789a705f2 0x174c4f48ba310c2 0x9f434d8329134a)) (q (w 0x2dcc2e9cdbd067a 0x36f43c789d71716 0x369c33e837916ea 0x30141a6806c8f1f) (w 0x254439a8cd904f2 0x23d438082e313e2 0x279c19485cb05f2 0x71434d878f1266)))) (q (q (q (w 0x2dd46d3869f1b7a 0x27823c7c3790cfa 0x27744c389a50e02 0x36f43c789df125e) (w 0x19f45ba8da70d3e 0x1c04455478f86f2 0x225a380c5d105f6 0x275c17d8b8b0ba6)) (q (w 0x26944f045d39b7a 0x2dd46de85d3125e 0x19f41bc878f0e02 0xbec45643799b4e) (w 0x1a7c33e878f06f2 0x8c1af43799b4e 0xde442745d395ea 0x19f653d858c86f3))) (q (q (w 0xde4380c6d5000d 0x172c4d1478f96ea 0xb8c68c48618baa 0xde65ba83790f1e) (w 0xde40598bdb0f89 0x1e3c3c983788f1f 0x1e3e1948b7286f3 0x1c0439b8dbb1582)) (q (w 0x36f41bc8da716ea 0xca419680da8e03 0x14b453787371582 0x2b046dd47938902) (w 0x10fc3c949778e6e 0xca45c287939256 0x23ba4bbc0e112ee 0xbe41a7834d166a))))) (q (q (q (q (w 0x14bc0c087fd04f2 0x2b0438e8b85114e 0x1cdc0e280e10d36 0x25dc17d84470d42) (w 0x36f41bc8b751b4e 0x28843fe49878e02 0xcac4dbc833134b 0x111c4c383290646)) (q (w 0xde45ba80e112ee 0x1e4a191cda71b7a 0xc9c6dd8ac10652 0x1c0419e80e10646) (w 0x36f41bc8b750e6e 0x36ec6d343239b4e 0x120453d8c768f27 0x1c7c32789a492ef))) (q (q (w 0x261e4bb87370a5a 0x261a4a8c2e312a1 0x254432789b7069a 0x1c040e280e112ee) (w 0x1b8434a8da70d3e 0x1c7c19186df0dba 0x2dd439b87930a5a 0x30a4a8cdbd06f2)) (q (w 0x213c280848114f6 0x9f43c98951064e 0xde46de833d01c2 0x1b7c36e86930e02) (w 0x2dd43c78b750646 0x162c4c140c39b7a 0x36ec5608481128e 0xc8e39b80e104fa)))) (q (q (q (w 0x24c4327834d1349 0x1a543708bdb13ce 0x36ec296871f1582 0x369c34f83230e6e) (w 0x36f41bc80c316ea 0x25220e2c0e1038a 0x714059858b85c6 0xc8c6dd8ac10dc2)) (q (w 0x2dd439b87011b4e 0x24da0e2cdbd06f2 0x12045a743239652 0x20cc2968a210aba) (w 0xca41958323170a 0x2dd439b80c3038a 0x28b2061cdbd06f2 0x162c0e2c48106ba))) (q (q (w 0x36ec2968ac10dc2 0x369c19387370d36 0x14b40e24323867a 0xc8c1948b851256) (w 0x2dd40618da7064e 0xcf434d83790e02 0x296a061ca5f1b7a 0x366c00341c58666)) (q (w 0xde651a8b728647 0x162e19982790525 0x193e19982790341 0xde236fcbfb0de5) (w 0x28d2061c0c30d36 0xebc23243798d36 0x1a7c3fd43af88c2 0x258416b89488e03)))))) (q (q (q (q (q (w 0x2adc47e896e8f1f 0x9f434986d50dc2 0x23f631381f68f27 0x251e17682d71131) (w 0x9f46b34951978e 0x1a7c06187fa92ef 0xa9c54040c39b4e 0x30c54049878186)) (q (w 0x26de5ab889e934b 0x289a4ebca9b10f5 0x1b6c4f3c89f04be 0x22c447c8a5b0c42) (w 0x219417682eb05ae 0x28862e68bd093e3 0x296a4c3c9871329 0xbac16b88f914ce))) (q (q (w 0x28d61868a5a945b 0x24b2510c6791441 0x24ca537c93b0d4a 0x2dca49dc93b0d46) (w 0x1044024987930e 0x27a451089a68083 0xd7465a4a9b9392 0x26de37089b69653)) (q (w 0xce4335808b0cd9 0x22e36a86470c36 0x5de12f81770fb1 0x160212fc4930d7d) (w 0x19ec33c84530506 0x19ae15088768673 0x19e64ff86a513b5 0x4a23ecc1a71441)))) (q (q (q (w 0x27fe1c1805307da 0x261a133c2670ce9 0xd745244b4f96de 0x229c51c88ee96df) (w 0xbbc17682eb13b6 0x1a743508b4f0f26 0x1a844e0869b130e 0x9e44a34a39930e)) (q (w 0x2adc34c8b73157a 0x1a7434d843f0f26 0x2ade4d28b4f130e 0x213a2e9c5d315c9) (w 0x258251cca39156e 0x28e44b189211652 0x1a864d289870d42 0x239a51ccdbb130d))) (q (q (w 0x1c3e06b870f14ca 0x3dc4a1814b1641 0x77c0da80270b16 0x114404e828303ae) (w 0x90c2e88b6109a6 0xb5c175867b0d36 0x31144a94ab7930e 0x1bcc39388af11ee)) (q (w 0x1c3c55b8a6d0dde 0x15cc5a7869b1b72 0xbac17682ef01ae 0x1e4c177800705ae) (w 0x2d3c4c3869d0d36 0x1c3e4d286a11472 0x22a55bc01b195d 0x72c6d782610e4e))))) (q (q (q (q (w 0x163c26987588117 0x1c3e3878b728b1f 0x17b431285750cc5 0x11dc0138b9a8aeb) (w 0x2740a5851501ee 0x134c2288b210a86 0x19ec20a85750de6 0x35c34e896b0baa)) (q (w 0x2cfc4db47599242 0xc9c1998279069a 0x25bc4bb8cf91a5e 0x19ec34d87930eb2) (w 0x24842e9895d0d3a 0x25944c38b4f134a 0x174e3508a390e1e 0x162a350cabd109d))) (q (q (w 0x22ac4a38c91036a 0xbb406b82430d42 0x1c3e34d8b4f134a 0x251c4578333150d) (w 0xbb45a7870f0d42 0x28e42e98b73134a 0x1c3e26985448d43 0x10fc23c851508c2)) (q (w 0x1a863508d2c8eb3 0x1a5c4a783330ffd 0x52c1a18b8c8fff 0xce404e844d0a8a) (w 0x14543ff81a717b6 0xe4c5728b8f1b6a 0xb5c06b8b4f0d3a 0x34344d34339930e)))) (q (q (q (w 0x36c42c58a87036a 0x1f140d38a211286 0x2d3c34d833910c2 0xce64c382d701ae) (w 0x2a923ffc2ed1045 0x174c4d28b730672 0x256c69686a11472 0x174e2968b408673)) (q (w 0x28e42e980d716e5 0xce44d28b4f0d36 0x6d42c58a5a8673 0x174e16b824303ae) (w 0x1bbc393864f12a5 0xa0c228464f8326 0x90c5b085d309a6 0x213c06b8db90c9e))) (q (q (w 0x19ec2b98b730116 0x261c34e8b4f0f26 0x121c16b82eb0d36 0x28e419c89a50922) (w 0x174e510894e8117 0x6d42c5878f1286 0x2d3c34d824303ae 0x1244430848705ae)) (q (w 0x28e406b89870672 0x174c3c7464f934a 0x2a6c54383331b62 0x121c16b8b4f0c9e) (w 0xce44d284910116 0x3cc4db45d39472 0x9e4269864f869a 0x27144a784510666)))))))))) (w 0x174c0d38b890506 0x2d3c34e867b0ffe 0x2694045848705ae 0x174e4c38a390672))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1338767792904755849467804898082820),(3,2064508),(20,1140924421),(21,1126002723462176941),(22,14499618272979467206722),(27,4169428079253632917521),(29,9740061028098951421956),(30,9740205143287027277828),(31,9740205152083120300036),(32,7416374830838089588870),(35,92369178460297),(36,534850549461091679044652662928),(45,66498742336049359281422377),(47,292756517445337105),(48,14942214005766452543494),(54,869290396399935622),(59,508966138500227081),(65,616566985868160348488501362840),(67,7969898772232433631384),(69,5132021627241290641984753861304361),(71,1252047977422446613),(74,46734680629268),(77,26297162067840549613895699),(84,184665178854596613),(97,7986389017),(99,435807185773713844138603446325),(104,1252017190694215698),(105,1252047977422446610),(108,628941247846624910751009652919),(109,100066162573463),(110,117658147291287),(111,117659959255191),(113,4686035998007800537113),(116,9150449851205470584980),(125,1947311891813782304172406491709446),(128,46857153055948558150017808277369405452),(135,53331682893845),(137,140754468831325),(138,140754468872427),(152,572024230804463647),(155,53332488216599),(159,4353940568633399615526),(171,184663529318678545),(181,9445872513900143747292),(187,8892235962171398496401),(196,1008911880453062808),(197,140754468872421),(198,468400752277348360),(201,1139541005369638956),(203,168797668211071234014984479319514989953044),(208,9224480026828995969150),(215,609133602644441523650286567576),(222,1324083581899038754),(223,1324114368627277863),(224,1324114368627269666),(226,140200551833658),(227,100067236446375),(228,126455515512999),(231,252559716987517331320455872516),(233,307041169819196846699693965332),(241,139104126632036),(242,257511175503540295367609491477),(244,4169419062158102487081),(245,76473782453516197484429360),(247,77380144799411771899715744),(266,62129386938416),(274,141303285129407),(278,4169459613798752444461),(283,3837125451857222836232),(294,58337570675921678262050950),(295,1085464828586475654),(296,869292046204256390),(297,1085464828318040198),(298,1085473624947933318),(303,1153058410315047065),(304,900812293511520361),(306,454892702778163205),(307,9445818463005819019409),(317,619044377214654560521313239220),(324,139105000063069),(354,53836208575439373411277148594419032068),(358,104466155389082),(361,14499438098204019703812),(388,141304224292990),(389,1416251145683230387555718943855657895103545350),(394,18777536198219676280431294076728623120),(395,193137991266184144307630505990),(396,544987237797502998),(399,869297544165146778),(400,869299743993495686),(401,121510330073116),(402,869299743725060230),(403,995364242830393397),(412,8523368645134427529257),(413,1035937876733272169),(422,855784546460819582),(424,67),(429,1613958),(430,199),(431,1728646),(433,2147688455),(434,2150185509078721673959301611405318),(437,99516339626008),(438,3837377684774920298501),(440,20604981281222445425494349635869868038),(442,11953868503918762827780),(443,11953940561512800755716),(444,127005875314807),(449,116561924391109),(450,125358017413317),(451,125358554316997),(454,179226167279687),(455,179227241021511),(456,179227241136199),(458,14362935495),(459,15436677319),(460,15436792007),(466,468414498119122961),(471,8117526774615044055188),(484,14942340130748496445506),(485,1679494),(487,1794182),(488,1925254),(490,128657491853447),(498,508960090381066257),(503,74357461274957479365124279),(506,1062971021853065389),(507,71334740861516989100040349),(508,9445881518899032973502),(513,1008921229187940496),(514,7),(515,1144037465621479582),(516,76776013998561125484421298),(524,563003286043729945),(526,12396644407632368042000),(527,12396716465226405969936),(535,1148548761762881719),(542,11602029752402043787644045980056605914803732529156),(546,119861130461395),(549,3837377677628765667349),(557,1062975420973654229),(565,802215371812533100444062482436),(568,35667481138244808711151638),(571,999917878962077846),(574,172883715516376600335676694132683459338246),(604,436900847009046560),(606,9150449851205470584853),(607,46734747738132),(610,277332120402588647808542720046),(611,995415926924337330),(612,1144037465621422271),(616,8191345281055680061597),(620,572010485097168925),(627,508960089374457885),(632,2150173130585465956269840052797468),(633,84023517447329088113098760),(648,3837251552646923583513),(651,531478088451285062),(656,572019281995980887),(657,2576128491667288936085706539925510),(658,12913153249393756520478),(659,184665178586120197),(664,1108004270019068039),(665,1008928926708973726),(666,1080995317913796782),(667,1144036915530088606),(672,4686022498752112500783),(679,283744370790965268),(696,486445941138989091),(698,626469297182688124894374920233),(708,1031445275377049801),(709,9408947465916823945366),(711,1062975420972572754),(715,212945635287622766310694371332),(716,572010485097603098),(727,1080990369708310633),(729,486445391383535689),(745,5132021625728952735313353335283753),(752,9335119953372283437108),(753,1260140483612286810789112826616193675690033156),(769,382823562593116179),(773,2271899778577775274351287710793772),(776,16175161573),(779,76776124706047714859458758),(793,4169450608248966471721),(798,4686022498755132506159),(800,13503521126143666995246),(801,13503584176538450182190),(802,1108018015256764582),(806,140203773485158),(807,347124572430994675650522257826320059932798),(808,544994935452770340),(809,42207532678108844387468964806379626630),(821,136902150914072),(828,1144052858179518583),(830,128658230165717),(872,123314971882583162079371284),(873,3837377657284981891077),(879,1139548159443574896),(886,7971266780119782930207345771823140),(896,15436030071),(901,69826371108926),(902,40877614981350712323733611348555407368),(903,121502545199136),(904,79),(911,1153061708313116862),(912,633898146049189266215732322480),(919,140204444491991),(921,141304358903904),(930,74356907868130567932788888),(931,138555176788092),(937,14351864145614343290884),(938,14352044320389790793794),(939,4501537032622934810643),(940,609131789255725586114845351968),(941,14647012050793696116740),(942,14794766178158820032578),(943,14610172612439680614406),(944,12064467880474358890500),(945,15089787958356128956422),(948,3252489),(949,3350793),(951,727940178934465571109608898568),(952,14351918195407746891782),(953,14462598659850004201478),(954,4095645585116200509448),(955,14794640053176776130566),(956,3136320309993406652420),(957,1315893708236805254329856215789287278739849222),(959,3252503),(961,3350807),(962,6571758233337262296218131197403161),(963,3219739),(964,980472087565787576298069237766),(966,2028404384168011847711556643110916),(967,954868686601748533),(970,1139536611080765480),(971,2416933),(972,3252517),(973,67103352950434535405985812),(975,3252519),(977,3350823),(978,66498742336053757865033852),(979,3285291),(981,6510207008),(985,564532698138107373520033136656),(986,3219773),(989,11695532999000167858180),(990,3350845),(991,193140408490553001469529890820),(992,11145265872909527110849665386693454350641667293188),(993,3350847),(994,1867876),(996,3219781),(997,3252549),(998,3318085),(999,17614096571487847502423012084151386128),(1001,3252551),(1003,10323059698186064803007398237336947566836132839428),(1004,4390779999839381266473),(1005,14610298737421724516418),(1006,4686022498755535527998),(1007,6174711875),(1008,15053020595190753755202),(1013,6510313551),(1014,1581237),(1015,563017031214604365),(1016,84025030373112842538901522),(1017,1482816),(1018,797199263834407016),(1021,1884262),(1022,8117522257819062239384),(1023,10469515317),(1024,1753174),(1025,127006882062505),(1026,95668115996806),(1028,6899861500321755955334),(1029,13466600604851732316226),(1030,1067482317055287474),(1032,990909030103941254),(1035,8412471988114417819676),(1036,990909029164671124),(1037,842273747042033821),(1041,1277980),(1044,14462751801481875750928),(1050,544758907139085299434448658468),(1051,52232909922324),(1054,4501537034272000852003),(1056,135802438246554),(1057,594280135451020834569070125081),(1059,837765198806908986),(1061,14647012061241271173124),(1063,1736788),(1070,16644038775),(1072,1026930674324283433),(1077,50583642480708),(1087,141303418986592),(1088,3984965149813551734820),(1103,75564763632451740893315206),(1121,36573990994972750305894436),(1124,563017030879158357),(1129,628946083992408995423637078056),(1139,1409068),(1150,9335119983065339117739),(1155,1474612),(1170,69823436044569111323549849),(1181,139653413257335),(1184,9408965512754617630815),(1187,102265050898485),(1192,105565599793205),(1197,1572928),(1199,5963285945831141958529916231499784),(1205,9335083931173273862208),(1210,1638472),(1211,138551351525429),(1212,986394433817075869),(1213,135801364349095),(1215,990910679707459718),(1217,1130524467246309524),(1219,8054038581),(1221,4686004481607575838758),(1222,1139547611433148632),(1224,1080989263015518249),(1226,2031736),(1228,1139547611097522392),(1229,572025879401341013),(1231,128657491853509),(1234,10201522229),(1239,954858789118541908),(1242,3837377677625946963973),(1243,5172559199072495879951453772742790),(1244,505137873599138095433996525703),(1246,2048768509300306193827614299308036),(1247,139653010940059),(1256,4169450604950028886052),(1259,1135012669414613016),(1266,486447590608248900),(1267,619042866131027395395489865862),(1271,277332120402588647808542720049),(1272,76473708761153978801594421),(1277,499956736397221924),(1279,64080448024509075166568596),(1280,1080989267109290089),(1281,1080990369707925609),(1282,5192923325111779756712358850478280),(1283,16040427691),(1284,1013405584475791494),(1285,963856087936147509),(1286,2271823009066154195719340926566406),(1287,1876077),(1288,2150158270771006118228631549427716),(1289,12148162581),(1290,16980517093),(1291,1764762774112797123438590556241924),(1292,515036254982392440542709620756),(1293,4501537032623069241394),(1294,16175112365),(1295,108307600261140),(1297,102266125385793),(1298,2576145827663652890332513010057222),(1299,1062946280693801105),(1300,117110136520861),(1301,4169450606598088564781),(1302,77380587624856173937172533),(1303,9076798002144061079686),(1304,140754468946029),(1305,1139536614571597997),(1306,102263104741439),(1307,1139548160517644445),(1308,14362271797),(1309,572010485164728352),(1310,4685981960860727042096),(1311,38387564223371075928989737),(1312,1139545959749345458),(1313,436900847075991581),(1314,436900846606229533),(1315,609136322764451669309830643864),(1316,9076770979996407218326),(1317,140204713017537),(1318,1153060609606721693),(1319,5192923331760982485590207970820296),(1320,8302007727800892760212),(1321,140754200232147),(1322,1153058410315129045),(1323,2150158270771006118235229424582662),(1324,4501537034272000925731),(1325,1523770),(1326,977391630326628436),(1327,1376296),(1328,16980418733),(1329,15369674953),(1330,1153060609606852781),(1331,1153060608197222573),(1332,1966192),(1333,436895897662758932),(1334,8744788083430233243692),(1335,139652339515511),(1336,47834460618772),(1337,626473226929561713427973046316),(1338,1876102),(1339,136905171460262),(1340,118760745795718),(1341,1053968221517553861),(1342,544992186539212836),(1343,1139515171880190106),(1344,1245208),(1345,3763523139640452431888),(1346,8523368657784919367830),(1348,3579051192005664382998),(1349,9445872508950126370985),(1350,1153060609002799277),(1351,139104396026052),(1352,140204444623064),(1353,139103590449325),(1354,1135043453592805429),(1355,138550008356917),(1356,1134992872366841884),(1358,140204713124056),(1359,102266124640309),(1360,1139548161390157981),(1361,77380587593328782958895257),(1362,1835104),(1363,88521223381088),(1364,118760746311816),(1365,65289853292827638014066824),(1366,12080128029),(1367,12080873537),(1368,572024229395619902),(1369,4169450606598088400937),(1370,1148557009979646172),(1371,30830486299435568262791184),(1372,4169401049959085973529),(1373,9335025397028340605076),(1374,9335025397028340605081),(1375,563003285440069652),(1376,9445881521098324631742),(1377,1148522920890466438),(1378,10469515323),(1379,9224214310602354712733),(1380,954862638751514776),(1381,4685981960860727042128),(1382,12483526721),(1383,1139548160853287085),(1384,21103604053777527074330755494157131812),(1385,837768498280669236),(1386,499958389490360388),(1387,35738288791561),(1388,12483657793),(1389,4169450606599229276177),(1390,4169450606599229415441),(1391,9445732885816805687392),(1392,486445941273698340),(1393,4685981958111478079550),(1394,8523364151435908800665),(1395,8117346603139205333137),(1396,130857387352233),(1397,1139531116543770772),(1398,311984466277949301900057903110),(1399,121506639347867),(1400,508942496181854240),(1401,1126006022265561242),(1402,127008023060646),(1403,481942341511651369),(1404,4169401045560502591513),(1405,554002134774620196),(1406,328785314464317460),(1407,2080894),(1408,1153060607593390253),(1409,16980598910),(1410,382851052867067929),(1411,328785314934104084),(1412,1153058410315129033),(1413,3578997135614385790996),(1414,454914145604149268),(1415,140754200223945),(1416,3837377677627759034388),(1417,3726679198787327729684),(1418,436884899660742676),(1419,4169450604949156732964),(1420,7969961829224420925593),(1421,9261238420732495978649),(1422,12483272749),(1423,594278926524678776545201168409),(1424,508960090381426720),(1425,3579051196402905620505),(1426,50583374045204),(1427,46733807747091),(1429,122610177753243),(1430,1130524467044843673),(1431,1153058410315030681),(1432,4353927054535982620742),(1433,4685981958111746515017),(1434,869292046472691846),(1435,35667149065323534627446819),(1436,414377898519330836),(1437,4169432588350818648072),(1438,67626139820052),(1441,382835107532316680),(1442,14161453204),(1443,139104999932013),(1444,9076653868811560337447),(1445,4169419053361002782728),(1446,12550840468),(1447,17046626357),(1448,628947897159993720095179522198),(1449,140203907670214),(1450,37782916828106975730901013),(1451,8117346601489669456017),(1452,572025880072405054),(1453,2292174757820739162940200003551238),(1454,2271904730338006148787891343589382),(1455,1040449724912951465),(1457,531472590490353686),(1458,67626139820100),(1459,1416257951995142192348054169828767023767879686),(1460,414379000178581533),(1461,130857387614409),(1462,9076793500193768792262),(1463,1108004270019092630),(1464,9371954913421210411066),(1465,182),(1467,74357129233564152391721113),(1468,1004372544281559102),(1469,50583374045252),(1470,972891882211819529),(1471,414377900465627161),(1472,414379000178581529),(1473,4169419070954866581540),(1475,69827377856604),(1479,8523395679932774949014),(1480,12482781237),(1481,12482682909),(1482,17114734823),(1483,1947304454500553425822304321011718),(1484,74357719596867471739789348),(1486,31435797966661147397750805),(1487,16845807764),(1488,106115691405438),(1489,8855464075062946955301),(1490,414377898519330841),(1491,1058450378587562157),(1492,4612235519711112863829),(1493,831929559901816493596364832784),(1494,140204444491977),(1495,50583239294995),(1496,12483272757),(1497,1153060607928541310),(1498,3837107435809445978117),(1499,3136275291040301424665),(1500,436871705521192977),(1501,2576128492272046993798200480104454),(1502,3726625148992582090772),(1503,382835108740366361),(1504,252563344724350988826827685894),(1505,572024230469492798),(1506,137455463710854),(1508,2576128492272047016320048250077190),(1509,9445746397716004733009),(1510,3984965149814021595204),(1511,123314344747336099095494722),(1513,17614238568164229386743450646725435398),(1515,9372054006909886062790),(1516,123149664657433),(1518,4612154448320548675625),(1519,436895898602283033),(1520,436884902143983641),(1521,1008892082800304153),(1522,3984965149814423920681),(1523,572010484829003835),(1524,2039860),(1525,2039989),(1526,2271892346101135253292025345753104),(1527,486445391383273513),(1528,119688341966159519812812806),(1529,84025030373112846296997906),(1530,572024230268117079),(1531,1139548161390157852),(1532,1677885447),(1533,139104127131760),(1534,2040001),(1535,2039872),(1537,9076653868811559428119),(1538,9445818439365110898848),(1539,6383330140562767585417),(1540,140202431144114),(1541,4685981960310971211824),(1542,53332421550100),(1543,15089995133836471926812),(1544,508965588745101348),(1545,38387564173825979718180896),(1546,572024230469492830),(1547,119989724978912830534524936),(1548,119687825596956837415600194),(1549,9224480051020600803506),(1550,9777152703221035737092),(1551,262469585527588075253608267780),(1552,136127071398036826470888273034426607255556),(1553,68916889258320926755881160),(1554,1112512817314111641),(1555,3726625148993387438105),(1556,7971237063815741353522026153918470),(1557,572022031445876783),(1558,12064648055249806393410),(1559,572022030372134943),(1560,1139548160047939757),(1561,427877700808679444),(1562,12550840341),(1563,69827176611919),(1564,38387305919409498479984711),(1565,12080128059),(1566,128654404575399),(1567,215510050996295),(1568,14462679751585358856222),(1569,1121518367436087494),(1571,16845856894),(1572,12483272769),(1573,98961750958101),(1574,5704802324),(1575,102266662002753),(1576,138550948839547),(1577,105784551419031454325391380),(1578,1139548161390158037),(1579,436865108451442708),(1580,1148557009912217778),(1581,139104932864215),(1582,3578997148809330630676),(1583,140754200223957),(1584,3984965149812410720297),(1585,1153058410315030729),(1586,1153058409308397769),(1587,4169459613798752452653),(1588,4169459609948582707241),(1589,1807965587151371051028),(1590,3578997142212260896793),(1591,572022031244836955),(1592,1153060608600146093),(1593,2576170576490284032236265043787782),(1594,172882219830605574496700169146098136514566),(1595,990910679707459780),(1596,1252028735968968727),(1597,572019279445483552),(1598,531476438915391558),(1599,1582216129874555527191914881269764),(1600,172882219850887986820508720680906210541574),(1601,1416257952161194309489453994390389930370252806),(1602,314472437459624835183918235710),(1603,74356907868128918665347224),(1604,508960090515644448),(1605,68726725304412),(1606,21103644591356310488466182758950109190),(1607,1252017190694215701),(1608,4169419053361002782758),(1609,4612172464368527310916),(1610,4612194981816908029993),(1611,118780098020886115820675078),(1612,81915763957768),(1613,8302007727800892956829),(1614,1393944954803470532306562123364968728857985028),(1615,1144037465621504158),(1616,9187446939738518765720),(1617,436871705521209361),(1618,1121517267924459668),(1619,9445818464107209531561),(1620,53332622319625),(1621,982954919004746136508650536964),(1622,9335137992516247593129),(1625,207996898847158477818741964804),(1627,9335115471769667403924),(1628,508960090515800137),(1629,486445941139071012),(1630,18777556473198315224145453590945931270),(1631,486445941139333188),(1632,3984965149813551693844),(1633,454892702174224403),(1634,563009333223923732),(1635,16845856892),(1636,1148553159004086455),(1637,38387453524891685003911241),(1638,9372067517708566831302),(1639,1126004372998103194),(1640,138551350435869),(1641,572019281996062758),(1642,508963389520060452),(1643,4686022498754461417503),(1645,990910679573217414),(1646,619044377214668071320463827122),(1647,1139545959749345463),(1648,1139515171880214682),(1649,572024229798092847),(1650,9224480042224239411378),(1651,572025880072536158),(1652,572010484829044798),(1653,436900845800652817),(1654,436899746289295377),(1655,12148170810),(1656,4685981958111478079561),(1657,508963389520125997),(1658,1153060608667132061),(1659,12282388538),(1660,138551351279669),(1661,1067415241476603984),(1662,572025879736918108),(1663,139104060407931),(1664,454910297112125460),(1665,5132068675007301998615649877065756),(1666,16712130686),(1667,1153060609606901933),(1668,9224430485583491866778),(1669,1139548161390289069),(1671,4169428067156857503780),(1672,1139543211641413805),(1673,99516339626068),(1674,139104126631980),(1675,15973802119),(1676,17114816570),(1677,15503646889),(1678,1482931),(1679,21103888009987858054903997273445834756),(1680,17614096554156082120614530692296097798),(1681,328785314934104086),(1682,139104127590444),(1683,212949262507803467967247810566),(1684,117110539198621),(1685,986392784549593245),(1686,16911966261),(1687,138551351410741),(1688,12147916858),(1689,572024230804963375),(1690,990909029164687508),(1691,8117553783565672751244),(1692,4464598510128509558804),(1693,68916889258322026468835528),(1694,172883050740102098074403659647592524513352),(1695,38387748713332559537995867),(1696,21103786607843360405955800021114101766),(1697,50583239335955),(1698,3837377677625947004933),(1699,3984965149811403948052),(1700,1139536614571860141),(1701,628946083992661255283329531944),(1702,140754468946125),(1703,140204713124045),(1704,1139545959749312570),(1705,4612194982366663966756),(1706,7969952822025031753883),(1707,76168968148188647481917488),(1708,572025878663061566),(1709,8855247895676850700337),(1710,1153060607123480733),(1711,12885925941),(1712,973048679308345234545711300612),(1713,963869284827586612),(1714,8154415749262129758261),(1716,9335065933272942387357),(1717,136905171460294),(1718,990879888884989980),(1719,860257356205531223),(1720,3837377660033761067016),(1721,3837143469554602901512),(1722,1012664271464551554390421651462),(1723,1153060608667295901),(1724,117108257234972),(1725,1062975420369567944),(1726,4685909891720541642781),(1727,727941387934315386650405183527),(1728,4169401061504159588377),(1729,139104060407995),(1730,572019281996005459),(1731,119857371897885),(1732,3984965149811403989012),(1733,8743972888462271741964),(1734,4353895523839958990921),(1735,1071983718196240550),(1736,3726625153942532038681),(1737,76473634857100590554030133),(1738,11543257141),(1740,1139536612960370788),(1741,139103053717532),(1742,972894623742074901),(1743,53332622811168),(1744,283744370790965256),(1745,1153060607123234942),(1746,623990696393527666154492207129),(1748,9335047913924751196309),(1749,1008892084880941109),(1750,1035913683047817269),(1753,837761894030155816),(1755,83015275585544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c449587d9124d 0x124404584870ba6 0x1c51c8339134a 0x163c379408b85de) (w 0x19ec4b584150aea 0x2d3c36a85d50d3a 0x2574243896112ca 0xce4061887b0922)) (q (w 0x15d64c3808b1472 0x25842ba87d912cd 0x21ec248895d090e 0x22c51c83390186) (w 0xccc13c864e8aeb 0xbe444d893d11c6 0x25bc19382fb05c6 0x248424389610aea))) (q (q (w 0x1a74061808b10f6 0x28e419c8987169e 0xccc16b88788117 0x275c36a87291582) (w 0x22c246887b10ee 0x2d3c06183391472 0x30e14f8b728117 0x2a02045c08b134a)) (q (w 0x22c52f4339853e 0x261c3808b7306f2 0x22c6b1891c8117 0x2be437f8c6886f3) (w 0x22c45c89171ab6 0x163e0608aba8aeb 0x2f122e9ca451395 0x9e435c864f8db6)))) (q (q (q (w 0x1a8617788d88cf7 0x151237fc61917ad 0x131438247018682 0x35f445547939a66) (w 0xbb445247d993a6 0x226e17688b490f7 0x1bba471c2a71329 0x2e44483493d8db6)) (q (w 0xe0e1c18a8e92cf 0x241a4b5cdb31171 0x25dc48d49879a5a 0x27fc54949a5989e) (w 0x272e0aa8544938b 0x2886547875114c9 0x28e61b48b9d1619 0x2ef42b3856917a5))) (q (q (w 0x69c1b485811472 0x27fc51087c5150f 0x1c44175826111ce 0x25d452f8351080a) (w 0x111c35c8907178a 0x238c35e86db04f2 0x2b4a130c96701ea 0x1a8445c49ff953e)) (q (w 0x246c17988dc8d43 0x9844c34a93952e 0x195468a426181e6 0x35743798751152f) (w 0x2a6e36d884f0a1a 0x1d42560c0bd109d 0x2ca63798ad38c42 0x238c35e82eb1535))))) (q (q (q (q (w 0xe1259fc261120e 0x2cb453d838587e2 0x2f409486d70db2 0x2cfc5c841298a1a) (w 0x2cb65f3890e87e3 0xfc4480890d090e 0x2e621f8c261167e 0x1bcc11a819f0cca)) (q (w 0x236c35c86db1536 0x273c6d187510a1a 0x67c16b8956833f 0x247446d89ad0baa) (w 0x98447186bd07e2 0x23bc5f388e0833f 0x20046b7829287e3 0x1996010802310d2))) (q (q (w 0x199444f86931021 0x199605e827916ae 0x199246dc19f1a59 0x356454983410e1e) (w 0x2434243890f0a36 0x1ae446d891d1236 0x67c4d2819f04c2 0x30c41f68512833f)) (q (w 0xbac44942619442 0x22ac34c844304c2 0x208445185d5150e 0x12a44508891113a) (w 0x98635e844705da 0x1c2c639839f0ee9 0x5541a08ab119d2 0x150c2a2840d0686)))) (q (q (q (w 0x1bc2221c51b19da 0x1c3e26986659652 0x121c2ea88a70886 0x227441088a31126) (w 0xbac45288a11122 0x1a62221c6bd05da 0x984221445988b2 0xe0a130c89b0db6)) (q (w 0xfb6510838387da 0x1d7c5f8822f0689 0x236e0cd875a8eeb 0x2c4c51c80a5016a) (w 0xfb461840a589c6 0x1dd40528913016b 0x1514590851f122e 0x1af422384e319da))) (q (q (w 0x24744858905105a 0x29648485d502be 0x29448684590cc9 0xbc446e40a58d7a) (w 0x98445c8895014a 0x238c35c82790db6 0xb6c6cd40a5833e 0x229c5f3889884c3)) (q (w 0x116616d889087db 0x251c48082db1129 0x2252052c19f014a 0x29467c891b05ea) (w 0x1b2c3ed40a5833e 0x323c5588c0d097e 0x67e21981550682 0xc44345826f01a1)))))) (q (q (q (q (q (w 0x1b2c5fa8ab10bbe 0x15146cf84d5005a 0x1f543e98783033e 0xc64236838f0fa2) (w 0xf6461640d18866 0x150c36586cd071e 0x146c5588ce916f6 0xd041cd85931002)) (q (w 0xe3c236880091c3 0x1a04365802d0fa2 0x137c26a853d0e12 0xd041cd859311c2) (w 0x745b1885091c3 0x33a44c048518032 0x33a44d849a586aa 0xd044d288e107fa))) (q (q (w 0x1b2c36689ee91c3 0x146c558870b1b3e 0x26b657883451002 0x32414980230cf5) (w 0x1ae4400851b0632 0x26b24d8c2790922 0x23844d88307134a 0x23862c988e30922)) (q (w 0x24fc4a28b7101a1 0x164c07088e11296 0xb5c47184910736 0x2ac2068c49d109e) (w 0xc1c26a802d0d96 0x67c4d885451b3e 0x1f443ea87d30f06 0x10cc18c846d071e)))) (q (q (q (w 0x232c45e88cd0a36 0x38406888c71182 0x1274248839b0b26 0x255a068c2d711c6) (w 0xb5c068886d0cf6 0xff45e040d1814a 0x251628d8c7c91c3 0x15fa068c0d11a59)) (q (w 0x172c4abc5670bb2 0x1b2c3ec881717ea 0x134c26a802d1862 0x1e0c0cf85451b3e) (w 0xe3c3e887d50fa6 0x224c28d89450632 0x227445188a70db6 0xbac45288b51122))) (q (q (w 0x1f6667c82ed12a2 0x177c1888c790d15 0x205e3658bf51562 0x15146cf84d50059) (w 0x1e0c40b819f116b 0xe3c3e887d50fa6 0x146c21989450632 0x242c48e890f121a)) (q (w 0x124424e80d1120a 0x164c07080a50736 0x2964ad8aa511c6 0x292068c15d19d5) (w 0x296a052c2991a36 0x146c18c415d85b6 0x205e1278750833f 0xa4c167821f0391))))) (q (q (q (q (w 0xbac4e288e691c7 0x213c4ba8a870f8a 0x241c1a88711080a 0x1ac0e449ad8676) (w 0x121c4d649b18526 0x3cc052849101ea 0xbac1768892935b 0x23741788894938b)) (q (w 0x2a1c45549c5938a 0x208445188a51142 0x832410c895113a 0x205e3128a65102e) (w 0x24024a3c9471129 0x251c4e7c2db12a2 0x297c4d68aae928f 0x28866ca8906935b))) (q (q (w 0x59c54dc77f17e1 0x2c9418c8545191e 0x2abe3f583110a36 0x3392589c2eb11d9) (w 0x2ca636d82d5020a 0x48c27e850f1835 0x7d636d82c903ea 0x26bc57181771391)) (q (w 0x7d459442c9938e 0x5dc40241f5851a 0x1bbc287875107aa 0x18d43fd41778de6) (w 0x26441218b298cbe 0x17b4310862517f6 0xb445d3810502ee 0x2b1c01586bd03ea)))) (q (q (q (w 0x174464041778db6 0x5dc51041f58486 0x1af425480f301ea 0x102079c0a5135a) (w 0x9045f64041803e 0x5de1a28d9f0a8e 0x2432079c0f314bd 0x1e0464749919626)) (q (w 0x1e066398777097e 0x2cfe48782d71295 0x2d060aa81670f01 0x2cfe59f8be714b5) (w 0x2cfa5a7c68d0cc9 0x1312079c9ad01e6 0x367c0bb822f0716 0x28820bbc3fd068a))) (q (q (w 0x1bcc37887510c42 0x1992510c50d0db6 0x143424e80f50252 0x1af451089fe81eb) (w 0x1af407980f50253 0x3d6505890e81e7 0x5da4ffc87b1219 0x1b2c366863f1682)) (q (w 0x146c5718ab10e16 0x282e1fe83550866 0x2abc2698b4f11c5 0x1b6c35e8a0b060e) (w 0x24525a0c51b0632 0x21444a28b410fb2 0x2d864e280f5128e 0x1af4254839b13fe))))))) (q (q (q (q (q (q (w 0x6400e847293ff 0x22b41c588a096c7 0xff40fa817702be 0x33a438586cb0d9a) (w 0x269628d89a51562 0xbb41f686db0885 0x1d8c6cf87e087db 0x3440af863b0a2e)) (q (w 0x242444a8ccb0716 0xfb4482890b122a 0x2d8c4d28311061e 0x127419d80f50a36) (w 0x29407089ff088e 0x2242068c0f3135a 0x3cc06888b905da 0x34413c8b3e81a3))) (q (q (w 0x2e5a068caff135a 0x344552407580ea 0xbac0cf88ee81a3 0xb22079c1291322) (w 0x4a6400851b0632 0x4a44008aaf109d 0xac44f8b5709a6 0x12a459f80e10db6)) (q (w 0x2cfa094c6bd014a 0x34406b86bd1442 0x4a4428884c833f 0x8406480f3033e) (w 0x34407880d501ae 0x243424e890881ab 0x146c23983190716 0x354078c915121e)))) (q (q (q (w 0x34406b80c9014a 0xc6443d40d595fe 0xfb2079c0f50a36 0x3240798447093a) (w 0x3c406880d701aa 0x34406b80c9014a 0x34444d891c81a3 0x1d42068caa501aa)) (q (w 0x35637986f10c36 0x34669680d112b5 0x11b2078ccc7113d 0xd541ab89810a36) (w 0x4a665481de81e7 0x241a0cfc70116b1 0x1982068c95b01a2 0x170412184150c6a))) (q (q (w 0x27cc4f889a913ee 0x12a2164c4930922 0x2fba19dc447054e 0x1d4451689eb1462) (w 0xb5c52d86db13e2 0xfb4253833a87db 0x27ca164c0a50592 0xb2605282c9054e)) (q (w 0x29ca19dc3ed13e5 0x27044e3899d19e2 0x124c36d86e714ba 0x296c19d82c9093e) (w 0xb2605282d705d6 0x1b6c19dc27911c5 0xb2606882c887db 0x34416482a711ad))))) (q (q (q (q (w 0xa9c54a42c995fe 0x11ce127820c8887 0xb2422144a98c3a 0x13840cf42c981a2) (w 0x145e2198d8c8887 0x242448685c18a36 0x124c253849f121e 0xb2448c891d122a)) (q (w 0xb2655280d1014a 0x258c4ae85c112c1 0x25a424984a7093e 0xb244b6897112ca) (w 0x29614c80a501a2 0x167a068cdad1229 0x2eea164c67f0df2 0x127e3838ce30c76))) (q (q (w 0x161a2e0c07f0689 0x2922f0c9130bc2 0x2a6444a40a58546 0xbb417a891a9137) (w 0x204244dc89b11c7 0xe2c1d4481186be 0x2476596890091df 0x2fd24aec4d31485)) (q (w 0x20a42a349618c76 0x4dc09684df116a 0x19ba414c6cb0f02 0x146c22149638c36) (w 0x1940b680488887 0x35c35d839716a2 0x259618383ec8093 0x2d420e4c1c90525)))) (q (q (q (w 0x1aec052896986ba 0x2aa45a8496d81ae 0x1aec06b80f702da 0x12605285930092) (w 0x1ac13c83310391 0x1aec0a38a2e80d7 0x35c4d8416d803e 0x2c620e4c5930d76)) (q (w 0x7224b8c69706ba 0x25c44b680d702da 0x25b2024c0a50092 0x164c024894700d6) (w 0x12606b86bb0532 0x1522035c5190971 0xa64483416d8816 0x12602488008393))) (q (q (w 0x26ac47482791681 0xe2c5f385931286 0x6d467b82928973 0xb4a4b6c02703ba) (w 0x323c0eb877d0372 0x29c405c80a70506 0x151c20583b706c2 0xcfc4b680f70296)) (q (w 0x16fc18383110972 0x164c1cc80a51416 0x110c5f3846901e6 0x146c18c8b6305d6) (w 0x151a25cc0e1128a 0x18fc0a588290b82 0x2ac4571870b01ee 0x2b1c01583070082)))))) (q (q (q (q (q (w 0x22f413c86db07da 0x12e446288b711b2 0x164c05280e105d6 0x2d8c23480f30866) (w 0x110c5f3851b0632 0x12e64a2838b07fa 0x240448d89651415 0x164c07084b91172)) (q (w 0x146c18c894516c6 0x12414c844317ce 0x1f2c647846a8973 0x1b2c5e787db0f06) (w 0x69c0d2859b0e0a 0xff428d81df03ba 0x135426f85bf0716 0x1e044b08a56834b))) (q (q (w 0x137c26a81a51952 0xc441878aaf067e 0x11a407984331416 0xff428d831916c6) (w 0x38452f81a5928a 0x17b40d1865088d7 0x134c06a86f31226 0x282c5a08aaf11ba)) (q (w 0x11ac45c89011236 0x110c25c86910d1a 0x2d8c4a2831917ce 0x146c14c859301c2) (w 0x2242235c9950092 0x29141c5827916c2 0x164c44d8945128e 0x12e628d8469088e)))) (q (q (q (w 0x11ac25c85d31161 0x146c14c844701c2 0x324237446b8092 0x12428d843308d6) (w 0xcc44b4404992b6 0x200435d859307da 0x12407780a5000e 0x72407081a505de)) (q (w 0x265414c896714be 0xa64510404992b6 0x124077cd2d109e 0x10fc6cd83ae834b) (w 0x2d441cb82ed114a 0x164c35d83ed0662 0x5dc0a580f6875f 0x1c2c02086cb0d9a))) (q (q (w 0x26945588ae319d2 0x146c2c983070662 0x5de6cd88a48083 0x1041f68b4f12ba) (w 0x3d4079851b16c6 0x12414c8593014a 0xebc4e286db0056 0x69405280490532)) (q (w 0x193a020c1a519f2 0x3bc67c802104f2 0x10602480410522 0x1240208ac10ffd) (w 0x3be03f85468083 0xa64483804114bd 0x1bcc56988dc8083 0x19920d2c2f10de2))))) (q (q (q (q (w 0x2af428683f11306 0x101c09e80f68523 0x118423184c10762 0x292421f839708f2) (w 0xa444a843af8d76 0x12405282eb0f1e 0x35c1d742918082 0x1041488976875f)) (q (w 0x2f9c1d7890e8523 0x294148890d1202 0x10402482990b26 0x2f44e788948523) (w 0x1041488b91121a 0x32ca020c0490532 0x1044ca404987c6 0x25a2020caa512b6))) (q (q (w 0x1b6c56386bb01ae 0x294696880104f2 0x2d43a84291920e 0x22842ea882114ca) (w 0xebe26482d0816b 0x9e45728b8f137e 0x5dc23043b181ae 0xfb6223843f07c7)) (q (w 0x1b6c1f683b10169 0x229c175889319f2 0x29414888ad112a 0x1b2c4f742918082) (w 0xd145788ab10e16 0x52c1838d9f00d6 0x7c01180f70526 0x1ae428d82790cf6)))) (q (q (q (w 0xc6442743ed909e 0x146c05283ed0192 0x11a451087fb01e6 0xc6614889870082) (w 0x225405a839b0fb1 0xf8e22383e287db 0xc1c6cd81f50dbd 0x2f120fac6db05a2)) (q (w 0x11040fa810700ce 0x1ae4451827907c6 0x1b6c1f688930db6 0x11a4079851b16c6) (w 0xbac67c8893115a 0x3841488319112a 0xec2083c041014a 0x29020fac3931636))) (q (q (w 0x1782148c279087e 0x113c590836106d2 0x11e45c784311212 0x57c52284e30a2a) (w 0xc643ac890c8633 0x245448786b901ae 0x6921d8c15f05da 0x146c2a284d305da)) (q (w 0x29447186db0762 0xa64020810702be 0x1e3c486410792ce 0x69608589ce82bf) (w 0x41e52f8299020d 0x1aec0528ac712d1 0xec636d827901ae 0xbac0fa80b51125)))))))) (q (q (q (q (q (q (q (w 0x2d605282ed0db6 0x34405a83191129 0x1aec02080a50762 0x2dbc4b3884f01ae) (w 0x29605286bb01ae 0x2b4468f833f03bd 0x69c2e58a87136a 0x25141fe843308a2)) (q (w 0x241c04e80e10f8a 0x10cc22884d301aa 0x3cc36d809d10a2 0x41c020884f1002) (w 0xbb46bc4041814a 0x1060838041120e 0x261c02080a5167d 0x1064ca8a5f0532))) (q (q (w 0x256a052c4cd0889 0x4d423740418082 0xa9c0208aa4816b 0x22bc67888a08083) (w 0xcbc40240d1915a 0x41e0228a7881e7 0x4d648982ed1155 0x1020facd8508dd)) (q (w 0x19fc60a40418546 0x10457f43198b3e 0xcbe3b3803c8083 0xec61868b4d123d) (w 0x1602144c2890a89 0xb6452d43e386e6 0x1060208b7287db 0x2a1a077c07b01dd)))) (q (q (q (w 0x9dc52043f18b9a 0xf9e1f3858487fb 0x296a222c3d9089d 0x1fbc512446b8db6) (w 0x1d841c744b98d86 0x133636d86648993 0xfa62c383e90805 0x193a2c3c1551ae9)) (q (w 0x202c306459b84ee 0x17063288a7d06de 0x2a144df8697075d 0x6a41f143af971e) (w 0x134c2c3854487c7 0x17b430486f30fc2 0x1b9c31a86510b82 0x1b2c37c8d3c8ba7))) (q (q (w 0x59c11d83448bc3 0x127c31d85c10c9f 0xdbc2f087071786 0x16c428c8a7d06d2) (w 0x1ec412445c18aca 0x92603f80611906 0x7722f0c7390315 0x245a33dc0170036)) (q (w 0x29a237cc9151332 0x1ab412f47598bc2 0x1d860538bae84bf 0x1c1a3c0cc130689) (w 0xc623d8ca2518e6 0x1aac30b43198c6a 0x1f6617688968c2f 0x1d8a05fc0bf1a61))))) (q (q (q (q (w 0x190426288150826 0xbd4411480b96b6 0x20a661887c49043 0x2fa44dc86906bd) (w 0x51464f40bf85b6 0xdfc1cb8c4308f6 0x118e3568ca508c6 0x100620083ff0e15)) (q (w 0x99223dc0a7164d 0x1fc2a448a38172 0x1e02456c167068a 0x10045e784c50b0e) (w 0x9222c3c4df0e16 0x9261a285490426 0x28e23c0c51f1395 0x16c459848b18b92))) (q (q (w 0x17f420a8a2a916f 0xabc48349478b8a 0x2ee05d882292a3 0x24d44968cf1124d) (w 0x34440049339266 0x258631a8c8492bb 0x26f466180a71105 0x351c2c2857f0022)) (q (w 0x1c224b2c5cb034e 0x25a636685190e02 0x644268a891039 0xf861f083e6909b) (w 0xd4c4be8b0510f9 0x1464384435786ae 0x72c16043e78d9a 0x1f6a4b6c04104fa)))) (q (q (q (w 0x1de24b8c7070bb2 0x104540497d833a 0x1df43e483769303 0x25406983a1033a) (w 0x3459284570ef2 0x2cc5d28b7f0a92 0x26040b28b431512 0x260e42787810ec2)) (q (w 0xbac020866510e5 0x32a24c8c4d30db6 0x1df401f80570fe2 0x2c141b982d30ece) (w 0x1a24136826f1b22 0x1a2c365802c8fe3 0x2c1401f85790ece 0x335c3bc49a59b22))) (q (q (w 0x2d0c56b89a50d02 0x228c0b287ab1512 0x26b60598285033a 0x15e465486fd0d15) (w 0xc443bc8b05134a 0x228c142819d135a 0x2cc5448b430fe2 0x2fca2bcc1650f56)) (q (w 0xe841ce8547128a 0x1d4c3be87c706ee 0x9bc582800f05a6 0x1f121cec68904da) (w 0x135426f89910af2 0x1bf626986db01aa 0x2a7c5308579129d 0x137c26a86fd10f2)))))) (q (q (q (q (q (w 0x23b237ec2d70082 0x134c37e878f099a 0x1041ab884d1306 0x149237ec96d05d6) (w 0x1fdc5f887091866 0x205c4ee819d0eb6 0x2b1c44f806f00a2 0x26cc020888704f2)) (q (w 0x1b6c42b8855130a 0xbac47882ed1152 0x1a0421a8013125e 0x2e945bf8b2508ae) (w 0xb5c4a680b31a86 0x74a009c041110e 0x4a0e9c6810d96 0x1b6c17588f10e1e))) (q (q (w 0x1bf44e182d7129a 0x149612487068027 0xb4c37ec767007d 0x1a24136826f1b22) (w 0x212c5f889708e1f 0x1fc44b28033005e 0xa1426f8683073a 0x5940768b15174a)) (q (w 0x14921cec0b3181a 0x5945bf87810d02 0x27d23a9c0b3181a 0x102463d8c7515d2) (w 0x14451384a914da 0x219c4cb8ac7113e 0x27b413c88691376 0x1d4c26f8579198e)))) (q (q (q (w 0x2b5c11381d10d42 0x265c175827d1aae 0x59407689bb10ce 0xbbc49c80b3181a) (w 0x1e40cc87be8813 0x115c2a487790742 0x12a600680b316fe 0xcc01c81991841)) (q (w 0x66600680b3034e 0xc0c88a1b01a5 0x31cc3bf87990362 0x646187831117e2) (w 0x15e40c8806f01e1 0xc3c25484df0332 0xbac49c84090622 0x9fc6068b1510d2))) (q (q (w 0x219c4dd839d001a 0x2cc07682ef132e 0x25dc4f189fd02ca 0x275c1778cf91a5e) (w 0x3642780130082 0x4e28786270de5 0x3c63c0877908a1 0xd143d8851f1825)) (q (w 0xa9452f419198f6 0x10442a4419995f2 0x91c1a241b189be 0x340cc898084ff) (w 0x2fec6c1419996e6 0x115a1cecb3909a6 0xa9449a440986de 0x2cc13e839d1746))))) (q (q (q (q (w 0x1b6c6ca87591a16 0x26040cc82d714b6 0x41460d4199801a 0x1abc13c8ba705a2) (w 0x2dcc1cec6db0026 0x66418384a991ce 0x208c00682d714b6 0x34da006c2eb05da)) (q (w 0x34552419989fa 0x5ac1c18a8e801b 0x34b4006884e8707 0x29c46cf8376801b) (w 0x308400180d30a36 0x36006895a8007 0x1bc22bcc3731095 0x1edc18046a18db6))) (q (q (w 0x1d663b587e88ea7 0x28923c7c62d0cdd 0x1fa45d547998bfe 0x34823d8c7631776) (w 0x1f1e0598c0d1a86 0x10cc44286bb07f9 0x1fc604e84510862 0x17042f68cff0e11)) (q (w 0x1c1a2e0c6e70ca2 0x34483478f8f1e 0xd1412381908fef 0x39c00587be8323) (w 0x2fc43bf80d301d6 0x350c590851b0836 0x59463d85450a92 0x186c3c7400b8622)))) (q (q (q (w 0x5941a28247844e 0x23e446188f28f1f 0x21363ab84f2902f 0x176440b86210cdd) (w 0x102c11a82271792 0x18b40b28363045e 0x194240bc6cf0e0e 0x18364c486410c1a)) (q (w 0x1c1c40b83c51326 0x201c11a86550dce 0x8bc03088130ee2 0x1b3c0b283630482) (w 0xd14205878f081a 0x2cda40bc6cf02ca 0x115c2278c970d0a 0x16d42c248558b7e))) (q (q (w 0x1c1a42bc85513d6 0xf7412388571016 0xe341df83c307b2 0xc0c3678817083e) (w 0x102c3e987b90fc6 0x1ddc3b887730a36 0x1e042a285490ebe 0xd8c32a810b0dce)) (q (w 0x8bc11a806b0f56 0x91e0b283450482 0x1e3c02d808907d1 0x186c06a86c10db6) (w 0xefe020839b0dce 0x1b2c33288e5179d 0x1c241f4c4d30d82 0x1b3c181478f8f7a))))))) (q (q (q (q (q (q (w 0x1e3e373878f0e12 0x175462e844d0759 0xda456a48178072 0x264c4f58bbb0b9a) (w 0x1d8c1f48707102e 0xefc3c7851f0a76 0x8d43d583630216 0x5941a28241045e)) (q (w 0x260412384df09a6 0x30bc18143bf801a 0x1f943f187b50ee2 0x19543738547083e) (w 0x2874473478f8f56 0x268c4ab8bba902f 0x215e4d4897310c2 0x9c40698c9701cd))) (q (q (w 0x177c3ab80ff16ce 0x146c0358bbb093e 0x1e2c3af877f0ee6 0x5943d5851f0eee) (w 0xf1430640ff8e0e 0x204c3b8880701fe 0x5943d5851f00c2 0x2dac4f943c58e0e)) (q (w 0xf144c989d9093e 0x1b9c383862d10ae 0x146c0b283630caa 0x1ee41f48303102e) (w 0x1e3c28f87770ec6 0x90412384df077e 0x341a28235045e 0x1eac1b1810b0dce)))) (q (q (q (w 0x18f2123c98102ca 0x1f8c01687710d96 0x1f921dfc41f0fca 0x1c2420f86cb116a) (w 0x1f821e2c7ab0a8e 0x1b2c36683030f7a 0x91c52f43e98d9e 0xfa42a08a0c848f)) (q (w 0x18b44b187c4893f 0x127c1158c730e0e 0x22c41a287df044e 0x72c32a810b0dce) (w 0x102c67687810802 0x344ca8549081a 0x26040b28363048e 0x13ce3bf84f2881b))) (q (q (w 0x1c1c109875f0f7e 0x25422780b10d02 0x350c3ef83bf07b2 0x15243c0806b0802) (w 0x5941a285450a36 0x46c1434541915a 0x72c32a85408237 0x91c206816506c6)) (q (w 0x1994472440d9302 0x183637386c107d2 0x17241c4847713a5 0x113406483ad074e) (w 0x283456b80ed01d6 0x145428f853b0426 0x18343848ab10e0e 0x100426f84d306c6))))) (q (q (q (q (w 0x1f121d3c165068a 0x135426f84c50ba6 0x1b2c360870b0802 0x160c4c444c58e12) (w 0x19fc26285d386a6 0x131650a86550e12 0x18f633f85d318e5 0x1f141b485c90af9)) (q (w 0x147c2008a570bbe 0xd642e947578e0e 0x147c31e87570f1f 0x193c0fe822b098a) (w 0x1041cd84b3074e 0x72c32a810b001a 0x285426a84df06c6 0xd142008247081a))) (q (q (w 0x160a1d3c98102ca 0x1bcc47985ed137a 0x12ce33288e50cca 0x2c4051844d173e) (w 0x283456b80ed013a 0x1c24383851f0426 0xd8c0e586550c1a 0x134c50a84d509be)) (q (w 0x13160b283450802 0x1c241e2867f0ba5 0xdcc3df80ec878b 0x1f143abc583089a) (w 0x1e3c5dd48578bbe 0x147c31e870710ae 0x193c0fe822b078a 0x10041a283a7098a)))) (q (q (q (w 0x72c32a810b001a 0x137c4c0816506c6 0x1fdc123840d142a 0x11141f44247932a) (w 0x21521d3c7df0d02 0xf0c1ec880b071a 0x10043b987df077e 0xc0c2ef884c871b)) (q (w 0x1ed41c680391792 0x1dd43b987d30efe 0x1c1c32d82490426 0x1ac1a28401074e) (w 0x15243c087df115a 0x84e0b285450a36 0x22c436d81e30ddd 0x8f416c854112a6))) (q (q (w 0x42c3738213046a 0x174a124c165068a 0x6441ac88e514c2 0xe362f684011a2a) (w 0xe3411e82d912a5 0x134c26f86a10dea 0xd8c1a2806b0492 0x91c4ca875102ca)) (q (w 0xefa123c981001a 0x29ac04a80ed0742 0x1e042a488ad015a 0x1ac20087df0426) (w 0x13143d2421382ca 0x138c44986650db6 0x1b9c006821309a6 0x10412381890fee)))))) (q (q (q (q (q (w 0x19544c0816506c6 0x22c450a88aa8313 0x161a124c6550a82 0x1d5a1c6c4df1776) (w 0x1c242bf851f0b92 0x17041c686cb0ace 0x9242698a151156 0x8ac11d8235113a)) (q (w 0x91c0c482f103fa 0x1ac1a2840106c6 0x6420c4c98102ca 0x1f7c2a482130822) (w 0x84e0b2806b0802 0x137c44e8191115d 0x8ae035840109c6 0x84c178823d115d))) (q (q (w 0xd8c1a281890456 0x26040b286e7001a 0xc0a0c4c995048e 0xc34115c7770f72) (w 0x5943d5830f0622 0xc0c3da877c847b 0x8f403c80eb01a6 0x15246a18311061a)) (q (w 0x8f60b285450a36 0x3b406980791535 0x146c11e80ad01ce 0x350c3d585450a92) (w 0x3411ec31102ca 0x5941b181890dce 0x11ac37842479302 0x296c36d84b28493)))) (q (q (q (w 0x2c4051844d102e 0x9243a884d506c6 0xe3626987ab09be 0x1a2c229856706ed) (w 0x146c0698097086e 0x2f3c01a8ca90052 0xe3462680e701da 0x1edc3de87cb0efe)) (q (w 0x8ac26f83030c1a 0x91c27184d30f56 0xc34188830f06c6 0x1b9c4c081650312) (w 0x6fc0ca4029801a 0x113c04bc59d0d12 0xe841cf83a3032b 0x8042f9841f0072))) (q (q (w 0x2eec02681e70ade 0x9dc16741bf8fbe 0x8040f08a5b0db6 0xc1c0df83df07ba) (w 0x1e7c3818549061a 0x1dc43b687630fd2 0x325c05880ad01d6 0x2fc43bf80d3162a)) (q (w 0x1f7c6a185450a36 0x1eac188830f0ee6 0x15bc04b41bf82ca 0xe7c1d1844f03ce) (w 0x8d43df83a11792 0x3ac0588c97037e 0x1dfc3cf80d3162a 0xc3c1888bf10ee6))))) (q (q (q (q (w 0x15243d58d430fbe 0x5942a287030a36 0x7dc10e866e812f 0x1bbc1678751140e) (w 0x17b452d86db04ee 0x325c2eb81e70402 0x3ac069877d005a 0x8ec03c807301da)) (q (w 0x146c20580970826 0x1eac03585450a92 0xc3418387df1a86 0x7e40b283630622) (w 0xa44c081890fee 0x1bcc0f08d8a80e7 0x296c36d8277059e 0xc1c058804d012f))) (q (q (w 0x1dc43b684d3061a 0x31fa026c311061e 0xbc00141bf8012 0x3b40df8096805f) (w 0xc441868307009a 0x137c27184d3061e 0xa4a026c1650f56 0xc3469841bf8d76)) (q (w 0x3b4038809683cf 0x59402681e7013a 0xcfc269830d060e 0x1fdc1b1802900e6) (w 0xa60c4898102ca 0xa2026c401093d 0x1fda014c7f717d6 0x8d41a2407397d6)))) (q (q (q (w 0xa4552409782ca 0x17442df8b5c8053 0x6260ea81df0432 0x3940cbc1971679) (w 0x1a0436586cd0312 0x14920c4c7090e16 0x96433a41e78f02 0x79c0058917043b)) (q (w 0x152420582c10396 0x2a4c17985ed12d2 0x59436184e11192 0x246c41689051216) (w 0xdac143422b90ea 0x21bc43c82770477 0x91e44782f505ba 0x1c242ff85190321))) (q (q (w 0x230446386c31192 0x5941b18af911b2 0x84c26f83e886d7 0xdde361899713fa) (w 0x23242f6816d0ce1 0xf742a4416d89c2 0xd8c46485d91776 0x2f84117824102ca)) (q (w 0xe3627087090e0e 0xc0c1c6816d131d 0x18b428f87770f72 0x10041bb87070e12) (w 0x904113816506c6 0x5b61618be1045e 0x84c18184df01fd 0x1ddc3dc899713fa))))))))) (q (q (q (q (q (q (q (q (w 0x10041bb87090a3e 0x5b4624816506c6 0xdac5f08241045e 0x1c2428c81e681ff) (w 0x230446386c309c2 0x84c4fe416d91b2 0x5b407f84e305ea 0x236207fc16506c6)) (q (w 0x91c07f82f3012e 0x34014874f0456 0x8ec43740978082 0x3243468b4881ff) (w 0xcc651889f03aa 0xc0c3dc877700de 0x255413a8307067e 0x21a447d88b31272))) (q (q (w 0xc3c188830d1376 0x2d6a037c16506c6 0x348c20f416d8be2 0x1d8c3bf87e901a6) (w 0x84e187831117e2 0xa4c35c86bb13a9 0x16fc52d82770762 0x77c064809d036a)) (q (w 0xcc6518bb903aa 0x15241ee816d0426 0x38c6a187df00d6 0xc1c464833f186e) (w 0x5941878311061a 0x1baa0b6c4e10d86 0x17d4375423b8c0a 0x1ac11d8a5706d7)))) (q (q (q (w 0x26521bbc4e10d86 0x5941b1806f02da 0x5941b1823c80df 0x1be03784e305ea) (w 0x17d403c84f30fb5 0x1ac2a483770c0a 0x1be0378a5e82db 0x77c2f9803314ad)) (q (w 0x1ac2e8830b0362 0x8040f082ce847b 0x84c1ee83df198e 0x350c2a485450a36) (w 0x84e11a8165060e 0xdde01c85d503bd 0x27458a802f01d9 0xbe4dd816501d2))) (q (q (w 0x2f3c01785cb15ed 0x1d8c3e5877f0426 0x265c187831117e2 0x27f418689551376) (w 0x27d2017c93904ea 0x6d42df82930d72 0x328c0ea81df0192 0x8f41bb802f0066)) (q (w 0x26ec4fe893904ea 0xc3c1888307132e 0xbcc11a816506c6 0xbc17988d8805f) (w 0x8ac04b824700de 0x10400680290e9e 0x1e64653888a805f 0x22b44b487810c5a))))) (q (q (q (q (w 0x138446485ed0e0e 0x207444788730d86 0xa5c49c406f90fa 0xffc3ef81e6812f) (w 0x13840eac7090a32 0x5941b180970d86 0x1a037c1cb00de 0x1be037809785e6)) (q (w 0x325a0f3c29710ed 0xe841d1839f032a 0x34c20f80eb162a 0x1dcc3bf879f0fc6) (w 0xc3c1888bf10ee2 0x34e6a187df02ca 0x34c03c8c3501d9 0x1f7c30585db0bba))) (q (q (w 0x5942a483dd00d6 0x5b6270816c81a7 0x1c0c0b680d31891 0x110c3ef8d430016) (w 0x72c4648c37033e 0x1b0c0b2830f0622 0x5941b1800709c2 0xbc037809703ce)) (q (w 0x34014874f0456 0x104123400b8082 0xbe05885268053 0xcf422380730015) (w 0x64693400b8dee 0x1ce0e88be080df 0x1b9c19e86f70051 0x1ce03980ec8053)))) (q (q (q (w 0x2c546a18c3700dd 0x138436184431772 0x3a404e8311061e 0x2dca069c33d0396) (w 0x65652f816d852e 0xcf437b804101a6 0x1ca069c02917d6 0x59419e80e9013a)) (q (w 0xbcc0ea8beb0396 0xa40b2836301a6 0x2c19e86f70082 0x3448384e10d86) (w 0xa637b833d088e 0x199444481a310e5 0x21c43f884d301aa 0x21dc36d8297050e))) (q (q (w 0x9dc19e8041111e 0xc0c27180f081a7 0x1ed400181a30336 0x2fc43b987cb0efe) (w 0xc345838b151772 0x5940178311061e 0xa1c04e81650f56 0xd8c13b8447001a)) (q (w 0xcf45f580d302ca 0xe37b800b0052 0x34e49c829711b1 0xc3452d80030329) (w 0xcf437b89808007 0x2740b2807281e3 0x1bdc02081cb01d2 0xc5f580f1067a)))))) (q (q (q (q (q (w 0x2cf40ea40738016 0x1c2428f804c833f 0x138c26f83e90322 0xd140768ad7033e) (w 0x1522026c16500d6 0xd120c8c1d5074e 0x1320cfc16503f6 0x136200819f189a)) (q (w 0x1cc0b28363013a 0x2c014800301e2 0x1bdc19e8447001a 0x23944de88f283a3) (w 0x199430680d50d16 0x64426984df0892 0x2c4200819f00d6 0x1a5402680ad0146))) (q (q (w 0x5941b1828704d2 0x2fac078807301a6 0x3400580290006 0x74437b833d088e) (w 0x2e3e587848007 0x1bdc19e84470fed 0x1ce458740038006 0xe0018aa48053)) (q (w 0x2f92026c1610ee5 0x3352035c5650b6a 0xd642ce40738346 0x200c3fd40b186aa) (w 0x3c665f845481a7 0x64622380e10189 0x3ea0cfc2ef120d 0x6ec07dc0330072)))) (q (q (q (w 0x16ec1218d0f03be 0x7565f5819e83a3 0x24e414d8d2d1235 0x302c64641e783aa) (w 0x25407d42138486 0x49204ac01701ca 0x15f2115c1f31412 0x1dba11ac35306b2)) (q (w 0x5443c4423d831a 0xd5628386a0848f 0xe3641182f111cd 0xb5c23582ed17ed) (w 0xe8e2818b00873f 0xe9e13b83551591 0x35ea1d8cd150de9 0xe321d1c6250746))) (q (q (w 0xe8c56c838d86aa 0xefe22383a38e76 0xc0f3839f17d1 0xf43ac841c8787) (w 0xffe14d88ba878b 0x12206cc49000d 0x330401885690146 0xda458b83ad0afa)) (q (w 0x1360a8804c800b 0x104e0ac80ad01cd 0x222a20fc6211279 0x2f0a221c9170532) (w 0x17e432f4445867e 0x244a22ac8890893 0x111422a82990892 0x16bc22186c30c6a))))) (q (q (q (q (w 0xa6448d44438b26 0x28f2221c443111e 0xcfc38344498bf2 0x24d436186350892) (w 0x24e42c985af1262 0x17e451f44438886 0x112422288d28893 0x1b0c2c986f70bf2)) (q (w 0x11162c985af0f8a 0x29a211dc4eb0475 0x12d42274445888a 0x7442bd85e3086a) (w 0xf745e18c150622 0x13430181d08893 0x1f6c01685e30eb6 0x6e41ee84490d9a))) (q (q (w 0x302c330865f0376 0x90c31a8d451316 0x265c4dd89ed13f2 0xc29c88d910ce) (w 0x110c22285930b5e 0x9d414c80fe8887 0x2dcc17a80ff920e 0x246c14c8938888b)) (q (w 0x11562228449911e 0x1ba40178d430f19 0x3ec0e8818d0682 0x2c43f786610cbe) (w 0x30dc5e1830f0622 0x16ec121867b05e6 0x1b0c2b980030a72 0x11ae5348a5f0c6a)))) (q (q (q (w 0x3ec1a08c9901d1 0xcf45e18ce30622 0x197c33083dd01c2 0x127e31a85bb0486) (w 0x183c18881ff03a1 0x6ec0268807068a 0x1b342cf802d0eaa 0xf7424f867f0d96)) (q (w 0x90c31a86610cbe 0x26ec4fc891b0b76 0x11ac46c8867132e 0x14e4221857308aa) (w 0x26520e8c3c30006 0x1e410944438786 0x1e8c0e081dd002e 0x15c433184db0fc2))) (q (q (w 0x90c2fc8b87046a 0x2f2a109cc0b061e 0x11565c3866309a6 0x84a03ac01700e9) (w 0x1fbc3e285d10486 0xeac3c242138d86 0x1f2c541844f01ca 0x91c2918435106e)) (q (w 0x195c42c89890f66 0x145422a85f90dd2 0x5440b086310c72 0x2bc438387090296) (w 0x90c2e88c370006 0x30dc10986c30fde 0xf0c19e874d0886 0x3aa109c6c30dee))))))) (q (q (q (q (q (q (w 0x10d425c446b9806 0x1ba43c287df089e 0x1dd433186610f96 0x90c019803901f6) (w 0x702259c6c30fde 0x77c0c681b30f2e 0xd8c01784b303ba 0x90c18783110682)) (q (w 0x6ce17985d10ae6 0x20dc072818d192d 0x544121804d0972 0x1f7c33d863902c2) (w 0x52c28a84550dd2 0x6cc57887070e12 0x84c22185d1186e 0x1d3400185390486))) (q (q (w 0x74437b83c3067a 0x63652f84450d86 0x27942bf844d18d5 0x1bac26d89ef0ace) (w 0x63453441b38476 0x3232109c449031b 0x1de46a184bf09ba 0x6d40eb819b0eb6)) (q (w 0x2b407380c90526 0x11165f88311060e 0x68c2fe8d7f03ad 0x302c22283030893) (w 0x2fc43cf802f061a 0x1c3401987730f6a 0x90c2e883070682 0x276a222c311061e)))) (q (q (q (w 0xf6c1ec8b6b16f6 0x198c32f80fb0c5a 0x26ac2e889bb10ce 0x11144f68a0f0072) (w 0x9dc35c83410e1a 0xc3c18889551272 0xc29c8307061a 0x27d44dd899710ce)) (q (w 0x27f42e882431236 0x7fc0c443db8786 0x254072866306e2 0xdc20c4c5d1047a) (w 0x1b3c0748709013a 0x1ed43cf81890606 0x14e419e804d048e 0x564070891b0006))) (q (q (w 0x90c1a2816102a2 0x26ec1e189fd07b6 0x13646c8867132e 0xfa407281ff03bd) (w 0x198438583dd03a6 0x13431c865f0e0e 0x84c1ed834502b2 0x27f44fc82430ba2)) (q (w 0x63446c89971376 0xf0c001853903a2 0x1a040cb404d85de 0x6dc3ad879081d3) (w 0xdc203ac07502d2 0x5a638387090c72 0x3a636586cd01d1 0x1fea026c04d000d))))) (q (q (q (q (w 0x5b448341898d72 0x58413f404d809a 0x30cc41b87ce831b 0x1c177804c832f) (w 0x1c246198168809b 0x74e0e48a8083a3 0x209412185d103b9 0x74a109c0170036)) (q (w 0xf6e5b9827f85da 0x11221f4c5d114bd 0x1e7c3dc830300e6 0xc3c1868bf10eee) (w 0x35fa181c33f0622 0xc3c6488b4717de 0x239a224c33f0db6 0x1b6c22484559052))) (q (q (w 0x141c411444985d6 0x2fc43cf84488967 0xc259833f042a 0x2d2c03c81ea8893) (w 0x112422a833f0db6 0x74c17584b30db6 0x297c00183e90426 0x296c1ed8443009a)) (q (w 0x141c37941eb861a 0x11261518a8087b7 0x1d20f5cb7303d6 0x1a1c137813107c6) (w 0xda419744b98d06 0x19fc36685810dda 0x228c05380750262 0x2d2c56b84b9050a)))) (q (q (q (w 0xc29c81a71922 0x1d612183450802 0xcbe5408d950391 0x1d41a983590b01) (w 0x141c4144075834e 0x297a25cc6db1046 0x72419784b900ea 0xc54089950426)) (q (w 0x9fc02681eb0786 0x7ae10f81c680eb 0x1a10fc61b000d 0x9e45b9432f8c42) (w 0x131635a858a8973 0x3522279c4ff1549 0x1ad4664452589fa 0x150600e88e08a4f))) (q (q (w 0x249228bc6a70a2d 0x1a944a2456f8922 0xb2633b82c88b0f 0x1ff22c5cd5d109d) (w 0x1a9c238459f8396 0x16be1ac89bc88e3 0xc622dac6a312c1 0x299c1c643198d46)) (q (w 0x3ee00b80fa871b 0x41a1f7c48307dd 0x1b0c07445c1893a 0x174e00b870e81d3) (w 0x5a22edc7eb0f61 0xcf40d241698d3a 0x17763a0818a834b 0x3ea2f1c5c91101)))))) (q (q (q (q (q (w 0x2e46b040fb87f6 0xfbe35c83ee87f7 0xf0c03a83e91329 0x9fc07f40758caa) (w 0x2a0415180751722 0xdbc2fd80f080eb 0x1d603a8b7281e3 0x21d434e829b1119)) (q (w 0x3fe03a88770116 0x23fa13fcb730532 0x9fc48c82a7854e 0x1d4045869d01fe) (w 0x195442e804c80eb 0x241a07fcb730536 0x13407f827f8116 0x284c02f40ff8caa))) (q (q (w 0x198424f83dd18e6 0x72c31a80b10cbe 0xc29c829b04ea 0x1d410a830f0622) (w 0x2fc2058c5d10486 0x17c22984bf0016 0x1fea1f4c4bd0017 0xa6c4ca82130162)) (q (w 0x29434c40b18396 0x2c435c8275088e 0xc1c07f8ce10db6 0x2c04c806e814b) (w 0x104c0ab8c4d088a 0x3fc37380ad176e 0x72c109830f0622 0x17441218075042a)))) (q (q (q (w 0x8f43cf82468017 0x1b9c18140998e1a 0x90c10a80ff04fa 0xff421883e88607) (w 0x26401c80330606 0x174410982150016 0xcf40528469132a 0x72c13e80ff01c2)) (q (w 0xa6c13a80750486 0x1ae42c9830f060e 0x2e1868a5b0162 0x2b9a04cc29b1329) (w 0x17b459440a59412 0x174407f86db0de6 0x384223805b0486 0x2bc40a580ff0dce))) (q (q (w 0xc07f84b300ea 0x2c603a8af102b2 0x1d457881591045 0x25460b43038016) (w 0x198c32f8639048e 0x25603a81510486 0x3fc36d83db0605 0x2c42c980950bda)) (q (w 0x2bc420081cb0426 0x14e404c85d10016 0x284c0b440958006 0x167c28388990d9e) (w 0x5440b08213012a 0x264578814b02b2 0x111c00185390016 0x72c07f86e701c2))))) (q (q (q (q (w 0x262005c27500ea 0x24da005c00b0d3a 0x225a04ac00b17d6 0x2c6121834502b2) (w 0x2c04a86bd057d 0x1d4070833d0396 0x3a40e8400b832a 0xc29c80ff0dce)) (q (w 0x1d434e818d0802 0x25603a8bf9189a 0xd644c485c30b01 0x9fc1e1415186a6) (w 0x5a6005890682c3 0x9fc22141d185da 0xcf4160427f8016 0x9fc07086bd0016))) (q (q (w 0x1e41b8430380ea 0x1e631a8c150cc2 0x70e35c81c30525 0x23d407485b700f1) (w 0x1e43fd435991d6 0x30c4501821501d2 0x9e425981c306b2 0x14e436d86e70caa)) (q (w 0x39c5a180c916e6 0xc0c175833f0682 0x5a4059835717f2 0x111c1838311061e) (w 0xc0e880ff01c2 0x1e613f869d00ea 0x1d403c8c4b0129 0x28d413f800b03a2)))) (q (q (q (w 0x9fc17680948017 0x1d400581690166 0x1d6302857c8017 0x21da03cc7a31029) (w 0x21d204ac2b30536 0x2564ca8095054e 0x7600e801b0b41 0x3a62de85b11345)) (q (w 0x10207fc27d0129 0x5a624984a506f2 0x104177839f1399 0x22c1e1833d0dee) (w 0x67a04aca81012a 0x226c52841c381fe 0xbb41cf88b3017a 0x22c37b804102d2))) (q (q (w 0x2a0404a8907067a 0x117a04ac1c301fe 0x2544ca40ff94f6 0x5a63108d76812b) (w 0x70e31a85b90b39 0x2d32079c33101e5 0x25240e8c8a51a26 0x24aa10ac2dd05ea)) (q (w 0x188c1fb427f8536 0xf342608d3a854f 0x121421f8c4301b2 0xc0e060882281b3) (w 0x22541af850119b5 0xd6669488968663 0xf0a1b8c38508cd 0x24d21edc90d06f2)))))))) (q (q (q (q (q (q (w 0x15ac2ce43e98016 0x14c43298c428803 0x3282209c6af087e 0xe14232443186ba) (w 0x79e0f389948887 0x2952222c2751451 0x30f414944938e76 0x1bcc16780dd101a)) (q (w 0x9e436d850d14fe 0x129617688a0893f 0xe76357839d093d 0xbc447f890d112a) (w 0x12a43ff449f85d6 0xde41e1849f120e 0xc1c5f580e10dee 0x341aa887a897f))) (q (q (w 0x322d0c6f7067a 0xcf4483808b073e 0x143466d45b78dee 0x17c639d8a4e8b73) (w 0x1ce42f9c2ed115d 0x10fc29885b88bff 0x10540878c5c8b73 0x22e44888917112a)) (q (w 0x317c39c85b90ffe 0x16dc242843f0be2 0x12fc5f586ad0db6 0x12142dc84a4821f) (w 0x242404583c3133a 0x12fc3568beb021e 0xf0c152892a821f 0x16de15288fe897f)))) (q (q (q (w 0x225c4548d1b01a1 0x294c2f840d1914e 0x342c068460d892e 0xbb41cf84a91126) (w 0xc1c07085b7093e 0xac41bc83c30db6 0x12fa068c6f7021e 0x1d1224fc5b70116)) (q (w 0x127c24282a506ba 0x43c15880d10d5a 0x299c58940d181c2 0xcf4486800d0e76) (w 0x3172087c3c30dee 0x12946d5895d0156 0x1bdc66686f71a96 0x116c0b544a9872a))) (q (q (w 0x12a439c898d0c36 0x384357839d0926 0xde408789070db6 0xc1c0688beb0dee) (w 0x116e1cf890682d7 0xcf45f5816b0575 0x79c1868a5b01c2 0x1ce41c1416b812a)) (q (w 0x22c486800b122e 0x337a087c6db021e 0xaec1c1c43f0d5a 0xcf40b58beb021e) (w 0xc3452d80d101c2 0x2dca068c09503ce 0x346068816b854a 0x29bc249c3c31255))))) (q (q (q (q (w 0x12fe37b84a98536 0x2434006873b0b41 0xcf425f83790786 0x2be44d044bf8dee) (w 0x18322d0c8c5134e 0xd122dbc6db0e76 0x3602306c24317c6 0x243c488860f8a36)) (q (w 0x5945a589dc8c7b 0x90c01c863d15e2 0x233430788ce8c9f 0x1b7c47b464f8c9e) (w 0x245c2ff82eb0a1a 0x16dc2d086db0c9e 0x245a2d0c4bf17d6 0x193e32785f38be6))) (q (q (w 0x357432784a51211 0x12fc5f585b70b42 0x1bc41768d9a894b 0x129448387390db6) (w 0x22ba252c4bf17d6 0x1a4c64d44bf85b6 0x245a2d0c4971542 0x2fac61d45b785ae)) (q (w 0x18f616b863c8c9f 0x194e37b800d1219 0x296a32dc2d71211 0x79c04a84a50c9e) (w 0x31541d144a581a2 0x1996499892e8c9f 0x1bdc14d86178c2e 0x17843278677872a)))) (q (q (q (w 0x1cec1c6464f8db6 0x19ec5ec8af08cf7 0x28cc1768d028cf7 0x1b6c2b982eb11ee) (w 0x43c2f0867b122e 0x322446a464f8c9e 0x2334467851b118a 0x193e3278a5e8cf7)) (q (w 0xa6c2d080b11269 0x178433b8a150746 0xf0c19e815e8163 0x3fa1d1c6f706f2) (w 0x315434986d70db2 0xe8c07fc49709fe 0x196a1d1c0b10c9e 0xe8c2f085b70c7a))) (q (q (w 0x168422c40b18162 0x233435283c31196 0x233c0b2867a8747 0x11641d1896a88b3) (w 0x296c2f080b10c9e 0x79c04a84a50c9e 0x210c48b40b181a2 0x116621f8a048747)) (q (w 0x12960588c5b03cd 0x2c1218be11385 0x272414d83e88b43 0x14c42cd463d8b42) (w 0x166e24286ad087e 0x1ab431e843f07f9 0xe8e2d083a28c9f 0x245a2d0cdab1221)))))) (q (q (q (q (w 0x317c2dc860d0bfe 0x1ab432783a3090a 0x12142c7860c8bff 0x18f4242858f097e) (w 0x18f616b8910897f 0x183455d809d18ba 0x16dc1d1865b090a 0x12942ff8a5b097e)) (q (w 0x25405880d103ce 0x267404583c28747 0x1a8c37c44bf9212 0xbc40bb45ff8116) (w 0x1bc40b0858b11da 0x5de36d87391a16 0x1836486808b0ca5 0xe8c0f3817712cd))) (q (q (w 0xe5c06c417797d6 0x5dc24289990576 0xcf41d184a517d6 0x79c04a80e10dee) (w 0x116446540d98162 0xffc45c808b0786 0xffa0bbc73b0916 0x16e444843a381b2)) (q (w 0x3424286ad05da 0xcf41d188b90116 0x79c06c81770dee 0xefc13f40d98162) (w 0x9fe0058a6882ef 0x3640bb80d1163e 0x79c50a809503ce 0x17fc1e140d181b2)))) (q (q (w 0x122c0af81778016 0x15d44f0415f867a 0x57c306800b0786 0x178425f810f067a) (w 0x2c40f3809501a2 0x298451140d181b2 0x344242858f0b36 0x36605880d903ce)) (q (w 0x26342db8ab90c79 0x296c1c489750d5a 0x316c15d83830826 0xcf4068848501b2) (w 0x79c04a80e10dee 0xd18162 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1008876143438897217),(2,10323059695464470380223261205513778369177843867654),(3,2064508),(5,69826572361793),(6,76775054641742657115570229),(9,1139548158436941981),(14,531481937547378695),(20,1139547611097391305),(21,1126002723462176941),(22,14499618272979467206722),(23,382828510462550021),(27,4169428079253632917521),(29,9740061028098951421956),(30,9740205143287027277828),(31,9740205152083120300036),(32,1144037463540572278),(35,92369178460297),(36,269896318663066720822047588356),(38,9298239946887090839617),(45,66498742336049359281422377),(47,292756517445337105),(48,14942214005766452543494),(53,486445391383207977),(54,869290396399935622),(55,25994783020972103023345680),(57,508963389520060457),(58,4612154448320548937796),(59,508966138500227081),(60,3006759),(65,616566985868160348488501362840),(67,7969898772232433631384),(69,974901),(71,1252047977422446613),(74,69827041959960),(75,16911966253),(76,12282404984),(77,26297162067840549613895699),(82,557139515018746075017269878918),(84,184665178854596613),(88,75263528378286506788192321),(90,4353854987594686259231),(93,99516071190556),(95,959366236700418077),(97,1581209),(99,435807185773713844138603446325),(104,75263011725314714386309161),(105,108863933456486),(106,628950013739552860415534530752),(109,100066162573463),(110,117658147291287),(111,117659959255191),(113,4686035998007800537113),(116,1026930674324283495),(119,53332622581777),(120,34155991781794751376367636),(121,860290345447063686),(122,963869286773473345),(125,237708971094752496350132379657),(127,1139547610292166869),(128,46857153055948558150017808277369405452),(131,972888031773270150),(137,140754468831325),(138,140754468872427),(141,995395035397857435),(148,31435650401695414199025681),(152,572024230804463647),(154,1026919681556774977),(155,53332488216599),(159,4353940568633399615526),(168,1026887243077804068),(171,184663529318678545),(174,12482781213),(176,1121495271785275457),(180,9445872508951267221661),(181,2039977),(182,1482921),(187,76473745542050486738919489),(196,16577388646),(197,140754468872421),(198,508942496181723153),(200,85771906883609),(201,1139541005369638956),(202,1482792),(203,17614197983535865760860709009420877840),(204,9335038892430503157900),(207,12080619585),(208,9224480026828995969150),(210,102266661511197),(215,609133602644441523650286567576),(216,508960089911697440),(217,93547249988155269335102491259910121842100849474797593),(222,1324083581899038754),(223,7932955736241568268438),(224,1324114368627269666),(225,38387748713329261070065734),(226,140200551833658),(227,100067236446375),(228,12282175540),(231,252559716987517331320455872516),(232,954865937487134748),(233,12281348120),(234,16711131201),(241,139104126632036),(242,257511175503540295367609491477),(243,16912416833),(244,4169419062158102487081),(245,100067035119783),(247,77380144799411771899715744),(250,38387748713329260801744918),(265,756671265435557895),(266,954862635194155073),(270,9445818463005818855593),(271,132507057823868),(274,141303285129407),(277,4564086910962576823344362855432326),(278,4169459613798752444461),(282,59380608049219),(283,3837125451857222836232),(285,563017030409297997),(286,88859885123836129285840904),(291,119686534126683053747281926),(292,140754468700218),(294,58337570675921678262050950),(295,1085464828586475654),(296,869292046204256390),(297,1085464828318040198),(298,1085473624947933318),(303,140754200223897),(304,1139532216054325307),(306,454892702778163205),(307,9445818463005819019409),(317,619044377214654560521313239220),(319,131949918855233),(324,9335178530952758149152),(328,9335160505017161965751),(339,72845898136035275568423069),(354,53836208575439373411277148594419032068),(356,4686026994657910317094),(358,104466155389082),(361,14499438098204019703812),(385,117110136283164),(388,141304224292990),(389,1416251145683230387555718943855657895103545350),(394,18777536198219676280431294076728623120),(395,193137991266184144307630505990),(396,4685981958661636603942),(399,869297544165146778),(400,869299743993495686),(401,121510330073116),(402,869299743725060230),(403,995364242830393397),(407,132507057365116),(408,68010047306128419272949788),(412,12953509912),(413,619044377066954497796020174998),(422,855784546460819582),(424,67),(426,1153060607928787101),(427,116558433640501),(428,959369537182408732),(429,1613958),(430,199),(431,1728646),(433,2147688455),(434,2150185509078721673959301611405318),(437,563017030812082268),(438,3837377684774920298501),(440,68916889258320926084333709),(442,11953868503918762827780),(443,4464440855001540362265),(444,139652339499127),(449,9335174015816044077239),(450,125357748953229),(451,125358554316997),(454,9445872502354197569601),(455,179227241021511),(456,179227241136199),(458,14362935495),(459,15436677319),(460,15436792007),(462,5132066188548827254780361274794136),(463,1139547610022420533),(466,468414498119122961),(467,77380587521264041156059288),(471,5152351079170898174805638609592470),(472,1153060607592628268),(481,1121466134123159617),(482,237708971094869580593655521284),(484,14942340130748496445506),(485,1679494),(487,1794182),(488,1925254),(490,128657491853447),(493,628948803485405515948141060148),(496,468429892825489444),(497,3837377684775725506565),(498,508960090381066257),(499,572022030372397118),(500,1080963974650568769),(502,12482781229),(503,1040449725718405303),(504,2048763556028991764277431701413894),(506,1062971021853065389),(507,71334740861516989100040349),(508,9445881518899032973502),(509,118780356360881986638880774),(510,1139545959749345461),(511,136901345738792),(512,4353927056185317187654),(513,1008921229187940496),(514,7),(515,1144037465621479582),(516,454914145604182036),(518,16912957505),(521,628948803854358431068067512503),(524,563003286043729945),(526,12396644407632368042000),(527,1153060609002528941),(535,1148548761762881719),(536,1121514519010918552),(542,11602029752402043787644045980056605914803732529156),(545,68916889244808477934780557),(546,117110270763165),(548,12282306584),(549,3837377677628765667349),(554,1139548159442976812),(557,1139547610023362625),(561,42208039755684025570193541756507275412),(565,609123930057148783290159931400),(568,4169459613248057319446),(569,8892393588158423466118),(571,999917878962077846),(573,46733808017427),(574,172883715516376600335676694132683459338246),(585,9187433411892441169985),(591,9187433410795748188225),(596,76775976987964540588122177),(601,139103322218524),(604,1532083),(606,9150449851205470584853),(610,1148520721598955670),(611,995415926924337330),(612,252561531298705554139634515972),(614,628950013665657792779689353389),(616,8191345281055680061597),(620,572010485097168925),(627,508960089374457885),(632,2150173130585465956269840052797468),(633,139103053717600),(648,3837251552646923583513),(651,463922444504834121),(656,572019281995980887),(657,2576128491667288936085706539925510),(658,1139536614504374429),(659,140201826934967),(664,1108004270019068039),(665,1008928926708973726),(666,1080995317913796782),(667,1144036915530088606),(672,3763460089245669244944),(679,283744370790965268),(695,8523364146487770816665),(696,486445941138989091),(700,982954919705794484848919207942),(707,572010484829167686),(708,1031445275377049801),(709,1153060605378404436),(715,212945635287622766310694371332),(716,572010485097603098),(719,8117522257818525302825),(720,1008905283047260225),(727,250093812170447533423001124868),(729,486445391383535689),(730,4685981958661636407358),(731,1080962874132144187),(736,959377232891158662),(745,16783227615024978621924743024086163460),(749,1416249784221313715604778705854924835998793734),(750,139104396026049),(752,139104932995301),(753,4464598510128509558820),(760,5132068675007560307133059528540360),(761,1080962877085319233),(769,382823562593116179),(773,2271899778577775274351287710793772),(774,8265096213708078571604),(775,38387564173822132165812249),(776,16175161573),(779,345768926677954448590660380306601858744447),(793,4169450608248966471721),(800,13503521126143666995246),(801,13503584176538450182190),(802,1108018015256764582),(806,140203773485158),(808,544994935452770340),(818,72544035688075634574540927),(821,136902150914072),(828,1144052858179518583),(830,128658230165717),(848,140754468700347),(872,123314971882583162079371284),(873,3837377657284981891077),(886,7971266780119782930207345771823140),(894,14462571634952765513732),(895,628950013591942883427355246765),(896,436900847075991615),(901,69826371108926),(902,40877614981350712323733611348555407368),(904,79),(911,1153061708313116862),(912,633898146049189266215732322480),(919,140204444491991),(921,141304358903904),(931,138555176788092),(937,14610379787920023584796),(938,14352044320389790793794),(941,14647012050793696116740),(942,14794766178158820032578),(943,14610172612439680614406),(944,50583239565331),(945,15089787958356128956422),(948,3252489),(949,3350793),(952,14351918195407746891782),(953,14462598659850004201478),(955,14794640053176776130566),(957,1315893708236805254329856215789287278739849222),(960,572010485164548127),(961,3350807),(963,3219739),(969,21103969179244888091607775611196112962),(970,1139536611080765480),(973,67103352950434535405985812),(979,3285291),(981,6510207008),(986,3219773),(989,11695532999000167858180),(990,3350845),(991,193140408490553001469529890820),(992,11145265872909527110849665386693454350641667293188),(993,3350847),(994,1867876),(995,1182071540368334500109677942478795286432129030),(996,3219781),(997,3252549),(998,3318085),(1001,3252551),(1003,10323059698186064803007398237336947566836132839428),(1004,100066027642933),(1005,14610298737421724516418),(1006,4686022498755535527998),(1007,6174711875),(1008,15053020595190753755202),(1014,1581237),(1017,1482816),(1018,797199263834407016),(1021,1884262),(1023,10469515317),(1024,1753174),(1026,95668115996806),(1028,6899861500321755955334),(1030,1067482317055287474),(1032,120960574455942),(1035,16175112236),(1036,990909029164671124),(1037,842273747042033821),(1040,10470006849),(1041,1277980),(1050,544758907139085299434448658468),(1054,4501537034272000852003),(1056,135802438246554),(1059,837765198806908986),(1061,14647012061241271173124),(1063,1736788),(1064,117655663714311),(1077,50583642480708),(1087,141303418986592),(1088,3984965149813551734820),(1103,75564763632451740893315206),(1105,454910295165779973),(1110,436899745752399889),(1115,4464643551073793777734),(1124,563017030879158357),(1133,982954919004692093313122091012),(1137,138550545227805),(1139,1409068),(1143,3837386685926861209608),(1150,9335119983065339117739),(1155,1474612),(1166,64684394348895839225126964),(1181,139653413257335),(1182,140754468831419),(1184,9408965512754617630815),(1187,4169419077551936512045),(1192,11342651444),(1197,1572928),(1199,5963285945831141958529916231499784),(1203,12483723329),(1205,837768498012233768),(1210,1638472),(1212,986394433817075869),(1213,135801364349095),(1214,250089580671711853758600372228),(1215,990910679707459718),(1219,16912908353),(1226,2031736),(1229,572025879401341013),(1231,128657491853509),(1239,954858789118541908),(1242,3837377677625946963973),(1243,5172559199072495879951453772742790),(1244,505137873599138095433996525703),(1247,139653010940059),(1256,4169450604950028886052),(1266,486447590608248900),(1267,619042866131027395395489865862),(1277,499956736397221924),(1280,1080989267109290089),(1283,16040427691),(1284,1013405584475791494),(1288,2150158270771006118228631549427716),(1291,1764762774112797123438590556241924),(1292,515036254982392440542709620756),(1294,16175112365),(1295,108307600261140),(1298,2576145827663652890332513010057222),(1300,117110136520861),(1304,140754468946029),(1305,1139536614571597997),(1307,1139548160517644445),(1308,3837377681477190885412),(1309,572010485164728352),(1311,38387564223371075928989737),(1312,1139545959749345458),(1315,609136322764451669309830643864),(1316,9076770979996407218326),(1317,140204713017537),(1318,1153060609606721693),(1323,2150158270771006118235229424582662),(1324,4501537034272000925731),(1325,1523770),(1327,1376296),(1328,16980418733),(1329,15369674953),(1332,1966192),(1333,436895897662758932),(1335,139652339515511),(1336,47834460618772),(1338,1876102),(1339,136905171460262),(1342,544992186539212836),(1343,1139515171880190106),(1344,1245208),(1346,8523368657784919367830),(1349,9445872508950126370985),(1350,1153060609002799277),(1352,140204444623064),(1355,139104396091436),(1358,140204713124056),(1360,1139548161390157981),(1361,77380587593328782958895257),(1362,1835104),(1363,88521223381088),(1365,65289853292827638014066824),(1366,12080128029),(1368,572024229395619902),(1369,4169450606598088400937),(1370,1148557009979646172),(1371,30830486299435568262791184),(1372,4169401049959085973529),(1375,563003285440069652),(1376,86321931657300),(1377,1148522920890466438),(1378,10469515323),(1381,4685981960860727042128),(1382,12483526721),(1383,1139548160853287085),(1386,499958389490360388),(1389,4169450606599229276177),(1390,4169450606599229415441),(1391,9445732885816805687392),(1392,486445941273698340),(1393,4685981958111478079550),(1397,1139531116543770772),(1398,311984466277949301900057903110),(1399,121506639347867),(1400,508942496181854240),(1401,1126006022265561242),(1402,127008023060646),(1403,481942341511651369),(1404,4169401045560502591513),(1405,554002134774620196),(1406,328785314464317460),(1407,2080894),(1409,16980598910),(1410,382851052867067929),(1411,328785314934104084),(1412,1153058410315129033),(1413,3578997135614385790996),(1414,454914145604149268),(1416,3837377677627759034388),(1422,12483272749),(1424,508960090381426720),(1425,3579051196402905620505),(1426,50583374045204),(1429,122610177753243),(1431,1153058410315030681),(1433,4685981958111746515017),(1434,869292046472691846),(1436,414377898519330836),(1437,4169432588350818648072),(1438,67626139820052),(1441,382835107532316680),(1442,14161453204),(1443,139104999932013),(1445,4169419053361002782728),(1446,12550840468),(1449,140203907670214),(1450,37782916828106975730901013),(1451,8117346601489669456017),(1452,572025880072405054),(1453,2292174757820739162940200003551238),(1455,1040449724912951465),(1457,64877494984711),(1458,67626139820100),(1460,414379000178581533),(1461,130857387614409),(1462,9076793500193768792262),(1465,182),(1467,74357129233564152391721113),(1468,1004372544281559102),(1470,972891882211819529),(1471,414377900465627161),(1472,414379000178581529),(1473,4169419070954866581540),(1475,69827377856604),(1479,8523395679932774949014),(1481,12482682909),(1482,17114734823),(1486,31435797966661147397750805),(1487,16845807764),(1488,106115691405438),(1490,414377898519330841),(1491,1058450378587562157),(1492,4612235519711112863829),(1494,140204444491977),(1496,12483272757),(1497,1153060607928541310),(1498,3837107435809445978117),(1500,436871705521192977),(1501,2576128492272046993798200480104454),(1502,3726625148992582090772),(1503,382835108740366361),(1506,137455463710854),(1510,3984965149814021595204),(1511,123314344747336099095494722),(1515,9372054006909886062790),(1516,123149664657433),(1518,4612154448320548675625),(1519,436895898602283033),(1520,436884902143983641),(1521,1008892082800304153),(1522,3984965149814423920681),(1525,2039989),(1526,2271892346101135253292025345753104),(1527,486445391383273513),(1528,119688341966159519812812806),(1530,572024230268117079),(1532,1677885447),(1534,2040001),(1535,2039872),(1538,9445818439365110898848),(1539,6383330140562767585417),(1540,140202431144114),(1542,53332421550100),(1543,15089995133836471926812),(1544,508965588745101348),(1546,572024230469492830),(1548,119687825596956837415600194),(1549,9224480051020600803506),(1550,9777152703221035737092),(1551,262469585527588075253608267780),(1553,68916889258320926755881160),(1554,1112512817314111641),(1555,3726625148993387438105),(1556,7971237063815741353522026153918470),(1557,572022031445876783),(1559,572022030372134943),(1560,1139548160047939757),(1561,427877700808679444),(1562,12550840341),(1563,69827176611919),(1564,38387305919409498479984711),(1565,12080128059),(1566,128654404575399),(1567,215510050996295),(1568,14462679751585358856222),(1571,16845856894),(1572,12483272769),(1574,5704802324),(1576,138550948839547),(1577,105784551419031454325391380),(1578,1139548161390158037),(1579,436865108451442708),(1580,1148557009912217778),(1584,3984965149812410720297),(1585,1153058410315030729),(1586,1153058409308397769),(1587,4169459613798752452653),(1590,3578997142212260896793),(1591,572022031244836955),(1592,1153060608600146093),(1593,2576170576490284032236265043787782),(1594,172882219830605574496700169146098136514566),(1595,990910679707459780),(1603,74356907868128918665347224),(1604,508960090515644448),(1605,68726725304412),(1608,4169419053361002782758),(1609,4612172464368527310916),(1610,4612194981816908029993),(1611,118780098020886115820675078),(1613,8302007727800892956829),(1614,1393944954803470532306562123364968728857985028),(1617,436871705521209361),(1620,53332622319625),(1621,982954919004746136508650536964),(1622,9335137992516247593129),(1625,207996898847158477818741964804),(1627,9335115471769667403924),(1628,508960090515800137),(1629,486445941139071012),(1630,18777556473198315224145453590945931270),(1632,3984965149813551693844),(1633,454892702174224403),(1634,563009333223923732),(1635,16845856892),(1639,1126004372998103194),(1640,138551350435869),(1641,572019281996062758),(1645,990910679573217414),(1646,619044377214668071320463827122),(1649,572024229798092847),(1651,572025880072536158),(1654,436899746289295377),(1655,12148170810),(1657,508963389520125997),(1658,1153060608667132061),(1661,1067415241476603984),(1662,572025879736918108),(1664,454910297112125460),(1666,16712130686),(1667,1153060609606901933),(1668,9224430485583491866778),(1669,1139548161390289069),(1672,1139543211641413805),(1673,99516339626068),(1674,139104126631980),(1675,15973802119),(1676,17114816570),(1677,15503646889),(1678,1482931),(1682,139104127590444),(1684,117110539198621),(1685,986392784549593245),(1686,16911966261),(1688,12147916858),(1689,572024230804963375),(1690,990909029164687508),(1692,4464598510128509558804),(1695,38387748713332559537995867),(1696,21103786607843360405955800021114101766),(1697,50583239335955),(1698,3837377677625947004933),(1699,3984965149811403948052),(1702,140754468946125),(1703,140204713124045),(1704,1139545959749312570),(1705,4612194982366663966756),(1706,7969952822025031753883),(1710,1153060607123480733),(1711,12885925941),(1714,8154415749262129758261),(1716,9335065933272942387357),(1717,136905171460294),(1718,990879888884989980),(1720,3837377660033761067016),(1721,3837143469554602901512),(1723,1153060608667295901),(1724,117108257234972),(1729,139104060407995),(1731,119857371897885),(1732,3984965149811403989012),(1734,4353895523839958990921),(1735,1071983718196240550),(1737,76473634857100590554030133),(1740,1139536612960370788),(1741,139103053717532),(1742,972894623742074901),(1743,53332622811168),(1744,283744370790965256),(1746,623990696393527666154492207129),(1748,9335047913924751196309),(1755,83015275585544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c1ff808b1171 0x43e06883fe81b3 0x43c15d838312d5 0x2c406880d91196) (w 0x79c04a80e1067a 0x3462f482d48163 0x127c06cc2b10161 0x1a342f8410f8162)) (q (w 0x1cec24b86bf0d1e 0x19920afc10f03ce 0x179c5eb4383854a 0x229c28686f31ad6) (w 0x1aac36d890f05da 0x1bfc37943898dee 0x22a4175850d11e2 0x1b6c37b891105da))) (q (q (w 0x24d435583890c1e 0xe541c18d1b124e 0x162c3ec88fe8707 0x111c1c18739054a) (w 0xb5c48e89108707 0x2540af838314b6 0x36408780b103ce 0x43c07f81e681b3)) (q (w 0x1bdc30b40ff81b2 0x3fc2f082a5072a 0x36605881e701b2 0x43c06c82a50861) (w 0x265404a80e10162 0x1a6c35784928163 0x23fc152808281b3 0x245c3518379122a)))) (q (q (q (w 0x1bdc486800b0786 0x20e058809501c2 0x1bdc4e686790785 0xeec215804681ff) (w 0x3437b83da821f 0x3637b833d06f2 0x8520afc73918c5 0xa6c37b8a6f0786)) (q (w 0xdfc04340ff81fe 0x8561af8cda810f 0xb7417a835914b5 0x3fe07f829b1272) (w 0xa9e1bd8423054d 0x3fe00380ff033d 0x20e5f582ef0105 0x14c417782f50661))) (q (q (w 0x1ab45f58083087e 0x20e05880ff091e 0xa6c49d83c303a1 0xb7452d82f50dee) (w 0x7ac0a182ce83a3 0x1a4c2d583af01b6 0x9dc0e88393148e 0x25407082dd14b6)) (q (w 0x123c041829b0d5a 0x10c437b80b101fe 0x3fc04a80e10536 0xcf40b0860c83a3) (w 0x123c1ae841282c3 0x20c37b81610576 0x3840e880b101fe 0x20e003833d012a))))) (q (q (q (q (w 0x128439d80d90d7d 0x267a06cc0830162 0x1b6407fc45f06f6 0x13fc62a86930dae) (w 0x20c05880d90942 0x1bdc254800c81b3 0xfa4495400d81b2 0x2c4041800d0052)) (q (w 0xa6c0bb860c82c3 0xcf4006848f02c2 0x3606c80830162 0xcea043c49b010d) (w 0x1b6c13c82d101ba 0x384183830d14b6 0x14346c14161812a 0xb5c1768a5b1152))) (q (q (w 0x24444ee8bef0bda 0x2be404a417793be 0x58452f817714d2 0x2fac0708399010e) (w 0x34357815f012a 0x21e06c80b10106 0x1d6c0b0c43b08dd 0xcc0cd8bf1142e)) (q (w 0x241436981dd03ae 0x90c18782ed1216 0x208c2e3851b06c6 0x3d409a86f706f2) (w 0xa4c0da8be30be6 0x9e436d82d101ba 0xc3452d839d0b42 0x1abc0af80e1060e)))) (q (q (q (w 0x3640068beb0106 0x3453180950162 0xa2c53b40f58162 0x296c1ce8d83044a) (w 0x24442d0850d05ae 0x20c5f5809501c2 0x2c40438c6501b2 0x3d457c4087801a)) (q (w 0x57c5348095010e 0x2c4041800d0d5e 0x3542043cb7314be 0x2be42db40f5861a) (w 0xa6c0bb829114b6 0x3421f86ad01ea 0x2c404180870052 0x36a2014c09501b2))) (q (q (w 0xa42c484630536 0x20c04a80e10dee 0x10fc058849b01b2 0x22e2014c00d010e) (w 0xfbc014829b1b26 0x21c05880830d5a 0x361528b73001a 0x2dca014c4f30de1)) (q (w 0x1e4a006c995001a 0x20e61b802d1882 0x2a04043c29916e5 0x2c62e58a5e812b) (w 0x220a04ac095130d 0x1bdc19e80410006 0xec206cc00d0d3a 0xbac2598a690e7e)))))) (q (q (q (q (q (w 0x36455680f5920e 0x69c52f41358016 0x5de39f8aa282bf 0x25454082990269) (w 0x1cfc0f18d76812b 0x213c04a8b72826b 0x74614c8a80812b 0x113a0e9cd2d03a5)) (q (w 0x2ef42f6844b0226 0x69c2e583690bc6 0x22840b488e883d7 0x12cc37a428b8e7e) (w 0xa2c0bb88930c42 0x3417582ed03d6 0xa0c66041eb8e7e 0xa461b485c90bc6))) (q (q (w 0x115c22782830895 0xa442f686f509a6 0x1cfc00685c906d2 0x224465688928523) (w 0xbac145842702ee 0x7240f582ed0522 0x2a040e980d904fe 0x2a3417588f282ef)) (q (w 0x22ac14c85071226 0x74417689128393 0x27a439f81c902ee 0x3640e98a8102ee) (w 0x136c43540d98016 0x5a639f816882ef 0x36642780d916e5 0x2b120e4ca1d0099)))) (q (q (q (w 0xe3437a8a5b0a0e 0xc13f861b0e7e 0x7240e8c00d0d3a 0x25c473800d0d3a) (w 0x2c94629409783a2 0x1ddc0cb87f909d6 0xc29c805f1866 0x3434e86c3186e)) (q (w 0x2d64671863b0393 0x3434e86c30e0e 0x2c07a898683a3 0x3d6006869d0006) (w 0x245c46e86db159d 0xbb417881a511c6 0x1a74001800b01ea 0x29440440f5801a))) (q (q (w 0x236c2c040a583e6 0x5dc56a85af0fb6 0x74e61a80f4834b 0x82c404842d0cdd) (w 0x18b41278b4d0232 0x3434e86c30e0e 0xc3fd8d170206 0x1a7436187070c5a)) (q (w 0x93c10541eb801a 0x4940bf81711012 0x52414782be82ff 0x52634682cb0b5a) (w 0x28240a4889f057d 0x1441ae81f31012 0x93c40d82be8293 0x72c0bf81490412))))) (q (q (q (q (w 0x7440f587fb1a2e 0x145431681d317f2 0xcf40708b590e0e 0x3434e80030d7a) (w 0x15c20a4c6c301ea 0x31345928a170dd2 0x287c1db417f8b96 0x20040378489086e)) (q (w 0x1f144ba842702fe 0x3b4583802706ba 0x25c001805f01ce 0x1a7401786c3186e) (w 0xc3c1a084bd001a 0xcf407081490622 0x72c07a800d0d7a 0x13407a8007032a))) (q (q (w 0xee2017c00d0d3a 0x9c01c8975084e 0xd045b988410e1a 0x9dc0018307067e) (w 0x1f142e5835d01ea 0x17e006869d012e 0x15540908c07076d 0x79411386710ab2)) (q (w 0x25d40e48427013a 0x6942bd836913f6 0x17c5ac87070c5a 0x172c6a2823b0bea) (w 0xe1c202835d0f8a 0x141404b844701c2 0x72c6a187df0006 0x1b0c61b84d3170e)))) (q (q (q (w 0x11ca02fc00d0d3a 0xc1c5b98ba707aa 0x1a74001850509f2 0x9c6db406f801a) (w 0x155440083b708ee 0x9041a186710a46 0x72421381e5044e 0x15ec1b489fb12ea)) (q (w 0x1c1c28a862d034a 0x8ec2fa806f16b2 0xd743e285cb1a8a 0x4740818387080a) (w 0x1b0c5c38c3700be 0xc2828097088e 0x1a742698d430fbe 0x47c5a64027801a))) (q (q (w 0x9c52f8259041a 0x13407a802f000e 0x8aa013c00d0d3a 0x34ac16683d5040a) (w 0xf5407982be805f 0x81402882d50dca 0x7440d9405f84ee 0x49c0a5809d068a)) (q (w 0xc1c383805f024a 0x1f141a885cb005e 0x2c19e80e1080a 0x25c34e80030d7a) (w 0x1b0c0e580f504ee 0x342f68b8709a6 0x17e08c8b4c805f 0x16bc04180a30135))))))) (q (q (q (q (q (q (w 0x1a1c34285670aca 0x10b450c406f986e 0x7cc404844d1412 0x17c03782070afa) (w 0x14e400583110682 0x3d4006869d0006 0x25c3e280f90bda 0xf54127840506a2)) (q (w 0x40c30a8623020a 0x20e052820680df 0x16a42d281f312f5 0x2740e887fb040e) (w 0x1c1c316805f0106 0x172c6a2824f00de 0x1f141ea840506ba 0x13ac01781050206))) (q (q (w 0x1b0c5c384d309b6 0x25c006869d0006 0x188c30a85ed01ea 0x65407a402f8396) (w 0x1340138007005e 0x3422013c00d0d3a 0x32742be402f8dc6 0x1360bb85af0b02)) (q (w 0xbcc47380271045 0x17e37180d0804f 0x29a2013c027000d 0xc00583550e7e) (w 0x208c013800d0d3a 0x232037cc49004f 0x1bc00340838086 0x2c0b48a6880df)))) (q (q (q (w 0x3434e800300de 0x25e1f68d14811b 0x26e283873f0dea 0x254c16c808d11ed) (w 0xc013806f0136 0x208c005800d0d3a 0xc08581908007 0x57407a8277050e)) (q (w 0x16bc2c040038006 0x1be35a8bc4804f 0x26e5b9808d869a 0xc1c0018c4704ee) (w 0x2dca051c00315fe 0x1ad45b940a58342 0x20e129808281a3 0x2bfa051c0a31891))) (q (q (w 0x28c48340f38006 0x3d6097854e8147 0x214207cc1390169 0xbbc051411988d2) (w 0x337437840a3800e 0x68c0eb411d9a9a 0x2984500411f8b8e 0x49e21a84508243)) (q (w 0x14d20a4c7291765 0x306a0a5c5eb0442 0x179c60d415d8026 0x1bc41fc8d4d0dde) (w 0x7e450341698e36 0x170c3ca88d082ef 0xc1c04d417f8ba2 0x28c68e80031606))))) (q (q (q (q (w 0x15242f78bce8137 0xc6c20d8add0f86 0x241a0c8c34115da 0x18b44a0409b8136) (w 0x15220cac6610a8e 0xc1c05241a18836 0x9f44b386b30972 0xc0518b030136)) (q (w 0x9e404640a59002 0x1c9c546408d9606 0x174c65e865e834b 0x64402c821b03d2) (w 0x4843788729125e 0x30c449881a5126a 0x28c581892911be 0x10cc07c81190006))) (q (q (w 0xd5c16b82eb067e 0x2c9426980e1088e 0x2cc0458a71001e 0x23452d40598136) (w 0xb5c4ca8b4300b2 0x29400180a3060e 0x2a9202cc3410136 0xe7c37884d30a8a)) (q (w 0x1c7428a809b0682 0xc1c0518b030e4a 0x16600180591a0a 0x3ca046c27902d1) (w 0xa5c413405980b2 0x28e64b8c288137 0xee2052cb530ff5 0x2e543fd40438086)))) (q (q (q (w 0x134c5a3800481f3 0x2c8420a85c5128e 0x160b280031606 0x23208cc4df0811) (w 0x15fa046c6b50666 0xac448341219916 0x30242894169932a 0x1c940468b728323)) (q (w 0xb5c52d80031606 0x5a60f3899502d2 0x9dc60d811b00bd 0x13f43778d4f1a0a) (w 0x1c940018b030de2 0x17e48381e7132a 0x2a940b28af11a29 0x17c52d82d914be))) (q (q (w 0x2a84377816900b2 0x26540018b030e4a 0x23415d405f83ce 0x17c13e82d714b6) (w 0x1c940b4833d01c2 0x79c4ca80031606 0x353c397819080bf 0x23613b87250de2)) (q (w 0x79c4ca8725074d 0x2a7208dc0e1088e 0x384046811b0956 0x2c0c4ca805f088e) (w 0xff2046c00303ce 0x2345d685130986 0x1bc46a78d05088e 0x79c58189950e4a)))))) (q (q (q (q (q (w 0xaea046c05f0006 0x116c28983f90666 0x111c19e80e1011a 0x1bc46a78d0502d2) (w 0x79c58189950e4a 0x2b32046c05f0006 0xafa02fc08d00be 0x3840108023098a)) (q (w 0x23602f86bd067a 0x5b404680d11789 0x214a046c90704ee 0x34b404640d188fe) (w 0x1134013408d881a 0x232013c4df09aa 0x23600382dd1a32 0x2c0c1a6827900dd))) (q (q (w 0x9e41998003011a 0x25c377411b96e6 0x65c14440978e4e 0xc58185d70c32) (w 0x25c53441698f56 0xc046811b1606 0x64614b88bc812f 0x1bb4368818f058d)) (q (w 0x1dac09980cb05a6 0x3c01f87bf0ece 0x1bcc00285ed1982 0x306c29284fd11a2) (w 0x39c0768c0d02d2 0xc581801300b2 0x6c441288c1118e 0x32e07084bc800b)))) (q (q (q (w 0x3c1b480a30df9 0x9c4292845311a2 0x1460d868904e6 0x8cc06580ed02d2) (w 0x20941a2818d0362 0xa5c009817f1182 0xfb4552819111ce 0x16419e809715e2)) (q (w 0x46c581805f0d7a 0x2dcc13a827d0d6a 0x2f64001808d0292 0xe001808d0292) (w 0xc61d811b14b5 0xe079811b159a 0x1192002c1ad1955 0x125c55240598d1e))) (q (q (w 0xc41b383ac80bf 0x2360978da08063 0x42204bc1a703bd 0x16c43fd40a38882) (w 0xe447740cb8f8a 0x2e40138a3881e7 0xda42e48b11014e 0x24e049868a8237)) (q (w 0x1c14385821118e5 0x47e11c811e8267 0x148a0a4c48118ed 0x5a61c5846d074a) (w 0xc7a0bfc5c31aa5 0x10020c6c06d03e6 0x1f2c3f3418f8c5e 0x65e362836a8323))))) (q (q (q (q (w 0x168a024c0490b01 0x7d20d8c6370376 0x1f343d041b38d4a 0x1a3c60d41c986ea) (w 0x74e1ea821483a3 0x20ec41782ef10d1 0x79e36a8ab483cb 0x10e460f836500e9)) (q (w 0x1b3c34541e98876 0x2caa0f5c08b04d6 0x10841fb41f58996 0x152403f81de8413) (w 0xdda03fc1630066 0x13220ffc1fd03fe 0x846237846d019a 0x151210ac18d0249))) (q (q (w 0x1804559414f829e 0x1b1c26b86ea8443 0x7cc08b820a8457 0x29fa036c06d031a) (w 0x138c0a7418d8206 0x82e00287da829f 0x1bc2120c0051821 0x90452b424f8e56)) (q (w 0x17e466242418ebe 0x17e45aa84e104a7 0x186451b425989c2 0x914331427182ba) (w 0x9e416742738836 0x1e4321427f863a 0xc9c28089ae80f3 0x217c3168d8e8513)))) (q (q (q (w 0x940118c150e0a 0xa840df84ac8517 0x213c001883b063a 0x9e407080230042) (w 0x2d6c0b18546837f 0x85c36586cd062e 0xc64571828b019e 0x20fc42480150366)) (q (w 0x146c35c87fb0d36 0x1a442384c510da 0x84011806700c6 0x33e41986bb10a6) (w 0x2bcc3788d5d15dd 0x6ce34680670e82 0x142c17c89b911cd 0x239c15389b8851f))) (q (q (w 0x208c579828f05f2 0x218c0d988690832 0x209c41785bf019e 0x1a3419e829d052a) (w 0x1abc43286b90ff6 0x211c262886d0a36 0x8c033806300d2 0x20cc35d88530042)) (q (w 0xa3e69481e48367 0x256c43482f51046 0x133440681f68523 0xb3c51d84d30de6) (w 0x21b4346827900d2 0x1abc0108023098a 0x256c0b286bb10a6 0x20341ea429b954a)))))))) (q (q (q (q (q (q (q (w 0x1334175882a854b 0xa42153ca3b09a6 0x6fc25881b30536 0x19c0318069108e) (w 0x20cc35d86af154a 0x59415341b381c2 0x6fe4368aa512b6 0x1bbc6a684c70549)) (q (w 0x33c43187410de2 0xcf414e88270b7e 0x211c2628279037e 0x8c033806300d2) (w 0x1ae43fd868d0042 0x1aec42986af10ca 0xa6a067caa51066 0x211c067882f052a))) (q (q (w 0x20cc033806300d2 0x5942698a3a819f 0xa54689895b08c2 0x26bc35d88530d1e) (w 0x6fe031806900ce 0x20d41b6819d03d1 0x216c06581690aca 0xdec1c08361108a)) (q (w 0xf546aa83d70a16 0x239c5d388411a56 0x208c0df882f05f2 0x34cc20c89af0c76) (w 0x21a436180e319ce 0x212400a81b3019e 0x1a6c3478279107e 0x1abc43286b90ff6)))) (q (q (q (w 0x13144368aa50a36 0x19c0318069108e 0x1aec42980210046 0xa7c02040cb9066) (w 0x211c26280cb103e 0x8c033806300d2 0x32e419869b0042 0x15cc431813503c9)) (q (w 0x309442780d90016 0x256c41782ed1046 0x21b440f829f0532 0x33e0108023098a) (w 0x34ac40688fd07a9 0x7940348a37059e 0x1a40338003135e 0x20bc3ff895b00c6))) (q (q (w 0x28fc43140e392b6 0x21a43798acf0bda 0x239c6678aef05ea 0x16fc033882305e2) (w 0x21141b080f2826b 0x326c689849508ca 0x209c2df81350a02 0xc4d780e3052e)) (q (w 0x1a4033806312b6 0x8c262886d04f2 0x1fec346868f0042 0x1abc43280cf0d72) (w 0x148a071c6bb10a6 0x305401b81b1031e 0x21a43a586c310c6 0x102c1ec8d690abe))))) (q (q (q (q (w 0xe2c01c83ab0752 0xde0c0883f002a 0x239c2f682091371 0x5431a82f908fa) (w 0x21143468af3067a 0x20bc4bc8537006e 0xa7441385bf052a 0x33c357886501c6)) (q (w 0x1fec35d88530196 0x21b4361869b0d72 0x18c0348847098a 0x20cc010802300ce) (w 0x3ce3a581ee802b 0x26e209ac74306a9 0x3254473885b06fa 0x3cc431801505f2))) (q (q (w 0x20bc4368037108a 0x214c067869b052a 0x219414e88270b7e 0x2bcc35c87fb0d5e) (w 0x25e429b81810d1a 0x1aec0108023098a 0x20cc071813510d2 0x18c03488470196)) (q (w 0x4d4434828900ce 0x38c14a882f067a 0x18c03488470196 0x210200ac83300ce) (w 0x21a43a186f115de 0x20bc00a882305f6 0x211c06580e3052a 0x1a34033806300d2)))) (q (q (q (w 0x1cfc1c640159066 0xc00580d910c6 0xbc44154037909e 0x20cc14680148197) (w 0x26bc373828e802b 0xa4c18e895b0006 0x19c13c80210046 0xbd4411806300d2)) (q (w 0xa4c18e895b1502 0x33e010802304f2 0x1b9c067829903c9 0x8c13c8293063a) (w 0x5ec55540cf8042 0x20bc24c82ed1046 0x7c0208299006e 0xc744ad800d0d3a))) (q (q (w 0x131443682790526 0xb0200fc0210046 0x26bc35e81cb1a52 0x19c4ad8a810006) (w 0x66201bc06300d2 0x134416a8551040a 0x239c1388441020a 0xdc04d882f05d6)) (q (w 0x3574262886d001a 0xc4d7850d0de6 0xc744ad801f1502 0x9e401080230526) (w 0x1b6c031806900ce 0x15fa01bc0cf10d2 0x345c3fd85b103f6 0x20ac42d867f068a)))))) (q (q (q (q (q (w 0x133406a8ab102ca 0x1af41838037154a 0x1314436800d10a6 0x143437982250bda) (w 0xc4d78d5d0db6 0xc744ad801f1502 0x9e401080230526 0x21a4031806900ce)) (q (w 0x1ac3fd4037819e 0x188468b885b1056 0x1a842f682250c36 0xbc06540d59b06) (w 0x2bbc27d85091836 0x26c578886301aa 0x208c1768159105e 0x2a0400189af006e))) (q (q (w 0x33c43486db003e 0xc1c034806700c6 0x9e4149831d12b6 0xb52017c0210046) (w 0xf4c26084cd03ee 0x120423f89bf080e 0xc4d78a49087e 0x9436d801f1502)) (q (w 0x1af4034806700c6 0xa4c18e895b001a 0x8c262886d04f2 0x11fa00fc02f0042) (w 0xc4d7843f16f2 0x21a40f282991502 0x3434e802f003e 0xa4c183831d12b6)))) (q (q (q (w 0x9e4262886d002a 0x940118021108e 0x20cc034806700c6 0x26bc2228820802b) (w 0x2a0414a895b0006 0x1a403380630532 0xb8c417401f9066 0x54434801f005f)) (q (w 0xde2228ac4803f 0x259a065c2951065 0x5416188330132 0xdc16040cf92b6) (w 0x1af44ad80151066 0xa644b34037819e 0x541618833006e 0x259a01bc1cb12b6))) (q (q (w 0xb0c41980370136 0x20ba01bc95b002a 0xc40f829905ae 0x544198037109e) (w 0x5e4411403792b6 0x146c34b80d08137 0x1d0c1a48aa50526 0x145401280230042)) (q (w 0x1b6431383d48043 0x143452686f518e2 0x8c010828a8047 0x22c2868d1110c6) (w 0x33d436b83d48047 0x218c14580210dde 0x216c31285250bba 0x2a040598285034e))))) (q (q (q (q (w 0x22c14e829f104e 0xf52010c023109e 0x4c3788d0709fa 0x239c01088228027) (w 0x20cc36782df05c2 0x32c417826b003e 0x20aa010c015006e 0x32c417801305be)) (q (w 0x7c39586d5002a 0x4e010803715fe 0x20bc00982e11045 0x4e00a80370196) (w 0x208c1708295105d 0x218a00fc833002a 0xf5428d86130516 0x353428384fd154a))) (q (q (w 0x1a6c34686ef0de2 0x21b436786bb10a6 0x5441980130d6a 0x218c28d828a8043) (w 0x843a18741154a 0x1b3c35d88530d36 0x20cc00986b510da 0xba009c01f002a)) (q (w 0x4c4348015052a 0xb5c4ad40139066 0x8600a8013003f 0xb6c4d784451045) (w 0x20bc14c8a810006 0x4c4ad80630042 0x20cc034801500ce 0x5609188228027)))) (q (q (q (w 0x992010cb4508c1 0x170c3304023815e 0xbe3dc82fe804b 0xaf201bc4db024d) (w 0xd52031c34f04ae 0xc54040678e52 0x1a624d884f094e 0x1fea065c593072d)) (q (w 0x16943fd40cf8c8e 0x3562d387fa81a3 0x1fea071c6b70ff5 0x19243fd40f38d62) (w 0x48e1c987fa820b 0x1fea09aca850ff5 0x19143fd415995ea 0x5e65b587fa82d3))) (q (q (w 0x1fea0bdcb5f0ff5 0x15bc3fd4199971e 0x6fe2c9833a8367 0x320a5c5930295) (w 0x34942c841e58d3a 0x7de0068afe83df 0xc2102c2fb120d 0x1e7401682d3081e)) (q (w 0x168c2b680cd037a 0x70c0c7830f08e2 0xe2c2da86350a42 0x10e21580428063) (w 0x13340c7c52716e5 0x1af429c82eb11ce 0x213c373832306be 0x6f6009895b0006))))))) (q (q (q (q (q (q (w 0x18ac599818902b9 0xf2c1e783d10f8a 0x197a0e1c01314d2 0x18d401882098472) (w 0x2904312818911ce 0x173c5b984b90386 0x29a44008aff12ea 0x1cfc0a48067092a)) (q (w 0x1bcc2f681bd154a 0x208c1918cdb1aba 0x1c44202835106b6 0xc427808b06be) (w 0x4c3738cc712b6 0x259c483895b05da 0x1b54127803192b6 0x19c0f3899480cf))) (q (q (w 0x20446898ac480cf 0x93c4ad8003109e 0x4c52d86d500ce 0x126427981d280cf) (w 0x63c52d41bd8a72 0xb746778a288387 0xc42782f51046 0x896003819f000e)) (q (w 0xa1c04e845d0f35 0xb6c28a880119de 0x366c0b285451476 0xc427835d09e6) (w 0x2ccc0c48b72849f 0x12543e2880112ea 0x13345198d150292 0x296c47383fd1b06)))) (q (q (q (w 0x344c41182db05e2 0xd7c1ad8cdb1022 0xc42786f7067a 0x134c12741498026) (w 0x1af411280310292 0xb6c0e14031867a 0xc427835f1b36 0x63c03341498026)) (q (w 0x63e0098aff06be 0xc40c7814915fd 0x1c698819e8063 0x20820a4c2dd0062) (w 0x241c00181491a26 0x264483414985de 0x2665b9814905de 0xff4677826100cd))) (q (q (w 0x31646828003109e 0x2bfc1af8099000e 0x19e00986bd001a 0x19c5b9852712cd) (w 0xd7c35e800d15fe 0xc44ca40678026 0xc604c800700ce 0x36400585731b31)) (q (w 0xf3c1e881bd109e 0x1bdc02083cb06b6 0xcf40188a8103ca 0x2b0440840678026) (w 0x4c22388230646 0x2a0437382ed0133 0x347403741498062 0x241a037c01316e6))))) (q (q (q (q (w 0x1b9c04c8149017e 0x315a04cc0311502 0x120c23a40bf8156 0x147c09885448293) (w 0x6600c8596831f 0xc820dec0131009 0x4c12a41c38026 0x93e00983ce844b)) (q (w 0xc9212ac0131585 0x4c06342618026 0x99600983ca818f 0xd7a126c0130499) (w 0x4c1e842718026 0xa26009835a850f 0x942145c0131669 0x4c4db42518026))) (q (q (w 0xa3e00985c0851b 0x41a148c0131021 0x4c4f341078026 0x20e00980828537) (w 0x25fa152c01314e9 0x4c10a42a78026 0x4e009806c842b 0x772036c1890525)) (q (w 0xd3a158c1db03f6 0x36e06d81430276 0x1bca09dc1131671 0x13cc350414389e6) (w 0x3fe27980fe8577 0x10fc09180e3190d 0xb062418134857f 0xa2c10181030429)))) (q (q (q (w 0x64420e4203849a 0x11920c8c3d906ea 0x91c12542158512 0x182a03dc07b0f5e) (w 0xc44ad420b8416 0x22c02082479502 0x9365848aa48083 0x1a4c36b86d901fd)) (q (w 0x1c9c39f804081ff 0xb1e24a8aa48083 0x2a92165c7431549 0x1cdc55241818302) (w 0xb663a48aa485ab 0x2a9216dc7291549 0x126455242dd8e7e 0xc362a58aa485e3))) (q (q (w 0x2a9218dc5071549 0x140c552431f8a02 0xc962828aa48643 0x2a92198c52d1549) (w 0x14bc552433b8a56 0xd362a68aa48693 0x2a921aac4271549 0x10b455243598852)) (q (w 0xd7e2128aa486b7 0x2a921b2c5531549 0x128c55243678aae 0xde62448aa486d7) (w 0x2a921bdc48d1549 0x614552437d8902 0xdfe27a8aa4830b 0x2a921c0c4f71549)))))) (q (q (q (q (q (w 0x14a4552438389f2 0x5d60ba8aa4870f 0x2a920b9c1731549 0x61c552417182e2) (w 0x60e0c18aa4830f 0x2a921c4c5631549 0x1574552438d8ab6 0xe5e2b08aa48727)) (q (w 0x101a1ccc5390a65 0x14e4201439d8a72 0xe8e29c8750873f 0x12b21d2c5390a25) (w 0x14e43a743a78a72 0x1063a080408753 0x20a07fc2c701fd 0x16ec0d8406580ca))) (q (q (w 0x6c63538d8c8107 0x46a1d5c71107e1 0x3fc014411b8e22 0xec61aa8674875f) (w 0xe321dbc28908cd 0x522044c3930112 0x133c08441498246 0xefe033895a8777)) (q (w 0xa121e1c00d12b5 0x1c443af43cb84d6 0xf4638887da879f 0x1821eac7110ee1) (w 0x1c443b940618e22 0xf6e388876287af 0xb21f4c7110fc1 0x1c443ae402d8e22)))) (q (q (q (w 0xfbe388875487db 0x1bb21e4c7110791 0x1c4427843f18e22 0xfe638887c087ef) (w 0xc2a1fec71114ad 0x1c443bd430b8e22 0x10063888a1687ff 0x31d2201c711183d)) (q (w 0x1c445e744078e22 0x10363888cbc8813 0x16ba18bc711062d 0x1c44639440f8e22) (w 0x106638887c68827 0x132210c7111421 0x1c44013404d8e22 0x108e3888bec804f))) (q (q (w 0x3062099c7110265 0x1c4455b44258e22 0x7a638881e8884f 0x1ea120c7110481) (w 0x1c44105407b8e22 0x241ef804e8417 0x13e60e803e8013 0xdd61ba87cb07a1)) (q (w 0x526071843f0291 0x9d613a81890d31 0x19f21c1c3831045 0x203c32043df8c22) (w 0xef61aa83bc8853 0x2742216c6070ca1 0x10c62fc86eb0cfe 0x10ce0ba81870379))))) (q (q (q (q (w 0x2db20f2c1e516b1 0x18a221cc0e30246 0x3421e6c3cd07a6 0xe840c843d3872a) (w 0x16143318077001e 0x17f40d1823903be 0xfac1cb41918b86 0x1041d143eb8726)) (q (w 0x10ee0d48bb48747 0x107a161c2c30b3d 0x146c07744418082 0x774158824a81df) (w 0x1f603e85428497 0xac633f859517e9 0x3be28d80ef0251 0x1512094c5d90c81))) (q (q (w 0x7cc473407d80fa 0x11161ae80d083e7 0x177c1c787d307a1 0xac637d868b0562) (w 0x2fd43e886cb0059 0x254a158c2b1071e 0x116645788f70406 0xe2222dcc0f07d1)) (q (w 0xeda22ec2c706aa 0x64c377446185e2 0x111c06c857305d6 0xccc69541938006) (w 0x111c04a8b0288c7 0x5cc0de40958006 0x2c0c941738306 0xdac1de400b8746)))) (q (q (q (w 0xb6c3784045808a 0x19621580648307 0x145438c862d0b39 0x17c35f41938a2e) (w 0x338c164870a85b7 0xb2631f81bb061e 0xb1c16e83550719 0xe3628a851b09e6)) (q (w 0xf4a0dfc333037d 0x14421d1c2c706fa 0x1d402643bd8baa 0xf4e342843700eb) (w 0x65c375860507d1 0x11c616586f488df 0x110a0c1c31b0305 0x3fe34980ff054a))) (q (q (w 0x68206cc00301b1 0x18b43fa41a182ce 0x7a634281e88887 0x50626581410731) (w 0x103a1ccc2cb075d 0x284090857f09ca 0x2cc69c41218506 0xb7c48343af881a)) (q (w 0x143414844738182 0x6ac2c240c18182 0x11d6143862a8523 0x296a221c443069d) (w 0x304427447785be 0x1d0423a8a368183 0x11f623b890688eb 0x239c15284750db6))))))))) (q (q (q (q (q (q (q (q (w 0x856349821488eb 0x2b6a148c5c30521 0x11d4427423f847e 0x3064ad80c104ca) (w 0x293410a847314b5 0x143447380c11aba 0xa7446240c1909e 0x10d42104473924e)) (q (w 0x113a23ac44f086e 0x7ec328448189aa 0x12d42a341fb83fa 0x31ba242cced082e) (w 0x182401644898a32 0xd8465b448b8bee 0x123e6cd86f0891b 0x124e03e8d330bb5))) (q (q (w 0x64a24ac335059d 0x17342b2838b0d4e 0xe2e12e88e68327 0x125e699807d07ad) (w 0x126626b8d3f0455 0x3224385812f0265 0xddc32c8d41048a 0x105401c83ad0af6)) (q (w 0x17ec2f785d10d3a 0x1a04158846c825f 0x2fd4244870b0d06 0x5cc1cb41338a36) (w 0x2d628e80b482e7 0x1c158c31b1045 0x126e1748a5a875b 0xafa16cc2d905b5)))) (q (q (q (w 0x4c06342db8906 0xc9c46482030bda 0x2eec61c80828027 0x146c28f83ff0ad6) (w 0x18d420a841b0822 0x2d461f40838b76 0x1b2c209859d005a 0x1c140dd867f0d02)) (q (w 0x122404183190e16 0x18d420a841b0822 0xd540b940838b76 0x5ce34f88b6818f) (w 0x239a101c61d11cd 0x2d9411d43199862 0x17f455943ff86de 0xf5c6b98b4a8827))) (q (q (w 0x26d220dc767007a 0x8e4633449f8172 0x9741fa8d108943 0xf6c3f4425d8c4e) (w 0x87e10f89f887eb 0x2bfa251c6b315fd 0x1b2c3ee43318662 0x1d6c16280fc894b)) (q (w 0x1e1c008810d0122 0x1f42a283cf0f92 0x125c60684811972 0x1c1431c8599031e) (w 0x146436683c10d3a 0xa8c45f4011886a 0x239a07ec9210123 0xa745b9410d840e))))) (q (q (q (q (w 0xb160568b24840f 0xe4a1e0c3730841 0xcc11b43cf86f6 0x13845ce8abe846f) (w 0x96e12d88e6894f 0x239a106c20d11cd 0x95c473405380a6 0x12a60fc862a84af)) (q (w 0x239a255c61911cd 0x2a2c473405180a2 0xae01588e6895b 0x239a258cb5711cd) (w 0x344447344b3974e 0xa2e14588e6897b 0x30f225fcc0511cd 0xcbc47344c383f2))) (q (q (w 0xa3614688e6865f 0x239a262cd0b11cd 0x694473429b8536 0x5760ae88e6834b) (w 0x239a031c06311cd 0x107c47344c79a0e 0x110622088e6883f 0x30210ec21d11cd)) (q (w 0x4c47340c183f2 0x7e612e88e68027 0x131a0fbc6bd03ed 0xc4540425d8dae) (w 0x9c2b484748063 0x161458885810bf6 0x33f43e240279822 0x20e414e882488eb)))) (q (q (q (w 0x2ff412344c79062 0x2ff4034895a8993 0xc4e640699522 0x2cbc42744cb911e) (w 0x133626486a90e5a 0x2ff44ad82eb102d 0x97e12f89da899f 0x236200fcbfd003d)) (q (w 0x1cb40ea89ab0326 0x1f145fe895b0d52 0x7c52d86e1099e 0x11a41ca80a5099a) (w 0x97a00fc16b00d2 0x256c396801f03aa 0x131200fc4c917fa 0x256c00f86d505d6))) (q (q (w 0xacc483401f97fa 0x7e0fb84c9003e 0x2ffa034c99b109d 0xbe4483401f803e) (w 0x5ae5c98906814b 0x27e066809f01cd 0x297a066c7ed077d 0x33458141938552)) (q (w 0xc5a0eaca970dde 0x7de1f385191a66 0x10f212fc01f1329 0xb424b820b174a) (w 0xf44425808b031e 0x86c03e83168417 0x82c1f385190912 0x1baa105c08b031e)))))) (q (q (q (q (q (w 0xace1428c611b3a 0x17ec203808d07f9 0x2b2c12281cd0bde 0x20c24481bb004a) (w 0x16c434f863519a6 0xbfc3de83e88107 0x2f743038c8a811b 0x73621f82c08377)) (q (w 0x2eea160c69d1855 0x10cc25f43958592 0x1e40e043e990fe 0x47c4fd8af70ae2) (w 0x107203cc5fd0346 0x208a0ecc1d900ee 0x6a41e941818302 0xf4e27084a7089e))) (q (q (w 0x208a18fc31f1045 0x2b72060c2f70182 0xec0b38485084a 0x67400282d30ece) (w 0xda408d8b3b08f6 0x1244083403b8b86 0x30617580c0820f 0x58e0b1807701d9)) (q (w 0x208a0b3c01f14d1 0x34cc2144407954e 0x6ce0d9892c8853 0x2314465803b11ad) (w 0x23044128a6911a2 0x113e16586a08077 0x11a64818d6512dd 0xa240d381ef0f89)))) (q (q (q (w 0x11ee5b4890683df 0x112242c61b0f89 0x1160188a5f06ba 0x25d404c85b3109d) (w 0x2a5c2f6806b008a 0x1164ad80f9090a 0x1b5402282dd0ddd 0x11ec40040459496)) (q (w 0x1b9c26983ad109e 0x3e617088bc8133 0x1b5417b806f120d 0x11454b86e7075a) (w 0x1be5df80c0808b 0xb7436a80450de1 0x13cc17881d2808b 0x11ee14e8a5e83a7))) (q (q (w 0x25d41aa836b0769 0x2a5c2f681ab0bc6 0xa241ae865503c6 0x74e30f81d3109e) (w 0x74c242c7ed120d 0x297c154890683a7 0x17b4570806b0356 0x125e32a81e3152e)) (q (w 0xa5465d806f120d 0x17b40698a5f0346 0xd7432a81e3152e 0x2a0424b8b7300df) (w 0x2b458641d383a6 0xeb4279884f0f8a 0x1b9c37a85dd09a6 0xb7413183b112ea))))) (q (q (q (q (w 0x297c0e982b51502 0x129e279884e892f 0x1bd2262c0b30275 0xb7437382f7075a) (w 0x30c54044c983a6 0x1f140d384c5099b 0x132425e82a5094e 0x125e24b81d305ba)) (q (w 0x2e7a253c1d5120d 0x241c15586ef018a 0x1bd416e831b09e6 0x265416e81d3092e) (w 0x98c1d840c5803e 0xdbc1b983f883a7 0xb7408a43b186d2 0x74c4ba40c5818a))) (q (q (w 0x19542de85b103c6 0x2dca08ac0c505ba 0x45608a835d01a6 0x1f1408a80b10189) (w 0xefc00f8995054a 0x2bfa022c04515fe 0x93c02240b1877e 0x31606c884e808b)) (q (w 0x18a06cc387079d 0x26aa08ac1f30866 0x1b0c5fa41d3808a 0x78e0f1821e85bb) (w 0xe5a10fc42b04cd 0x1b2133c379070e 0xc7408e4379836a 0x208a08ec6db04f2)))) (q (q (q (w 0x135400840138026 0x1b0c17d80128023 0x6c0ed4013867a 0x102c5be4387802e) (w 0x1454064854701d6 0x10fc0a48123026a 0x1ccc57f40eb8906 0x4d665985808247)) (q (w 0xf3e1ec83dd0b09 0x6321ecc1f30929 0x2bfa0c6c1bd04aa 0x2e04a833d0016) (w 0x6361ec84b10319 0x24fc04e84d30519 0x297a12acc4d0fbe 0x654121828d8546))) (q (q (w 0x6521ecc6b50666 0x6561218af1060e 0xf640ca82a31179 0x14f429d84550b86) (w 0x1ad4540809509a6 0x213c35e800b0006 0x10d425d883c832b 0xf661eb83fd05a6)) (q (w 0x94316842f14b5 0x9628a85490686 0x22c12083c707b1 0x12440df81988483) (w 0xec466896b01ae 0x147409c82a315e2 0x1ad454080950a2a 0x1af4483800b16e6))))))) (q (q (q (q (q (q (w 0xee32a884f0006 0x25413c846302b9 0x296c427800b0d6a 0x85c391813f0c9a) (w 0x8cc1a283070436 0x1454451803b0482 0x22c3b081a104aa 0x104429f85c30ae6)) (q (w 0xbb44118195004a 0x2dcc00186b51502 0xb5c04a86bd0016 0x1142012c84f120e) (w 0x213c01286890502 0x241c16b8b73032a 0xccc2598cdc804b 0x11542878a5b04f2))) (q (q (w 0x1ad404a82d7004a 0x208c35e800b16e6 0x96427890705da 0x9201dc2a30425) (w 0x2dcc540803b05d6 0x964278003120e 0x29a402081c50e39 0x2c5b986b5004a)) (q (w 0x145442786bd012a 0x67c003890705ae 0x25c24f803c804b 0x1d9c1518a5f0486) (w 0x54422a85c307e2 0x135402b80031502 0x29a464480950632 0x2c2a284d3034a)))) (q (q (q (w 0x55442782eb0d7a 0xa8c0af84548083 0x5542a284d30082 0x213c0018a81012a) (w 0xc224404185d6 0x7bc52f4057909e 0x241c4c3805705d6 0x30340db83fa80af)) (q (w 0x1dac1f883d50812 0x127c01e841b0eca 0x90c0eb80971952 0xf42045cc110006) (w 0x30341428b110af2 0x46c045828c8273 0x115453485c30076 0x9540208095034a))) (q (q (w 0x2c0018a8105ae 0xbb441182eb0d7a 0x6dc1ea408b909e 0xf43b3876505a6) (w 0x174412181d703be 0xee001803b082a 0x29a468a829b14b5 0x2e41518a5f0076)) (q (w 0x1f42a187611672 0xb5c12a808b09a6 0x2a04175804100ae 0x9417688230006) (w 0x241c4c3800b012a 0x632001c84f0d7a 0xc5b9400b8972 0x27ec18987068007))))) (q (q (q (q (w 0x60a012c6cf0d3a 0x1b6c0f389950006 0xbb44118d2d14b6 0x265201dc27d05ae) (w 0xc6c001827118b2 0x34b452d84b90076 0x9f416b82ed1046 0xc8c05e800a8007)) (q (w 0x296c36d82ef0006 0xbac16b82ed1046 0x34b419e80b11a5a 0xcec57f40038062) (w 0xee12f89f68017 0xf637880290131 0x2482020c04514d1 0x2202bc8ff05d6))) (q (q (w 0x15cc0f1400980e2 0x22e361870680e3 0x13a04ac38b08b1 0x17f4148404f801e) (w 0x2c621a84808133 0x128205ec36b018d 0x171c20940c78b8e 0x5561a98374827f)) (q (w 0x8220aec4eb07fd 0x1a74382415f8ba2 0x6365b182108307 0x2bfa0cac1a70565) (w 0x1b7457f41998d6a 0x3ce0798afe833f 0x2bfa0d0c73115fd 0xccc57f41a58e6a)))) (q (q (q (w 0x6fe38b8afe836f 0x2bfa067c0cf15fd 0x1c4c57f41c58c96 0x78e38a8afe83bf) (w 0x2bfa0f3c32915fd 0xcb457f41ef8656 0x84619b8afe8413 0x2bfa109c33515fd)) (q (w 0xb5457f42178c9a 0x8ce1a48afe8437 0x2bfa120c71f15fd 0x1c7457f42438e36) (w 0xa4638c8afe84ab 0xe7214dc6f70a6d 0x1bdc1d442b38dee 0x45e08b882285ab))) (q (q (w 0x208a081c1031045 0x142c41142d78a1e 0x14e029882285d7 0x208a0bec17d1045) (w 0x5bc411405180a2 0xbb6192882282df 0x208a0b8c1711045 0x42c1d24125824a)) (q (w 0xc4e0e282428217 0xe4c04481710379 0x5c631682408113 0xc6605984191671) (w 0x8320a2c1450565 0x119a159c10d0bd2 0x90a18dcd79063e 0x4418541b7836e)))))) (q (q (q (q (q (w 0x172c2fe82391856 0x1d6a192c69d185e 0xc543f381310c06 0x2bec2b883cf083a) (w 0x2e0c11c811f027e 0x1a7411b8d450bfa 0x49208fc1a30b96 0xb5c37a412580a2)) (q (w 0x7e43a0861f05ee 0x834040839e8263 0x46c0d58a97095a 0xd441d58a5f04c6) (w 0x7c0988995080a 0xa943e280450e82 0x2064ba8907109e 0x44c586809d173d))) (q (q (w 0x68c0c941138dde 0x172408985ed0b0a 0x1f144ca897506d2 0x7c04081d5109e) (w 0x2e4a040c741054a 0x111c06041138db6 0x2e4c191411b8102 0x1b9c08d841f097a)) (q (w 0x241a040c7410102 0x60a040c081019a 0x120c3168801071a 0x1b0422f835d01a2) (w 0x1bc414486930d1a 0xb8448340cd84be 0x1b6c52d8b73052a 0x1d0404080cd1b36)))) (q (q (q (w 0x7340a2814881a3 0x9d408e816a8237 0x184c1388b730312 0x3346cd80d10dde) (w 0xed2066c0810e82 0xa7c06983a7021e 0x204022801f16e6 0x19a41a740d1819a)) (q (w 0x6f408583b902de 0x87c37a8261008e 0x2a0452f85cb00de 0x1143a0829f01a6) (w 0x4f41a74047820a 0x6f406d847f028e 0x71c0218263020e 0x5e40ac8105008e))) (q (q (w 0x9943e280d101c6 0x9c41ae8289132a 0x2043a0818b003e 0x352021c24f019a) (w 0x1112023c4c302ee 0x10c037c0cf01e6 0x33658e89fc8103 0x33e0cc81e704a9)) (q (w 0x902068c5cb0375 0x3144ad40d3838a 0x8240f781bc81ab 0x38e1bf884e81b7) (w 0x4163f68087048d 0x21fc1a680d30865 0x41e0cc81b681a7 0xbd4085c7f3120d))))) (q (q (q (q (w 0x10b2087c31f05f6 0x128c148411d8346 0x43c00341318662 0x2f34427410f808a) (w 0x213a0a2c5ed09a6 0x25d4087814506d2 0x5161798326821f 0x97c08780e900dd)) (q (w 0x51448340e98f8a 0x43e08280e90406 0x43c07183df109d 0x1c6074865500e2) (w 0x21412080db048d 0xed41dc830d06d6 0x48c1ae86730512 0x34a042c07106aa))) (q (q (w 0xc9a069c43303de 0xb1c1b5884f0062 0x1140038721120e 0x199c03883550246) (w 0x21d2071c085020a 0x134c193890f058a 0x246c5c0888e81d3 0x213c26980e913b6)) (q (w 0xd5423480d304ce 0xe0c1bf8045020a 0x1c407184c1017a 0x34e0918085038a) (w 0x2f406982f50995 0x38c260837f0706 0x48c0388085038a 0x134c5c34071808a)))) (q (q (q (w 0x1c038c0710bda 0xd9c3374085808a 0x6fa05ec0850cda 0xe5c33884c10536) (w 0xe146b640d3810a 0xc0c18f802081c7 0xa9c21c811a8043 0x19c00340e98906)) (q (w 0x43e2e18a6880cf 0x46e241828f057d 0x50a091c3bf000d 0xeda0a1c6d70956) (w 0x38c18d41459af2 0x6041b88d6c828f 0x24e20a4c31f06fa 0x7cc1674159853a))) (q (q (w 0x62e03c80c682f3 0x15120dbc33104a9 0x66412141bb82b6 0x32c09441bf83ce) (w 0x1842ed88130736 0x14543828d3300fa 0x63c21f8a4908f2 0x1f60c7849280c3)) (q (w 0x5e2065c10305a1 0x32a094cc470426 0x6f2065cc470422 0x14c6b6417982fa) (w 0x128c0a0405385d6 0x50662382410486 0xc7c69a82c701c5 0x4a2010c3030042)))))))) (q (q (q (q (q (q (q (w 0x52c07940e384ee 0x311c12082cf04aa 0x135c28c807c838f 0x1c433841cd8d86) (w 0x34c1c4407195be 0x7563a081d481a7 0x3620fcc0db069d 0x90a06cc381030a)) (q (w 0x8cc14541859742 0x2e8412a834f0407 0xc7c0a242119a0a 0xd640518c22843f) (w 0x28e18f812506be 0xc7c1788d79028d 0xb3408b810c828f 0x5f40b781bd03e6))) (q (q (w 0x7ce5d082ce822f 0xc4a120cd0505b1 0x4c2109cc470426 0x1b2404641318c5a) (w 0x1bac0cb836f0d8e 0xf8c03a408d9926 0x37a03ac685086e 0x37e1c980f70662)) (q (w 0x21c4ad8003120d 0x3de6238106810f 0x3622043c087048d 0x69c2e5813b0bda) (w 0x4ee0208006820f 0x6f2127c00b04a9 0x2652065c0cb0252 0xbcc4ad412982ce)))) (q (q (q (w 0x98e581803c84bf 0x99615c829f126d 0x21c132866b1119 0x2e84108806284cb) (w 0x2ec4108c21b188e 0x4241e6820c84cf 0xa841334109824a 0x265448380e10302)) (q (w 0x27f2132c08704ca 0xa5449b42678e8e 0x21c133826517d6 0xa2c05181f884cb) (w 0x8441c983890466 0xc7c10d82b900be 0x17e04381810042 0xe2400a83b301bd))) (q (q (w 0xbc46bc81470636 0xc7c04381810436 0x604010805f057a 0xbe43a34021810e) (w 0x241c132808700bf 0x81404387ed132a 0x37e15c80868147 0x2a046d2824d1355)) (q (w 0x241c05188d901be 0xab468280870436 0x80c0e340a3810e 0x38c21983e9069e) (w 0x37e10d8ba104ee 0x21c12080a31329 0x8cc0b840a3932a 0x38e113828b0cbe))))) (q (q (q (q (w 0x2320a3c38b14d1 0x90a046c59f09a6 0x5c6079819f042e 0x21a0cfc06b00dd) (w 0x6041a741c78186 0x80e0e38a8083f3 0x38435e827d0579 0x84046884e8423)) (q (w 0x36c0c38ba1067a 0x17e42e58235010e 0x2b412940218f8a 0x126c010408d89de) (w 0x21c5d0821101c2 0x7e2010c0a30406 0x172c043821b01c6 0xba448f40e38f8a))) (q (q (w 0x8407188ff01be 0x28c10180870422 0x3ea010c7c50bf2 0x198c32f812b0432) (w 0xa2c648809707c2 0xbec21881f9044e 0x241c2fc85cb034e 0x86c01081e7052a)) (q (w 0x80c05187c5010e 0xa5410281f88043 0x21c10d8b7303ce 0x297c0438021028e) (w 0x2e840f3891e8043 0x247a071c2e701bf 0x90c6238901052a 0xb9c063862d01c6)))) (q (q (q (w 0x86c17c865101e6 0x24d2071c1a30c0e 0x38c303806b00de 0x245a07dc7c5010e) (w 0x181c0cf82f9052a 0x3ec3e2808701c6 0x1c52f80a30042 0x4546c382cc8043)) (q (w 0xadc4ca40a38436 0x3ee043802101c7 0x9ea095c1f50249 0x14409582ed0566) (w 0x8241288ba1014a 0x78c00580db030e 0x8415481e703be 0x21c5d0849b010e))) (q (q (w 0x1bac26981088017 0x1f1453485f918a2 0x12ba084c05104a2 0x1940698adf063e) (w 0x61c35e810906b6 0x19612882b500a2 0x1bac32e86c10261 0x2241cb84d30816)) (q (w 0x4342f486288113 0x14456f82ed041a 0x18b41dd829081a7 0x102c1b2865d024a) (w 0x170c2fc808901a6 0x61c12887c514d2 0x7bc00580650946 0x2e840f3820901b6)))))) (q (q (q (q (q (w 0x21c10d802101f6 0x2b7c042820c80cb 0x86c028806506b6 0x61c010820904a2) (w 0x2e005808701b6 0x2a032c2a90149 0x2e0438ba1163a 0x2c0438ba10935)) (q (w 0x7e403282568017 0x93c05140658436 0x18c16781750d22 0x294623821b022a) (w 0xaa403286bd056a 0x8404380650936 0x21c14e800b01f6 0x6da005c0070042))) (q (q (w 0x43c3e240218946 0x2c0c198803c80cb 0xfac12e827a810b 0x98c06c84a306f6) (w 0x86c1a38ba1010a 0x21c155800b1606 0xac41728a5a810b 0x2c0c10d8ba10de2)) (q (w 0x21604280870016 0x128c1988271035d 0x2b4592835d1002 0x1bc442784d30562) (w 0x82401480851502 0x2c58180870436 0x954251803c810b 0x86c1a7828b0466)))) (q (q (q (w 0x2260058b03010e 0x28e49e8d4d0951 0xf2069c5e70951 0x21c581821b0556) (w 0xb14400403d8016 0x1bc426982b1109e 0x8401e8a810052 0x21c10d8b03010a)) (q (w 0x34c37740218016 0xa602286f10642 0xf63778d4d01a5 0x604219802b02d5) (w 0x2c58181e70112 0x2c0c0df8029010e 0xa5400580870436 0x12a2005c0870042))) (q (q (w 0x55c2114021850e 0x2c8c046815d006e 0x56c2a48197015a 0x11ac1de402989d2) (w 0x138c59c40378072 0x2cc0834039816e 0x2260908d46810b 0x1192046c36f1799)) (q (w 0x2de575881903a2 0x1312069c04f0af9 0x21a06cc6510bda 0xfcc01040db856a) (w 0x2c0c37786f10043 0x41e518865081f7 0x1f140d58b03034a 0x24e2084c907010e))))) (q (q (q (q (w 0x4360d586510c0e 0x43445c811d1235 0x4a414f87c50212 0x426534808701b6) (w 0x17f4679806b1171 0x42606d87c50212 0xea06dc0db14bd 0x4260848087055a)) (q (w 0x41e1848b03020d 0x41c0358607000d 0x1f1408480db0346 0x1ac06d4107810e) (w 0x1ae3e281070bfa 0x27e206dc2f913f9 0x23fa083c01f05f2 0x4f40bc4109853e))) (q (q (w 0x2e84109834f04aa 0x11f2087c1a5188e 0x7ca08ac03d030a 0x296c0df82790296) (w 0xec32a82df126e 0x45201dcb030612 0x241c01d801f1a0a 0xee58180870612)) (q (w 0xec06d8cf3020d 0x30201dc7c5120e 0xc240d58a8101b2 0x1f14035803b120e) (w 0x5dc0a0406b810e 0x43c3488841059e 0x41e0d28ba1188e 0x894086810315e5)))) (q (q (q (w 0x311c17b89f9020e 0x33cc17c82df12aa 0x1f1401d806b120e 0x265201dc0870016) (w 0xab44fe406b8342 0x41e03989f88207 0xee04387ed0075 0x11da071c0e3010d)) (q (w 0x241c079803d030a 0x21c0408b030612 0x5c4051403d8076 0xec037410d9742) (w 0xf402f80da80df 0x43201ec907010e 0x21c0408b030612 0x110c0c2405f8076))) (q (q (w 0x17f416f88bd1742 0x17c4a940db94d2 0x21c01d808105be 0x26c15a80db0316) (w 0x2c0c18487c501e6 0xf401d808100ca 0x17c43c409b810e 0x1a1c16f80c1177e)) (q (w 0x19453485fd0afe 0x6ac01d80870102 0xbdc01e809b0f8a 0x17e0378a68807b) (w 0xf601e82f9000d 0x241a037cc470309 0x1e40af403d807a 0x8203cc5cb0c0e))))))) (q (q (q (q (w 0x2c0c37786f10102 0x8601d80870612 0x20652f816d0079 0x26e0d0830913f9) (w 0x40c02f865501f5 0x26e01e80870136 0x31c316806f0199 0x1ac37380f3055a)) (q (w 0x20401e803b010e 0xf602f809b0f8a 0x17c03c8021000d 0x20401e87c50076) (w 0xee5fe89948043 0x81c52f403d810e 0x213a035c08700bf 0x71c5408907010a))) (q (q (w 0x21c3e2830900d6 0x9ac425875280f3 0xf403c80068103 0x1a1c1368048807b) (w 0x362414280a918da 0x69c01c40499986 0x1e60ac88d88073 0x6ec28a80cf16e5)) (q (w 0x123c26981c71502 0x2c1848b030de2 0x41401e8007010e 0x18b4348806e807b) (w 0x89c12d865f0196 0x32a037cba1069e 0x43c031869102fa 0x45a031cba1034a)))) (q (q (q (w 0x69453440859742 0x31e15089948137 0xf2066c0e314bd 0xe2c08740cf85c6) (w 0x59c15e89f70332 0x80c07080cf14b6 0x3340e58021010e 0x1bc1a58084819f)) (q (w 0xb8c52d89950342 0x21c06785c70bf2 0x3343e2803d0042 0x69406f834e80df) (w 0x18c52d40cd8716 0x18e1c586bd01c2 0x18c14e80f71179 0x5bc0be81bd038a))) (w 0x29a40d282e3019a 0x254c13c80ca80c7 0x65c25b0716 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,532533),(2,119989614136321549866778630),(3,2064508),(4,1207009233309114377),(5,15301853280),(6,8523808833),(8,314473344153930992212609875974),(9,477901377132259768032645521452),(10,990879889287708700),(12,25994340245071138465660932),(14,531481937547378695),(15,2040049),(16,15301853229),(17,454892702778204165),(18,38387859353237114002415652),(19,153824911860972945420415869905207971332100),(20,309515538777341530666057310233),(21,1126002723462176812),(22,1769972933713297474),(23,14757683521233120231452),(24,1245249),(27,40877614981350712951035499845632917529),(28,3726679198785985650717),(29,1581176),(30,15301853308),(31,9740205152083120300036),(32,16979460192),(33,1139543209828933734),(34,16980516960),(35,1108014162670043181),(36,1159776240518421765031945235004452935783579654),(38,170158465473148278385631907805168402481156),(39,25390246441303525526994953),(40,79724055724060),(41,7859236301294742634524),(43,105565331554349),(44,1112510068535361684),(45,66498742336049359281422377),(47,1581096),(48,12354660452289854021863989682977468053100215725340501943533574),(49,262727897448762786044935703812275475546137),(50,131956697145449),(51,8523841601),(52,954832948380401761),(53,40),(54,7010587004609114587238),(55,8412526014821768273948),(56,5192893617573040740107650897780832),(57,508963389520060457),(58,2535558722513143427688659610312710),(59,508966138500227081),(60,138551418126376),(61,980482362844958496334863867910),(62,1416263397510136817633414597568765735285047302),(63,31435650392684366317953041),(64,2515182218282761501179397982437380),(65,21103948884453163779499441867626586118),(66,58337570671411478611197980),(67,192),(68,170159130148033020083452654315839990841348),(69,572025880072536126),(70,3984965149814021595213),(71,1252047977422446613),(72,864791744037257256),(73,4501537032622733172755),(74,66498041319215767084171292),(75,3837377660034230853640),(76,4464621028125505396781),(77,141300197212272),(79,391830761713639443),(81,633901773896658355467159298093),(82,12080619565),(84,184665178854596613),(88,53332421550148),(90,4353868498393568370719),(91,626473226376195468948147830932),(93,99516071190556),(94,1085498366912495712),(95,436878302859436054),(96,139093858492461),(97,1581209),(98,125358553686081),(99,12953510008),(101,477900170051119072618578542620),(104,4612231009513811320873),(105,17946687563788653775548177312309706761),(106,125358554218623),(108,5192923292768512558481607154237465),(110,117658147291287),(116,7933059328925179363425),(117,64987622022541325113753625),(119,38387232132428803246161937),(120,34155991781794751376367636),(122,34636696854548),(124,837761893224742941),(126,105563384447016),(127,76473819347059323438211168),(128,46857153055948558150017808277369405452),(131,76171181631380004012400681),(132,106114952929332),(133,524340),(135,74357830106240766480203804),(137,139105065672733),(140,454916894383251476),(141,7933059328928870899814),(143,172883549261435364409902289884641996513286),(145,12885942396),(147,50583642480660),(148,983152),(151,172883549261455172962130883881838143807494),(153,2576158206762257105676513871200322),(154,141574248130441323420369958661613280083972),(155,53332488216599),(156,144297005587186668443736528811644871147526),(157,8322416736),(159,508962288599146537),(161,1139539912635973676),(162,990910679572750364),(164,564565645536151493110689169436),(167,436900846605951005),(168,1026887243077804068),(170,32039855012065095822385156),(171,184663529318678545),(175,4464621033075992010793),(176,531476438914875411),(177,34156139369260884686962705),(180,1108018015256232038),(185,544996034964398150),(189,968384433085554790),(191,4612231016111485255716),(192,106113677393948),(193,572024231006421086),(196,16577388646),(198,19608181976366106143532830172054233092),(199,4686022498754461663263),(200,36574175462419535453593641),(201,12953493544),(202,35893476348960192418011556118106882089),(203,68726658211932),(204,16577388670),(216,463922444504809545),(217,60755754379060061355688022),(224,1324114368627269666),(225,106115691405456),(228,10883957347643608834052),(230,172884213976872542589718755775333335056390),(231,252559716987517331320455872516),(233,1085477469681352776),(234,1139543209829376044),(236,3746679018929680503367601267922563509627699236),(242,572025878461554750),(243,106115691372670),(244,20771337627079354349598598020185767940),(245,572011034249224245),(251,21103969179240354066210741959428014086),(252,9445602264932789518364),(253,544992186539057197),(255,4464602998332289523737),(257,24),(258,12080619549),(259,1581225),(261,428039346854966105814751755025409368820727469903204619408014997241860),(266,138003474981012),(270,9445818463005818822700),(271,972894627768827932),(272,4612194982365254492201),(277,68726725288027),(278,4169459613798752444461),(282,59380608049219),(283,3837125451857222901777),(285,563017030409297997),(286,88859885123836129285840904),(287,4169450606599229251601),(291,1573016),(292,140754468700218),(293,6166129849513340434471460557422600),(300,37783101295547713162223669),(303,12885925933),(304,106115691372688),(313,4169450606599229218833),(319,1126006022265561258),(323,235),(324,197),(326,12282175528),(344,139103052759068),(349,1153060607123480672),(352,572023680713318447),(353,8117522243524336508969),(356,4685941425712683933737),(357,141304224292960),(358,104466155389082),(361,14499438098204019703812),(362,9482761497345134682209),(365,7933059328928870760550),(366,572025879535558743),(376,119311307055200),(389,172882219932034959418422668585538846703622),(395,19345137664821423367127046),(396,17614238565688349234385713802558775302),(399,121510329843740),(402,172883549261435364712133744795996140150790),(407,132507056963628),(412,12953509912),(424,67),(426,132505178546272),(427,116558433640501),(429,132505178087520),(433,2147688455),(438,3837377684774920298501),(443,4464440855001540362265),(444,7010587004608040452135),(450,125357748953229),(451,57177356402695),(453,132504104607788),(455,179227241021511),(456,179227241136199),(458,1416241617112322320978191464731873665345519622),(460,1139527817203556448),(465,9076870060287720210528),(470,121504357154844),(471,20106865598621645519263515703135903750),(472,166077403320541306758232108489573891457030),(478,4464440851153048338457),(479,16980115583),(480,17614319690375003683939406437205295110),(481,12885942392),(482,237708971094869580593655521284),(484,1824016129241743426),(485,32439150084116),(487,468429892020183076),(488,1783483732595408962),(489,2535558722513586158553627894292486),(491,1765436344710070278),(493,1841997538375368710),(496,468429892825489444),(498,508960090381066257),(499,572022030372397118),(500,8892199942721368752172),(502,1806001730732261442),(503,1751958535203815490),(504,973055026870090689722576289828),(506,1517738365204692998),(507,262472305979671137239836409884),(510,262470491963644309505084358662),(512,215421515808933400127878594564),(513,32039744327097051387052036),(515,88520954478620),(518,2292182186669716159834600509743110),(519,30529029805961730265759748),(526,12396644407632368042000),(528,262470491963644302907209203716),(530,14610330273066020192322),(531,3763342978062366261264),(532,8032148676692631408784709444747358),(536,4612194980716792324132),(541,3837377653436489867269),(542,11602029752402043787644045980056605914803732529156),(544,1139543209425674284),(549,3837377677628765667349),(551,1139531664957333600),(557,2515281261344770776888861727752220),(558,77380144776888824685133920),(560,990909026278735968),(567,123315045836205289259089986),(568,1139540462862344288),(569,109964115378216),(570,1026890542418370652),(573,12953509928),(574,12483723309),(578,1581108),(580,572022031244861531),(581,14499631789826468495405),(582,9335115471769667010629),(588,4686036009554417557595),(591,3837377677626752442373),(594,572022031446270014),(595,1153060609001422892),(606,1139543211641413676),(607,9445818439365110792236),(611,4295294983),(614,1581080),(620,572010485097168925),(627,508960089374457885),(633,139103053717600),(672,3763460089245669244944),(696,486445941138989091),(707,572010484829167686),(719,8117522257818525302825),(749,1416249784221313715604778705854924835998793734),(769,382823562593116179),(793,4169450608248966471721),(808,544994935452770340),(848,140754468700347),(873,3837377657284981891077),(896,436900847075991615),(941,14647012050793696116740),(948,3252489),(960,572010485164548127),(961,3350807),(969,21103969179244888091607775611196112962),(979,3285291),(986,3219773),(989,11695532999000167858180),(990,3350845),(994,1867876),(1003,10323059698186064803007398237336947566836132839428),(1007,6174711875),(1014,1581237),(1036,990909029164671124),(1061,14647012061241271173124),(1063,1736788),(1087,141303418986592),(1088,3984965149813551734820),(1110,436899745752399889),(1155,1474612),(1192,11342651444),(1197,1572928),(1199,5963285945831141958529916231499784),(1214,250089580671711853758600372228),(1226,2031736),(1256,4169450604950028886052),(1266,486447590608248900),(1298,2576145827663652890332513010057222),(1309,572010485164728352),(1324,4501537034272000925731),(1325,1523770),(1327,1376296),(1332,1966192),(1333,436895897662758932),(1342,544992186539212836),(1344,1245208),(1368,572024229395619902),(1372,4169401049959085973529),(1403,481942341511651369),(1405,554002134774620196),(1406,328785314464317460),(1410,382851052867067929),(1411,328785314934104084),(1413,3578997135614385790996),(1424,508960090381426720),(1433,4685981958111746515017),(1436,414377898519330836),(1438,67626139820052),(1445,4169419053361002782728),(1452,572025880072405054),(1465,182),(1467,74357129233564152391721113),(1471,414377900465627161),(1473,4169419070954866581540),(1475,69827377856604),(1481,12482682909),(1490,414377898519330841),(1492,4612235519711112863829),(1500,436871705521192977),(1501,2576128492272046993798200480104454),(1503,382835108740366361),(1519,436895898602283033),(1520,436884902143983641),(1522,3984965149814423920681),(1527,486445391383273513),(1532,1677885447),(1544,508965588745101348),(1555,3726625148993387438105),(1559,572022030372134943),(1564,38387305919409498479984711),(1574,5704802324),(1584,3984965149812410720297),(1604,508960090515644448),(1608,4169419053361002782758),(1610,4612194981816908029993),(1617,436871705521209361),(1625,207996898847158477818741964804),(1629,486445941139071012),(1633,454892702174224403),(1635,16845856892),(1640,138551350435869),(1654,436899746289295377),(1661,1067415241476603984),(1664,454910297112125460),(1674,139104126631980),(1692,4464598510128509558804),(1695,38387748713332559537995867),(1697,50583239335955),(1698,3837377677625947004933),(1699,3984965149811403948052),(1705,4612194982366663966756),(1711,12885925941),(1718,990879888884989980),(1720,3837377660033761067016),(1724,117108257234972),(1729,139104060407995),(1732,3984965149811403989012),(1741,139103053717532),(1743,53332622811168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x32c0f3809b069d 0x6640878a5a8137 0x3340428952819b 0xaf417180cb0136) (w 0x1af407080630396 0x216057808880c7 0x17e411585c31a8e 0x55400d83bc8113)) (q (w 0x304404480af09ca 0x69c6308d890862 0x17e412c822b00d6 0x8404380630b86) (w 0xf4101806f0f8a 0x241c01e82fb0016 0x861b483d28017 0x2e04387ed0015))) (q (q (w 0x10f43ad84290911 0x1f142b38569081e 0x19c07e403d8016 0x2a031c0c30016) (w 0x364540406b8246 0x2cc09c406f8e82 0xd5c037888f010f 0x194430485f7003a)) (q (w 0x16c42b281ab088e 0x1bd46cd884e80df 0x19442f680070e82 0x6ac34e806b00de) (w 0x1f140318a690016 0x1e44b740638252 0x19c03180450137 0x2362031ca690016)))) (q (q (q (w 0x10c03c40cb853a 0x18c534800b00d6 0x336061806a80c7 0x75c36981b91965) (w 0x159400e81ab03f6 0x330c5f786090b96 0x1bc060888f03fe 0x2c53e869d17de)) (q (w 0x302037c7c50356 0x1bc083888b010e 0x18241a980cd00d6 0x15945f78a7d003a) (w 0x2c34e8af70356 0x21a037c7c50b96 0x4d2043c0b30232 0x7f4343826d0da6))) (q (q (w 0x330c6c482850c12 0xf2067c1ab0b96 0x172c34e8be515f6 0xb3206cc00b0f8a) (w 0x5a407580dd008e 0x25c0da80e500da 0xc7413c818903ae 0x26ac4e682df12aa)) (q (w 0x2bdc4cb8087019e 0x219c44781ab0b96 0xf840c783d6808f 0x15c457d80d905a6) (w 0xa04023822903fa 0x8dc5b980cf015e 0x265c44780871986 0x1ac037804310ce))))) (q (q (q (q (w 0x2c34e8af7019a 0x11e3e281ab0b96 0xf5c2b883e70915 0x8a40a98427062e) (w 0x11c1bb83bd006e 0x2dcc0c48279063a 0x265c4478955046e 0x19c0d5804310ce)) (q (w 0x1a743e282df0b96 0x334035806f0016 0x4a4031813b14d2 0x1824046403785f2) (w 0xdc483404389be 0x1aa01bc90705ee 0x97c01b80478fda 0x117201bc0370fda))) (q (q (w 0x18e43f8181063e 0x2c00682ad12b5 0xa1c051406d932a 0xdc32a873d0db6) (w 0x2c006895b132a 0x1b4052800708fa 0x1b620a813e801b 0x161c14f81b31175)) (q (w 0x441f887d1071e 0xd8411a8651098e 0x6ac2fe800b0132 0xdc32a800d00ca) (w 0x2efc540406f8f8a 0x1942bf868700de 0x2c0d580670caa 0x1f1400680370bfa)))) (q (q (q (w 0x11b405a854080df 0x15fc043c23f0d0a 0x2bec0c186391562 0x1954032869d0a36) (w 0x17f400581ab0ca2 0x2363e2800d006e 0x22ec495811b1259 0x23640bd89da812f)) (q (w 0x1bc04680970182 0x1f142fe81ab0ca2 0x1ac4838037001a 0x722037c06b08e6) (w 0x36240e781c1014e 0x8d404c801b001e 0x10446488b4b0ae2 0x17f40af813f0c72))) (q (q (w 0x1cc11c865500ca 0x1f1400680370016 0x7c40a787d6811b 0x1ea431c8a251776) (w 0x57c11f813f06e6 0x15c457b85850792 0x17f40088043064a 0x2c006865500ca)) (q (w 0xdc11c87c50346 0x2ac404389d08087 0x146c57d81830c72 0x1954032869d0bfa) (w 0xdc00580730346 0x243a043c7c5001a 0x10c486808701d2 0x23441689051212)))))) (q (q (q (q (q (w 0x2c3e2806f00e6 0x32ec5df4043806e 0xad4043ca8100df 0x1942fe80571176) (w 0x6ac01b800d0caa 0x24404340578f8a 0x195400680650bfa 0x11ec3e281ab006e)) (q (w 0x15e005806700ae 0x32a043c0c11271 0x15c043806b0182 0x1dc00783c480af) (w 0x4fc1e78b4b0132 0x15c11c819100de 0x1943e285fd0356 0x10c01b800d0caa))) (q (q (w 0x30404d4043920e 0x2c0d58b8300ce 0x64202bc7c5006e 0x6ac5c1805700da) (w 0x241c01b800d0f8a 0x18e411640438086 0x10e023804280af 0x1f12023c01b023d)) (q (w 0x3432a806500ae 0x10a02bc0370016 0x294021406f84be 0x21d2037c06f0326) (w 0x24345d4811f0212 0xbe43618903105a 0x1f142fe823505e6 0x195400680650016)))) (q (q (q (w 0x1de0378043006e 0x1ea41e484db109d 0x35b4025820103e2 0x134c11c80bb080e) (w 0x15c411a82e705fa 0x3440d183e115ee 0x1dc034806f00ae 0x17f400680650086)) (q (w 0x2c01b86550f8a 0x1f940e081d88097 0x220c26d83f10f3a 0x15c411a80730472) (w 0x88406881a307c2 0x10c034806f00ae 0x1f142fe800d00ca 0x12c00580370caa))) (q (q (w 0x64402381d680ef 0x1bc11a82390346 0x3432a80650016 0x11e3e280370bfa) (w 0x11c441888100ed 0x1942fe80690096 0xdc005800d0caa 0x1f1403781a30086)) (q (w 0x3c3ce895e808f 0x1b424c8155005a 0x15c411a80730472 0xf840bf8af70bfa) (w 0x3440d1865500ca 0x1bc01b80570086 0x2c006869d0f8a 0x111c0c88047088e))))) (q (q (q (q (w 0xdc006806f008e 0x81c4ad400d8f8a 0x3e52f800b018a 0xde0068741094d) (w 0x34171801310f1 0x18ec0f440138016 0x11e10382468087 0x12e18f80ff1ad9)) (q (w 0x15e18f844f000d 0x14c0258385016d 0x340a184f31ada 0x14e16582ba8097) (w 0xabc4838d5f00d5 0x1a023c047040e 0x18c42f240698732 0x11c52f406d83c2))) (q (q (w 0x10040968018808f 0x2bf4583836d0462 0x660d385cb06ee 0x9b400c80531355) (w 0x2ac14281570d0e 0x69c0a88cc31726 0x250a00cc7c5008e 0x1a1c040826b06da)) (q (w 0x343e28bf9050a 0x2ccc1bc83bc80df 0x276c4d5881904c2 0x12c1c2805101ba) (w 0x2746b680150292 0xc7c0c0805700de 0xcf40068b730032 0x2c0a88a810b96)))) (q (q (q (w 0x1a43e28047034e 0x83c425807a802b 0xddc1de8b0706da 0x1a1c2c08353001a) (w 0x663e285cb034e 0xa1202bc1d3134d 0x69c1de801b0032 0x21fc0fc40198f8a)) (q (w 0x12c02889f904c2 0x2ac18f81811ada 0xddc1138019013a 0x69c0068b7300ae) (w 0x5454087c5008e 0x12c1cc89388097 0xfa4663802a80d3 0x27e40348b93063a))) (q (q (w 0x12c00a800d0732 0x12c1cc89f900c6 0x1641d14015802a 0x654382809d0c5a) (w 0xfdc34384b5050a 0x134c1f089d106c2 0x354c64a81511822 0x111c21885f905f6)) (q (w 0x2c36181a70d3a 0x12e02387c50b96 0xc740fc887f14d1 0x35b4028826080b3) (w 0x6443f809d03f2 0x11c02c894312a6 0xc7c00680950302 0x21fc18e81f88033))))))) (q (q (q (q (q (q (w 0x2dcc00c888b10f2 0xb8c006804b012a 0x6600a82fb063e 0xbec00c806314d1) (w 0x5624280150096 0xea00cc053000d 0x645c94015802a 0xaac483401985f6)) (q (w 0x6600a8019008f 0x87a025c1c3097d 0x5600a82f10032 0x544ad401980d6) (w 0x6c6b8882c802b 0xbd400a4051802e 0xc400a40198032 0x546bc8460802b))) (q (q (w 0x35400ac019063e 0x129421040198016 0x1a740a680f50c06 0x13742104031815a) (w 0x17bc2068ba504da 0x36240d38cc30bf6 0x14e2e180ad1a8a 0x2dfc58284dd0781)) (q (w 0x1034344826d04de 0x6202cc5fb0bde 0x10448d40638186 0xb8416582488083) (w 0x1a600c89091356 0x1ae2f684711235 0x1a240358bf9075d 0x31340348d391a02)))) (q (q (q (w 0x2a0405680190f8a 0x11403c406980c6 0x64269806914d2 0x115c1b4847280d3) (w 0x2a0405680190f8a 0x3e2034c06900c6 0x2dcc14e88b90d42 0x1be26980190596)) (q (w 0x1bc039c0790031 0x2364197821c80df 0x29a4022887f06aa 0x9fc03683d0808b) (w 0x2e94089800500b2 0x2dcc14e88b901f2 0x2cf409380f10d0a 0x2fe46a18451189a))) (q (q (w 0x1f1400585c300e6 0x640318a81015a 0x34034804500de 0x14c48340058032) (w 0x1f140028c4d17f2 0x1160318a81015a 0x1140208c2700ad 0x140318a810f8a)) (q (w 0x107411883f480af 0xc4512865d0cbe 0x64029806b0ae2 0x31340ab8bf91a8a) (w 0x1f1400580050b96 0x13740318a81015a 0x134c02b839b09da 0x88c34682928063))))) (q (q (q (q (w 0xc7433883e90056 0x3241c5887f06aa 0x11c407389f91272 0x2efc2f682690222) (w 0x1040d38d891726 0x3426980570062 0x1f142e580ad0032 0xae0318a81000a)) (q (w 0x11402081a71671 0x2a0405680050056 0x1fb410280630f8a 0x1600a884f0032) (w 0x54062805f12b5 0xac4350402b8016 0x16a018c0070596 0x140c08015075a))) (q (q (w 0x11c00280310056 0x2efc5fc80808063 0x172c0068d450166 0x1334020c7c5034e) (w 0x31401881a702a2 0x1f14015800b002a 0x7b2018c13b000a 0x159c31885e50c66)) (q (w 0x2c3e287a707da 0x11346c44045801a 0xba029c5cb18c2 0x11a017c00d008a) (w 0xc42fc8b8700a6 0xb0c005802b0f8a 0x134c26d8053005e 0x17e45c382350ae2)))) (q (q (q (w 0x140c08015018a 0x1f1401585cb0476 0xbe018800b0d86 0xc1c045862d0179) (w 0x29a41c5887f03f2 0x3434e80150b3e 0x2c01580050302 0xae061802f0062)) (q (w 0x2d64316851500e1 0x12c183835b0116 0x341c5887f069e 0x2c00281810d3a) (w 0xac017803114d2 0x24c22940058032 0x15dc2bd8075009a 0x213a00cc5cb0352))) (q (q (w 0x256a002c015000a 0x314002802b8076 0x2a002c00b002a 0x3a00aca6908ea) (w 0x30c4ad402f888e 0xc60058447018a 0x21d2009c0130009 0x4e5b98013052a)) (q (w 0x2eec3de802505fd 0x73403e807f08de 0x3418c80210032 0x1b0c5d48447018a) (w 0x172c5c386050bea 0x1f14005869d0fbe 0x66017800509c2 0x15ec3d680b10059)))))) (q (q (q (q (q (w 0x15402e81db0496 0x4c00c80170036 0x1b0c5d48447018a 0x172c5c386050bea) (w 0x1f14005802f0fbe 0x2a02009c00509c2 0x26543ef80130052 0xbc00284e10f8a)) (q (w 0x111c062895b0062 0x138400a40138016 0x4e009801f000a 0xaa00ac295120d) (w 0x5e223800b018a 0x116a00cc013000d 0x314006802706de 0x446088013088e))) (q (q (w 0x2c3e285c302a2 0xa1200dc005002e 0x9a00fc26f014e 0xa0c608844b0762) (w 0x1b3c34e80a70172 0x1f142e1800b0022 0x6c1e58005002e 0x127c00f8151070e)) (q (w 0x5c3e285c3034e 0x256c5b9847b0023 0x12140058447018a 0x2c22380c512b6) (w 0x1f1401c80048037 0x860188a80803f 0x8f2008c01f0021 0x1e741eb8033048a)))) (q (q (q (w 0x2dcc0088014804b 0x2c22380c512b6 0x9e5b9847b0023 0x2e941b9813712f9) (w 0x138c5ef8a6b017e 0xa5c48180b30036 0x445b98027117e 0x111c06287c50042)) (q (w 0x29a2008c0050016 0x6e008800d03aa 0x6c19c8041120d 0x4c00780c50032) (w 0x2dcc0058017088e 0x29a401b8018802f 0x440078017003e 0x134c25e400f888e))) (q (q (w 0x3c4cb898f0fbe 0x256c0098011001a 0x3e0058447018a 0x2e1c0cb86050415) (w 0x1417186c3001a 0x3622008c7c50016 0xe1c26b86e9010a 0x1f142e58005034e)) (q (w 0x1b4c107843a8027 0x4430281f707fa 0x1bac0cb818f00fe 0xb8c1c380890026) (w 0x172c00a81a71986 0x1f145b9833d00be 0x1b0c26680050d3a 0x23c5dc40118016))))) (q (q (q (q (w 0x11bc1fe87831946 0x1bac302818f032e 0x2c34e80050d86 0x4400340138f8a) (w 0xb4c012803c800f 0x9ac52c81eb0046 0x3c002800b185e 0x31a008c7c51986)) (q (w 0x1eea003cb73000e 0x8c18080a10ad2 0x3465d8d470afe 0x100c0c640178f8a) (w 0x249c04b851b1b3e 0x14005869d001e 0x3d40fb83ec8033 0x2743dc80ef1562))) (q (q (w 0x3a410a83011296 0x360c37989430d82 0x5c2f685fb025e 0x29a40d383871822) (w 0x194373833d002a 0x1c0068d9b097a 0x2c34e87c5000a 0x565b984cd00be)) (q (w 0x34fc25b80110609 0x3401287b5005a 0x141608c2f0d9e 0x17bc2fd800b0d3a) (w 0x1b9c19e8a690f8a 0x194266805f00a2 0xa540038d9b097a 0x543e2800d16e6)))) (q (q (q (w 0x345404e848c8023 0x3448b8d8918c2 0x242200bc7c500ca 0xe444878ab901d2) (w 0x58200dc0050016 0x330c00d851b0802 0x109c3ea843b05a6 0xb04139802507b6)) (q (w 0x30bc0088571002e 0x1402f8051002a 0x194005869d099a 0xa540038d9b097a) (w 0x463e2800d16e6 0x144008808314d1 0xa5425e806500be 0x2dcc003800d1b36))) (q (q (w 0x1334002800b0f8a 0xd4401d800f109e 0x384008c247000f 0x2c033896e802b) (w 0x6e4a88a5e802f 0x2a0200fc00712b5 0x2f8200ac0150036 0x1464009830f045e)) (q (w 0xd8c3748a3b0a8a 0x4e005800502ca 0x145421f848716ed 0x1455881e5121e) (w 0x2a00dc00b0d86 0x182010c0051476 0x84487848701ae 0x20b4374801b0682)))))))) (q (q (q (q (q (w 0x540098a810532 0x1a74007884f0312 0x2c3618b73000a 0x1f1430285f50bf2) (w 0x4e00f8007002e 0x297a00ac21d1171 0x15242058015052e 0x3454081650dd2)) (q (w 0x1af400282d516e6 0x29a400f85ed0016 0x1c00b87c50bf2 0x5ca00acb73051a) (w 0x1f461c88ad0e06 0x1a742b2801d0bb6 0x2c3c087c50b62 0x1c040f24021800a))) (q (q (w 0x1b0c0108ced072a 0xb2430285f50bf2 0x16c42b2801d0dd2 0x14005869d0f8a) (w 0x5c00f8013002a 0xc00f4013800e 0x109c0ee40138026 0x151c4f284170742)) (q (w 0x2424487851b0f26 0xc2c0a2849d090e 0xc441878341067e 0x134c26b84e50036) (w 0x1b0c14c8b87105a 0x172c34e85710312 0xa8c52f80130f8a 0x3c4278b73003e)))) (q (q (q (w 0x2c00380170022 0x10c0d84015800a 0x2424487851b05ba 0x740a2849d090e) (w 0x6a40cd84d30532 0xa8c52f8651170e 0x542b285b10022 0x1a743e2800f109e)) (q (w 0x5c5b980050016 0x7a009c013000e 0x1c00b801305de 0x4e003800b077e) (w 0xf0c00982991245 0x4600380110016 0x256400880031209 0x2c00383c30026))) (q (q (w 0x5540cd85828007 0x18c420784210cae 0x146c099809f0a8e 0x249c27382db125a) (w 0xd8c054800f126a 0x1f14001815b09b2 0x1e002800b0d3a 0x4600182fb1271)) (q (w 0xfc00480010201 0x1db41f28549026e 0xfbc3b484d30f16 0x17bc21286f307da) (w 0x13643e2800d0bda 0x14005800309ce 0x6b44f280188003 0x58c6a3804f033a))))) (q (q (q (q (w 0x20c43e2800f0002 0x2ac07680e705c2 0x110453484e700ca 0xc0ad800d1726) (w 0x33ec6c14009800a 0xd428f84d3144a 0x136420a8c891642 0xc0ad800b09ce)) (q (w 0x15940694013800a 0x4c000800902c6 0x1f140078a6909ce 0x3b407382e11062) (w 0x1104032815b0156 0x3400180051726 0x24d404180068003 0x2e4c22080011616))) (q (q (w 0x1f1405588310226 0x4400180050016 0x6540800d0216 0x23642e581a70091) (w 0x223c0ad80ab053a 0xc00782fb10ce 0x29a2003c0050f8a 0x3624142884b084a)) (q (w 0x56c05580a909b2 0x9f42e58051034e 0xc3e28b930882 0x2a0400680050016) (w 0x3342002c00708f6 0x2c0008005077e 0x3c427810b0006 0x19a000c95b0186)))) (w 0xe005800305ea 0x600183510001 0x400580c70785 0x144858d16e6))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h58 h64 h66 h73 h81 h82 h92 h113 h116 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1099 u150 150),(R u37 (R u7 Z1974 7) 37),Z2768⟩,⟨⟨(R u71 Z364 71),Z3950,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u30 Z1294 30),Z2250,(R u57 Z2924 57)⟩,⟨⟨(R Z625 u5 5),Z4018,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1524 30),Z2368,Z3230⟩,⟨⟨Z800,Z4087,Z800,Z800⟩,Z1755,(R (R Z2565 u58 58) u178 178),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1171 71),Z2048,Z2794⟩,⟨⟨Z443,Z3968,Z443,Z443⟩,(R u92 Z1427 92),Z2266,(R u57 Z3002 57)⟩,⟨⟨(R Z699 u94 94),(R Z4035 u27 27),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1582,Z2394,Z3262⟩,⟨⟨Z876,Z4107,Z876,Z876⟩,Z1831,(R Z2618 u179 179),Z3505⟩⟩,⟨⟨⟨Z185,Z3914,Z185,Z185⟩,Z1199,(R u121 Z2096 121),Z2829⟩,⟨⟨Z485,Z3985,Z485,Z485⟩,(R u92 Z1446 92),(R u101 Z2304 101),Z3105⟩,⟨⟨(R u71 Z746 71),Z4052,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1609 30),Z2450,Z3305⟩,⟨⟨(R Z943 u27 27),Z4132,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u37 Z1875 37),Z2657,Z3611⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3931,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1225,(R Z2166 u122 122),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z546,Z4001,Z546,Z546⟩,(R u30 Z1506 30),Z2341,(R u121 Z3144 121)⟩,⟨⟨Z775,Z4070,Z775,Z775⟩,Z1712,Z2486,Z3327⟩,⟨⟨Z1023,Z4149,Z1023,Z1023⟩,(R u37 Z1910 37),(R u37 Z2716 37),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1124 u82 82) u94 94),(R u101 (R u71 Z2000 71) 101),Z2772⟩,⟨⟨(R u71 Z369 71),Z3954,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1369 92),Z2254,(R u57 Z2928 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4022,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1555,Z2372,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨Z807,Z4091,Z807,Z807⟩,Z1765,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3445⟩⟩,⟨⟨⟨Z152,Z3901,Z152,Z152⟩,Z1183,Z2055,Z2800⟩,⟨⟨Z451,Z3973,Z451,Z451⟩,(R u92 Z1431 92),Z2270,(R u121 Z3026 121)⟩,⟨⟨(R Z704 u94 94),(R Z4039 u27 27),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1586,Z2409,Z3293⟩,⟨⟨Z880,Z4111,Z880,Z880⟩,(R (R Z1842 u44 44) u164 164),(R (R Z2643 u113 113) u116 116),Z3524⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3919,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1205,Z2124,Z2839⟩,⟨⟨Z493,Z3989,Z493,Z493⟩,Z1487,(R u101 Z2313 101),(R u57 Z3112 57)⟩,⟨⟨Z754,Z4056,Z754,Z754⟩,(R u92 Z1639 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3309⟩,⟨⟨(R Z966 u81 81),Z4136,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u37 (R Z1888 u5 5) 37),Z2661,Z3633⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3936,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1235,Z2170,Z2895⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4005,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u30 Z1510 30),Z2345,(R u30 Z3178 30)⟩,⟨⟨Z780,Z4074,Z780,Z780⟩,Z1726,(R u57 Z2497 57),Z3353⟩,⟨⟨Z1032,Z4154,Z1032,Z1032⟩,(R u101 Z1932 101),(R u101 Z2736 101),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1137 7),Z2025,Z2780⟩,⟨⟨(R u1 Z392 1),Z3960,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 Z1377 92),Z2258,(R u121 Z2938 121)⟩,⟨⟨(R u30 Z668 30),Z4027,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1563,Z2376,Z3246⟩,⟨⟨(R u1 Z821 1),Z4096,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1791,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3471⟩⟩,⟨⟨⟨Z156,(R Z3905 u27 27),Z156,Z156⟩,Z1189,Z2064,Z2808⟩,⟨⟨Z455,Z3977,Z455,Z455⟩,(R u92 Z1435 92),Z2274,(R u121 Z3036 121)⟩,⟨⟨(R u7 Z714 7),(R Z4044 u27 27),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1591,Z2427,Z3297⟩,⟨⟨Z887,Z4116,Z887,Z887⟩,Z1848,Z2649,Z3550⟩⟩,⟨⟨⟨Z287,Z3923,Z287,Z287⟩,Z1213,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2855⟩,⟨⟨(R Z514 u27 27),Z3993,(R Z514 u27 27),(R Z514 u27 27)⟩,(R Z1496 u94 94),Z2325,(R u57 Z3123 57)⟩,⟨⟨Z764,Z4060,Z764,Z764⟩,Z1659,Z2471,Z3315⟩,⟨⟨Z982,Z4140,Z982,Z982⟩,(R u101 Z1899 101),Z2665,Z3644⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3940,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1253 57),(R (R Z2194 u44 44) u171 171),Z2909⟩,⟨⟨Z576,Z4010,Z576,Z576⟩,(R u30 Z1514 30),Z2351,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z788,Z4078,Z788,Z788⟩,Z1730,Z2511,Z3382⟩,⟨⟨(R Z1049 u5 5),Z4158,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 Z1938 101),Z2755,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1148 7),Z2030,Z2788⟩,⟨⟨(R u1 Z402 1),Z3964,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u92 Z1423 92),Z2262,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z683,Z4031,Z683,Z683⟩,(R Z1578 u27 27),Z2385,Z3258⟩,⟨⟨Z866,Z4100,Z866,Z866⟩,Z1817,Z2610,Z3491⟩⟩,⟨⟨⟨Z161,Z3909,Z161,Z161⟩,Z1195,(R u57 Z2076 57),Z2815⟩,⟨⟨Z460,Z3981,Z460,Z460⟩,(R u92 Z1439 92),(R u37 Z2285 37),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z725 7),(R Z4048 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1597,Z2435,Z3301⟩,⟨⟨Z921,Z4125,Z921,Z921⟩,(R Z1867 u116 116),Z2653,Z3602⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3927,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1221,Z2144,Z2863⟩,⟨⟨Z538,Z3997,Z538,Z538⟩,(R u30 Z1502 30),Z2333,(R u121 Z3137 121)⟩,⟨⟨Z770,Z4065,Z770,Z770⟩,(R u37 (R u1 Z1678 1) 37),Z2477,Z3321⟩,⟨⟨(R Z993 u148 148),Z4144,(R Z993 u148 148),(R Z993 u148 148)⟩,(R u37 Z1906 37),(R u37 Z2703 37),Z3663⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3944,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1274 121),Z2219,(R u57 Z2920 57)⟩,⟨⟨Z599,Z4014,Z599,Z599⟩,(R u30 Z1518 30),Z2359,Z3225⟩,⟨⟨Z796,Z4083,Z796,Z796⟩,Z1737,Z2551,Z3388⟩,⟨⟨Z1076,Z4163,Z1076,Z1076⟩,Z1958,Z2764,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3769,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,(R u101 (R u71 Z1988 71) 101),Z2769⟩,⟨⟨(R u71 Z365 71),Z3951,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1305 30),Z2251,(R u57 Z2925 57)⟩,⟨⟨Z628,Z4019,Z628,Z628⟩,(R u30 Z1525 30),Z2369,Z3231⟩,⟨⟨Z802,Z4088,Z802,Z802⟩,(R Z1760 u66 66),(R (R Z2566 u58 58) u178 178),Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),Z2049,Z2795⟩,⟨⟨Z444,Z3969,Z444,Z444⟩,(R u92 Z1428 92),Z2267,(R u57 Z3010 57)⟩,⟨⟨(R Z701 u94 94),(R Z4036 u27 27),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1583,Z2401,Z3263⟩,⟨⟨Z877,Z4108,Z877,Z877⟩,Z1837,(R Z2619 u179 179),Z3506⟩⟩,⟨⟨⟨Z186,Z3915,Z186,Z186⟩,Z1200,(R u121 Z2102 121),Z2832⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3986,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1447,(R u101 Z2307 101),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z748 71),Z4053,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1620 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3306⟩,⟨⟨Z952,Z4133,Z952,Z952⟩,(R u37 Z1876 37),Z2658,Z3612⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3932,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1226,(R Z2167 u122 122),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z547,Z4002,Z547,Z547⟩,(R u30 Z1507 30),Z2342,(R u121 Z3149 121)⟩,⟨⟨Z776,Z4071,Z776,Z776⟩,Z1723,Z2487,Z3328⟩,⟨⟨Z1025,Z4151,Z1025,Z1025⟩,(R u37 Z1911 37),(R u37 Z2719 37),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1126 u94 94),Z2011,Z2776⟩,⟨⟨(R u71 Z370 71),Z3956,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 Z1372 92),Z2255,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z652,Z4023,Z652,Z652⟩,Z1556,Z2373,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨Z810,Z4092,Z810,Z810⟩,Z1773,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3446⟩⟩,⟨⟨⟨Z153,Z3902,Z153,Z153⟩,Z1184,Z2056,Z2802⟩,⟨⟨Z452,Z3974,Z452,Z452⟩,(R u92 Z1432 92),Z2271,(R u121 Z3027 121)⟩,⟨⟨Z705,(R Z4041 u27 27),Z705,Z705⟩,Z1588,Z2411,Z3294⟩,⟨⟨Z882,Z4112,Z882,Z882⟩,(R (R Z1843 u44 44) u164 164),(R (R Z2644 u113 113) u116 116),Z3545⟩⟩,⟨⟨⟨Z247,Z3920,Z247,Z247⟩,Z1206,Z2126,Z2841⟩,⟨⟨Z494,Z3990,Z494,Z494⟩,Z1488,(R u101 Z2317 101),(R u57 Z3116 57)⟩,⟨⟨Z758,Z4057,Z758,Z758⟩,(R u92 Z1649 92),Z2462,Z3310⟩,⟨⟨Z970,Z4137,Z970,Z970⟩,(R u101 Z1890 101),Z2662,Z3635⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3937,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1242 57),Z2188,(R Z2906 u116 116)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4006,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u30 Z1511 30),Z2346,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z782,Z4075,Z782,Z782⟩,Z1727,(R u57 Z2499 57),Z3359⟩,⟨⟨Z1041,Z4155,Z1041,Z1041⟩,(R u101 Z1933 101),(R u101 Z2742 101),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1139 7),Z2026,Z2781⟩,⟨⟨(R u1 Z395 1),Z3961,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1393,Z2259,(R u121 Z2940 121)⟩,⟨⟨(R u30 Z671 30),Z4028,(R u30 Z671 30),(R u30 Z671 30)⟩,Z1568,Z2377,Z3253⟩,⟨⟨(R u1 Z823 1),Z4097,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1799,Z2594,Z3472⟩⟩,⟨⟨⟨Z158,(R Z3906 u27 27),Z158,Z158⟩,Z1191,(R u57 Z2067 57),Z2810⟩,⟨⟨Z456,Z3978,Z456,Z456⟩,(R u92 Z1436 92),Z2275,(R u121 Z3037 121)⟩,⟨⟨(R u7 Z716 7),(R Z4045 u27 27),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1592,Z2430,Z3298⟩,⟨⟨Z889,Z4118,Z889,Z889⟩,Z1857,Z2650,Z3598⟩⟩,⟨⟨⟨Z293,Z3924,Z293,Z293⟩,Z1215,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2856⟩,⟨⟨(R Z519 u27 27),Z3994,(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1497 u94 94),Z2329,(R u57 Z3124 57)⟩,⟨⟨Z765,Z4061,Z765,Z765⟩,(R u37 (R u1 Z1666 1) 37),Z2472,Z3317⟩,⟨⟨Z989,Z4141,Z989,Z989⟩,(R u101 Z1901 101),Z2666,Z3645⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3941,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1254 57),(R (R Z2195 u44 44) u171 171),(R Z2910 u116 116)⟩,⟨⟨(R u92 Z588 92),Z4011,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u30 Z1515 30),Z2353,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z791,Z4079,Z791,Z791⟩,Z1732,Z2541,Z3384⟩,⟨⟨Z1051,Z4159,Z1051,Z1051⟩,(R u101 Z1939 101),Z2757,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),Z2031,Z2790⟩,⟨⟨(R Z410 u137 137),Z3965,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u92 Z1424 92),Z2263,Z2999⟩,⟨⟨Z685,Z4032,Z685,Z685⟩,(R Z1579 u27 27),Z2388,Z3259⟩,⟨⟨Z868,Z4102,Z868,Z868⟩,Z1818,Z2613,Z3495⟩⟩,⟨⟨⟨Z162,Z3910,Z162,Z162⟩,Z1196,(R u57 Z2080 57),Z2817⟩,⟨⟨Z478,(R Z3982 u27 27),Z478,Z478⟩,(R u92 Z1441 92),(R u37 Z2290 37),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z736 71),(R Z4049 u27 27),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1598,Z2437,Z3302⟩,⟨⟨Z924,Z4128,Z924,Z924⟩,(R Z1868 u116 116),Z2654,Z3603⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3928,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1222,Z2154,Z2869⟩,⟨⟨(R Z540 u73 73),Z3998,(R Z540 u73 73),(R Z540 u73 73)⟩,(R u30 Z1503 30),Z2335,(R u121 Z3138 121)⟩,⟨⟨Z771,Z4066,Z771,Z771⟩,(R u101 (R u65 Z1692 65) 101),Z2482,Z3322⟩,⟨⟨(R (R Z994 u28 28) u148 148),Z4145,(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,(R u37 Z1907 37),(R u37 Z2706 37),Z3665⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3945,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1282 u73 73) u81 81),Z2220,(R u57 Z2921 57)⟩,⟨⟨Z609,Z4015,Z609,Z609⟩,(R u30 Z1519 30),Z2361,Z3226⟩,⟨⟨Z797,Z4084,Z797,Z797⟩,Z1749,Z2560,Z3390⟩,⟨⟨(R u30 Z1087 30),Z4164,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u37 (R u7 Z1962 7) 37),Z2765,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3771,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1112,(R u101 (R u71 Z1997 71) 101),Z2770⟩,⟨⟨(R u71 Z366 71),Z3952,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2252,(R u57 Z2926 57)⟩,⟨⟨Z635,Z4020,Z635,Z635⟩,(R u30 Z1526 30),Z2370,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z803,Z4089,Z803,Z803⟩,(R Z1761 u66 66),(R (R Z2567 u58 58) u178 178),Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3899,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1175 71),Z2052,Z2797⟩,⟨⟨Z447,Z3971,Z447,Z447⟩,(R u92 Z1429 92),Z2268,(R u57 Z3011 57)⟩,⟨⟨(R Z702 u94 94),(R Z4037 u27 27),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1584,Z2404,Z3291⟩,⟨⟨Z878,Z4109,Z878,Z878⟩,(R (R Z1839 u44 44) u164 164),(R (R Z2641 u113 113) u116 116),Z3519⟩⟩,⟨⟨⟨Z187,Z3916,Z187,Z187⟩,Z1201,(R Z2112 u73 73),Z2833⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3987,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u30 Z1451 30),(R u101 Z2310 101),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z749 71),Z4054,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3307⟩,⟨⟨Z961,Z4134,Z961,Z961⟩,(R u37 Z1883 37),Z2659,Z3613⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3934,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,(R Z2168 u122 122),Z2887⟩,⟨⟨Z557,Z4003,Z557,Z557⟩,(R u30 Z1508 30),Z2343,(R u121 Z3150 121)⟩,⟨⟨Z777,Z4072,Z777,Z777⟩,Z1724,(R u57 Z2490 57),Z3351⟩,⟨⟨Z1028,Z4152,Z1028,Z1028⟩,(R u37 Z1912 37),(R Z2722 u181 181),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1128 u82 82) u94 94),Z2022,Z2777⟩,⟨⟨Z386,Z3957,Z386,Z386⟩,(R u92 Z1374 92),Z2256,(R u121 Z2935 121)⟩,⟨⟨Z653,Z4025,Z653,Z653⟩,Z1557,Z2374,(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R u1 Z814 1),Z4094,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1787,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3449⟩⟩,⟨⟨⟨Z154,Z3903,Z154,Z154⟩,Z1186,Z2057,Z2806⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,(R u92 Z1433 92),Z2272,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z710 7),(R Z4042 u27 27),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1589,Z2414,Z3295⟩,⟨⟨Z884,Z4113,Z884,Z884⟩,(R (R Z1844 u44 44) u164 164),(R Z2646 u113 113),Z3546⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3921,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1210,Z2135,Z2843⟩,⟨⟨Z497,Z3991,Z497,Z497⟩,(R Z1494 u94 94),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨Z759,Z4058,Z759,Z759⟩,(R u92 Z1650 92),Z2465,Z3312⟩,⟨⟨Z976,Z4138,Z976,Z976⟩,(R u101 Z1891 101),Z2663,Z3639⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3938,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1244 57),(R (R Z2191 u44 44) u171 171),(R Z2907 u116 116)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4008,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u30 Z1512 30),Z2347,(R Z3205 u122 122)⟩,⟨⟨Z785,Z4076,Z785,Z785⟩,Z1728,(R u57 Z2503 57),Z3372⟩,⟨⟨(R Z1044 u5 5),Z4156,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 Z1936 101),Z2753,Z3742⟩⟩⟩,⟨⟨⟨⟨Z88,Z3825,Z88,Z88⟩,(R u7 Z1145 7),Z2028,Z2783⟩,⟨⟨(R u1 Z398 1),Z3962,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 Z1421 92),Z2260,(R u121 Z2941 121)⟩,⟨⟨(R Z674 u142 142),Z4029,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1569,Z2382,Z3256⟩,⟨⟨(R Z833 u145 145),Z4098,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1813,Z2606,Z3488⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,Z1193,(R u57 Z2070 57),Z2811⟩,⟨⟨Z458,Z3979,Z458,Z458⟩,(R u92 Z1437 92),(R u37 Z2278 37),(R u121 Z3038 121)⟩,⟨⟨(R u7 Z722 7),(R Z4046 u27 27),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1594,Z2432,Z3299⟩,⟨⟨Z917,Z4120,Z917,Z917⟩,(R Z1865 u116 116),Z2651,Z3599⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3925,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1217,(R (R Z2142 u58 58) u170 170),Z2859⟩,⟨⟨Z525,Z3995,Z525,Z525⟩,(R Z1498 u94 94),Z2330,(R u121 Z3132 121)⟩,⟨⟨Z768,Z4063,Z768,Z768⟩,(R u37 (R u1 Z1672 1) 37),Z2473,Z3318⟩,⟨⟨(R (R Z991 u28 28) u148 148),Z4142,(R (R Z991 u28 28) u148 148),(R (R Z991 u28 28) u148 148)⟩,(R u101 (R Z1904 u69 69) 101),Z2667,Z3651⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3942,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1265 121),Z2217,(R Z2911 u116 116)⟩,⟨⟨(R u92 Z591 92),Z4012,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u30 Z1516 30),Z2356,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z794,Z4080,Z794,Z794⟩,Z1734,Z2547,Z3385⟩,⟨⟨Z1058,Z4160,Z1058,Z1058⟩,(R u101 Z1940 101),Z2758,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1158 71),Z2033,Z2792⟩,⟨⟨Z440,Z3966,Z440,Z440⟩,(R u92 Z1425 92),Z2264,(R u57 Z3000 57)⟩,⟨⟨Z687,Z4033,Z687,Z687⟩,Z1580,Z2389,Z3260⟩,⟨⟨Z873,Z4105,Z873,Z873⟩,Z1822,(R Z2615 u179 179),Z3500⟩⟩,⟨⟨⟨Z163,Z3912,Z163,Z163⟩,Z1197,Z2086,Z2821⟩,⟨⟨Z479,Z3983,Z479,Z479⟩,(R u92 Z1444 92),(R u37 Z2291 37),Z3052⟩,⟨⟨(R u71 Z740 71),Z4050,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1606,Z2439,Z3303⟩,⟨⟨(R Z938 u27 27),Z4130,(R Z938 u27 27),(R Z938 u27 27)⟩,(R Z1869 u116 116),Z2655,Z3604⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3929,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1223,Z2156,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z541 u73 73),Z3999,(R Z541 u73 73),(R Z541 u73 73)⟩,(R u30 Z1504 30),Z2336,(R u121 Z3142 121)⟩,⟨⟨Z773,Z4067,Z773,Z773⟩,(R u101 (R u65 Z1698 65) 101),Z2484,Z3324⟩,⟨⟨(R (R Z995 u28 28) u148 148),Z4147,(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,(R u37 Z1908 37),(R u37 Z2710 37),Z3666⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3946,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1288,Z2221,(R u57 Z2922 57)⟩,⟨⟨(R Z620 u5 5),Z4016,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1520 30),Z2365,Z3227⟩,⟨⟨Z798,Z4085,Z798,Z798⟩,Z1750,(R (R Z2562 u58 58) u178 178),Z3424⟩,⟨⟨(R u30 Z1091 30),Z4165,(R u30 Z1091 30),(R u30 Z1091 30)⟩,(R u37 (R u7 Z1971 7) 37),Z2766,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3810,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R Z1123 u82 82) u94 94),(R u101 (R u71 Z1999 71) 101),Z2771⟩,⟨⟨(R u71 Z367 71),Z3953,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),Z2253,(R u57 Z2927 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4021,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1553,Z2371,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z804,Z4090,Z804,Z804⟩,(R Z1763 u66 66),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3443⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,Z1182,Z2054,Z2799⟩,⟨⟨Z450,Z3972,Z450,Z450⟩,(R u92 Z1430 92),Z2269,(R u57 Z3013 57)⟩,⟨⟨(R Z703 u94 94),(R Z4038 u27 27),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1585,Z2408,Z3292⟩,⟨⟨Z879,Z4110,Z879,Z879⟩,(R (R Z1840 u44 44) u164 164),(R (R Z2642 u113 113) u116 116),Z3522⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3918,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1202,Z2117,Z2837⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3988,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R Z1473 u157 157),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z751 71),Z4055,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u92 Z1638 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3308⟩,⟨⟨(R Z964 u81 81),Z4135,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u37 Z1885 37),Z2660,Z3632⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3935,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1228,(R Z2169 u122 122),Z2889⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4004,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u30 Z1509 30),Z2344,Z3158⟩,⟨⟨Z778,Z4073,Z778,Z778⟩,Z1725,(R u57 Z2493 57),Z3352⟩,⟨⟨Z1030,Z4153,Z1030,Z1030⟩,(R u37 Z1913 37),(R u101 Z2729 101),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1135 7),Z2023,Z2778⟩,⟨⟨(R u1 Z389 1),Z3958,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u92 Z1375 92),Z2257,(R u121 Z2937 121)⟩,⟨⟨(R u30 Z664 30),Z4026,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1562,Z2375,Z3245⟩,⟨⟨(R u1 Z817 1),Z4095,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1788,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3469⟩⟩,⟨⟨⟨Z155,Z3904,Z155,Z155⟩,Z1187,Z2059,Z2807⟩,⟨⟨Z454,Z3976,Z454,Z454⟩,(R u92 Z1434 92),Z2273,(R u121 Z3029 121)⟩,⟨⟨(R u7 Z713 7),(R Z4043 u27 27),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1590,Z2418,Z3296⟩,⟨⟨Z885,Z4115,Z885,Z885⟩,Z1846,Z2648,Z3547⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3922,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1212,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2850⟩,⟨⟨Z500,Z3992,Z500,Z500⟩,(R Z1495 u94 94),(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨⟨Z762,Z4059,Z762,Z762⟩,(R Z1656 u94 94),Z2469,Z3313⟩,⟨⟨Z980,Z4139,Z980,Z980⟩,(R u101 Z1898 101),Z2664,Z3641⟩⟩,⟨⟨⟨Z334,Z3939,Z334,Z334⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u171 171),(R Z2908 u116 116)⟩,⟨⟨(R u92 Z575 92),Z4009,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u30 Z1513 30),Z2348,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z787,Z4077,Z787,Z787⟩,Z1729,(R u57 Z2506 57),Z3380⟩,⟨⟨(R Z1046 u5 5),Z4157,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1937 101),Z2754,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1146 7),Z2029,Z2784⟩,⟨⟨(R u1 Z401 1),(R Z3963 u27 27),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u92 Z1422 92),Z2261,(R u121 Z2944 121)⟩,⟨⟨Z680,Z4030,Z680,Z680⟩,(R Z1574 u27 27),Z2383,Z3257⟩,⟨⟨Z865,Z4099,Z865,Z865⟩,Z1814,Z2607,Z3489⟩⟩,⟨⟨⟨Z160,Z3908,Z160,Z160⟩,Z1194,(R u57 Z2074 57),Z2813⟩,⟨⟨Z459,Z3980,Z459,Z459⟩,(R u92 Z1438 92),(R u37 Z2281 37),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z723 7),(R Z4047 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1595,Z2434,Z3300⟩,⟨⟨Z918,Z4124,Z918,Z918⟩,Z1866,Z2652,Z3601⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3926,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2862⟩,⟨⟨Z529,Z3996,Z529,Z529⟩,(R u30 Z1501 30),Z2332,(R u121 Z3136 121)⟩,⟨⟨Z769,Z4064,Z769,Z769⟩,(R u37 (R u1 Z1677 1) 37),Z2475,Z3319⟩,⟨⟨(R (R Z992 u28 28) u148 148),Z4143,(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,Z1905,Z2700,Z3661⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z3943 u27 27),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1268 121),Z2218,(R u57 Z2919 57)⟩,⟨⟨Z594,Z4013,Z594,Z594⟩,(R u30 Z1517 30),Z2358,Z3211⟩,⟨⟨Z795,Z4082,Z795,Z795⟩,Z1735,Z2548,Z3386⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4162,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z1957,Z2760,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2034,Z2793⟩,⟨⟨Z441,Z3967,Z441,Z441⟩,(R u92 Z1426 92),Z2265,(R u57 Z3001 57)⟩,⟨⟨Z696,(R Z4034 u27 27),Z696,Z696⟩,Z1581,Z2392,Z3261⟩,⟨⟨Z875,Z4106,Z875,Z875⟩,Z1825,(R Z2616 u179 179),Z3501⟩⟩,⟨⟨⟨Z164,Z3913,Z164,Z164⟩,Z1198,(R u121 Z2093 121),Z2824⟩,⟨⟨Z482,Z3984,Z482,Z482⟩,(R u92 Z1445 92),(R Z2299 u173 173),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u71 Z742 71),Z4051,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1608 30),Z2444,Z3304⟩,⟨⟨(R Z942 u27 27),Z4131,(R Z942 u27 27),(R Z942 u27 27)⟩,(R u37 Z1874 37),Z2656,Z3610⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3930,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1224,(R Z2164 u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z545 u73 73),(R Z4000 u27 27),(R Z545 u73 73),(R Z545 u73 73)⟩,(R u30 Z1505 30),Z2340,(R u121 Z3143 121)⟩,⟨⟨Z774,Z4068,Z774,Z774⟩,(R u101 (R u65 Z1703 65) 101),Z2485,Z3325⟩,⟨⟨(R (R Z996 u28 28) u148 148),Z4148,(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,(R u37 Z1909 37),(R u37 Z2712 37),Z3668⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3947,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1293 30),Z2222,(R u57 Z2923 57)⟩,⟨⟨(R Z621 u5 5),(R Z4017 u27 27),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1521 30),Z2367,Z3229⟩,⟨⟨Z799,Z4086,Z799,Z799⟩,Z1752,(R (R Z2563 u58 58) u178 178),Z3425⟩,⟨⟨(R u30 Z1094 30),Z4167,(R u30 Z1094 30),(R u30 Z1094 30)⟩,(R u37 (R u7 Z1973 7) 37),Z2767,Z3765⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
