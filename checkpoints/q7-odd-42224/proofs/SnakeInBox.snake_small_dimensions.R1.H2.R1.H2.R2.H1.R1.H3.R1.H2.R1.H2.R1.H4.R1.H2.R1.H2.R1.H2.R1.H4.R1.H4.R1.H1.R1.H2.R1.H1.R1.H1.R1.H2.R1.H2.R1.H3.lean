import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (lf 286739) (lf 106114751733905) (lf 8634112179769926238370) (lf 15033491552)) (node (lf 11879587985) (lf 106115691372719) (lf 132507057823949) (lf 13087637548)) (node (lf 121506840682651) (lf 14832738445) (lf 16980599003) (lf 14362894422)) (node (lf 56628003282983) (lf 15101272217) (lf 3424567) (lf 56628003282983))) (node (node (lf 13221568645) (lf 99517816152213) (lf 131407277777123) (lf 10201194520)) (node (lf 117108525670547) (lf 1614019) (lf 69826572574767) (lf 117659824472116)) (node (lf 14966579355) (lf 15101206673) (lf 1720445434923434078) (lf 15034081376)) (node (lf 1044931881915957384) (lf 139103053766869) (lf 3318163) (lf 1044931881915957384))) (node (node (lf 11342520453) (lf 1107989974220062870) (lf 1908967) (lf 13087506460)) (node (lf 30238650343447) (lf 15637995717) (lf 2023651) (lf 126456051843126)) (node (lf 8264866511433774596240) (lf 972894631594852500) (lf 3252619) (lf 139652204838996)) (node (lf 130304007577771) (lf 69825498701915) (lf 3482023) (lf 130304007577771))) (node (node (lf 1302673) (lf 33539064438813) (lf 15906726059) (lf 11274838056)) (node (lf 720660063086346376) (lf 1794253) (lf 2089207) (lf 1572931)) (node (lf 125906229436579) (lf 1777753) (lf 3473689) (lf 131956831289446)) (node (lf 16040452267) (lf 106390194929469984315408416) (lf 10470088732) (lf 16040452267)))) (node (node (node (lf 1335429) (lf 8855234388183685070992) (lf 130307766132901) (lf 16107044871)) (node (lf 10403094675) (lf 140200686117023) (lf 139104127590573) (lf 123156845821996)) (node (lf 121506840682645) (lf 778319) (lf 17114816699) (lf 15302418532)) (node (lf 8486285992611741450374) (lf 14832853203) (lf 3391803) (lf 8486285992611741450374))) (node (node (lf 13221666949) (lf 99517749035156) (lf 8781695141208057757862) (lf 123155503644696)) (node (lf 99516071190661) (lf 14295867589) (lf 9372022478413690945710) (lf 131953475846196)) (node (lf 1318945) (lf 14295916691) (lf 1720444884026638398) (lf 16107044943)) (node (lf 58827831877675) (lf 139103322218701) (lf 3514795) (lf 58827831877675))) (node (node (lf 24740957921293) (lf 31339638497305) (lf 16175145189) (lf 117658213859356)) (node (lf 7895918115861830975622) (lf 1044953874766020804) (lf 2056403) (lf 12886425658)) (node (lf 11476983971) (lf 1540282755513507910) (lf 3547567) (lf 131955757547606)) (node (lf 130303739076749) (lf 69825364418591) (lf 3187075) (lf 130303739076749))) (node (node (lf 1433735) (lf 68723570810909) (lf 1941613) (lf 116559507521576)) (node (lf 32437673631771) (lf 1794243) (lf 17114783975) (lf 14228652116)) (node (lf 125906229469349) (lf 53332287332377) (lf 3391773) (lf 139654083887216)) (node (lf 1450033) (lf 123709890896033) (lf 12080701492) (lf 1450033)))) (node (node (node (lf 1335443) (lf 12148170915) (lf 1062977070778040484) (lf 17046757502)) (node (lf 12013756563) (lf 140200551866527) (lf 9298240007368016167084) (lf 139649520484396)) (node (lf 990879889489035404) (lf 1827023) (lf 2072701) (lf 16912449603)) (node (lf 89464347826474012186542088) (lf 14967070875) (lf 3547567) (lf 89464347826474012186542088))) (node (node (lf 581639) (lf 1396149973103861782) (lf 1908841) (lf 138548666662936)) (node (lf 117108525670533) (lf 15369543813) (lf 111225344864161882050265136) (lf 12886392886)) (node (lf 106113677910169) (lf 12544200349672429617172) (lf 1148555359906676926) (lf 17046683727)) (node (lf 102816082649251) (lf 139103053717661) (lf 3424615) (lf 102816082649251))) (node (node (lf 112711552868493) (lf 1414164371881811994) (lf 1974505) (lf 131951865233436)) (node (lf 84628054144109948558278664) (lf 1044953874766020744) (lf 1728691) (lf 116560715481146)) (node (lf 29140078370853) (lf 122610110882003) (lf 3260687) (lf 126458870415456)) (node (lf 1062944631225090188) (lf 9371954918371161129118) (lf 3473789) (lf 1062944631225090188))) (node (node (lf 927837191354318982) (lf 34638576148527) (lf 68726792429613) (lf 126455112319016)) (node (lf 120409073885339) (lf 5436448781) (lf 16577650871) (lf 15436611686)) (node (lf 125906229436549) (lf 14564384921) (lf 3522857) (lf 125906229436549)) (node (lf 62125695639569) (lf 1013431976446263456) (lf 1572999) (lf 62125695639569)))) (node (node (node (lf 1089541) (lf 12550824099) (lf 1892455) (lf 98966247473176)) (node (lf 46731190542357) (lf 12953567392) (lf 9298240007367613317292) (lf 13087703092)) (node (lf 12819112095) (lf 62128917192721) (lf 16980590812) (lf 14228774996)) (node (lf 128104984289445) (lf 53332555767837) (lf 3359063) (lf 128104984289445))) (node (node (lf 1630343) (lf 855784546461073558) (lf 62129454227497) (lf 98966515908636)) (node (lf 7822122132367603810436) (lf 1630279) (lf 1085498367919390896) (lf 116560447045686)) (node (lf 123708011454621) (lf 119311307415701) (lf 70927023743073) (lf 125358553464916)) (node (lf 1417261) (lf 9298167940976811344028) (lf 3285391) (lf 1417261))) (node (node (lf 647199) (lf 1126004372998078618) (lf 7449960491) (lf 98967321215016)) (node (lf 119307280507029) (lf 876623) (lf 1024053) (lf 126456320278586)) (node (lf 99517145063587) (lf 9076798002144061571222) (lf 3358995) (lf 126459138850916)) (node (lf 12819243183) (lf 106390194929471084095537232) (lf 3441023) (lf 12819243183))) (node (node (lf 11879456909) (lf 106115691405495) (lf 139104127639781) (lf 98967589650476)) (node (lf 1286173) (lf 15906513101) (lf 16510681304) (lf 647235)) (node (lf 8412526040113757855876) (lf 14564368537) (lf 3391797) (lf 8412526040113757855876)) (node (lf 132504104607919) (lf 15369789603) (lf 14227767303) (lf 132504104607919))))) (node (node (node (node (lf 9518817198302440767492) (lf 132504104607913) (lf 1876069) (lf 15301640199)) (node (lf 14027202705) (lf 106115691372703) (lf 139104396091597) (lf 13892943916)) (node (lf 86322065875085) (lf 15906480269) (lf 16980598971) (lf 15033172035)) (node (lf 56628540153895) (lf 1777817) (lf 3473719) (lf 56628540153895))) (node (node (lf 10000375941) (lf 12148162724) (lf 128108608643239) (lf 13892780056)) (node (lf 117110136283283) (lf 1630403) (lf 140203907735783) (lf 123157382692916)) (node (lf 12819095703) (lf 8855446076609906966672) (lf 1720445434923434046) (lf 15301640271)) (node (lf 1044931881915941000) (lf 121510733455517) (lf 3375457) (lf 1044931881915941000))) (node (node (lf 11342585993) (lf 31339772813353) (lf 15638257833) (lf 10469629980)) (node (lf 47832447000599) (lf 14564237449) (lf 2023635) (lf 131953610063926)) (node (lf 11208532131) (lf 990909030104334484) (lf 3350935) (lf 123159664394326)) (node (lf 130303739125925) (lf 69825498701911) (lf 3506545) (lf 130303739125925))) (node (node (lf 1433745) (lf 68723570860077) (lf 16040943787) (lf 13087604776)) (node (lf 972861642219094152) (lf 1925325) (lf 2023655) (lf 1597632)) (node (lf 99517413531813) (lf 53332287348821) (lf 3490073) (lf 138553901154406)) (node (lf 12819226791) (lf 123710025212121) (lf 11274616839) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 8855301943827497320592) (lf 128108474179749) (lf 16107233392)) (node (lf 12013707411) (lf 105015911309487) (lf 130307497500845) (lf 125355869110316)) (node (lf 720662262378037388) (lf 909391) (lf 16846250171) (lf 15436636262)) (node (lf 8486322024707295297670) (lf 16846135515) (lf 3473723) (lf 8486322024707295297670))) (node (node (lf 13221798021) (lf 12148048020) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 117108257235077) (lf 15369609413) (lf 1974385) (lf 138550545711156)) (node (lf 53328528777241) (lf 14430134419) (lf 1148555360443678942) (lf 16107823216)) (node (lf 10994736874783114616866) (lf 139103322218653) (lf 3539297) (lf 10994736874783114616866))) (node (node (lf 24740957888517) (lf 1531963) (lf 1908965) (lf 123155772080156)) (node (lf 7896026205551422750854) (lf 972891882010476680) (lf 2056371) (lf 13087752250)) (node (lf 15235113123) (lf 1540282755513507862) (lf 3162383) (lf 138552827412566)) (node (lf 792728653582860428) (lf 140202833862875) (lf 3219847) (lf 792728653582860428))) (node (node (lf 1433759) (lf 68723570745373) (lf 68727060930661) (lf 117659019165736)) (node (lf 32437539397651) (lf 1925315) (lf 17114783927) (lf 14362869846)) (node (lf 125905424130181) (lf 14564384981) (lf 3375401) (lf 139654889193596)) (node (lf 26941055115281) (lf 1013431976714764496) (lf 12214919222) (lf 26941055115281)))) (node (node (node (lf 1597587) (lf 12148170899) (lf 1044961022799544484) (lf 85772107743256)) (node (lf 1220629) (lf 9371810785588483047582) (lf 8855504637150434525356) (lf 100067638165556)) (node (lf 6375858207) (lf 1958095) (lf 14020102025498287898684) (lf 16913031292)) (node (lf 89464347826477860678582280) (lf 14698569883) (lf 3342663) (lf 89464347826477860678582280))) (node (node (lf 1122439) (lf 1396146674501730326) (lf 62129454243941) (lf 139648178307096)) (node (lf 117110136348821) (lf 125908377247941) (lf 132507057856689) (lf 13087719478)) (node (lf 123708011454623) (lf 119311307530389) (lf 1148553160883421374) (lf 17047347326)) (node (lf 129205167022243) (lf 139103053652125) (lf 3457383) (lf 129205167022243))) (node (node (lf 112711552966797) (lf 105015911276715) (lf 16175145129) (lf 138548935098396)) (node (lf 84628054252200188107210772) (lf 1044953874766004360) (lf 1126035161941164210) (lf 117660227125306)) (node (lf 55528357437477) (lf 119311441748119) (lf 3293455) (lf 131956428636256)) (node (lf 1062946280693858444) (lf 9371950412022486253726) (lf 3359103) (lf 1062946280693858444))) (node (node (lf 5435957261) (lf 34638576148511) (lf 59930162339885) (lf 131952670539816)) (node (lf 120409073868947) (lf 5167947789) (lf 16510681304) (lf 16107700336)) (node (lf 6641602578041397330052) (lf 15101272277) (lf 3309867) (lf 6641602578041397330052)) (node (lf 106114751783085) (lf 1013430876934635680) (lf 1597575) (lf 106114751783085)))) (node (node (node (lf 9463472261) (lf 12550824083) (lf 1612349146718330950) (lf 102264782405656)) (node (lf 99516071190675) (lf 12953452704) (lf 1957999) (lf 12080242740)) (node (lf 14966595743) (lf 15101206733) (lf 139105000063196) (lf 14362001487)) (node (lf 792726454291169416) (lf 53332555702301) (lf 3424599) (lf 792726454291169416))) (node (node (lf 1122313) (lf 1107989974220161190) (lf 15638257893) (lf 100066027552796)) (node (lf 7822230218758660702340) (lf 12027664488512300269574) (lf 1085498367650955440) (lf 117659958689846)) (node (lf 106113677861009) (lf 121510330671253) (lf 70926889525345) (lf 126458065109076)) (node (lf 90673421238059478307651620) (lf 9298167940976811278492) (lf 3375473) (lf 90673421238059478307651620))) (node (node (lf 647215) (lf 1126004372998013082) (lf 16040960235) (lf 100066832859176)) (node (lf 88520954912905) (lf 12175328519692063703106) (lf 827477) (lf 131953878499386)) (node (lf 125905424130211) (lf 9076770979996205891734) (lf 3375385) (lf 131956697071716)) (node (lf 16040468655) (lf 106390194929471084095537184) (lf 3473791) (lf 16040468655))) (node (node (lf 10805715081) (lf 106115691405487) (lf 130307900350637) (lf 100067101294636)) (node (lf 85837127663781805736280084) (lf 14832738501) (lf 1900760) (lf 1695939)) (node (lf 1368103) (lf 14564368537) (lf 3473717) (lf 1368103)) (node (lf 106114751766697) (lf 15772475619) (lf 14228185172) (lf 106114751766697))))) (node (node (node (node (lf 1106053) (lf 132503030800529) (lf 13134568226422339960868) (lf 15301927012)) (node (lf 1234000593027235859) (lf 140200686117047) (lf 139104396091565) (lf 116559775957036)) (node (lf 121506572230805) (lf 663631) (lf 17114816747) (lf 15033983072)) (node (lf 127005875298467) (lf 6376087579) (lf 3506487) (lf 127005875298467))) (node (node (lf 11074117765) (lf 12148162708) (lf 9076870068535266394310) (lf 116558433779736)) (node (lf 99516339658901) (lf 1728707) (lf 8855513644349823500462) (lf 125356405981236)) (node (lf 14966579351) (lf 14430150867) (lf 1720445434923302974) (lf 15302516836)) (node (lf 32438747504683) (lf 139103053766813) (lf 3440993) (lf 32438747504683))) (node (node (lf 11342651529) (lf 31339772813337) (lf 15638257833) (lf 13892812828)) (node (lf 118209782145171) (lf 14564335753) (lf 2023603) (lf 138550679928886)) (node (lf 11476967587) (lf 990910679573102740) (lf 3449251) (lf 125358687682646)) (node (lf 97318390243469) (lf 69825498701855) (lf 3539313) (lf 97318390243469))) (node (node (lf 1695889) (lf 68723570860061) (lf 16846250155) (lf 11274936360)) (node (lf 972865490711134344) (lf 1794255) (lf 2023639) (lf 1572943)) (node (lf 95119098552453) (lf 48934106603545) (lf 3522841) (lf 139653412798566)) (node (lf 16040452263) (lf 123710025212065) (lf 11275395112) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 12282405043) (lf 130307497435301) (lf 16912449543)) (node (lf 14161191059) (lf 105015911309471) (lf 139104127393965) (lf 131952938975276)) (node (lf 990879889489084564) (lf 1712335) (lf 16846119099) (lf 16107044931)) (node (lf 1384489) (lf 14832853147) (lf 3522875) (lf 1384489))) (node (node (lf 188423) (lf 1499191) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 117110136316053) (lf 15369674949) (lf 111225898279995991999184976) (lf 139650057355316)) (node (lf 53328528744465) (lf 8043744303020015894674) (lf 1148555360443678910) (lf 16912449615)) (node (lf 102816082665643) (lf 139103053717709) (lf 3391845) (lf 102816082665643))) (node (node (lf 86321394720901) (lf 34638576050203) (lf 15638241449) (lf 125354795368476)) (node (lf 1253401) (lf 1044949476048404616) (lf 1859795) (lf 12482895930)) (node (lf 8338730055520019054755) (lf 1540279456911376406) (lf 3211535) (lf 139652339056726)) (node (lf 1062946280693907620) (lf 140202699612319) (lf 3375485) (lf 1062946280693907620))) (node (node (lf 1695903) (lf 11658900734476825231388) (lf 62129722662957) (lf 123156577386536)) (node (lf 10404368998033204142098) (lf 1925339) (lf 16577781975) (lf 15033958496)) (node (lf 99517413499013) (lf 15101272279) (lf 3408169) (lf 99517413499013)) (node (lf 62125695672361) (lf 1013431976714764448) (lf 12483354682) (lf 62125695672361)))) (node (node (node (lf 1597603) (lf 12550856883) (lf 1062975421309026468) (lf 92369177608216)) (node (lf 15944596496389) (lf 9371806279240076607646) (lf 9298240007368015970476) (lf 102266661453876)) (node (lf 10805829787) (lf 1712209) (lf 139105000063196) (lf 17047249022)) (node (lf 128104447402149) (lf 9224371956933029675162) (lf 3195211) (lf 128104447402149))) (node (node (lf 1237127) (lf 11437260579666835849238) (lf 57731273498665) (lf 92369446043676)) (node (lf 117110136283269) (lf 125908377182341) (lf 132506789224625) (lf 12214460470)) (node (lf 106113677893785) (lf 121510330785941) (lf 70927023841393) (lf 117661971955796)) (node (lf 1053937981860438178) (lf 9298167940976811344076) (lf 3506535) (lf 1053937981860438178))) (node (node (lf 918820095555379332) (lf 855786745484361882) (lf 16175145129) (lf 139648446742556)) (node (lf 84628054252200188107194376) (lf 647245) (lf 1024101) (lf 123157785346106)) (node (lf 55528894308389) (lf 9076798002144061571270) (lf 3326223) (lf 138553498501216)) (node (lf 11879702699) (lf 1843297) (lf 3383707) (lf 11879702699))) (node (node (lf 82209907429036952849055752) (lf 69823216705591) (lf 132507057873125) (lf 138549740404776)) (node (lf 981871590655615122) (lf 14027432133) (lf 2015464) (lf 16913006716)) (node (lf 8412526040113757855906) (lf 15101272277) (lf 3391789) (lf 8412526040113757855906)) (node (lf 106114751783081) (lf 15504023779) (lf 647175) (lf 106114751783081)))) (node (node (node (lf 10000343173) (lf 1482805) (lf 1612349146718330918) (lf 12886147096)) (node (lf 117108257235091) (lf 565315) (lf 69826572574827) (lf 13893009460)) (node (lf 10671579287) (lf 16174948557) (lf 16980476124) (lf 14362992726)) (node (lf 1044931881915957412) (lf 68725987057693) (lf 3490135) (lf 1044931881915957412))) (node (node (lf 22541666164741) (lf 1107989974220161174) (lf 15638257893) (lf 102265050841116)) (node (lf 1237015) (lf 15503909063) (lf 1085497268139327664) (lf 123157516910646)) (node (lf 123708011454617) (lf 990910679573217476) (lf 3195139) (lf 131955623329876)) (node (lf 90673421238059478307602444) (lf 9298167940976408625308) (lf 3408241) (lf 90673421238059478307602444))) (node (node (lf 9961593105864873607174) (lf 1126002723126591642) (lf 15906726115) (lf 102265856147496)) (node (lf 119307817394325) (lf 1695949) (lf 827445) (lf 138550948364346)) (node (lf 99517413499043) (lf 9076798002144061472918) (lf 3408153) (lf 138553766936676)) (node (lf 11745452199) (lf 106390194929471084095471648) (lf 3539327) (lf 11745452199))) (node (node (lf 11879456905) (lf 106115691405471) (lf 139104127639725) (lf 102266124582956)) (node (lf 85837127663781805736230924) (lf 15906480325) (lf 17114833147) (lf 14227767363)) (node (lf 30239321546787) (lf 1843417) (lf 3359031) (lf 30239321546787)) (node (lf 106114751766673) (lf 15504007331) (lf 14362001415) (lf 106114751766673))))) (node (node (node (node (lf 1204357) (lf 132504104607889) (lf 130307766132933) (lf 15436144742)) (node (lf 10134659219) (lf 140200686117039) (lf 139104127590605) (lf 117659287601196)) (node (lf 121506572230797) (lf 647239) (lf 17114816731) (lf 15301640259)) (node (lf 6715398561535624495238) (lf 14967087323) (lf 3522871) (lf 6715398561535624495238))) (node (node (lf 11074183301) (lf 99517749035156) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 117108525703317) (lf 1859779) (lf 9372026984762365821102) (lf 126455917625396)) (node (lf 14966841503) (lf 14698586323) (lf 14093889002892771967038) (lf 15436734566)) (node (lf 32438613270563) (lf 139103322218709) (lf 3490145) (lf 32438613270563))) (node (node (lf 6198790635083801870468) (lf 31339772715033) (lf 16175145189) (lf 116558702215196)) (node (lf 6715326495144419672198) (lf 15638077577) (lf 2056419) (lf 139650191573046)) (node (lf 15235063971) (lf 1761367) (lf 3482023) (lf 126458199326806)) (node (lf 130304007577765) (lf 69825364451415) (lf 3449251) (lf 130304007577765))) (node (node (lf 1302663) (lf 33538661785629) (lf 9224444023324234498218) (lf 13892911144)) (node (lf 1269787) (lf 1925327) (lf 2023607) (lf 1695936)) (node (lf 99517145063557) (lf 53332287348761) (lf 3277083) (lf 138554572243056)) (node (lf 16040583343) (lf 123709890961569) (lf 11543830572) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 12550840499) (lf 1062977070778040516) (lf 16912539772)) (node (lf 10403111059) (lf 140200551866543) (lf 9298240007368016167116) (lf 138550008840236)) (node (lf 990879889489084556) (lf 1695943) (lf 9372081034554964132026) (lf 16107724912)) (node (lf 89464347826477860678582308) (lf 16846151899) (lf 3178813) (lf 89464347826477860678582308))) (node (node (lf 319495) (lf 1396149973103861798) (lf 9076870067985174806694) (lf 131951596797976)) (node (lf 99516339626117) (lf 14295801989) (lf 111225898279995991999184944) (lf 102266795671606)) (node (lf 106113677910173) (lf 1744981) (lf 1148555360443547838) (lf 16913129596)) (node (lf 102815948431523) (lf 121510330736797) (lf 3359079) (lf 102815948431523))) (node (node (lf 95118293082253) (lf 1414164371881812010) (lf 15638241449) (lf 126454307012636)) (node (lf 84626873552489231146975240) (lf 1044953874094915720) (lf 1859763) (lf 13893058618)) (node (lf 1351717) (lf 12617996333166656798742) (lf 3244303) (lf 125359358771296)) (node (lf 1062946280693907596) (lf 8265145767599913156766) (lf 3416479) (lf 1062946280693907596))) (node (node (lf 1695919) (lf 1564735) (lf 68727060930605) (lf 125355600674856)) (node (lf 102815008792731) (lf 1053962173398220994) (lf 16577781943) (lf 15302393956)) (node (lf 125906229502117) (lf 1777879) (lf 3457321) (lf 125906229502117)) (node (lf 62125695672337) (lf 1013431976714698912) (lf 1572871) (lf 62125695672337)))) (node (node (node (lf 873787397950718084) (lf 12282388643) (lf 1062977070777794724) (lf 94568200896536)) (node (lf 29139004497941) (lf 12953567408) (lf 9298226494919463764140) (lf 12886376500)) (node (lf 10805829783) (lf 62128917192781) (lf 16980590828) (lf 14227767375)) (node (lf 128104984289447) (lf 1810525) (lf 3375445) (lf 128104984289447))) (node (node (lf 1368199) (lf 1396149973036613654) (lf 62129454243881) (lf 94568469331996)) (node (lf 6641530511650192507012) (lf 8412670172895966150788) (lf 1085498367919587536) (lf 13893025846)) (node (lf 106113677893777) (lf 121510599237781) (lf 70927023841377) (lf 123159530176596)) (node (lf 1053944579064422562) (lf 8265136760400524181660) (lf 3539303) (lf 1053944579064422562))) (node (node (lf 647185) (lf 1126004372998078634) (lf 1908905) (lf 94569274638376)) (node (lf 88520954929301) (lf 745551) (lf 1024085) (lf 125356808634426)) (node (lf 95119098552483) (lf 8191327264458147414166) (lf 3490065) (lf 139653010145376)) (node (lf 11879702695) (lf 53332690018385) (lf 3408255) (lf 11879702695))) (node (node (lf 10805715085) (lf 69823216672815) (lf 139104396091627) (lf 139649252048936)) (node (lf 981886983952621714) (lf 14832771277) (lf 2015448) (lf 17047224446)) (node (lf 8412490009117514285188) (lf 1777877) (lf 3522861) (lf 8412490009117514285188)) (node (lf 132503030849705) (lf 15772459235) (lf 1695879) (lf 132503030849705)))) (node (node (node (lf 11074084997) (lf 11363464596172608667668) (lf 1612345848116068390) (lf 13087473688)) (node (lf 99516339626131) (lf 581699) (lf 69826572574823) (lf 116560312827956)) (node (lf 12819095707) (lf 16175079633) (lf 2089087) (lf 15033172047)) (node (lf 1044928033423917192) (lf 139103322218715) (lf 3539287) (lf 1044928033423917192))) (node (node (lf 22541666230281) (lf 1107986125593821334) (lf 16175145191) (lf 12886179868)) (node (lf 30238247673875) (lf 8486466157489704943750) (lf 2056439) (lf 125356540198966)) (node (lf 123708011454609) (lf 990910679573217428) (lf 3227907) (lf 138552693194836)) (node (lf 97318390292645) (lf 1826911) (lf 3457393) (lf 97318390292645))) (node (node (lf 1187975) (lf 33539064504365) (lf 16846266603) (lf 12886278184)) (node (lf 119307280490633) (lf 1679555) (lf 696373) (lf 139650460008506)) (node (lf 125905692565667) (lf 9076798001593970114710) (lf 3424537) (lf 139653278580836)) (node (lf 12819226795) (lf 106390194929471083827036192) (lf 10201653272) (lf 12819226795))) (node (node (lf 14026940553) (lf 140200686117051) (lf 139104396091621) (lf 12886310956)) (node (lf 88521223397525) (lf 15906611405) (lf 16980599019) (lf 14228676692)) (node (lf 30239724216359) (lf 15101272217) (lf 3408183) (lf 30239724216359)) (node (lf 132504104607917) (lf 15772442787) (lf 14362402902) (lf 132504104607917))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162203ac5a900e915662d4859c8aaf17042df45538b8216ca042c5d50ab2021203ac55700e901762a9805c8a97152c02e454f8a9e017207dc26101f51f963f687ee88e311c43f240bf805a02fa145c215051520661508818902301b440847db8fda1f6a442c3650fd5209e29c88268ff708543fd44ed86de13b215dc03105751e3e273878e90530c4c4144835862220d23ffc21110191dfe15187fe808f00cc0234323861a0c8a064c0350191032e01a80ca818f00d406341dd83ba1dfa0c4c0370311129618984a4830f00dc0c3418b806e062a1e8c31107a10cb6152832c894f0c4c2534401854e10021e9c31107a50f3e18883ce857f0a8c15f44a9862612a22cdc1e10b35036e01980da906f041441b4883893e10723f5c0c3069515462a8805c836f06dc0e5458d8b2216320d5c0810fd503b62858256800303b400081aa91030e2c1c3852e90f30bfc18081ce90571b3c43c44b988b614aa17bc2f705fe12e21e4c50b08b6118429684c504ad0f1e1e483c705b516e6031806105290d76188830d07e10d5e1ab84c306b915462dc855084b7128c41584e884ab096c265825490ff0e2c1c6825890fb1b5436f83c30da51f963f2887c856f0a8415b487d897612f417f845b05dd0bee17d82f7059121ee141828100e11f9615082a3059114ce10087e48a6314cc25f853088e30c4c18684ba877b11c4237875a832300ec0c843b9877a0b841dc48798bda01c22cdc463036913a627484a308491516061812b06960f6c2a2859a81b701ec00e80db008d21de0fd829690eb0dac1ac487388a613ea438c377017121be261833c8fd308fc11e81e30fd121b611384d1068121ae1c18457008a0b3a060c4510fe902fe06080bf000521a61b684f69037030c11845c783fa07cc038456586ea13da2afc5c70abd15262a485648ee313f442b87410e2a1ccc40d82a909fa1c5439988570e8213fc3b884c906ee0cf2433c0ad04492196059822490c7048407b456f888213ca2a3c5470add218622b884e90bf10c427a485d85f20bdc28e485b83ce0a5a42bc4fd10ae216626d875e90af13f438a87331036215626384870556214e225840e90a305a411145618ade17042b0484f897e13d2426c38309f120fe047883e90970dbc27b4849897e211e1c184f6908b0df43e84843870213da420c48d0a3920fe08e80f68ac716a42b142b18562104a276c4e3088213b241ec183045d20ee21a8183031d206640c851705f6206a41cc44709e920c61d088308b3317542cc4179842a09e412c417582ea00240bc483781120e3407a4835823620ce040807090630c9c1a1482f82d60ad420941f783ee01c2416c0ab068120ae263852c83f3081c0fc8070905302040ed8070904f127c1e185269033147428c847709062062276c2bd09da1334215428d84ea08c2145c28b00e203bc1468258851706b41454825863e0fc2148c2ad081d0a2e1458256851f0a3c148807090471bbc23f86f2904306bc12e424184f6090240fc3c30a49204608a825904ba0464408481d88a213ca40dc4ff103314041774817850e0a2403845cb8342050c0d145af8b9616ba40ac4e709f1204e26f84d90e7d200e401869f09b61a92408c1df00e1203e0ae8228901b057411145698b9e15a2405c2fd05f61452404c38109f5201e27e8514900b1f9c16782d105560c8a401c4dd1003137c39c44ed857a13b41ad47ff89c6139415f47ef8fde1f6a3fec4c108211fee11e87f9897e09623fbc7f30c491fd61be84fa8fe70ddc27d47f1855a104a3f7c2d1059e0aa419144eb850a13ac29647ed85420a8c167424184fa01c211cc2390502131412047eb83b21fa608c807084730a0411c47e7861a0c3c16847e583ea01c22d6c5cf0b591f8e0ac82228fc309fc12c47df8422088a3eec4850a2d1f6e16882cf05ea0ada2a2c5450b491f661c187c28aeb173c2ba47d788ae1f323eac213013608923e9c4890a2d1f4622584f88f9f083c11147cd870613ea3e5c3770f93115c27d46ff8dfe005a3e3c5fb0e3201c2365c6cb0bda005a3e2c16904551f0e22584fa86ff0dfc09e80e486f3080c0d040e3815a0de407147c1840612ea3dfc4e709ed1ef6271843b09e51eee2e985a28f7312fc27b47b78eea15aa3dac12101e91ece3bc87b1815a131411247af89ca0dac27b45cb8baa16ea2cac2750a4915f6069854d8afa17542ad42db80ba0b6c2a685cb0b291eb617683ba8f5708ec11f812301911ea626282268f4f111c27947a186ea1e823d2c3b10a311e8e27e85168f430e9c19f479f89c610ec27a45a78b52169a3cec40b06811e6e192835a8f3312bc29087978ba616ea3cac213014608922d8c5c70b61161e2a485868f27113420845d38baa174a3c8c5b10b8e17623c7c20d04791e3628184d28f170f0c1ed47898bb216062e385808f0f0d2c3c2c5d90f07171c2cd431588d20c542584781830610722c9c32506a9155605982288a87164c02e85430aa91dfe0a4818a8efb024c112477b83a6073c0a281b68ef30dec27b47778baa16ba3bac5d50af91506003801102ed10060a384008a7b114c27a40fb81fa03ec02580eb01d2000e001805d0a7a172c2a6453f8006150429f477389c213d23b8c3a1075a0bba3b7c3a70a2915e62e785788737058c11142eb85d6005a18bc31707360f823b6c2ad0679) (ReplayFast.packedGroup 6 0x13d410683850a3a146407d8225021e12cc23b84830a021024013829b02ee1b9c00a454f8002153c28e85190a0213b4401454f8a9612ac1c2810f89ce13d4106851d0a3203ec11284ff0a021024013849302ee0c0c0088143017208fc41f810e8a971a4c358853f870a1dfa276c48708f2128634e84a0893b116c2524427847608fc09180c9810e03221f6c6b7002a002c00985e6878316642ad4317847e078c0a18188818b08340b081710baa031418b439383da19fa18bc23d047e078c0c442a38022002405c40fb841a088a07bc4e701cf112c27a40bf8a421e141a440bb893e148a000c0bb0e7e18c426f800081230dbc3e840018dea1aac04880010ed6138427b860f0e5e08b414d8299102e0a240fe80790d1e03ec088810f015e027c2fb80f70422141c1c98223028e134a048c0930132194c0488111004a08aa000c6dd04ea02fc3aa80010ece039c2c085d90a4a0f0c3a5826d89ca043622884f481cf091c40d883d0fc2222c3b140bf84ea0df427b83ed09ca0efc3a585250f0a2212000c4ab0dba147c37a822d000201760dc829b0e260a62000c2750dea1aac123872d0e221834000881b0e2a1fb2000c24704ea04341b485850eea16042b180bf0bb2039c29283c50a9601742a8858f0ae6159c1368000817708b405d86630ff10a76005856884e7110421342718a02146212fc4850a3909361e083c505b5039e01f812d01a902fe1cc812b048e04341b4855b0b2e168c14e831707b60f842c083c10bb2148c24e83c506320b6a05dc0e705461f9405d408584e609c42a781bd0376012c12681a70a7e02fc04240bb81761c0a0f5c1eb009206f205dc24709be15743428151017615fc40d883d051a08bc39a84ed0e7502ee2ae868504be1c6410e85790b12087c05d80970c8d157638c888f0ab92226341868d090610aa14ec36907aa091c095829c8857002c2154887802616ca151c2a30fcb09d4381c7710a31116627084f685471164151822d0efd128600a80130016173a151c6e9110e0a8c37682470942206c38144a18b02176429283bf06fa0fb2151c6e9110e1b9c12384a10de6222441e822f0fca1bc40bd851d0a3211dc24184c70a02002c15148898b02176429283c30e071bac1b7870a8943091c2504641802a004c00585d4894312842c085d90a4a148c1df83c30936127c37587e10de20dbc15e84411111128640d883d051a08bc37584ed0de111661c2869d0a3a1464447847d091a140400a80130b9d0e1628e8519099605fc14d81c7044505fe28c85010a3a123423e86e7111e005432040018afe16042c485d904a2093c2928523070a1164000410d82fe128411787890a45039e116861d0e061dfa05dc51d0a3213fc280825101ce043408780230606004c05d47038c461c0a331c6cf0cc522561b784f2812304341128091112708442fb4663911e198a381c88f0e052246109809f0449223e28c851d09fe1404246800a911b138c2b7488b887e13d2215c013002a1672151c43f090610ac00980150545222621284cd06a920163ba883c8fdb13dc27d829b05321314271843103d209bc1118763029e060c38fc83d0f6e063a38ac36f0e951c0e28c851d09fe14042468015002617ca331c5190a3a13fc280848d0ad3005400986ca8663005400985be853b026406a80d3007a00fc331839907c20cc4182829d0ad1198e381871f0ad303f4117455d8a32147427f8501091a05f600a866281fb05fc3f640fb8ff203ec13088050ca503ee0be87f9048e0d84329860d0e221cb404c837d06de1d543a583990256030c069855b0aba03f43ba856904e203ec119417d86c220141be836f0e2a1f940be83990a8a0f0c443c8570a312046270852e900b1dfc31f47f98d921dfc36e47ef877e14ba0bec17d0dd91c563f286eb02fb13d428c87150a39047627284f681fb156c2ae87750ad208bc08e80fb81fa05f402480fa8007069400147ed82fa02fa3f2c4bf0a311f8627184e50e8d1ee6271843f09e51dfe28e8519109e1c5614c829b09fa12cc389c1d9052a1c3e03082088e171ee428c44ed817a05ec276411d82fe08ba047c11d011e032a384c4c9067d1c160d780ed00290e5628683948e03086c10c82e88d03143434082588dff142412b46fb8a121f82077c1f303fa03ba34cc4c50ff103be120807101de09521c6c38d0a1a1a64371c21904b91ace26883428d331434174868104360972214c429098210b2340c0f305d1198e00985e08c83004c2ea461f900a1f92300c0671021005e30580168bf7180434045f78c1e198a2f9c5df0c3d179e2f586408bab17c42ea45cf8bd2173a2f0c5fb0dfd17262ff85c88b83181c2e045bf8bc216fa2d9c6050b6516a630885a88b4317942d0459d8bce1672177c5f705dd0a8e01c82a28b230c3c3bf41dd806e077215fc30f057d0aee2fb8590853f0c1c14f82ba85df17cc1774015802a0bba005c00b05dd004e00982ee802f1c3c00b46818e0a005a331c713002d187e30f80168c831acc00b45d58dc6005a2e7c699002d172638080168b831c2c00b45bf8c82005a2d9c709002d16a638a80168b43198c00b459d8d02005a2c8c6fb002d0ba6174801685470a8c00b42a5854a005a16fc2df002d0a861508016854f0a9c00b405d8b4201722a5c5c90a9515c62c885708aef16442bb45898b9e)) (q (ReplayFast.packedGroup 6 0xc7e10882130d9500861be831f05920b44010804700f601f445583f1070e11c212dc4a304b613a421683fd03c6061a47bc5250f760f6a2b4c5690a4523d605d849f0ad1234e27288d291e7113427c48f189860d021b8c371023923be22384fa91db130c3bc48eb89c21de2474c4570aa1239e273877891cb0ddc40e48e386ee1efa1adc137025e21ec1ad48e189ce237e22684f482ab10e40aa818e91bb115c46dc37709f1236600e8027033d235e01d81a091ab05a420848d386de229a468c433093e106a441c4331105233e056816f10d915f61c187be86b7171c14b42318afa08c2092c35b06aa049404380c6919b16143c3c5590695149e11d823f04de02f43c3852691770dbc15f48b9864a0cf244ac0a504490fee1fd84d290970e8419f482d855e20b2418c4e70a7920be3dd88b083b712f425b81db09511fae271844309e91b7e23684ae8dbb14041d085188adf138c1bb856e8cbb16bc20d461b850e12922f6c13704020a6a20bc4ff0a2d0ce6272884a853b139444a427183ce1292045c08b0cba1b4426d86d70fd6186c36f86db0672039a045c69509ba1b5c225869509ba1b5c26f86d109b21b743f5861b0dbe1b6c19c82710bda0a7445c83270a02105c269808b0d960ad40138412882f137c368837711750a7634a84dd0dae137c36884d90dba0a741fb882f0a390a762f6827109be1b4426e86d7082e1b2c045808d09b21b743f5861b0dbe1b6c19c86cf081e134c159850109fe0a723f5c2710bda1fac34a84df0da202ac04e86ca8fd709c42f680a901361b2a36fc6cf0dbe1b4426b84db0dba1b5c22388188dbf197434a84d909ba1b7436b847f0fd5105e15a8027082d197613885ed014602d436542718cba09c436e84d5106109c636f865d04e21a5426e883188961b5a138c2710db617b4056861b067220961bb84f684e3197422386d709b61b4436787eb090611dc417827100291fae28b851d09fe20ba32ec65d0c361abc36fc6d109be136c34a86d70da708440b082228d5f0dec27d43c186960f04069465d8fd61b6c27a83398672197427084e709c6139436f86af0db21b4c12388158186025621b8183093e08cc04a841c8fd7232c19c865d102a13d427084e709c6139435786d90da6091c0618183046616141be85590fd520564658831102a1abc27983390cba17b404984e109c6139436c86d30306030c11985850ac61564069834b0fd604a41df882490630ce432e8247106213e2465c36109f5230e0b087f0867317b419c844d11850ce62f6833911871b5c26e84db0d2a1b4405180b511861f7c36548bb898213ca417c6cf074222ea36ac4e109fa134a19cc4f5098a0ce436884df10a21a5219cc4f509ca1b4c27386af09f60d8427084c10bda024c1ba833906f620bc36a84130c3605a40ad80c30fd61a54365859f048a02842a4863d10fb04ac06945ed8bda1b4426f869509b621f436b481988fe145c40c84c7081d21f61128213042221f411548c9898a13d2463c3a70a3123162b488b09187059c0ac86ca8bdb17b436b84dd0d2a23061bb822510a7131427b45ed855a17b2418c4e70d5d17b62f6869509b21b7441888b910a620c436784cd07ee22ec1a148b98d9e11e4243829c8bdb23042f6837710db089c4368213042222e2460c17102c21b2c19488bf855a22f61bb83408817102c27d48bb875a0a7243ec1710d951fae369887d0fd522e615a82a0914f115c27c459389ca0dac2c942059036229c44241f7840a07da45bc1630f9d22d601380b8853f083411d4181883a106c0c0829e8a871efc362429f8a860a7a18bc3170f1d160e26d875c81ab045c06340958aa6160a01ec03d012a0352459c153100b20ec402856a8b4b0ab420984cd0681157e2af85a491630f0c29048af848e2272456c1ff053522ae18f837d07e522a622587f4914f15642c248a5844a08ac109821102de05c42ce409189ca0242434c75110d21d1a451c63711221672443c64f015e221a450c63b015e179a422c4e11089227e12386b0913b09d440f87891035226e22086a6913309d444bc83d0f1202ea443c64f013e170241fc299053607f440b47f9815e027c2f047ed82de088a383c2130be5192e325809f015e17ea301c2130bcd0b6e39187070c060b6a2b3c5670a02121c1c247e584ea196a07ec22f01fa08c23ccc72f002a002c00985f68f2f14040bec71902f91e1623f851487bf1c4c1ef477f8a9e120c3794715890a1234388471388fe121c388c72b002a002c009801687bf1d6c3928483002a002c443417f82fe19fa153c20d044907c615282a709a504b6182830907bd043e244851a807f04b401f407586160c24290403f807e07c418c8074800300040878674870b199c1c2453f89ca21a2087c10f0cbe14fc33484df0cb1198e0b6822a821f198c08786588cc7137c33443858016005400985a0800300041c286c50e7e139c27a864189b6112c3ae460d89ce165e1be84f68b1f127c290443d855610f42074573886e127c3cc405180a21dea2b4c797095d159e27f84790a350e1600083850d72043c2a8844b100505f6005817c870b137c1c2428385360a6414185c68a97112c2a5455d8cf6154627384f48a9f1b9c320454b909e1462198c00b066112ce27084e70d8d0e16000854f070a1a4c35484e702190e162a5810f89ce) (ReplayFast.packedGroup 6 0x1a443b48269044a1f8c1118093015a19dc0a7863303da030c1b3812b048e034c2b0883a8af305dc114410f89c2043c49a86ad0af2112c461457989c21d7c2708579097e231a461c4c1118524d645484e10f3b13743af40cb81960392087c10f09c21d7c1ba8611098613743568925074e15e626a876a84d313843ca85a8821f13842d48655126a043c27084bf1272028c3568269118e1daa087c4e10cee16a41ba84b309861314087824309f61ab4051879d044d043e27084e30eca12cc33b818309ca1d3425f89390126028c04e86ad0c66030c119857f0af2087c0a884d90d22043c3b5493986ea130c49b410f874e043a49bc2ad068124d6226837509f5248e3998015002616a213dc27b04ba05140da468187860812079c0f30436004400382ed0d02248c12e49318d32097413d81b4847709e410a823a8acf14742b38518925f13fc23c8516925b16c42ec80ba8f5712f43d5485f89ce217a490c3b30a3913b61d284ec923f0334068491381a2244a48cc297053207d447c491392261a4c123865892270914124865a922319bc35282430d7d2366004801d11b200a40d1841303ae0fd40c549018a6e1482464c64d015e24b2363c29b052e0a1c47c46bb89fa14bc29581e7094a116c28b465d85c61aea256c65d09591916296852b024e0f3a2d7c00d000a003c2ea44bd806a00dc11f420b833a191410540d191d20342162c5af095d034606884bd058a115c3b986c6918b045414c40d1897a0b1447480d10f96137c49040d1897a0b144748901118a115c469891101a21fcc34f40d187861a4c28f8457110a16642d184d70d5613d442787eb098a232429c890b0406246406848c989ae1fac35384570d5613d4262884f0d260f0c44287830bb216642d183670a3e24244588639093e2464101890a918b23a425e82c508ae1fd448f47f78866127c462470788d2145a25ec2c50c32115c26f87f6858b0b1422b84bd0e0e18ac46487e30446059c2f980a3105f136c312470782d212f411186d3099e084c20980290be512f6115822502b2059c38342c588ae15441628457097a13ec27a837706fa131425f84e1105e14e44988736905f12ac3ab853b0ed614641cd822510a2145c111802705fe056441785a8897b0b142558457097a24bc3b985050ed613d4427851909f6145c26282ff12260ddc1cd8223092605640b382ed0b5222441db492f897a1f2c22b877309ae1d02489c16910a21f1436984cf0426104c01485a8897b115c25e891309ae1fcc35c4913897a14444698457125e24d43e7808b04ea14143f988cb0e6a244c115822304221fe2489c6470e6e04ac489493588ae13d40b4816702b2131411289330146235a499c4d50b6524be26b84bc8fc708443f14545815e235225ec45709ea0b142558457098a12fc25e854509f60df422b851909f6089442882230a2e0ddc0ac816305fe1fe42c1c6bb0925151622b87f30e7d12f616284bd11a6115c2a285830fea1d522c1c74b065e0f0c2c188850f9e1e0c04585d9103f09d440f454588ae232c16284bd09f60cbc27184bf098a12ac469837d125e1514498c8511257136c3a7454592561512497c4bf098a146411288510446145c013815902c60bfc2e4882f8926224435dc2ed076d151606183c306961e0c2ec8545044a088c2908159093e221a25ec8d308ae1aec36284fb105e0ddc1be86b90d7a04ac25e492d8b66027c326482f8c76224441782110bce228446ac167045520be31d8891044608940ac88a0897b0f0c1b284f50fd612fc360892b093e20bc1ed42c588ae13d426084fb06ee12f416286f50dd2136c46a492b872e146246ac6ef10462352162c45709ea131427d8377058a1cf442888ab89b61d6a25ec45709f60ddc25e82c510b7135c37442c588ae13d427084fb0fd6154416244bd88ae13ec1bb84a989ae1cf2162c2031252056445581a1058a12ec25e845b10b612a2494c45709ea1314111452785fa0ada0bdc3c31252127c0bd85269253127c48187870b6202f42ec823d04de209a363c6ad048a1b1a493c4d909aa1a92492c33f067a028c150492383be06d2490c6b9048a1a7a48fc6a3048a1af248ec279052d246e26b8736922b135c46bc4d50e7108de26d86ee81a3091422b84fb06de0df41bb83610bd21a7c350890f0d461ab431c80c30786245404c812b0696022c2cf82750a92161c11b80d102f6235a48cc45709f60d8428c8297053617b41cb812902120f6c11285390bd21aa448782411231160e39f86c5048a1aac0b4858292330a5c14d85b9023201c40f181e70342245e16284ba922b0a5c120827b008606842e5c5cb0315244e39b873f0c8e0f0c1ce88f692231aec12286a0921f1a7412286b692032404358490d86260c44295490b8d8609143544909873215123c3c3c3093e240c3c385b4920f138c3f083670ea1241613a8236920710cc20e49018d2e091430e48ff8796141c29748fd8cbe090c3584645833a01f40cf43318c8a0cc2221c4e3088613e2419c115106523ee281850d0f3105360ef81e3029923e609b812f00e1186e1c388810c3614aa455c18b03c60a5a41cc45709e91b2e192836b067d141622b87f489d308040fa820309c2205c14c88350a5e14c428287eb0949128e094829a88e304e414d443f84de0a5a216c4e51071096e270843f04b5))) (q (q (ReplayFast.packedGroup 6 0x133426884c309921efc35b82750116081438e81870e4e10bc0a48256830f030c04a80de829305240c34205861e01b41888394819f0c3c0368311019e13941b8820506aa0d5c3df835c840b0dbc067c71d019e1c84102862308f612662be86b6892f1c940bd872688f7109406f87cd08821c9c0d98789104d081638e80cf0e42109410286b709ce087427a87bf08960ddc40142058786037c40d82050b021c642ec856f104e1c9a067c71d0dce0b94173830d06220b740d886230c1a1adc40d80c30b0a158c1be83f1025204e4198809709ba033c392803b08961f9a23ac4df0e31109639980a1121a13f426c872e872b0d5c1aec32b018d0cb631181b1870206c206fc72b06260c3406f8451096d087e0a8821e846b060c11a429382ba05b415d428f81f622d4153410186220c4c08041b1827a0d7206fc72b05ca0b9c06f872507be06c423a428589b21a720d8c44709f60ddc26b871881e3111c2a840df81e21cac0d8845108060b9c16e8497031a0c3c032830d109e13ec27a84c509ba1a7428c822504460cdc01380df0a4e0b32105c30f00de0c4c271842509320ff40c341b18e560c3418986e703fe06c20d9c243107906c622884ba82030a1429840f18cce1cac229830d06261f0437340df81be0074023404f843212ac2f6850301e2013c16e82e70dce145c28c88df092606bc0fd825d02020a6a027c00f0916140c3f1869701e212ac0d9820b0362013a105c50304320ffc269832509be1ba20d9c00f09161f8c34b80f10a06086425580110362013c17683ff09a6237419641b18766146c243814d89ba1bba078c7e30432003c26084c309ce1384105848b0d2e03c426e86ef02b606c40a6848708f20a4c0d9854e84170b7417382e50d3a0a3c26f817c8367049c1d2839481e3140c10c869904ae03c40d988bf002906c61fc847a82af056c0ab8492809f013c2818219002a03c41d2825d0a3605240d8820b09251b8e0508313062214ac39945ed8bda1bd2105c15b089a082a2f6c72f001e122e2f68241123111ee0ad879282070b4c37940ef8dde137434b404f84322034077800f00121c040d7804f0206200a233c4d50cdd105626a875a84e7138c13942d38a6a1bda11dc4e70475014e2818516809f003c004870100a6013c382428f8a061e92145c4d50ddd03be077882483a3136434b41c985a60b2c22082be8207057c0e8847b0205013e0d7800f00121c0410c8053009e0054120828f07fe1b8c285811f05160a4c0a681e70392119a083c48d08fa0052077c4c306ee03ba081c48b002903be0d7800f00121c0410c88fb002a1c141ff86e30a16047c26984e709c2105407781031212073c0ae847d124d040e0838103067d03be0ec80ee926b24d449c8759086e1d6a49cc43508721d8249ac66f0ce610cc3384927924e24c6355892389ba1d72484c1af0432003c0a681cb01df03bc1494415855a0fe40af833d082a0ebc23d801491f70aa41d7833c918713f445fc51705fe1462117c275045d208610782248f5b0b8c3d6470181e21434380882091770ddc3b648a181f2228435c8795016622ec11284d10c0600ac45e46ff84fe1bfa450c0f91122230c11288a10da622fa461c0f9112222ec3018171117f136c35f48bb8456088c10888a0912b06cc37146038422180a444c20305351b8e28586e286770cec207486982120a6a40ec50d01e20962076c46101d9013609b804d02211e661d285188a1f07c417582e90a1d12061ba87be88eb120423a87988ff305740b685f6872b03c41ca47f7814213ca3fac4c5112905ee1b1817a818b05a4062461b897e1fd2283c5070c3513c6259881c81e700340794499861e0c4c214449189220b8c24c408584c202120bdc53902f503f612380fc818b13c406247f5898a24c23f4c5390fed1f861b489088c370bb430d4231848a08c21e3c309078d0936184824c8c3f1f9c30f479d8fc221a23bec18d00011c1610c87048ebf12f43f4402188a20082079c50d01e510f61fa843c8e9b1c4c444460180c2180238ac0b30ff11c4e23e87148cef11e4389442b8d0610aa2c8c50b11f50c7e107831e8aab00e445d44b38072164215fc039057d029e399800b1245028627080a70cee02843a084c509be1ab44288858814f13840508741098a137c3568223044a009c0538655112216a40b08858814f12cc27084e50e9a02843a080a709c61d940c1824709be1ab42aa80c309b608cc3af858508961fd42b182690ead18ce3ba82328aab13143be417588ae19da053c4e10c660e0c27080a70f861d7a053c4e10142136c3a040a189c2028435681750f39028605380a1098a02d411340a78986028401580a682eb028426182b5021e029e01388bc8143138405080a70ebe043e260844b0fe1029e27088bf0142043c26285548143138408780a7014205d43af88bf89ba1ab20bac15d112216a2050c0a709c2043c261815f0b52028445f40a789c21f2c308859102ea029c1bb844b055a0b24167807f008d029e0ba810f09860dec053893682eb1f2c08784c510ca05d23b5c45109f5158623e851684d3030c1b3887c821f138408786ad06ee13ec26e844b0ebd043e270810f0ed613143ca82230b52058426a875e821f138432a810f0eae13943a684e30eca12cc25f84c50a32145c17f83a1124611e423e84770ebe) (ReplayFast.packedGroup 6 0xb3c0a78190829b0e0c08e8721126e0532371c6b10cbe23f437187b90de614e4271871d02990ffe1ff821b105a1752371c6eb0de21b8c2a947218986211a38ec8fd0cbe1ac438e88970f7a1bc238ec7a70de50ffe1ff85da8e330e843674705815a2082367c2570d9e0972380c2fd09251b9e1fe85da8bfb112c14845db84321e3208ec11d10b61bd208ec57d0d62047413a86c904de1ba42fe858189be1a5a292c49f0b0104761c1811d0a72154a08ec65f0706154c29283c3023a1baa2a9c76b0de514962be86b10a4a1bac44686f1093e209c21b85db0aa61e02292c4e509f214942ed85530882024437881010ddd1b8e41385dd0b0e20f2367c11f01e9198e05486628d8f08bc3c485248d6f0294410469d830608ba34cc16102e217021f5c3a107d51a0e3a98667888e08ea311c4d70de9186e0b6809b0c1b05742ea45fd841e140c112822304ae026c05481450ba90d0e15983428bdb138c44545c78812145a2c8c17102c216822c0c7770839068622981a08a6702ac2ea41f7855a113c16741a183ee06820bdc6ef02f61baa298c6a70a4f137c39d43fb87f60cfc172c3a105c913a61e188f6899b01b432344bb82b2059c2fd44b782b2059c2ea434d82b2059c2f0402d805a00c41a685fc8933135c33443fb89fe0fea0c2c0110309125e1d6847b8016005423d448b827604c4038447b802617ca23ac00b002600542d9442f89fa14b2212c203052d0fae1d6835a814f0eb41d080a686570cac269439586e60cf21aec00b002600542e4435b8026002c00a85fa82e7002c0b942b3856a0acc1aac2ef0026005415043318026005400585c0865b0eb42438806830b06143d543138de611dc3bf43118ee21e92186c51908fa0e940be42e789fa14aa172c3ad0a9d006e00d848a85bb006c29941078036041a161c01b0d8d0aee00d88328507006c1ad427b803613a2129c01b11f1090600d883e8477006c40c41f7803607da105c01b0505002e00d800a8027006c00941f98036223a0eec01b0b8d005600d80148397006c43d41ab803606aa0d8c01b102d06be00d875e833b006c0fc419780360902038c01b00e1059619e8029067d055e03f80830341052e3d7874681bf1d1c365873a80df140c28d406d87620e841d6833080cb0834428404f8786233200dc6e70036019422b820b0e5e213c28b401b80361b3c03287eb0e4e0c4c06f84ab05ce0b7402788770926113446f88e109f6131427286b710a21c7413a869d0362188c0ab84df0b021c642ec83750619013e00d80650626147c037806d11d20a5200dc20b0e5e01943f587270626037c03682e705ba164428b851906221a7400d804f032e16042ec827b02ca130c27284890e3a052c30d8257106e09bc41387210f4211d20cbc01b009e082c397819705ba164428b831100de0b9c13d84e50e3a059424481b504ae09bc0ab81b10c45055e0ab86b682cb082c39782dd0b22145c188869d09ba1c9200dc20b0e5e01943f5819703ba0b742c8851701be12ac17384c50432086c46f82bb092607ec43b81650336094c00d81ca82af243c40d414b84161cbc03287eb032e077416e85910a2e01bc17381b50386070422b819c809f082c39780650fd6065c0ee82dd0b22145c06f84ab05ca01b41738011009e055c07a825d035e052c249844d082613ec161819e83bb082c16e859100ca037c172806f00da062c0ee8011009e086407a825c832f139c032823b04f213d40cb82968627082c397873309fa1b8a188c20f01be12ac03282e705ba22dc111816909250c3e41b825c861b209c390429390a20e6c249428582ce033a105c28504161354392427b90720192105c065089a237c03281690a22037c25582e705ba13143fe87ed092901960328666836301943eb8666829309ec12c41018306220a067c0a90455019637380cf0e32019445484db0e49033e032830d06220dd41f583a70e5e1354454872480cb1c840a4862302021adc067869d03620ddc1b787190e3a019439980a1121a13f426b872e80cb063406f84ab05ca01bc03282e705ba14e41e188af0fc2022c19887cf041e224426b822505261cbc2c8820910d214620d8c1490c46040435b80df09f613dc220844b0142139439387250e3a060c06183670f0d052608086b7019e1a740a480df03621c841c187cd09ee10c4220844b01421c9c3928539093e060c44c8903011616dc3e785710faa053c0c7829303da1a0a080c1010e66033c34e87bf041a1544306872109ce037c1b7837708821c7438c872702f6112c392420582860dbc3d5414982921c841be84f709ce1adc123832d0dcd0526067869d01be01b40a486b7048e188c1b8871d07061f34225844109ee1c9439384c5097e028424f818312060f0c2d885d9104e240413782750e5e022c28c8225106e09620aac0a50455052627384f7040a052439981010dcd0526067869d09ce13dc106855101be0ddc2258441092e1c62067c0cf0492090c24c8622819f0524311857d084a1b9c0a4862301be033c13786b70f9a10c422584410e4a1c9c24f8183083a16dc14b857103d205520a4c14906ee11d2102c36f0e39061e220818882931efc21280df0d6e052427184e50e4e205438e4149884a1adc0a4818d061e0c441aa871d030e1c9c220820a82930334067826f084a0634187806f0626)) (q (ReplayFast.packedGroup 6 0x17c61bd876a81af1cf43d986a906f613ec22584dd0eb5035606b808701a911ce1d38702880b0bbc00a800b00260a84152833c83e3027419f84c303e10bce23981bd05e610122f7c599069505460a8818e8ae3025c1344317841a0c5a2b6c0c3020e18cc2ad41db863a076a289c37706fa1972277c6f308a213ec1bb86e90de6114427786ef09ae08ec37a44ef86ee136c37444b78f5e1baa15ec211101d099648f889f0cbd0086112802104450556358889d115e247c32f4045808a055406086f282ab055425b86ee82ab0af437a82650dd20dec2f888cf0cfe11bc0aa44b7857a1bd42358154808b099437488eb00890af613286e9015a23ac277804484cb0994022823704d7112c3b94265915208da131c0a109e905560aa85cd0eee135c26a826b0dd21bbc05084e309ce02b41bd86f10d621c94477865f057a1bca0aac15509ae135413586e90dde130c27080ad06f60cfc47783970206144a0aac2630faa12dc36482650c7e05540b6860c84d7135c3bc86e884c719fc288826b04c61adc31f44b7841e089430d822285cf11bc135851283c3142412b81e10a5909c6173827111fd125e1d084968797065c07642e787960b9a19ac4e708962132172c20d09ce1e4c2134107813209a2042c377003a12cc3e8406f8a3a1464280810680430084042806f0a32145c19b840909f502ae05084e309ce1bc41eb86b0810b01bc04280218dea00840e8408589fe14042a783ad090e1472037c0ef0043009c0a780ad0442028c05984b70c3a175431f865f02c205740a386ef00420e4c037833505ca0e9c1d683a10a9e13fc26980a109c6139c05586f10d62227c2b8883a80df12dc01380a30baa05741108161028a008425586ef0166021436484d50dea01bc28186cf01fb0b841768492810b053c04980ad096e02cc31f8027014617540b0815d0cfe008432f83930dde11b430e85ef0dca1b843d686b1113e021441d87a8810b09842b5856d0eea15d40f581bd010a012c07e47ad804e028c2ea8221028602b427387af084d1ea62b786f086270dac45c42e58b561bba010c6ef016602b401082e509aa0c4c37a45ab89aa1bd2172c5ab09aa0b9437a45ab8de61eb423b84168043008437943138a3a14642808312896f028c25b43dd89860e9c19e43db83da1ea21ebc777057b127c21b878081571bb428f80450c3a04ac2d58539072e0aa437584e5066e0e5c2db85ab0dda14e409582bd07ae02ac1ee43d78bba1bb429c83d70ade163c37842bd89ca0cdc1cb85b70b561bb429c83db01570efc2c982b9057a1bc446880aa8fcf1bbc33f81530cbd098e37a867f04c61b22193c1430f550c36193830d0a2d1f8626c89228f830bfc24a43a387461c423dcc5650ea51d3605788a28e271c4c3a684770d1919de06182308937126c382438f871e0f4a1efc67707be11dc3ad47b588a21dca3c9c7930311120e1be832107e5118e24183b3100d078623181e1094907c6177801303e11ea621c8153031d1e861c887b4806302bc01841a7834e093a3cdc50100251e36285878c8f2f004c05c478b89fe11d22d2c00d000a17ca1aac143084d0aa61b3878a809f030c1b3804e82cb139c10688910f5500761bb844b003901fe0b2833d05520d52023c01702ba1a3200ec2ad059e0b2403f8047003e00742d2479389ce0834213806b03c603243c74791914e05a4087404f809e206a3c6c46104b9104636984108567132427f850105651c9e1ba87268f1311e40be478589fe1e5a3bfc4e50f351d7e3fc868e8e670594492472f841e2192395c0b50146005a38ac22b0446084438a402b80560a82393c3a70e4d0ace159833c8e4f1e9c25f87848e4b23cc0b487a889df210c26187a0883f02d405185f2806305c4113402f806200bc20f41f1801600540f8418589de0612390c20f0fd91c7627e87a48d8f09d4363416b82d62362382c4350f01061610b81848dcf13f428c43eb874e0faa217c4e1085d1b8e25988da8c07083430145db890a014a2bcc49308c2083c12e86cf000e004404485788b3b121c2154591875221022a9c71b09e30c1c1858309017d00861be84f100410c06329809f060114ce0b08171002d146e0b48590888f111c0b1815902ce1672223c65702da05742d043018ca602bc2fb42f790f20c0417b81e10ef50d0e1d983428887059c0ac80168823027c05780168817120c28e43ff8fb60adc023807f05910fee22584108687121c28d433b8a061462193c3b305eb123428d4045808a1bda145c4c90a1a142c1a141918152055e0b8822a829b1f542fd409d864e212a041c11b07a101161c1809d0afa21cc221814d057e011422b886b05a20bd419180630106172c0ab414d91a6027208ec8d30c91033e3f187d50bc20d34067409d8dda027437a811d0706053434b828b015a24dc26184f6829b027426c86f481571f44377409d823a197c1c183710dd61c8404e8697111a15f435887050d9209d405683410de202ac3778553104e1e4408040ab8be2102c436409d8e420dc42be86b1023a0e0c37182750d9202ac27186e7029a0274299414d89c60cfc1fd83a1075a0ffc2a740ab8afa1ac41c1811d06e21c8437182750d9223f432f86f1057e060c0a6809d0156175426e85030dde0fe42ed81910de6208c223833b0f09064637884370a4a0ab4225810f0ad6) (ReplayFast.packedGroup 6 0x1f6a10ac1a10306220c2db858700d2019c02f822f1056014c26a860e83fb068403481db05c6129c01c8037085200a40c186110c16127c10a8033001e001400682ab059a0b3c18d836106de0e0c20e85fb0bfe16942da855903f9085601c8037086210dc214860683b7076c2f6860683b7085420c82e308a2076a10ac00f000a003406085fb047217940d08039045a096c014818309c200cc0078005001a114430688e5063a08542d285e1059a0dbc12382ab0bfe18142b684d50b7e118c3074239801e001400685d508a600dc0198378842b00e4019845105a1080e10786fa84030e941d982ee83fb068406181f187860d2a0d0c5eb09ce06820f2c4bf0fb9068641281a10bd2003c006800509be17820d0c5eb000a180c25e419581d20a64100819680231424296852f0022166c12b825504361e82008c01104321e8412c407d85da09c2014c0290d4e068403e875100521a9c0f2873b06ea065425f83dd0ede13743ac840709f5065603e875103ca159439d410d814220e206fc0a11049032613c821504ad01f603e81950ec6079439d83ad07420cc401486a709ba1d6404ec3f708f217f203ec07d032a1d8a03ec07d03ca0ddc39d407d80521a9c29380c907aa0cbc365809d068a1c2419f80df09a2130c03e87650c8a202c0f8851480fb07f403e862d021a1d8429c833b0f7e1b6444e86c083e3116c0f841fd83ca1cec064837b11da0cfa0f2c02909be1a9a064c029019214c20a5c29b053207f40cb412590921462064c0c906c200a435381250ef2130c3b68284824b03241b083d50c5a0d9c483874709e60c9418982c10f7e0492064c10d0ec2052c29d85390de21d8c3b280a10ee21de438e88070c5a01f4327812b01920dac19283130f7e0a443fb40c98c5a024c01486a70e8e080c36084eb093a01ac0f280c90471080e061867704de1fbc1e0414b8406052a148c2c10249080e10186d9052218b403e837700521a9c3df86c1113a02843e88284852300a435387cd08960a1626e875880fb18b4014807d0d4d081e15984fb0a2a1de4203886e80fb092403e420380521a9c26c833b0ec5068626c8762832b00a426c86a682930a6414d8207032d043601486a709ba0432030c4550406222414b8061023201c40f181e7122e0682030c06300c201ec2e581a0821b1d6422480290d4e137c3f9873a805300a437840d988920a4206ac20f0dfd02b61bb8458810714dc457407d81a219c2014c07d015a1d64041826f01b21b0406a8751005205a433882470122112c3a38773009e1d92014c0ad0446133c3ac822b0da6084c2e0802901ff112c20940d5815a22a43ac40ad81aa1d442cb80ff01aa1d44056807d0106036426284bf09c2088c112810d0a0a009c20180cd0a8205dc05c814508e204e40ec820900c2120c18785b8821b12fc06a8751118e0d7a07fc0d501821d4206ac4d50ec603543b080ff097e146428b88bf08ee0cc41d0839081ff0354086876081ab13543b183d500fa020c13780d90d8212ac06a8671048e0ce43a3804f0eca028414486e70d76141c1e740d5862e0e42056c0ad0721032e10788210f9e09f441b878d029102b63ca82e70ffe0654115407d8c0e0364041862d0faa0d6406a807d015a100c0658847097e1fd43d8873b09ae1d8c28c8517117e160a065c60d0c5901f609e853f10120e0414d81d900fa01c41048127096a0fc203ec06100fa032a06ac7e3050a1702056c0ad0eb1020e1ca8759010618b4056c7d501a9020e1ca8759010622a43a8408381061cec1ca80ad01fe02643ac829902520364360809108961d1c27a80c3098a028442883c30ce2102e12383c0872b020c1c8c4db0e750d663ea87ff05ce186a056c36506d21e72041c6070f2a020c115822509a2084401588bc81070c5c3ca8299010602d405980ad0b821b4c3ff8759052e0d641afc4d50ec50d6604088c70a32145c45f8141074201ac198847704110c5e3ca87e30b82059c102c0b5045503fe3ac864f0722224434c40d58d321b4c30d40838532036436080ff0db2132c1128223097e132406a829706b214343b1877109fa140413a83170c5a020c3278865025e04e439d83d1040a1d42041c297097e132c111835f01f20a5c07f86d90a1a1d8c18b84ff0a020cc406c877109fa1b0425f84cb044608941ac80270992020c1d485910a3a121c17e8541072a02e2041c62d01b21b0413a808101aa1d440a0808300d6102c3ca873b040b1a04102440b804e0b9c05c8209075a102a18bc4bf09960c5c112450d8996088c26b873b0f2a1a6426a8758840b08143a3435986b219c41afc19909e90d66123862d062f037427b420586be15541ac40ff89960894111850b01fe00440448255052e07560df81d5036903fe28684cb0446089401385c1028a095410280ff0531081646280f4832b02d42e040d98d6e08341118225004e139c27a84f701b2081407c80b9010e08fc0ca8316840b139c27b80d9041a0894111864f110e224410246b7841a088c112802709ce1e5405685c10c67050c3d787aa81b3139c1068223044a1f5401380d90b821f8c18b461b845602a42e043918456088c108888685cf05b40ae85c084a30284297424f8706116209dc39110c503ae1ce853b05cd03a614d82970276065a001c251049e03a4075800281af035c306c4510f99)))) (q (q (q (ReplayFast.packedGroup 6 0xbe422b8551109e13d40308517117e13141494125824e0a62037c047009a1a8c3aa85190a3a132c25f84ff109e089411184f700de10240928377004e02e422b8540824b04943aa41cb84460894013854102ee18cc1474047809a1a8c3aa80f9008e072c28c851d0996213c432840903c324ac39b41cb8eaa0ec41d983a50e6e0d6c27f851708f224aa0d3c2bf052213d20abc04d0d461f5436985fb02ae053602686a3015205320cac7950bf612ec10241798a06247413c8179053205460fa81e082630fac03f4003834e000a07ac2e709ce085c26940c788f2201a058c1ed02a1013602684df0e6d01363aa80c707d602c4064804d018e0fac05884c3117503261bd820680df01bc0fc851d0a3217ec246879a818f0274058c4dd0e9d013646f8084808f08ac11182110c9500c614c81d7022e020401a4011829603a409881aa801302a43ea8016800f004436d8031000e00240e582230f2a14cc02381b9092100c636d8011000e065400482ed08be118402683df00621374354404d88c2117c00482ed039600c63ca88650d9d002610c821b002d001e379803104520bb422f80c90012097412a84c509a2083c13e826f0d86001c19781ad019a242c06387b90ed20f541e8804f10ea1d22004c6f304520bb40038009055e013407a8115023e0a64379404d876202c4359804d048108a60ca80098012072e0da86a880130024003820f0e5608a4299816d092106d626c8766835b035c317403188c200c40cac33b02230eb41d0871080631184379819500620bfc1d14031816211840da8767009a1acc01b881d0e220c0c08881cb035a12440188250836b0ad417e848e832b1d9c2308009000e065415a82530f8212540da82e100d6077c07a825709b202d4354425785161acc12c425383861f3c128c4d90d51065620a87668023004436d4005800a06520a5c00502950526002814880c300140304241800a0f2a015c005005503a600280e884730014399421f800a122a00dc0050035082e00282dc8403001416141fd800a143a0f0c00505750776002828283b7001413d41cb800a094a0e0c005048106c6002820a835700140ee41a1800a0a820cfc00505d1067600282ea832f00141524121800a0e32071c00505bd030600281ca80e300140d54069800a06c2033c0051051017e002819c8073001441a4037800a065a01ac00500e10046379827f0a12147c050852d079200dc02f82fd00221bfc0f080670922166c0a2803480230014379827f0a3e1424050852d04a2086401c80110b36095409082c310520a6201cc0050a3e142413f825100d20954090803880d309fc033c1c1052d017e002827f079200dc284851f04a2125438883cd0073077414b40378a3e028437388c311021c42001c261000500d612b82c1082500ce133821e801f025c43e400d814213da002c03508ae1f340078005001a03042fd8035067e1dcc2d48539006e00cc0cf81db00be08e419181a100d2019c01c85f309ea13942e480d105a20b3444e8377056e103404587c700a6135c2fb403583fa0c3c002800f001a16840d08183059607f41bb82010b9203042fd8039006600d41a285cf01c613ec2f9801d08a2030c1b385b30f0e005a1a2c005001e00340fe83570d5e112c1a24357800a003c00681fd007200741a2c4dd0b650b2e0fe800f000a003405685a8840300e401a836b0efd07f60078005001a07f42f981db000a0e0c3e682cb08960ada0fec005001e00340fe85c9012200140ed82b706de0b2a0fec00f000a00340d0805f00d2019c3e385a1048e03042fd81fd0896085427a8183097e15b426b85bf0bee145c28c8479040107f60078005001a07f2165c0c103b6017c01c803309f60b2c228832281830df4282800f000a00341a280c1002d0d162d7803500660dfc002800f001a16840ed803908b216a445485b3068a0a4418783fe868b06840c1800f001a001401a803306fe17cc12381010b6e161c29f85c9018608ca19fc2390c1501f620c807c80c3106403042e588320b920f0c41903c10cc620c849c8053223401443258bda00a20c2c185005109ce1398028863b106449a43178832141a189c4190aa90c3e2b7802885f31fac01440c588320312177c7bd00510b9e1fe8028858310ec01442bf89c600a2155c44500510a462208028831310640c4418b8832062a142c421005109c6211802884b71064200425787ea00a2117c419057d08563cf802883b7076c17c82fd007200cc0078005001a0b2c1668377089607f62f084db0c09076e0078005001a08542fd81fd0bca076c30581a100d2019c02f80390066095c2ff84570c3e0ddc1c185e10b4a03443b986110a72135c44e822e84af07f42f2821503b6017c01c8033000a115c1b7861e842b07f428285e483fb003c002800d0baa07f427081db05c60b8403482150c0a10f4422844b05560244252840f098e191210ac1fd00d2019c02f84db015a1f1a0fec1db0c160b840fe82150882181a10ac1a10c2201a4033805f007200cc0078005006a003424f8183042a177c1bf85fb07a214e422583830c0a0d5c44185ff0b620f0c2ec8595120208ba10ac6110342091c10a844b0c0908be41580530c1d07f603481db05c6129c01c8037085200a4308860b034200cc002803503fa181410a8243048e17a42ef80e30706) (ReplayFast.packedGroup 6 0x5ca028c2e3052e0a0402880c082e704640b9402383e2052439f848d08fa05f42808519071209ec1c384850e7a00dc01185390e820284374852f0a56070418b80690ffe0a1403b81b70daa071e0b682130bc1008e0a4873f047607c4312848d08fa05f42808519071209ec1c3830d091200dc3ff80230bc2084c111839b044a071c04382590a3e1ba414d82970232050403185b909ce08fc269818904e109663a080a10a561b5412d828480471ffc1868647025614641cb80370da205b407d822304561ae4262802309ee08d43a0852f0dd206de0e0828700e206da11ac36104ea23dc1e1836f0e6907c60a4873f091a11f40be8501061a191c28c827b072e121439e80370da207c411a862504771ffc06a41f18a7207c211ac12b0aa21ae414e8735046a168c15481f0846b174c40f81f18ee61d020a4c91502de088c26280e681ab198c3ea85e0809b017c37440378dd2004431286e9029209bc13e81ab01aa1d04374804d0d7222dc3348037048e013c0dfc3390e69052637487cf02960a5c0df81ab022a0952026c27902960a5c02681aa81af04cc09f803481ab138406a86e880bf114427a84e50e6a154435c84fb064a1ed43a084ab046a1094334805f0da209d406b81f10c49017e25f84c502920a5c300805e846b13d427287350aa21ae427d87b50e820c94255826f01ae18940f886690aa213ec030832483e3030c1b08247046a1614063855903e1086606882490cd105ce0ef8034806f052c14b813f006d058613d82570a9d03fe09684f68157083427384d280af12fc46f80ff00ae0584055415f848e226202bc0ff00ae057c055c17301fe140427f84c70896215420780130055015e07f850109fe2154055400380ae000a0c0c057030106260a1818883c309d40c182470e3d05ce07f8409109d03fe28084ff098e05cc2438013002a002c0d080fe82e7131c1fd406b80d61c3a05fc33709ed02de07c80b6815700540b9407d815613ba03ac25d027e011a02bc05706721c6c03e843108a2112c148872900ea1c8a03ec05706120c2c18384f509f602841b080be80af015c396807d014214d429b87290273031c3b5407d89ea13dc02b872d018e114403e412588660c3a03ac0570e5a0c2c183830508d612b202dc4e5027213da02cc2570a39015e19c871b034e049402c82190b6a156402d871706ee16c42ec80750e521be416c82d500ae17d418580ad0f7e1cc435a853903c101d6228855111961ad438d81a7024a016410c85b50ab2016c38b8309060e0d3c06185f10c41016e184830706c60d2202cc1a708620164394855100b61c8c21a866510e60184372405b80b21ca4218823a80b31c6c09280590e2e0d8c21887730e6214e42a94059834e01d434d82d905ae0b5402d805900ae09643948433086e0b6c160866484b310c40d3823b0e4610d43e58664824b031c0d380750d3613dc27d84c5097e088c28b85190812086c39184db0e2d046e12c8519071e046c092425984f6096409283d285bb07a425140d981b20b3610d85188007098400142cb848a15c2026c11900990b0e122881a85830ddc3c840d9825a03620a0c3d502810aee1ea83ba856b0f541db42b387aa0ed2152c3d506450a861ea83ce85270f541dc404787e2011a145c3ef008d0a0e1f98046827f04fc02341338266011a13dc39f008d09de1f38046827b04f4023426787d2011a12ec321008d09661f2804684af0ea402342538636011a128c3ab008d08a61f1804684370e9c02341b38702011a09cc36d008d04c609c8046825b0dcc02340d9899213fc2808130818f0df4023407580ea031a064c843008d01d603a80c90c420924122866511c21ad2064c0750fae199412183350d6901f629d872880eb136403a401b8036022a03ac07506c213ec22580c680eb01d426f871680eb01d405083770fa2031a03ac72d00ea01f402385390e520ddc26e872308fe1e9c26080d880fb0c2418583a708e60cec24086cd0d6a09d429485dd0b0e06cc06440758e5a01d4023812d0e62028403e80c789ba1c8a03ec3a706ea1c9c19680c700fa1012096c3a706120cec24086cd0d6a1b1c0c180c98a0a199203ac0c900ea168a064c0c90e5901d63bb85d3043210c41bb80750fed0326184830507b20e5c09684dd0e46086c321812b0192188210dc309060a0f641cb87a506220acc278836b0e350866183830b0835085e27388dc82ab13bc29c84e709ca055437541e18a46148413b83c6815311443f9404d822e04543fd4047808e0134351404789b2011a037c0a111bd013602686290faa011c05485fb0da601ba054c04d0c5202a41128195898a211a0abc43708de07b424f85350ad10536123869c81ab1f3c13f80d50a120a5c2968145037e166a026c0471236011c026806f89aa1d3a026c377019a0bbc048822f0f220072023c6ed032a211c0ca8157009a1a8c3aa806f008e131425f87b1044a145c45f865d029a1ffc3068492832b01bc023804d0d461d5431481e108b21efc27b84fb0eae131425f82bf09ca088c28b88bf0812085c33688730fc60e6c0ca8582842f1af43a180c3048e1dac04a875283c318a40378047009a1a8c3aa83770cba081c33681e1042a1a0c22584370aa21dcc42784f50d7a1d5c3e984c5048e060c344822307ae07b40a7856b031d07861bb81e0840f)) (q (ReplayFast.packedGroup 6 0xa6414d85b90246076401a41bf823a1f5c22b80cb0c26034427a85510142013c31d406d8a321584036415b8426067202cc15b00b106f625f882480ff0ddc03f41a5834a0ddc27b84bf0f4906ee10c8624835f017c39e41a580461a7c26e873900ae152c1a18517074a1e220cbc50300ae1b5a055c52b0a5a0a241504005815600120c8c0570a2d05d615780b5068105c6128851882cb0b3428e84c909fe1c0419e403180620a5a02cc3f900b101be037868b089613ec1bb81650d0901be037817082cb01bc26b868e8293060c119406f8cfe052433c819100de195c22b84fb109e081c289851880df05940a4867900de1a2c0d28377016a0abc47884f682cb06340c881490cf201bc0d78165019a0ce434381970a2e146445f8175015a0ddc1d086910f7e1dac2bc87130cf619f429c88ae82eb01bc0ba41a589b61a120cbc4cb097e089411184f70a8221c20c8c1490cf2065c0c88656832f03e43f18545114506460b283390d0e065c33d80c3035e0d9c037868b032212fc15f80a10a2e1e640c187870e2506460b283390d0e065c33d80c3035e0d9c037868b09ea1144148868d03061e1c34887710321065e0a48679112203e40b280cd09ce03ec1068327032d05260378148809f09d4027406f835e05940dd8637025606f4226806f11be13ec2ae84c509ca0d8442886870cf2030c04b823104de09d4045833b00a621fc0d241bd837618dc02b81af02ca195c07b867b048e146410a8517030606941d086850ada0ce434341bb80ae145c28c83a5034906de10681ca835f00a406381650f7e19ec27b84e501421a1c061876b01961a3432b8247012906a613d8518834b11e42ce41978cf218dc3a682a683231b9c4618517074a10ac22d842f0a56049c06a41898a32230c18b82b482cb059430b87d902eb1a1426d868a806f0cec02982ff006d05c626a868e82cb185c3578779098a219c33c844b029313743454029818e00a208bc48708f2004a08ac27b002503760ce819f01c60aec20240d5870e0a82067c329032d03060f38330815707d410f40a7814602d4071408d8ffe1e542df816d04090226450863a8103084c19540778142037c3a084f508962162034c7710ac2029c28c4059889e1fc2028c0a102ea13d2026c0a111b9012e026873c80471ba40258069004618943ea81910bc1008e026873d0096085403b8669086e016435c818300461a140f68069048e0144368820f0f9e08940a78171031e17842b5808904060f5c3a0405180ee19a402c86b9009a1cf4025809108961cd43b984fb00a21d0445780c680ef016435c804d0e7a012c0b4844d11a6237c3e780cb0f9a1cd405086d10a721894068889c80d31b4c02540678fae19a202cc0f70097013401186e9122a1cfc025805900ce01dc11182250a82009c03484f50522012c0118077044615041128027010202e4312806702ee050c13786850e7a19a40f687390672059435c82471165020601186e9122a1cfc025805900ce01dc11282230a82009c4238069897e138427380690b720a6c0ec820880ef019c137804b0cd21cf439c84c5041a13dc35c80770706189203bc4f500461a140f68153048e2014148406780b21b4439c873d009619a421c80230d0a07b437489150e7e11b414b829900d602040338209085e075c3a08077099e1314265820d09ee146435c827704ea14e447a827280ef245439f86e9052e008c025806b0532019c2178741010208240eb80590da21ce439e866908721a140f68153044608942a0802702ee051c03484bf09ee0a7c06e86b90c4a078413940698a32145c45f8109092602e417682b50279016637489150e7e008c10780530a0602ac45f80ed0925012e374891500961b44055808c8097016437480cf0e7a1ce4060804a80b31ba448a873f00ee1d0402c84590dce076c13b829a8097092c03b851f009607a414b829b0232032c0a088e90b71012e17c849f00461a1403b864704c210cc23685f90dfa012c25885bb0b8a16f42e985770b5a06ec0de82f303520694024806880970be424f843300461a14236804b0b8a12bc29c80cb88ae01ce06384fa80970be424f80230d0a01dc323826108da17e437e858d0aee06ec0de81a9034a0bc4039804b0196174c034c0690a7209342c740698bf21bf402d80690e6a09bc1e385288197127c219846d0b7612bc29c800304de01a2060c14f125102ae011873f0a06014c0658518811b083c14b82990416180408a850b04aa1f3c3f181d480ef1c54448834c80d30a5c14c8133041501663a080230e7e1dc437387a3117e00de24982ed0569008e01180370dd2017c39e80590e821e8c0e0873f0a7604cc09f81ab00d20a5a02cc5350a721cfc02c87850a2d014627a84fb014214e4063403780a21ba401180370cd2058c43b81fb01820a6a01bc7ff01aa18940db8023006e063412386b9041a139c2a881b101f605b42f0808d010e1e3c11f81af00e20a040c4827100ee02ac0e784650ef5014601b86d102921d04374805f0ffe1cf406a862500a207ec0d58669022e06c435c8899034d06de3ff822b038e089208bc0710266045c3c786b9113a06fa028c1490e821ba401180370da20a5c14d80c1025205bc46b873f0a3a145c1cb838b097e13fc27b817d04ee014411a86b88293008c3d181490e7d03060e981cd00ee) (ReplayFast.packedGroup 6 0x1efc2f380c30bdd028e01c80870a321324280807e802f005c08881dc811b07940f881db09ee132c19b8224807300e4083816d02ba1e54499875e80731f3c01c404782560aa42af826880730cbc008808b0fbe011c01c82230e2a1e543d9822b011a134405a841f025608e42d485f70c060d841b58537073a09d447b83c30b91011e3ef801100aa022c37b84ef0dea0b4c02384d1042608342ea80370d622274375836b02e9011e02a808b0dee055411380b5014607f2008c1cd018203dc116817101a604f4008829902460a6c0d58127008d05c606384f7097e130c06080ff059a00e411c40d3818e13dc26282250446009c25f84fb01a6008c0b884d50c8105c60438519117e05c413d879682ff0284081c0c709ed03de07b80c709ee1efc25f86c50a3222fc043827b07d903de26a80d28183034c06085aa81a7034c37b84ef01821bbc25586f5042a07cc081808b01ee00dc358889902c3032c32f40f781a603dc37740d381fe034c11288a50456084c0b685b281a703fc02d80930196031c014876b09f613dc3df84310896131405086bf0e8a19bc3ad82230306053c01385b30146026c011862b06ca091c06183d70ab615ac06982dd031d03060bf8161010f13fc0ff403784ca0152004c32f0ece00243b488570142021c01b806e810f0cbc3798773038a0624148406f8dce230c28b82b501fa0e1c4408215018214aa004c7670012194401bc1d31155002619781ad01f20024361820d0aa20a9c273857d051e0a8c043823f047a078c0c34009865e03e400480370db609d40e4862f00de211c25f81218a2e03f409041c9835a19cc12386810391002600482150c5e112c0d6867309ea154427286c30e92071e12381b9830615b2037c1c700dd05ce0b9806e807300e403741658372059207ec1b901f901b6036806e84130bd4037408d811a01ba034c06900dd080e2ed806e80d706e40354011802201ba0dbc1b9036d07fe2b0806e83cb079403741fb837215020fcc2bd00dd07d60dc87e683e71c8403741f18fba01ba079c1b901e507060e0806e83cf1fb403741df83720e4a0eec1f900dd06ae0d5806e83b7097c03741d78372124a0bbc1b902ed0756246806e82bb0574037416d82da01ba0b1c16300dd074e20888910a6608aa0e7c4a90ecd07360638458838f1f5433187ff002d07160da8713038906b637981cd0d5206b43ad844d11c2071a0d6c4db0359073626f81ac836b14043cc41ad835a022c0d781cd0d52001c02981b4839b1f3c3ca8442835b06bc0d682170d8506b60d7804d039a19440d78275035a1ebc3a481d30d520b0c2a681ce83a71f8c3ca872b088608aa0e7c2cb019507360e686a909b206943b341cd91221f8c2a2801680e301c403741c986721d220e2c9210a2e13fc280871081d324b44414005800a03a20e1c8ad00dd06c6011869e833f11a424484af03da01ba090c519117e0ad201bc7cf006e014c19d816d091a070c09082b482e712340ff82f704bd05be148855082970d54172413f83da1b7a08fc0c70e16047c315821b105d047e2a5892f023d04ce225862a823f09ec12b847a820f05bc03740ff8ffe01ba03ac1b300e9039624f85390eee174c2908437093e0c641e183c50301038e13d847480131f543698533001208aa06ec8210115036e21c81cc81af0ddc2a18377019a19d4042830f0eba035c3b5876681af060c1eb856b07b5006e47486c508ae1f5c27d863101a20d841bb80c30e7e04341e1834b0b3e15242c38107051a006c32940838786127c44287830bb2072a038c0570fa50156022861c8073039401c80550526016c09980d704ce09dc0d584f7052e13140ef82230fda089443c816302da036c15b81c880ab1ffc0988891021208ac0b681d2807303943ff81b9065e1ecc3ca87af0072015409881dd0e5e228438a82010116111c0b687f90b5217cc04185c880ab03943d78039052e1e543ff8071016a0cdc05380dd033a13ec27b813f098a05cc02a87ed039e114424740718f2a1ffc115822502da1314071819f057603fa01cc7950f661ffc0d581f300e200e40ff8133025e0374115822502da132c18f881103a903963ff81b9115a07040d8829b02960a640f481ab0116047c07287b30f2a1ebc0e281d5025a03fc27d84c509860afc0508431044608940ba814f088e107c0f085e683ab1e543ff81b901ba08ac112844702da1fe42d480170be6180c2e48535115d037605a833701b9071605981c481cb0a6414d81ab023e1ffc07282931122071405781d381c6067c15940e581ca008a0e2c22b038a042a072c4d70c8201ca023c1b301ca011c16384fa817b074c35680bd03aa0ddc1b780c70c321a7c35083c303ae1a940ed869309ae030c44286ab0b3e15242c38913020e0a3431c808b067613b402941db83ae03dc35241d7817a0ddc26d869e83ab0e0c05e41d388b20ddc1358802817b02f434b41cd858a1c1205ec76b017905362cf81018b0e052205ec7bf0d261aa427d889b067213ec22b865908961a9435084f70142135435581010b6217642db8587093e060c0e581cd0d2a09d40a689050a52186405e83bf027a03941638046839b13dc27084bf098a014c19d88bf023609ec2508075048102ee24f84af017607a421f41cb8a7222c20e3c7e302d221443e284cf042605ac0d084128247))) (q (q (ReplayFast.packedGroup 6 0xc411e40518346066c02882aa8067025c019409981ae18c2046c3a5000901be28081a880c71cd406186b880c3077c379405d8166001200cc65f00c6004400d801900ee028422c808d0cea1dc43d188c30dce017403781b5070a116c19c80aa80bb09ec11484b9070900660318669015a0184045851f00ce185403186690036005c0468675003202641b485390152146c2b3805d11220e5c27a8551000a139432d812b0cd609d427440a980c602a43344099819a146c2b3892f01320452066c01102ee009c11280bb818e214a02ec0570b8d0066046867500c2147c00d80170022088c07d822b098a132c109865b09ee13d428c85a1003202bc00280bb0a7209dc02e40bb80c2022c008843104ea033400d80170bc6198406880030b1616242ab85d701760a42068c4310036005c00881ef11ea0a42046c063093101860318669002220843e7802701a216840bb8061011903460318669015b1b4c054c4db0cdd018e031820f0f2a20843978223016a16840a280a90cea0cec281871880c71ecc008808b015a07a432f879501a619bc14b829b118202cc05a85a10422088c0a3814300c6135433a40638232006c0318141025a086c0b2406380c6034427084e7052903463d784f7084e0ccc36a85b8815b02b406840d38f2a1b4c28d82050b410346068867501531ecc3d780a90cd5034603b87b3010a06f433787af0cd60cbc00881a5000a1ecc30a80cd0036005c16685190fd20f0c29c812b06ce0e5c15f88f7036e1f92066c01b002e11a4237846d0cea064433740a9861e0d1c117801d08cd0276127806680eb09d4074406780ea136c0334075870601d43ec86ee80eb019c00d809d0f9a032c22584d70eba211c19c84bf015204f414c829b023607640358075006902a604380a901c6146204ec067013a02f43ec8011065e006c26b875d09ee12fc3fa8120813b137c033c09d019a02741bd806701a201dc26e80d30f861d72069c37b003613ec27b88e701b610c425f844b043a06343ad86bf1222127c06980870a3222fc1d0847481a7060c058856b0eee1e0204ec1b10f9a112c26e873880cf019c06880cd01a60dec27b84bf117e14641d087d7070a027426e866e81a71f5c33a40d18706034406940db857e1de2069c4fb09aa112c39c40d189b203363d980bc818304c400240a984ae082204cc057117d01460f1818a800b0264323800509b61932002c0e70132191c00d8651018219540288539034e127c0028635086e02a432984e70c76060c26d85250c9a16ec225819f0f9a014c309815f0115026600d86510182195402885390c7e069c24f80a90ca6001431a87af0c920ddc27b84fb0f7e12fc225863b0c9a060c48187070b62036c2ec81e9087e209a028c0a90ca6014404c81b309f6136c225864c8133030432a81a7000a18d400d86510c26040c273863b048e060c063809907ae13ec05e856b089600441ed864c8183116406380a90ca61164270851f034e006c1bb80c10c7d02a626a864d042a1354326801b0ca202a429a826b0ca902a626a864d0152033405080e681531354054864c819b1354326801b0ca2136405e801108de001431a81ed0ae60f0c04886488193138406440a9889601ca051c4b3062613e204cc00509ba1934042809880a3036432340058c7e032c051864d09aa115c00d8651037e18f40c6865309f61dcc27a800502f204740288377057e184c31d80830c8d028e00d8651089a1dcc32a80cb0146191c46f84e709ca0afc31d86490f9a020c30940a38146043c46e40a382d202f422684fb06ee026626f864680c3014c079811680bf127c21b84af07ae16ea00dc01b095613bc3b5837700c1006e09c84ab09de1834051805f015206bc00d86670c560da4069864d02560264066866f01a214f441884e50d7e1d1406183c30781033602f80a90036199c25584ef035e033405140d3836a0f7c28b89210f150336306862b064a114413685510e8a1afc1e180c3048e0534442401b895613bc05481af0146017c192860d0c621d741b480f1085a1b143a580c30786006c1a586750b3e091c080405f895613bc05484db00bd028e3da80768137004405e408d89ae19d2034c4ef09be06ba01cc53b007213bc030c4d7035d00e61bb85370019005e0d686728023005c01184db002200e426284f50266065401cc01101fe023411181e702da18ac04d85b2802303fc04680cd0672048c00880390446079c0b186bf05ca05ba01cc4cf041a088430180390d7d004609180ff002e008c0468011045a018426284f508ae03da030c06102460ce406980ff002e008c04680930022088c0f3806911921d141238399008d0186051833901a6004400b802306d2023404985370a72002419281c308a21dac09481070aa201843a586c50cea0f0c061840a8247005c088c4db0045041e043820303b607c40b981090a020ad207bc3390522112c46487450cde071c35f40d38146005c00880770382034c100812f0355034e01180a100ee13d414884510182135c32040c18ee20622051c0170046188c00b802300e208da046c1f9045605b44528225042616cc00b84db0bc101a608381630cdd00e622582b0802f02b401c80690f660cbc008808701fe1e543d7808d002e14e4051839707620e841d684cd092e002c1ae812b07860d9c15485a306ee) (ReplayFast.packedGroup 6 0x2dc3b880870dba02a400a80130016068406788bc80a302340be404f89b61cfa026c01b0ecd00c6000803109aa136c06f873e806300ec3b8817f0002013400d80df0061013628c80ff0221011e45f85170036075c3f18047044a23540ad4047813e02bc0ce403b817a00d626e80008067006c361402b8036045400f828b10ba075a006c6c310361d22002c11f0c61000600280010fc21a92002c6ef001a1ce400288e30d7d001600687390f5e1d1401d80350c5600043528245000a1b5c015804f0ee100ae00286d700021a9401d80350c5600cc00687390f5e1d141b3851901fe025c095867704ea0132002c03b006a18ac019800d0e721ebc3a28367000a006c01580fd00021a9419d8503023a0bfc04b812b08ea19dc230826f05320a5c0a882548077032c01940358fae00ce01986bf0f7e00341bb8738806700ac00d800501fa00ec019801b00021a9418e830f100100ce337862b001a1ce401980ff0a32132427f807e8067006c3ad80010d4a0924019857b0a8e00d4187403b800203344014035830602c2015c0050002021c0ea84750dba200a00fc1150a39001620b800508ea003439c83ad0a2a132403f400d8002137c35240058a02145a000c01b00221d6c000875d077a007c33781ed000a040c00d875b0142139c15f853500be1afa002c005001a1e5402e822504561344108802b1179003600089150eb90016000875d0072006c3ad8011003e19bc0f683bd01d617442ab800506ee0c3c21b84af093e003200fc0010eba1f8c00f85b311aa02d4002401f80021d743ca800589ae1ce2000c01b0eb61bbc0088001000a027400f81e903da0a5c14d866f023203e43f1807b007602143ca8034807703ec028401f803e1f8c01d8795010a08142d9403b803e0014000803590c2004400d80318a32145c45f80fd0215007e04e80050002004400d802501fa00c401384cb003d00c633780310a3223041cb87af0e8a02743158005000200ec049833709ee1efc05086bf048e011a018c7af0e8a004400d8005013a009407e84690cde18ac000803b0eb6132c3b884ff032e089445783c308ea1afc2b98185014d009600885170a3a132c25f8225017e009a00fc519117e042a002c6ef00361d6c0088031098a0834109821109ea13dc35f88c90b6608ac46a814f003e009433781ed006a18ac1b8810101c2023c00240358862091c1b782910e8a060c061811b031d00c6000803b0dde006c3ad8011044a088c052809f119202140a181470cde07b4018808d01e60414084847505320a6c27f889500d6076428b846908b60184078885f00690186050807709ee134c1a880d4806b09bc07888f50f7e139c213823f06a603d2018c01b0eb600443778223044a027c042866f03da0174052862b029e00ec288851906761c0c25f8197109e1df40878107006a018435f82810061018621881e10521000601d86ef0a220044033804500c2010c06081150a320cec265884f0002066411140618022011403380bb0196009a01dc03b00c2146425f810280c300ec04880670022045403084f709f6131422b802680c3031c01dc0910dde006c3ad80110a7202843b884f70a32145c45f80fd08ea042c030845d08b601dc073803b01c6041c06a829b01020d4403c813b09a6001410888c881231bbc00d875b00221b743d780450a7202843b885190a2e22fc23a845b00ee039c07180d4808b006c10d8044810b059c0ac85b280fb084c4494061841e035c076404381820a6a01dc0e301b600d2013c223044a07ec01380b8806f0b3c16480430549008601b86f503a2024427b803b0dd21314010405580ba037201bc03b0dd20ddc3e1803701dd011609680d2806f00ec37484b700761ba41bb87bf006e1ac402a804509de030c0308539113a1b24107802080c300ec37483770f7e00dc358830f008a13bc04a8160808b0114358803b11c61ba2022c1170cbe1dc4050803b0dd2006c116807d017a004401b8061008a1bbc0fa830f116620ec137856b01ce1ddc24d404580fa02f4022811700760214374407d80761ba426e807d0ddd047607f8518822f00ec02686e8812300ec1bb86e880fb0ddc3e1403b8b02069c03e80a1007620e432f403b80aa00ec008804509de006c0c68061086e0ce437580c50d62099404881830186046c0c781f5022e188a08dc56b0eea0522062c2a7023603ea048c6b104ca06e203ec04500fa0a9c07d80910236031411b411b841a139c0a5409180fa0834273803b09de0194469817a80fb00ec27780550d62020c37584db01221bba01dc16109de10dc008801b00c2046c24f80c700aa1efc35882650306136c377844b0fa212cc03e856b0b76063c0c9814f00761ff418a82d08237031c05087d1046d045e02b854b117e24bc046854e81f303e40a0410b81f20ad205cc0f9017100160858004822b0944002410f825e0012082c105000902be0578004821304240024107826e0012080c135000903fe1d88004813f027c00240a5814a001207bc3af000903ce1d9800481e3147c14a40e98a3e0f4a03bc52b00ed039e296807681c70a2403b40db850e01da06bc27f00ed00be017818081a7152c0b240d1887204fa019c24900650326121814880cf032403340cd91d6019a059c01b0c1102b600d862e8157006c38640a9875a0822018c20d053e)) (q (ReplayFast.packedGroup 5 0x72c1f0862706ba04ac0464003800e01cc05e84df034e001419c822f000e1f3400580690076154431281bb0d72018c001810d0cd2060c21b80c90f6e02c2001c1a7000e00143e68339045e002c312873506ce154403186b9037601a41e185390bde22742ad808b001e014c19d801700050016002800700e5001604e81a7000e0014008804d0c6204ac006873f07320ce4131874b007a127c0e587bb055100460d380070036001401c84d901360ce405182630016073c24f80eb0b9a174c45884d70e69003600386e3001700741bb800d000e006c01b88dd05f621ba002c0070f9a001c03981a7000e006c0098339014600140e782630022022400586310046020c3a54011834e00bc062400b8072001c1318029004e0ce4008800b011200640d381ed08de055c13a857301ba0f0c05785c88027069c05e80070146204c002c007003600341bb801d005600dc01a804105c20b8c07b80048017002c0098025003e133c00a40278426027c1124025803e00940148213004e068201ec0390a720132000c19f000100ee0388000806b01640004033925e0002018c0570001007600e8000805f0194000402b83ee0002014c6d30001009e0b58000804b1f14000401f90a2000200bc479000100562098000802705a4000400d855a0002005c44f0001001e2258000800b033c03f4001800200d404d400381e60142000c013001a0ddc00580cd000e00540c68003000200143df80d90d8a091c04c4003861e0032000c00b000614e4000843903da11b424f80d10b76170c3f4857311ea1ddc1df811311a200bc15c80490b2600fc3134015801a0ddc01d87c90031001e009800b000600040038017025a036406680cb00521efc00280150cea00d4362815303da02f40f08054802f00840038001009e031c06080030956045400f82830a32094c27f81d6800f002c00180010a72003401d805d054e0224003830f01ba00640c18074801b200c10e80310361001e22b87e3000e213c02340078602235403e82248007000426a800309de00ec026801b035a019c02d8045000e02ec01340078006006c0d6806f0016030408a80430a3201ac27f80e90055000e00084d5009602b402f812b0002006c00b8153001600ec0d680b3015608740268009004a06c43d78469000e1d241b3800300660a9c06281850e55000e1308017045a091c13a800d0afe16142ba85890ac607ac01e800280bf00ec00d8013043a013400481b1023a01742658224809700ec00d80cd039e012c28880088063136c0004015824a0002005c00b00271354000400b80620044401893100621dc4043806d01521b740058013019a) (q (ReplayFast.packedGroup 1 0x1444018801b000e1f3419c80030a2e146427d8263006622fc1cb836106ee031c10380230032002421b849f0a7200042dd85c30b32174c2d3802d01ca) (ReplayFast.packedGroup 0 0x1081a7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h32 h58 h60 h92 h94 h100 h122 h124 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1225,Z2537,Z3926⟩,⟨(R u71 Z368 71),Z1584,Z2791,Z4004⟩,⟨Z682,(R u101 Z1940 101),(R u121 Z3137 121),Z4088⟩,⟨Z924,(R u124 Z2268 124),Z3575,Z924⟩⟩,⟨⟨(R u65 Z65 65),Z1322,Z2621,Z3949⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),Z2815,Z4026⟩,⟨(R u71 Z746 71),(R u100 Z2055 100),(R (R Z3232 u59 59) u61 61),Z4119⟩,⟨(R Z1021 u92 92),Z2361,Z3756,(R Z1021 u92 92)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1392 u92 92),(R u124 (R u100 Z2681 100) 124),Z3967⟩,⟨Z499,(R u100 Z1847 100),(R u121 Z2936 121),Z4045⟩,⟨Z806,(R Z2167 u122 122),Z3322,Z4139⟩,⟨Z1106,Z2385,Z3830,Z1106⟩⟩,⟨⟨(R u71 Z320 71),Z1508,(R u101 Z2736 101),Z3985⟩,⟨(R Z593 u92 92),(R u101 Z1891 101),(R u124 (R u121 Z3026 121) 124),(R Z4065 u32 32)⟩,⟨Z899,Z2223,Z3436,Z4158⟩,⟨(R u71 Z1171 71),Z2461,Z3898,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1231,Z2580,Z3931⟩,⟨(R u65 Z418 65),Z1589,Z2797,Z4010⟩,⟨Z691,(R u37 (R u7 Z1973 7) 37),(R u121 Z3144 121),Z4092⟩,⟨Z966,(R u101 Z2307 101),Z3591,Z966⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1339 u94 94) u122 122),Z2643,Z3953⟩,⟨Z480,(R u100 Z1749 100),Z2858,Z4030⟩,⟨Z758,(R u121 Z2100 121),(R (R Z3237 u59 59) u61 61),Z4124⟩,⟨Z1032,Z2369,Z3763,Z1032⟩⟩,⟨⟨Z261,Z1408,(R u100 Z2685 100),Z3972⟩,⟨Z541,(R u100 Z1865 100),(R u121 Z2940 121),(R Z4050 u32 32)⟩,⟨(R u65 Z849 65),(R (R Z2191 u41 41) u59 59),Z3339,Z4143⟩,⟨Z1121,Z2401,Z3866,Z1121⟩⟩,⟨⟨(R u71 Z328 71),Z1519,Z2753,Z3990⟩,⟨Z602,(R u101 Z1898 101),(R u121 Z3036 121),(R Z4070 u32 32)⟩,⟨Z905,Z2236,Z3452,Z4164⟩,⟨Z1182,Z2476,Z3904,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1270 121),(R Z2589 u122 122),Z3938⟩,⟨(R u65 Z430 65),Z1595,Z2801,Z4016⟩,⟨(R Z704 u94 94),(R u101 (R u71 Z1999 71) 101),Z3158,Z4099⟩,⟨Z994,(R u101 Z2317 101),Z3620,Z994⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1364 u25 25) u59 59),Z2647,Z3958⟩,⟨Z484,(R u100 Z1754 100),Z2882,(R Z4035 u32 32)⟩,⟨Z790,(R Z2139 u41 41),(R Z3261 u128 128),Z4130⟩,⟨Z1060,Z2374,Z3787,Z1060⟩⟩,⟨⟨Z289,(R (R Z1470 u25 25) u61 61),(R u124 (R u100 Z2690 100) 124),Z3976⟩,⟨Z568,(R u100 Z1869 100),(R u121 Z2944 121),Z4056⟩,⟨Z875,Z2197,Z3386,Z4148⟩,⟨(R Z1127 u94 94),Z2432,Z3877,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1564,Z2771,Z3994⟩,⟨Z635,(R u37 Z1909 37),(R u121 Z3041 121),(R Z4074 u32 32)⟩,⟨Z910,(R u124 Z2259 124),Z3515,Z910⟩,⟨Z1201,(R Z2486 u128 128),(R Z3910 u32 32),Z1201⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1279 121),Z2594,Z3942⟩,⟨Z453,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2805,Z4021⟩,⟨(R u71 Z739 71),Z2031,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4115⟩,⟨Z1009,Z2342,Z3716,Z1009⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1388 u92 92),Z2660,Z3962⟩,⟨Z488,Z1765,(R Z2909 u128 128),Z4041⟩,⟨Z800,Z2158,Z3272,Z4134⟩,⟨Z1076,Z2378,Z3823,Z1076⟩⟩,⟨⟨(R u7 Z315 7),(R Z1496 u94 94),(R u37 Z2716 37),Z3981⟩,⟨Z576,(R u37 Z1880 37),(R u58 (R u57 Z2953 57) 58),Z4060⟩,⟨Z892,Z2219,Z3401,Z4153⟩,⟨(R u71 Z1163 71),Z2456,Z3883,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z363 71),Z1580,Z2784,Z3999⟩,⟨Z652,(R u101 Z1934 101),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z4081⟩,⟨Z916,(R u100 Z2264 100),Z3564,Z916⟩,⟨Z1217,(R u121 Z2523 121),Z3921,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1226,Z2541,Z3927⟩,⟨(R u71 Z370 71),Z1585,Z2793,Z4007⟩,⟨Z683,(R u101 Z1941 101),(R u121 Z3138 121),Z4089⟩,⟨Z926,(R u124 (R u100 Z2269 100) 124),Z3577,Z926⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2624,Z3950⟩,⟨Z476,(R u101 (R u65 Z1698 65) 101),Z2837,Z4027⟩,⟨(R u71 Z748 71),Z2061,(R (R Z3233 u59 59) u61 61),Z4120⟩,⟨(R Z1022 u92 92),Z2362,Z3758,(R Z1022 u92 92)⟩⟩,⟨⟨(R u100 Z186 100),Z1396,(R u124 Z2682 124),Z3969⟩,⟨Z503,(R u100 Z1859 100),(R u121 Z2937 121),Z4046⟩,⟨(R u65 Z840 65),(R Z2168 u122 122),Z3328,Z4140⟩,⟨Z1109,Z2388,Z3831,Z1109⟩⟩,⟨⟨(R u71 Z321 71),Z1509,(R u101 Z2742 101),Z3986⟩,⟨(R Z596 u92 92),(R u101 Z1892 101),(R u124 (R u121 Z3027 121) 124),(R Z4066 u32 32)⟩,⟨Z901,Z2224,Z3437,Z4160⟩,⟨(R u71 Z1172 71),Z2462,Z3899,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1232,Z2583,Z3932⟩,⟨(R u65 Z421 65),Z1590,Z2798,Z4011⟩,⟨(R Z699 u94 94),(R u37 (R u7 Z1974 7) 37),(R u121 Z3149 121),Z4094⟩,⟨Z969,(R u101 Z2310 101),Z3594,Z969⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2644,Z3954⟩,⟨Z481,(R u100 Z1750 100),Z2859,Z4032⟩,⟨Z771,(R u121 Z2106 121),(R Z3258 u128 128),Z4125⟩,⟨(R Z1046 u5 5),Z2371,Z3764,(R Z1046 u5 5)⟩⟩,⟨⟨Z264,Z1447,(R u124 (R u100 Z2687 100) 124),Z3973⟩,⟨Z545,(R u100 Z1866 100),(R u121 Z2941 121),Z4052⟩,⟨(R u65 Z856 65),(R (R Z2193 u41 41) u59 59),Z3382,Z4145⟩,⟨(R Z1123 u94 94),Z2411,Z3868,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z330 71),Z1520,Z2764,Z3991⟩,⟨Z605,(R u101 Z1899 101),(R u121 Z3038 121),(R Z4071 u32 32)⟩,⟨Z906,(R u124 Z2252 124),Z3508,Z4167⟩,⟨Z1194,(R Z2482 u128 128),Z3906,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1271 121),(R Z2591 u122 122),Z3939⟩,⟨Z440,Z1604,Z2802,Z4017⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z2000 71) 101),(R Z3182 u61 61),Z4100⟩,⟨Z995,(R u101 Z2320 101),Z3651,Z995⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1365 u25 25) u59 59),Z2648,Z3959⟩,⟨Z485,Z1755,Z2898,Z4037⟩,⟨Z794,Z2147,(R Z3262 u128 128),Z4131⟩,⟨Z1067,Z2375,Z3789,Z1067⟩⟩,⟨⟨Z293,Z1484,(R u124 Z2691 124),Z3978⟩,⟨Z569,(R u100 Z1870 100),(R (R u121 Z2945 121) u122 122),Z4057⟩,⟨Z877,Z2200,Z3388,Z4149⟩,⟨(R Z1128 u94 94),Z2434,Z3880,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z338 7),Z1565,Z2772,Z3995⟩,⟨Z644,(R u37 Z1912 37),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R Z4075 u32 32)⟩,⟨Z911,(R u100 Z2260 100),Z3524,Z911⟩,⟨Z1210,(R Z2487 u128 128),Z3914,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1280 121),(R (R Z2615 u49 49) u59 59),Z3944⟩,⟨Z469,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2806,Z4023⟩,⟨(R u71 Z740 71),(R u100 Z2048 100),(R (R Z3209 u94 94) u122 122),Z4116⟩,⟨(R Z1017 u92 92),Z2344,Z3719,(R Z1017 u92 92)⟩⟩,⟨⟨Z141,(R Z1389 u92 92),(R u124 Z2675 124),Z3963⟩,⟨Z490,(R Z1787 u36 36),(R Z2910 u128 128),Z4042⟩,⟨Z801,Z2161,Z3278,Z4135⟩,⟨Z1098,Z2379,Z3826,Z1098⟩⟩,⟨⟨(R u7 Z316 7),(R Z1497 u94 94),(R u101 Z2729 101),Z3982⟩,⟨Z583,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2954 57) 58),Z4061⟩,⟨Z894,Z2220,Z3432,Z4154⟩,⟨(R u71 Z1165 71),Z2458,Z3884,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1581,Z2786,Z4000⟩,⟨Z675,(R u101 Z1936 101),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z4084⟩,⟨Z917,(R u124 Z2265 124),Z3568,Z917⟩,⟨Z1219,(R u121 Z2525 121),Z3922,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1227,(R Z2564 u49 49),Z3928⟩,⟨(R (R Z410 u25 25) u41 41),Z1586,Z2794,Z4008⟩,⟨Z685,(R u37 (R u7 Z1962 7) 37),(R u121 Z3142 121),Z4090⟩,⟨Z958,(R u37 Z2291 37),Z3578,Z958⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2641,Z3951⟩,⟨Z478,(R u101 (R u65 Z1703 65) 101),Z2855,Z4028⟩,⟨(R u71 Z749 71),(R u121 Z2093 121),(R (R Z3234 u59 59) u61 61),Z4121⟩,⟨Z1025,Z2365,Z3760,Z1025⟩⟩,⟨⟨(R u100 Z187 100),Z1397,(R u100 Z2683 100),Z3970⟩,⟨Z535,(R u100 Z1862 100),(R u121 Z2938 121),Z4048⟩,⟨(R u65 Z843 65),(R Z2169 u122 122),Z3333,Z4141⟩,⟨Z1114,Z2392,Z3832,Z1114⟩⟩,⟨⟨(R u71 Z322 71),Z1510,(R u101 Z2746 101),Z3988⟩,⟨(R Z597 u92 92),(R u101 Z1895 101),(R u124 (R u121 Z3028 121) 124),(R Z4068 u32 32)⟩,⟨Z902,Z2227,Z3439,Z4161⟩,⟨(R u71 Z1174 71),Z2465,Z3900,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1265 121),Z2586,Z3935⟩,⟨(R u65 Z422 65),Z1591,Z2799,Z4013⟩,⟨(R Z701 u94 94),(R u101 (R u71 Z1988 71) 101),(R u121 Z3150 121),Z4095⟩,⟨Z970,(R u101 Z2311 101),Z3596,Z970⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1341,Z2645,Z3955⟩,⟨Z482,(R u100 Z1752 100),Z2880,Z4033⟩,⟨Z776,Z2112,(R Z3259 u128 128),Z4128⟩,⟨Z1051,Z2372,Z3776,Z1051⟩⟩,⟨⟨Z284,Z1461,(R u124 Z2688 124),Z3974⟩,⟨Z546,(R u100 Z1867 100),(R u121 Z2942 121),Z4054⟩,⟨Z859,(R (R Z2194 u41 41) u59 59),Z3384,Z4146⟩,⟨(R Z1124 u94 94),Z2424,Z3873,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1526 u32 32),Z2766,Z3992⟩,⟨(R Z621 u5 5),(R u101 Z1901 101),(R u121 Z3039 121),(R Z4072 u32 32)⟩,⟨Z907,(R u124 Z2255 124),Z3509,Z907⟩,⟨Z1195,(R Z2484 u128 128),Z3908,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1274 121),(R Z2592 u122 122),Z3940⟩,⟨Z451,Z1605,Z2803,Z4018⟩,⟨(R u71 Z733 71),Z2011,(R (R Z3205 u122 122) u128 128),Z4102⟩,⟨Z1000,Z2325,Z3663,Z1000⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1366 u59 59),Z2651,Z3960⟩,⟨Z486,Z1758,Z2904,Z4039⟩,⟨Z796,Z2150,Z3266,Z4132⟩,⟨(R Z1072 u69 69),Z2376,Z3791,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1494 u94 94),(R u100 Z2692 100),Z3979⟩,⟨Z572,(R u37 Z1873 37),(R u58 (R u57 Z2951 57) 58),Z4058⟩,⟨Z879,Z2217,Z3390,Z4151⟩,⟨(R u71 Z1158 71),Z2435,Z3881,(R u71 Z1158 71)⟩⟩,⟨⟨Z360,Z1566,Z2780,Z3997⟩,⟨(R Z647 u69 69),(R u101 Z1932 101),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),(R Z4077 u32 32)⟩,⟨Z912,(R u124 Z2261 124),Z3528,Z912⟩,⟨Z1213,(R u121 Z2516 121),Z3917,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1288,(R (R Z2616 u49 49) u59 59),(R Z3945 u32 32)⟩,⟨Z470,(R u37 (R u1 Z1666 1) 37),Z2808,Z4024⟩,⟨(R u71 Z742 71),(R u100 Z2049 100),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4117⟩,⟨(R Z1018 u92 92),Z2345,Z3722,(R Z1018 u92 92)⟩⟩,⟨⟨Z155,(R Z1390 u92 92),(R u100 Z2676 100),Z3964⟩,⟨Z493,(R u100 Z1799 100),(R Z2911 u128 128),Z4043⟩,⟨Z803,(R Z2164 u122 122),Z3319,Z4136⟩,⟨Z1102,Z2381,Z3827,Z1102⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1498 u94 94),(R u101 Z2732 101),Z3983⟩,⟨Z585,(R u101 Z1889 101),(R u58 (R u57 Z2955 57) 58),Z4063⟩,⟨Z895,Z2221,Z3433,Z4156⟩,⟨(R u71 Z1167 71),Z2459,Z3886,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1582,Z2788,Z4001⟩,⟨Z678,(R u101 Z1937 101),(R u121 Z3132 121),Z4085⟩,⟨Z919,(R u124 (R u100 Z2266 100) 124),Z3572,Z919⟩,⟨Z1222,(R u121 Z2529 121),Z3923,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1228,Z2579,Z3930⟩,⟨(R u65 Z415 65),Z1588,Z2796,Z4009⟩,⟨Z687,(R u37 (R u7 Z1971 7) 37),(R u121 Z3143 121),Z4091⟩,⟨Z964,(R u101 Z2304 101),Z3579,Z964⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1338 u92 92) u122 122),Z2642,Z3952⟩,⟨Z479,(R u101 (R u65 Z1704 65) 101),Z2856,Z4029⟩,⟨(R u71 Z751 71),(R u121 Z2096 121),(R Z3236 u59 59),Z4123⟩,⟨Z1028,Z2367,Z3762,Z1028⟩⟩,⟨⟨Z188,Z1402,(R u124 Z2684 124),Z3971⟩,⟨Z540,(R u100 Z1863 100),(R u121 Z2939 121),Z4049⟩,⟨(R u65 Z847 65),Z2170,Z3335,Z4142⟩,⟨Z1115,Z2394,Z3861,Z1115⟩⟩,⟨⟨(R u71 Z327 71),Z1517,Z2748,Z3989⟩,⟨Z599,(R u101 Z1896 101),(R u124 (R u121 Z3029 121) 124),(R Z4069 u32 32)⟩,⟨Z904,Z2230,Z3446,Z4163⟩,⟨(R u71 Z1175 71),Z2474,Z3902,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1268 121),(R Z2588 u122 122),Z3936⟩,⟨(R u65 Z424 65),Z1594,Z2800,Z4015⟩,⟨(R Z702 u94 94),(R u101 (R u71 Z1997 71) 101),Z3155,Z4096⟩,⟨Z992,(R u101 Z2316 101),Z3598,Z992⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1363 u25 25) u59 59),Z2646,Z3956⟩,⟨Z483,(R u100 Z1753 100),Z2881,Z4034⟩,⟨Z787,Z2117,(R Z3260 u128 128),Z4129⟩,⟨Z1054,Z2373,Z3784,Z1054⟩⟩,⟨⟨Z287,(R (R Z1469 u25 25) u61 61),(R u100 Z2689 100),Z3975⟩,⟨Z567,(R u100 Z1868 100),(R u121 Z2943 121),Z4055⟩,⟨Z864,(R Z2195 u59 59),Z3385,Z4147⟩,⟨(R Z1126 u94 94),Z2430,Z3875,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z332 71),Z1553,Z2768,Z3993⟩,⟨Z628,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),(R Z4073 u32 32)⟩,⟨Z908,(R u124 (R u100 Z2257 100) 124),Z3512,Z908⟩,⟨Z1198,(R Z2485 u128 128),(R Z3909 u32 32),Z1198⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1276 121),(R Z2593 u122 122),Z3941⟩,⟨Z452,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2804,(R Z4019 u32 32)⟩,⟨(R u71 Z736 71),Z2025,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4114⟩,⟨Z1003,Z2329,Z3707,Z1003⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1367 u25 25) u59 59),Z2654,Z3961⟩,⟨Z487,Z1763,(R Z2906 u128 128),Z4040⟩,⟨Z798,Z2156,Z3267,Z4133⟩,⟨(R Z1075 u69 69),Z2377,Z3792,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z306 7),(R Z1495 u94 94),(R u124 (R u100 Z2693 100) 124),Z3980⟩,⟨Z573,(R u37 Z1879 37),(R u58 (R u57 Z2952 57) 58),Z4059⟩,⟨Z891,Z2218,Z3397,Z4152⟩,⟨(R u71 Z1161 71),Z2440,Z3882,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1571,Z2781,Z3998⟩,⟨(R Z651 u69 69),(R u101 Z1933 101),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),(R Z4078 u32 32)⟩,⟨Z913,(R u124 (R u100 Z2263 100) 124),Z3534,Z913⟩,⟨Z1215,(R u121 Z2519 121),Z3920,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1309 u25 25),(R (R Z2618 u49 49) u59 59),Z3947⟩,⟨Z472,(R u37 (R u1 Z1672 1) 37),Z2811,Z4025⟩,⟨(R u71 Z745 71),(R u100 Z2054 100),Z3211,Z4118⟩,⟨(R Z1020 u92 92),Z2358,Z3724,(R Z1020 u92 92)⟩⟩,⟨⟨Z158,(R Z1391 u92 92),(R u124 Z2678 124),(R Z3965 u32 32)⟩,⟨Z496,Z1817,(R u121 Z2935 121),Z4044⟩,⟨Z804,(R Z2166 u122 122),Z3321,Z4138⟩,⟨Z1103,Z2382,Z3829,Z1103⟩⟩,⟨⟨(R u71 Z319 71),Z1505,(R u101 Z2734 101),(R Z3984 u32 32)⟩,⟨Z587,(R u101 Z1890 101),(R u58 (R u57 Z2956 57) 58),Z4064⟩,⟨Z897,Z2222,Z3434,Z4157⟩,⟨(R u71 Z1169 71),Z2460,Z3896,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1583,Z2790,(R Z4002 u32 32)⟩,⟨Z679,(R u101 Z1939 101),(R u121 Z3136 121),Z4086⟩,⟨Z922,(R u100 Z2267 100),Z3574,Z922⟩,⟨Z1223,(R u121 Z2532 121),Z3924,Z1223⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
