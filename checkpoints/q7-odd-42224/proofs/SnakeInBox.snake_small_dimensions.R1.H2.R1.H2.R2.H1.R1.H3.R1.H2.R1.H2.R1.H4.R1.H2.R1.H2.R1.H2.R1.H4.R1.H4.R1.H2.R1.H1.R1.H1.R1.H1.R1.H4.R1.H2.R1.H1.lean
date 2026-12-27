import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2264376 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12214919222) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275619) (lf 96716463925156082222497824) (lf 59930565189677)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994520702001000833058) (lf 14832738445) (lf 1900760)) (node (node (lf 84023517438318590189256710) (lf 139650460008506) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766673) (lf 53332287332377) (lf 3277083)) (node (node (lf 8117414157133615939724) (lf 126458870415456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 104466155389082) (lf 123709890961617) (lf 3391829))) (node (node (node (lf 4630814725) (lf 15435874311) (lf 4630814725) (lf 4630814725)) (lf 94569275629700) (lf 55530505183301) (lf 62129856929895)) (node (node (lf 9731940489) (lf 11543371820) (lf 9731940489) (lf 9731940489)) (lf 130303739125925) (lf 101553901350691461298487312) (lf 115457101795695841518534718)) (node (node (lf 48930482233365) (lf 1597524) (lf 48930482233365) (lf 48930482233365)) (lf 3959840803) (lf 14967070875) (lf 3244331)) (node (lf 12819095707) (lf 33538661785629) (lf 59930162274341) (lf 3514795))) (node (node (node (lf 1237127) (lf 10201194520) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 40136939708425) (lf 1974385)) (node (node (lf 84672462880915) (lf 1695796) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 51132995624981) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 14362001480) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407855654) (lf 123709890977949) (lf 3473719)) (node (lf 88521357631641) (lf 35738356211743) (lf 130857454854342) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 10469572636) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 1925315) (lf 974931)) (node (node (lf 46732801122309) (lf 123157516910646) (lf 46732801122309) (lf 46732801122309)) (lf 62125695688745) (lf 122610110881943) (lf 3293449)) (node (node (lf 981871590655615122) (lf 16107044943) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558553) (lf 140202833862871) (lf 3162439)) (node (lf 8264866511433774596240) (lf 105015911309487) (lf 16175145191) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 12886007872) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 106115624304800) (lf 62129722662957)) (node (node (lf 1187975) (lf 11274977320) (lf 1187975) (lf 1187975)) (lf 129205167038635) (lf 647239) (lf 1007675)) (node (node (lf 118208171548823) (lf 12885549120) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 123709622509721) (lf 3522845)) (node (node (lf 4228128799) (lf 16107044964) (lf 4228128799) (lf 4228128799)) (lf 4362575931) (lf 1013431976714698912) (lf 3539285))) (node (node (node (lf 10000375941) (lf 17046683655) (lf 10000375941) (lf 10000375941)) (lf 30239724216359) (lf 55531042086981) (lf 132507192090855)) (node (node (lf 11879456905) (lf 123156845821996) (lf 11879456905) (lf 11879456905)) (lf 130303739076749) (lf 132506252353681) (lf 17114579134)) (node (node (lf 84628054252196339615170568) (lf 15033983072) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 33538930286613) (lf 6510321755) (lf 3522861)) (node (lf 14966841503) (lf 106115557187757) (lf 13134568224772871192612) (lf 3424613))) (node (node (node (lf 22541666164741) (lf 123155503644696) (lf 22541666164741) (lf 22541666164741)) (lf 8486285992611741450374) (lf 99135754527523827993837576) (lf 132507192107241)) (node (node (lf 46730922074131) (lf 819252) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 51132995510293) (lf 3285391)) (node (node (lf 972865490711117960) (lf 16107044936) (lf 972865490711117960) (lf 972865490711117960)) (lf 93696104730988573316399126) (lf 121510666272924) (lf 3391803)) (node (lf 123705863954585) (lf 69823216672815) (lf 130857387475110) (lf 3473779))) (node (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (lf 128104447385737) (lf 6241787981) (lf 1007667)) (node (node (lf 83572884127876) (lf 139650191573046) (lf 83572884127876) (lf 83572884127876)) (lf 35737416572945) (lf 122060287959190) (lf 3244303)) (node (node (lf 85837127663781805736280084) (lf 14362001492) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339638497305) (lf 140202699579551) (lf 3408201)) (node (lf 3422855203) (lf 140200551866527) (lf 131957033582760) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 688135) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 565315) (lf 7315693613)) (node (node (lf 1433735) (lf 126455112319016) (lf 1433735) (lf 1433735)) (lf 59926672416811) (lf 1695943) (lf 8255266875)) (node (node (lf 118209782210711) (lf 123158187999296) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497287824) (lf 1794139) (lf 3309861)) (node (node (lf 4228112407) (lf 139654083887216) (lf 4228112407) (lf 4228112407)) (lf 33539064438813) (lf 7181475939) (lf 3490135))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 13691822274) (lf 140203907735727)) (node (node (lf 14027202705) (lf 139649520484396) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 5839167571) (lf 1040449)) (node (node (lf 84122774184073) (lf 15436636262) (lf 84122774184073) (lf 84122774184073)) (lf 11363464596172608782356) (lf 6510321749) (lf 3391797)) (node (lf 53328528793625) (lf 105565801365676) (lf 108203214782563847118798886) (lf 3359079))) (node (node (node (lf 40134926016521) (lf 139648178307096) (lf 40134926016521) (lf 40134926016521)) (lf 22542605918217) (lf 12175328519692063703106) (lf 132506789224625)) (node (node (lf 29139004497941) (lf 102266795671606) (lf 29139004497941) (lf 29139004497941)) (lf 16040452267) (lf 12544200348022960848916) (lf 3416479)) (node (node (lf 50031738724379) (lf 14362001487) (lf 50031738724379) (lf 50031738724379)) (lf 12752183446) (lf 69825498701911) (lf 3350935)) (node (lf 123705863938201) (lf 106115691405487) (lf 57731273498665) (lf 3449251))) (node (node (node (lf 86321394720901) (lf 131951865233436) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 7315628109) (lf 13651140118577370775602)) (node (node (lf 30238247673875) (lf 12482895930) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 1777753) (lf 3358995)) (node (node (lf 121506840682651) (lf 16107044948) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665754) (lf 1843297) (lf 3162443)) (node (lf 11208532131) (lf 9371810785588483047582) (lf 7181459499) (lf 10470088732)))) (node (node (node (node (lf 872488965) (lf 15033171975) (lf 872488965) (lf 872488965)) (lf 95119098552453) (lf 1614019) (lf 132507057627309)) (node (node (lf 1187857) (lf 100067101294636) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 53331750395977) (lf 893021)) (node (node (lf 1253401) (lf 139650862661696) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 6107586587) (lf 3424553)) (node (lf 10805829783) (lf 4362575925) (lf 106993846205060452603936802) (lf 3211615))) (node (node (node (lf 188423) (lf 105563317338136) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 98530627489893313900199942) (lf 8855513644349823500462)) (node (node (lf 3422724115) (lf 548916) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 5839151123) (lf 925761)) (node (node (lf 119307280507017) (lf 17047249022) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 6241820749) (lf 3522869)) (node (lf 35736342700049) (lf 1564735) (lf 108203214782563297027211302) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 100066027552796) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347790445215167578120) (lf 1925325) (lf 1085498367650955440)) (node (node (lf 46732801155093) (lf 12214460470) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 103367511432038939215151126) (lf 3547567)) (node (node (lf 102814874558611) (lf 819279) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558581) (lf 69825364418591) (lf 3522881)) (node (lf 106113677861009) (lf 106115691372703) (lf 62129454227529) (lf 3391869))) (node (node (node (lf 112711552868493) (lf 100066832859176) (lf 112711552868493) (lf 112711552868493)) (lf 1400875) (lf 15906513101) (lf 7986798679)) (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 53332287348809) (lf 3490073)) (node (node (lf 121508719730837) (lf 126458199326806) (lf 121508719730837) (lf 121508719730837)) (lf 104466222637226) (lf 123710025212121) (lf 3293515)) (node (lf 1351717) (lf 4362592317) (lf 130857723322538) (lf 11543830572))))) (node (node (node (node (node (lf 1106053) (lf 12482723847) (lf 1106053) (lf 1106053)) (lf 29140078370853) (lf 106115691421873) (lf 7315742765)) (node (node (lf 139271) (lf 11274879016) (lf 139271) (lf 139271)) (lf 10994736874783114616866) (lf 15906480269) (lf 1040507)) (node (node (lf 100615582834835) (lf 12885450816) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 48933972287513) (lf 3326235)) (node (node (lf 8117414155484147122316) (lf 131956428636256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1548349) (lf 123709622460577) (lf 3424597))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 55531042054213) (lf 69826572574823)) (node (node (lf 10805715085) (lf 13892943916) (lf 10805715085) (lf 10805715085)) (lf 130304007577765) (lf 132506252353741) (lf 140203773386943)) (node (node (lf 31337759285257) (lf 14362001475) (lf 31337759285257) (lf 31337759285257)) (lf 3959840787) (lf 122060556427418) (lf 3309867)) (node (lf 14966579355) (lf 4094074925) (lf 13134568226422340206660) (lf 3228003))) (node (node (node (lf 1368199) (lf 13892780056) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 57729259986953) (lf 62129856946257)) (node (node (lf 1220629) (lf 688180) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 46734814781461) (lf 3195139)) (node (node (lf 972865490711134356) (lf 15033172040) (lf 972865490711134356) (lf 972865490711134356)) (lf 93696104730989123407855638) (lf 123709890863261) (lf 3506487)) (node (lf 106113677910173) (lf 34638576148527) (lf 130857454854310) (lf 3482023))) (node (node (node (lf 684626317392527492) (lf 10469629980) (lf 684626317392527492) (lf 684626317392527492)) (lf 128104447402149) (lf 1925339) (lf 974899)) (node (node (lf 86321931657363) (lf 12214632502) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 119311441649815) (lf 3178765)) (node (node (lf 981886983952621714) (lf 16107823216) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772715033) (lf 123710025162911) (lf 3227975)) (node (lf 1335331) (lf 105015911309471) (lf 132506789404841) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 589831) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 869299194305052832) (lf 7584194605)) (node (node (lf 1302673) (lf 117659019165736) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 778319) (lf 8523833451)) (node (node (lf 118209782161559) (lf 13893107776) (lf 118209782161559) (lf 118209782161559)) (lf 132503030800529) (lf 14564384921) (lf 3178785)) (node (node (lf 6375612447) (lf 17046683748) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 1013431976446263456) (lf 3359063))) (node (node (node (lf 11074117765) (lf 17046757502) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 55531042021381) (lf 140203907735787)) (node (node (lf 14026940553) (lf 11543543852) (lf 14026940553) (lf 14026940553)) (lf 6936768500368374268044) (lf 1080987069898670284) (lf 140203706269886)) (node (node (lf 84628054252200188107210760) (lf 819267) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339638464533) (lf 6241869909) (lf 3178801)) (node (lf 1318945) (lf 106115557187741) (lf 13134568226422339960868) (lf 3457381))) (node (node (node (lf 40134925950981) (lf 10201366552) (lf 40134925950981) (lf 40134925950981)) (lf 8486322024707295297670) (lf 99135754527527676485877768) (lf 132507192107217)) (node (node (lf 29139004465171) (lf 15435874356) (lf 29139004465171) (lf 29139004465171)) (lf 16040468655) (lf 12544200349672429731908) (lf 3293443)) (node (node (lf 1269787) (lf 17046683720) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 123160135041180) (lf 3440955)) (node (lf 123708011454623) (lf 96114251527134608856825886) (lf 1908841) (lf 3506547))) (node (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (lf 128104984289417) (lf 7315529805) (lf 811091)) (node (node (lf 85771907383428) (lf 105565599039546) (lf 85771907383428) (lf 85771907383428)) (lf 62125695639569) (lf 118761685827734) (lf 3260687)) (node (node (lf 85837127663781805736230924) (lf 15033172052) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35737953443865) (lf 8265145767599913156766) (lf 3424585)) (node (lf 2886000675) (lf 140200551833775) (lf 7449976939) (lf 3441023)))) (node (node (node (node (lf 1597603) (lf 1106004) (lf 1597603) (lf 1597603)) (lf 88253503491431971867082756) (lf 581699) (lf 7315497005)) (node (node (lf 1433759) (lf 131952670539816) (lf 1433759) (lf 1433759)) (lf 59926672416781) (lf 1827023) (lf 1007725)) (node (node (lf 6715326495144419672198) (lf 12885721152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691421747) (lf 6376104027) (lf 3309863)) (node (lf 6375596055) (lf 4094124077) (lf 6778806307) (lf 3539287))) (node (node (node (lf 7231862348606289805445) (lf 10200973336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88858040197222780681601030) (lf 13222035588) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 12214255668) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 6107603027) (lf 8523751521)) (node (node (lf 119307280507029) (lf 16107044931) (lf 119307280507029) (lf 119307280507029)) (lf 11363446580124630417428) (lf 53332555767837) (lf 3424565)) (node (lf 18143888220177) (lf 105565801365660) (lf 108202919607636519910162470) (lf 3408231))) (node (node (node (lf 40134926082057) (lf 92369446043676) (lf 40134926082057) (lf 40134926082057)) (lf 31338833158153) (lf 1695949) (lf 1085498367919587536)) (node (node (lf 46731190542357) (lf 105565330604086) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 12544200349672429617172) (lf 3449251)) (node (node (lf 10404368998033204142098) (lf 14362992726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12282282134) (lf 53332690001951) (lf 3375425)) (node (lf 106113677893777) (lf 106115691405471) (lf 62129454243913) (lf 3187075))) (node (node (node (lf 95117487743109) (lf 139648446742556) (lf 95117487743109) (lf 95117487743109)) (lf 1044928033423917192) (lf 7315496973) (lf 8523800679)) (node (node (lf 47830433718291) (lf 13893058618) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849709) (lf 53332287348821) (lf 3277079)) (node (node (lf 121506572230805) (lf 17046683732) (lf 121506572230805) (lf 121506572230805)) (lf 94905178115550791936065562) (lf 53332690051153) (lf 3195211)) (node (lf 11476967587) (lf 9371806279240076607646) (lf 109412288176133265261609002) (lf 11274616839)))) (node (node (node (node (lf 2483101701) (lf 15033491552) (lf 2483101701) (lf 2483101701)) (lf 94569275629730) (lf 1630403) (lf 131957302051020)) (node (node (lf 2214731785) (lf 102266124582956) (lf 2214731785) (lf 2214731785)) (lf 97318390292621) (lf 62127843418185) (lf 761917)) (node (node (lf 18143619768341) (lf 589891) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 12819112095) (lf 35738221912093) (lf 59930430972003) (lf 3318163))) (node (node (node (lf 319495) (lf 10201096216) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 98531217785703672605851654) (lf 9372026984762365821102)) (node (node (lf 82814444134824463330082835) (lf 1597492) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 48933972369477) (lf 794689)) (node (node (lf 119307280490633) (lf 647240) (lf 119307280490633) (lf 119307280490633)) (lf 31339772698647) (lf 6241820701) (lf 3359031)) (node (lf 53328528744465) (lf 35738356244535) (lf 131407277777095) (lf 3506539))) (node (node (node (lf 84122371432581) (lf 102265050841116) (lf 84122371432581) (lf 84122371432581)) (lf 89464347826474012186542088) (lf 1794255) (lf 1085497268139327664)) (node (node (lf 29139004465157) (lf 13893025846) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 103367511405016791359471638) (lf 3383707)) (node (node (lf 120407060603027) (lf 1695844) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 105785658228184424664121374) (lf 3547567)) (node (lf 123705863905425) (lf 140200686117047) (lf 62129454227497) (lf 3416479))) (node (node (node (lf 95118293049477) (lf 102265856147496) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 14027432077) (lf 7986798647)) (node (node (lf 47830836371475) (lf 12483067962) (lf 47830836371475) (lf 47830836371475)) (lf 106114751766697) (lf 53332287348761) (lf 3522841)) (node (node (lf 6936696433977169445004) (lf 131955757547606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 104466222637210) (lf 123710025179345) (lf 3342667)) (node (lf 24741763391523) (lf 4362592305) (lf 1941613) (lf 425991))))) (node (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 869299194305052832) (lf 7584194661)) (node (node (lf 253969) (lf 11274936360) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 8707854109071898083468) (lf 1007723)) (node (node (lf 118207768879251) (lf 13087801408) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833297) (lf 53332287234073) (lf 3440925)) (node (node (lf 8117414157133615890572) (lf 139653010145376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738222026805) (lf 1013431976714764496) (lf 3473749))) (node (node (node (lf 10000343173) (lf 16107044871) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 46734143692805) (lf 69826438324327)) (node (node (lf 11879456909) (lf 11543412780) (lf 11879456909) (lf 11879456909)) (lf 130304812916909) (lf 123709085556881) (lf 17114710238)) (node (node (lf 84628054144109948558278664) (lf 14362894422) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 31339638579221) (lf 1810525) (lf 3440941)) (node (lf 12819095703) (lf 4094074909) (lf 13134568226422340206628) (lf 3375461))) (node (node (node (lf 1630343) (lf 10201235480) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 48933166948361) (lf 7584211025)) (node (node (lf 15944596496403) (lf 14362001460) (lf 15944596496403) (lf 15944596496403)) (lf 11879702699) (lf 51133264076869) (lf 3227907)) (node (node (lf 972861642219094152) (lf 819272) (lf 972861642219094152) (lf 972861642219094152)) (lf 93696104703966975552176150) (lf 123160135155916) (lf 3522871)) (node (lf 123705863954589) (lf 34638576148511) (lf 127558852591782) (lf 3359091))) (node (node (node (lf 756683911430455428) (lf 13892812828) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318121824393) (lf 1053962173398220994) (lf 1007715)) (node (node (lf 86321931657349) (lf 126456051843126) (lf 86321931657349) (lf 86321931657349)) (lf 26941055115281) (lf 122609976533143) (lf 3162383)) (node (node (lf 1286173) (lf 17046683727) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 140202833862815) (lf 3342663)) (node (lf 2617548835) (lf 140200551866551) (lf 15638257833) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 1105992) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 106115624206496) (lf 62129722466349)) (node (node (lf 1433745) (lf 123156577386536) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 909391) (lf 8523833435)) (node (node (lf 100615985488019) (lf 12885590080) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607889) (lf 15101272217) (lf 3457315)) (node (node (lf 2080595991) (lf 131956831289446) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 1013430876934635680) (lf 3408215))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 97926090784102505085681668) (lf 140203907735783)) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 1008921229322190992) (lf 1040497)) (node (node (lf 84628054252200188107194376) (lf 1597540) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 33538661720085) (lf 6241869853) (lf 3211569)) (node (lf 18144022470681) (lf 103916399599773) (lf 1892455) (lf 3506533))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 1384489) (lf 99135754527527676485861384) (lf 132507192074417)) (node (node (lf 46731190509587) (lf 16107044916) (lf 46731190509587) (lf 46731190509587)) (lf 11745452199) (lf 12544200349672429731860) (lf 3326211)) (node (node (lf 32437673631771) (lf 688207) (lf 32437673631771) (lf 32437673631771)) (lf 104465886920854) (lf 1826911) (lf 3277119)) (node (lf 88521223381137) (lf 96114251522628260181950494) (lf 62129454243941) (lf 3539315))) (node (node (node (lf 9887797112474236461060) (lf 10469802012) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 792726454291169416) (lf 6241755205) (lf 811059)) (node (node (lf 85772108734596) (lf 12482797626) (lf 85772108734596) (lf 85772108734596)) (lf 91882494582086001678942224) (lf 999917878962077846) (lf 3293455)) (node (node (lf 88521223397525) (lf 819284) (lf 88521223397525) (lf 88521223397525)) (lf 1531963) (lf 9371954918371161129118) (lf 3457353)) (node (lf 6644129827) (lf 140200551833759) (lf 7315742763) (lf 10200743943)))) (node (node (node (node (lf 873787397950718084) (lf 14362001415) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274378863047984037892) (lf 680003) (lf 110016382146554406048989228)) (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 90673421238059478307651620) (lf 1958095) (lf 1007709)) (node (node (lf 7895918115861830975622) (lf 126456722931776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959857203) (lf 6241869907) (lf 3375401)) (node (lf 6375858207) (lf 35738221977645) (lf 7181492323) (lf 3490139))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 88859811084653856798556166) (lf 1630279) (lf 140203773452463)) (node (node (lf 1204243) (lf 12482723892) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 5704933395) (lf 8523620417)) (node (node (lf 88520954929289) (lf 16107724912) (lf 88520954929289) (lf 88520954929289)) (lf 11363464594523139899412) (lf 6510321741) (lf 3473717)) (node (lf 35736342732825) (lf 103916332482716) (lf 108203214755541699262988326) (lf 3457383))) (node (node (node (lf 79790579942186610048679940) (lf 94568469331996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 89462576903014139050622984) (lf 1679555) (lf 1085498367919587504)) (node (node (lf 29138736029701) (lf 13087719478) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 1761367) (lf 3482023)) (node (node (lf 87421711769747) (lf 15033172047) (lf 87421711769747) (lf 87421711769747)) (lf 104465886920854) (lf 69825364451415) (lf 3408193)) (node (lf 123705863938193) (lf 140200686117051) (lf 62129454243881) (lf 3219847))) (node (node (node (lf 95118293082253) (lf 94569274638376) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957384) (lf 14027432133) (lf 8523800663)) (node (node (lf 30238650343447) (lf 12482936890) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 48934106603593) (lf 3375385)) (node (node (lf 121506840682645) (lf 123159664394326) (lf 121506840682645) (lf 121506840682645)) (lf 105015911211163) (lf 53332690051105) (lf 3244363)) (node (lf 11476983971) (lf 1581121) (lf 16040960235) (lf 11275395112)))) (node (node (node (node (lf 4630585349) (lf 819207) (lf 4630585349) (lf 4630585349)) (lf 92370051022980) (lf 1613893) (lf 130307833036972)) (node (node (lf 3288473609) (lf 105564659515436) (lf 3288473609) (lf 3288473609)) (lf 130304007577771) (lf 62127843385361) (lf 1711434935858593852)) (node (node (lf 13745439023113) (lf 1597512) (lf 13745439023113) (lf 13745439023113)) (lf 3691405347) (lf 14967087323) (lf 3506473)) (node (lf 14966595743) (lf 4362575917) (lf 59930162520101) (lf 3342687))) (node (node (node (lf 581639) (lf 13087473688) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 963883583311200390) (lf 9372026984762097385646)) (node (node (lf 10134659219) (lf 589876) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 48933972369429) (lf 7584096321)) (node (node (lf 119307817394313) (lf 1695816) (lf 119307817394313) (lf 119307817394313)) (lf 34638307581975) (lf 6241755165) (lf 3408183)) (node (lf 53330676293657) (lf 35738356244527) (lf 131407277777063) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 105563585773596) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826477860678582280) (lf 1925327) (lf 1007735)) (node (node (lf 46731190509573) (lf 12214501430) (lf 46731190509573) (lf 46731190509573)) (lf 26941189365801) (lf 103367511432038939215052822) (lf 3178761)) (node (node (lf 120409073885339) (lf 15435874383) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 123710025195735) (lf 3178821)) (node (lf 123708011454617) (lf 140200686117039) (lf 57731139051561) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 105564391079976) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 15906480325) (lf 7986667575)) (node (node (lf 47832446984211) (lf 126456320278586) (lf 47832446984211) (lf 47832446984211)) (lf 97318390276241) (lf 48934106505241) (lf 3195163)) (node (node (lf 8117288054694580748428) (lf 139652339056726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 855787295844155546) (lf 123710025179297) (lf 3178833)) (node (lf 55528088969251) (lf 4362592289) (lf 62129722712165) (lf 1105972))))) (node (node (node (node (node (lf 1335429) (lf 12885426183) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 106115624304816) (lf 62129722662989)) (node (node (lf 9961593105864873607174) (lf 13892911144) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 663631) (lf 1007707)) (node (node (lf 100615985504407) (lf 12885491776) (lf 100615985504407) (lf 100615985504407)) (lf 106114751733905) (lf 15101272279) (lf 3490077)) (node (node (lf 2214846487) (lf 15435874404) (lf 2214846487) (lf 2214846487)) (lf 35738222026797) (lf 1013431976714764448) (lf 3490133))) (node (node (node (lf 11074084997) (lf 16107233392) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 55530236715013) (lf 110621361578709332567638062)) (node (node (lf 10805715081) (lf 117659287601196) (lf 10805715081) (lf 10805715081)) (lf 130304812884133) (lf 132505178579089) (lf 17114710206)) (node (node (lf 84628054252200188107210772) (lf 15033172035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33538930286629) (lf 53332555817045) (lf 3457325)) (node (lf 14966579351) (lf 4094009373) (lf 13134550210374361710628) (lf 3391845))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 6715398561535624495238) (lf 99135754527527676485877828) (lf 7584194609)) (node (node (lf 29138736029715) (lf 15033172020) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 51133264076821) (lf 3252619)) (node (node (lf 972865490711134344) (lf 15435874376) (lf 972865490711134344) (lf 972865490711134344)) (lf 93696104730989123407757334) (lf 123160135155868) (lf 3359035)) (node (lf 106113677910169) (lf 69823216705591) (lf 1071984270166769830) (lf 3391859))) (node (node (node (lf 756688309476966532) (lf 10469670940) (lf 756688309476966532) (lf 756688309476966532)) (lf 128104984289447) (lf 1679437) (lf 1007699)) (node (node (lf 85772108734610) (lf 131953610063926) (lf 85772108734610) (lf 85772108734610)) (lf 62125695672361) (lf 122060287959238) (lf 3211535)) (node (node (lf 51129237069845) (lf 17047347326) (lf 51129237069845) (lf 51129237069845)) (lf 35737953542169) (lf 140202699612375) (lf 3375433)) (node (lf 2885984291) (lf 140200551866543) (lf 16175145129) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 1105999) (lf 1335443) (lf 1335443)) (lf 55528894341157) (lf 106115489988768) (lf 7315693645)) (node (node (lf 1302663) (lf 11275108392) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 1712335) (lf 8523833403)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (lf 8855234388183685070992) (lf 123159866687640) (lf 3178789)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 4094124085) (lf 6913040483) (lf 3473751))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 56628540137507) (lf 97926681079912863791333380) (lf 132507192058031)) (node (node (lf 14027071633) (lf 131952938975276) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 1080978823360118928) (lf 1040481)) (node (node (lf 88520954929301) (lf 15435874371) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782372) (lf 53332555767885) (lf 3375413)) (node (lf 35736342749209) (lf 106115557073053) (lf 108203214782563847118798918) (lf 3539301))) (node (node (node (lf 40133852274697) (lf 131951596797976) (lf 40133852274697) (lf 40133852274697)) (lf 31338833174565) (lf 876635) (lf 132507191877809)) (node (node (lf 46732801122323) (lf 17046683700) (lf 46732801122323) (lf 46732801122323)) (lf 12819226795) (lf 12544182333624451366932) (lf 3350935)) (node (node (lf 32437539397651) (lf 1695828) (lf 32437539397651) (lf 32437539397651)) (lf 12752183462) (lf 53332690034775) (lf 3309887)) (node (lf 106113677893785) (lf 106115691405495) (lf 57731273498697) (lf 3252619))) (node (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044931881915957412) (lf 7315497029) (lf 679987)) (node (node (lf 1237015) (lf 12482838586) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 122060220711062) (lf 3326223)) (node (node (lf 88521223397517) (lf 15435874388) (lf 88521223397517) (lf 88521223397517)) (lf 94905178124558541550665770) (lf 9371950412022486253726) (lf 3490121)) (node (lf 87650737709102135901454371) (lf 7084410014100092207262) (lf 7449960491) (lf 10201653272)))) (node (node (node (node (lf 1089541) (lf 14362402902) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 811075) (lf 132507057873069)) (node (node (lf 927837191354318982) (lf 11543150636) (lf 927837191354318982) (lf 927837191354318982)) (lf 90673421238059478307602444) (lf 1712209) (lf 8255283261)) (node (node (lf 7896026205551422750854) (lf 131954281152576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187619) (lf 6376087579) (lf 3408169)) (node (lf 10805829787) (lf 35738221977629) (lf 6913024035) (lf 3277149))) (node (node (node (lf 73735) (lf 102264782405656) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 56630687899719) (lf 9372026984762366017742)) (node (node (lf 1543675923) (lf 12885426228) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 6107619411) (lf 925793)) (node (node (lf 119307817394327) (lf 17046683715) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608667668) (lf 6510321693) (lf 3506485)) (node (lf 53328528777241) (lf 105565801250972) (lf 108203214782563847118569510) (lf 3506535))) (node (node (node (lf 79791760533807327459983364) (lf 10469408796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 89464347826477860678582308) (lf 1794253) (lf 1085498367919390896)) (node (node (lf 46730922074117) (lf 12214403126) (lf 46730922074117) (lf 46730922074117)) (lf 16040583343) (lf 103367511432038939215151174) (lf 3514795)) (node (node (lf 102815008792731) (lf 15034081376) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 52232909938719) (lf 3440961)) (node (lf 123708011454621) (lf 106115691372719) (lf 57731273269289) (lf 3375485))) (node (node (node (lf 112710479126669) (lf 11274715176) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915941000) (lf 14832771277) (lf 8523800631)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 48934106603545) (lf 3408153)) (node (node (lf 121506572181645) (lf 14362116182) (lf 121506572181645) (lf 121506572181645)) (lf 855787295844155546) (lf 106389051217826615441096736) (lf 3260747)) (node (lf 93469629776035) (lf 35738356260897) (lf 16040943787) (lf 11543085063)))) (node (node (node (node (lf 2483200005) (lf 1106020) (lf 2483200005) (lf 2483200005)) (lf 94569074278532) (lf 46734412161093) (lf 1957999)) (node (node (lf 5435957257) (lf 11543314476) (lf 5435957257) (lf 5435957257)) (lf 103915460059301) (lf 101553901283135817486237712) (lf 2089087)) (node (node (lf 31337759301653) (lf 688195) (lf 31337759301653) (lf 31337759301653)) (lf 3691405331) (lf 14832853147) (lf 3522857)) (node (lf 10671579287) (lf 4362575901) (lf 55531981545509) (lf 3408225))) (node (node (node (lf 1122439) (lf 10201137176) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 1035941177349128326) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 647220) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 51132995625029) (lf 3162371)) (node (node (lf 720660063086346376) (lf 688200) (lf 720660063086346376) (lf 720660063086346376)) (lf 93694038668630720082395158) (lf 105180088500219139439820828) (lf 3424567)) (node (lf 87046201075363972919820304) (lf 35738356211759) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 13087506460) (lf 92919001325701) (lf 92919001325701)) (lf 89464347826477860678565896) (lf 1794243) (lf 974947)) (node (node (lf 46732801187861) (lf 117659958689846) (lf 46732801187861) (lf 46732801187861)) (lf 35737416622121) (lf 122610110881991) (lf 3227913)) (node (node (lf 102815008776339) (lf 15436734566) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 140202833862875) (lf 3227973)) (node (lf 123708011454609) (lf 140200686117023) (lf 62129453998121) (lf 3473789))) (node (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 32438747488291) (lf 15906611405) (lf 1908953)) (node (node (lf 47832447049751) (lf 131953878499386) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833321) (lf 53332287332425) (lf 3244315)) (node (node (lf 8117414157133615939732) (lf 15033204832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 123710025113761) (lf 3375445)) (node (lf 55528357404707) (lf 4362477601) (lf 7315742821) (lf 12214255623))))))
set_option maxRecDepth 524288 in
private def p2264376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cce05f87329533037c54bc53315212a562d3866b099d2a4627f8a909527108c4fb4a918846134a547c10b06a12a2e0db8a8a951b140c545c05302592a2606c84ce826b04d41364797846e0d3a3bbc20504bd1b263cb84510d921dda543c2230b692a1611483c306811cce0cf81628df31e8437c46d38e661cd436986d50fba1eac34e86650b492a0e1c5831513852a06085835294ff19ec116834094fb172c2d185ab0b1e083c10588ad0bca21d253dc08d06020fcc2064705875e101c20783df0e0929e601c803b068929de2e8822d04ad29d611685d704b529ce206856514c51e2e06c833684431f9c3c5421b8436001c1104a7187460cba537c1d9060e1032536c087079a1d3637587bf0e9929ae0ce80ad012d29a631485c094cf041c04b42f785ee025a532c23f0b89298e18682f9012d2986254858a8ee302b416580968d831b043b8845094bf0c541c2832e94bb163c2d2463b8bea18ec16b82d106f1296e25884d8813f112404f844694b3036428183310cde133a52bc68f06dd2956332866914a7169c528c9af065d293e0e781d11221293616a82cb04e9292e3ee87838fa21e0a51cc2fb1471292633b83c70685291e3838097148b055c1f1837a8e0f0a143834a438d762232520c1d708191dce3b984508e0f0f841bc46d78dae1c1a51fc8d10716226251ec3e707d2025a51dc5610d5128e610b826c8db71b6c3a38370946f0a1c1bf4a0d87a2283250ec19706f60dfc0cd8a1c946b0bbc04b4a338b1e251a518c3e506a128be0e7813e945b0f642024a2b881228a61ee83df012d289e13a81f104ed28961e78350944708ec04b4a2193b2133a50fc9d906692876167809694370bfc13b4a19937e16d250bc9bf0b4d1f7e3e187de942b08dc1a94a1383ba14340a34a1187b61a9a507c9af0b4d28361e9809694171eac3e18784941308ec1eb8354940f08dc1a64a058592280e0cd809694030bd411d827493ff1b5439a47278f861c9a4fec2f5012d1e9e3ed87a693f709dc13a81f1043d27e61ea837a93ef12c426749f5874a27ce29d869c8dfb1f5437e47258e661f4439249f193e20bec17f891693e3227418488ae8eab26743aa4921924200524f7c813129e025a3d4c7d10f5127b648981dd12fd27ae0ee858c93d30c2413a49e793761c524f2c1a302c1278e093873b8e761f9c37a49e1810e114437387d50ee5277e0d386a893bb0d3c1a981a502291d1636c87448fcb1f9c3f249db833e02fc089473f8fa21cfa39cc6d90e71271609487318e621c263ed86f6803300642e586a50c5a18c44e28709120d27663c3873693af07e413b49c58b96251c406893d138a220c2e88944938b0c2414986dd138a1032149c3db0525274e3e286708dbb0c240e3840c80b3021c02c86e50fa61b724e5c15706f51bbe03a82b28d9f021c36786ee938b076404b49c384060cba4d1c3a30fc3083c197470583a6025a368c1cb03be025a149c3df06121b4404b40198032235c352862d128e203449e891d087e18c430f86a907721c1448383df07aa025c477830d0d120c6c45e838f0fc2220c2f3893f05260d7441f86d180c2268a149c31b128e19ec406893d123a10fc14983410686088c077827509de01844a080f9107d0a4e39d873d0db61b4439787c706620a4c06c883e8fc319ec1ad87e08e0b1c141ac88bc8e0b0ee433d8705107e22f418989c30db61cec1a180ef01f2250427685071389270e1cc872f0662036449f47058e0a1c223f0c22d06821cec36d872f065e082c4a247098d0214344e24705877219ec2f389451106163c11685b10f6a1b543a08341062622f200cc6a5101a24f431586310d520ee41ed83e507da241c04b89c300322712239c20b065d0a4e340850b128a22f44a0858f062a19e40b5c4b10ce101be28589408033241c4778689071224fc04c880d127a24ec40584a9139e20fc4e88709138216140d580ad038a13c428388611282034c4e587810f061b4436986f70eaa1c143ee8127025a10040b5869d01ee006414984730bf601bc32d86e30bce1b0444186e505be021a384c9070952273c41f88ef071224fc49e891d13a611942a08861036a1c243f049d5862a1a7419889c993421f723f0c86101a6241c0da89d111de0e2434489c90bf6192434e86810fc2272c3c3c6d70f0d1c264e7883f01a601a4051816b0b161c244e586d90f11274e48389d108fe12042a18861036a27224e8c3671179273e0ed850d0b152726430890711de0e2406989c90da21cc445e89cd862a0cc24e5c4f10a0e13342588940939312a448388ef07121d5420082db0cb6179c44182e3113e0ecc0f949c7808e02ca0f9c2b3055e07cc14647d98fb61f624e1c9c3127d271635d894293871494406893d0a6214ec4a18861038a27062548588937f1e943d8c7e70f6126f63a989bb8fce1cea4dcc277136f02ac32d49b58fa21d5a4d9c001010e1b0c3ea86e68d8f0004362c6c70d8926c62d289af8e6a26b63e187aa93570c4c19847598db21d624d4c7db0f010fbe045808d07dd269e00084510d8a1f3c3ba49a588c615224d1c27504ee07c412549a18da61cca4cfc4a9061619624cec7db0e611cae37287d30e55266e1d68375055d07160ea81c5012d26663518656932f178c11f8274932b23bc47d88f50846132a230c4610029264e1ac83611065) (ReplayFast.packedGroup 6 0x23c04a47c98cfa2c2200ac82700291f1e40d87c68f871fbc3e147bb90021eea3dac8090f691e8e3fe87a28f43204c490479b902e1e823cac8230f351e463f887948ef3207c3c8477390561de23a8c7f50ee5119640687508837011420d443d892210f221fc491087d10ee244843a8873122421c443b882610ea21cc4130871004e00984648013002423240118022119200ac93500291f1e49480148f8720f400a47bb91aa00523dac90500291e8e45d80148f43249400a479b926200523cac85f00291e4649680148ef324e400a4773910200523a8c91d0029117e22f80148837106c00a445588aa0052196c75106591c0e3a8870288a31e6c22840878f36021a000c79b00011b863cd86e08b331f3c2cc47638f9e1d8a3b0c7d50ee51b0e3ea86c28d9b1f4c366475b8fa61d8238fc75b0e3d1ca63ad87288ed71f443b546e58fb61b923a4c7db0e91146e3d0851a8edf1e843c8476d8f421dba0f7c7c303dd1c363e187b48de31f0c3b640bb8fce02ea338c7c90ce11bb63e586708dd31f3433846e58f8e19c22f9c7bb0be516663d185988a371e5428d44518ef211420f7c70d03dd02ee37880ba810f1bb404346cd8dca021a365c6e9010d00063658000865b1b34000432986520cb255cc039157129ee0458a7a957f0c0459d4a1d882e2afa3c0c4ff0f0118ee24a863a812b025450e4059806e0162584c4f716ed2bd61e78b0894930c6c5244233807608ca11ac03b0469166620b85988c4f1234313449f890e127a217c411085d156e245855a885b10442164057806e015a02ac03700a910ee01e843a887300f421c44a1890e1282080c039020129ae2f18af48ee312543b84639892629aa032c03f00c9018e01f8062895f123c25744ad891e12b2255c48f095504560208114822f010408b41138082044a124c043049115b624a8638848f010c123424b8086092a218c4930ad9106620c8430886710642194637892a18da31ec4950c7915be249856e8ad7124c2b5443d883610f231fc4950c7d10fe20d843e80cf00fc0334afb85a22bea4edc04113b5188e3118b7d8b1e16c25bdc3db08192de62b0858696ef12c407c84d88de71bcc375c6eb010d2dd607c88f68d871b0c0004b7380ba09b25b8c423089128e60308a3896df08b412d4b6d81de13aa5b5c3710e5e1d1e3f38746940b02b45024b698fba1a725b3c66d0b492c3608783508c9f193c35549d38fce274a179c30505e6025a37fc28706f11b160a980010d8a1bfa240c2d7012d02060308b0d02921204014808096cb04441a84b63869e08ec3684b618a3a1aa24ffc9ff06612d7e23f8481055d2a760058041000600fc075813e865b030c1968a9d02912d7604b834d8082010c1a64b5b85120de25acc82f0416212a5abc47708fe195a5a6c20b13112cde1d58b4d166d2d561d2838f10b52d4e17d840e96a3108c5a7c4c309952d361ea83ab1396298a5a5c62d0ca91c2e04386e50fa61c2a5a4c08d01160fca276c1090ac613b23dfc493091e162a3a6c45308b615220a0c0ef008e05021e5c3cb0e9a021a375c7bf0dd52d1e10588aa968b11fc2a24b43862629fa5a0c51f06f52cfe30c8656967b037c4394b3b8116077c53d83a9081d2ce61d48b3787aa102a59ac62b0c2e195a599c33316631c6c12b44c38cd6130c2d34b2f820a13a2596c4b10999288e1a8834f020e288a595c23b069d2ca60e781dd0a8d2aa61d58aa8964f069404b4b2581de1362591c3d907ae025a590c3ab10b12c7e56286d3065d2c761078203111d2c6e02180450b8d2c6618989c2962f15842734b15945215943554b1381be20b2588c30713f92c3e1f583ed012d2c3603080b2934b11644d24b0b892a123c32c4b0987560dea583c307012d2c1625884da9607184430589888a9708f431a85c28a8f152c22b85469603198c3308ad895ff18b43524afd8cde0c942674afb8bee0a2a57cc217050e0aaa57bc28703ed2bd611e862f0b852bce18a838f0669153e25b854f09ad2bc603a81cd03091afe3e986bf00011d7e3e7875e95df03e40944aed92222bae35b891695d303bc26d4ae781e204a236fc7cf0dbd2b9631685c095c7111c26b82210ecd2b864c7867b11d12b7e4be867d11d12b7628384e895b71ec438a4ad9866227642664ad78bce1a0256ac39912311dee3bd845095a7140406c8acc95a3082c2ed825e959f163c2e88a77154a1692566c12d15971cc41984ac9862a0e141984ac786260d12501c35306a20b4c5014ac58cd219b434e86fb0b492b0e25884f50846133c560ca0b0b452afe2ca8597134d26f629884cc86c30d841dd831b080226f45564abd8cce133255dc31314e12ae607a80f113652ade1058ab586260cca4e6c38f13992ace111835295630d9c19b47c588461f12557c33313ff19bc266471b93fe1c6a525c69d14961332555c5e715562642556c0f90cfa0d0a555c60513152aa61e9837782ae0dda553c4370b691f7e18082f1012d1cae39580868f5716bc30f86568df71f7c3d546d98db21bea373c6e7010d2a2e398812c936b068c0b146d58daa1c6a3c0c0d315151c664da87188eeb1dd422847098e121e02552c7a70e2d2a8e25884ca8f8b163c2d1416b8b1e12c433c84cf02d61dfc3f387c49543042c27545758aea049a54fc4230bb216aa54ec04704bd2a6e28081bd024d)) (q (ReplayFast.packedGroup 6 0x19ac2d74baf8cd616a25d1c0d9178514be1058bae8a4f149c2978ba298ef173c2c78c7695972b2c0934a9b8a9a1a92239c31308e51c263848a9a98ef1e343c787a70de21c342d3844904a216d2604c35d116903b64ec8a9081cf039c00280ec93fb31d46048b23038627f42034c7583a631ce183840e8e770d1439d812898e312c42668c6f89ae31b64d4878c98d71dbc39b4c6985ce2e52633c9ad14f904762e7811c98cb036448e411d8b1e12c427a811d08461494631c5a318c3282c2654c5f8e362e5208ec4f5086e19e4258858f08462b0c2d187a50f5a08843b684db09ae111c224854d092e04742c2850d106d317654f88ee98b7083c19b4bcd81b22f3262cc5e711fd315e0da84cd0e12049a62ac9d30e5d314e25888ef09ea2652628c4d1189f19ac2d34c4d89b22e940934c25886e3092625c76f0f6d312660e86a48e331c6412e4c478d122342622c38106f20eac0b049bd8a0226f260fc389183d26f618980d906ba26f4621c9d90661185630a88ea98830b4c16a86a6987b0b3461e401d81aa007409686f7133a26a41998021151130de1088332803b006c00e8c36987f05641bd4c15955a30543e44c3d83ea0a2a17bc30b05ed296628180d3036a0d9c1cb812714b21bda5b1cb63081930ee28384e69873141c58b46438846163c2818679086e2b0c4fb877f0f0a1ec437885af0c86111a52cc99d135229625e6c36904162f34336866b186f28841994c35935e1e2a5e6c20b179930ce1ed86a8986308b453f85b7185f1c343a04c2d89461632533cb23069e0d441228a66980318046004c2b896e12e44d34c2989b6137425c86c70aaf1dd42ab86ca8aa703dc07989b281f727843ba85530d8e03ec52d4c27863a0c7c3614c258cf6175c612866d0cd629fc60a84d6984b19ec116835f0b6a1ee43db87450ede29fc33784d6967f0c142538b3e83f70d8c0fd4c23875e103a610c3630cf608b42d8861f17ba0d0260fc3991169307630f85ae840b0c0c1d7840a83f7014c2eb867b045a29d40fd834504ba08141728ab8975718445d54c1b8b8a170416a82469833133c3848128982f168c33584ca8e070dbc1b885ed02a61c0c3bd4c158ede1d0a609c8a9075e21aa608c857075e225a4fbc4f713ed303e378878482d313dc596414d829a06b40b44c0d8602103a605c3db081130265918408980f14044de4c058fba1e0c2654bf392aa2fca377c3010ddd300e25a84ce980316445d54323864612d43724bff830e04a25fec5910b45189631285ae950b0c6c54243c5863603d41e24bfb8cd616d25fcc62b0d492fde111834e952b1dd42c986c68f7b1e9c4d4842b041a2a5230ac389071e22da228c61508a21ef25fac4b309952fce40c892713c106c60d880f502551b2602984488a7f1b2429f4bd787b60d4253cca790ffd1f9e2c987e68eef2f045eb89e08c4318842d7404980921dda5bfc34116fe0d0a5f8cbc704b90f161e2834297df032426746bf929e1afa5f6c2e504bd2fae251858897d3096c5f3c0ef15652f9602681b302592f8e11185b097c30c545c54bdf8a9a231c45985610f9223125eec3b90d4d1f9e0fe85a4806f00e401b812a86431dec360832d0eba0c843f3842e97b71d845ecc4cd08da133a5ebc4150822133a564c4b30a261332385c0d9159106fe38581be97ab105420b89d28ea3133c21586c286e7221c004801300221d420f5c1eb06e52f1606c820b17892f4e00781148bfb17f42c885a497a3024c04583108d7f002435f4bcf8772187c3534bcd8b4e1ebc3d687390f0e0ccc3378a8897970a5c14a806d04fa1b043714bc9881e10241ec87de978f088c0778356971b242c5c64bc58a062e625e1c78b0e622a325c2c00917092d1e1018b46978300e401b8128977f1c6c12f4bbd8e1a1cd25d7c58f0ba2169224fc49f0d821df23c0c0d30a662ebc3c04bbb88462ee622485a7176f1e9c3b44bb588462ece3c28bb1935a169a5d7c6f713522a425d6c9ad0b492e3e4608b8e9757081c2d24ba981de04a25d3c0bd02291eee46d8013001200443dd4ba584421bd25d1c0cf174303844d34b9f8846169a5cec67b045a17445cd457581f212c4280872f0e6e088437c87870ae92e6e2c785b48aeb1f242ba84cc973317742118a94972f241419941bb809a06ec0964b9580a6177c12f4b938a0e2de25c8c4b509992e3e009801100121e8a5c6c013002200243da4b8b81b20cc25c4c609153d2dc62ee8b708e4700043918282970f17842e14b85802600443c846bf80261afa5bfc22916fd2e0e55687c9077215343544b818a2e1b125bfc22515712dde21284d283f708940fd825a96bb022c1874b41840e097a59dc67706812c261d6807505552bd64938955103226ca523c4a90b1924e6254865a926b0eb437749318d9e1e72496c6330bf124a617e82ef16b924961e783a9080a1f7c490c10706a1247618987d3066224164ce873c91ab0f941c048bb82ba2bd2440c31706321b1a1f1c15707c60df242fc3e506f120f602e80b286ef0ea4178830106ed1fc62c889d28fcf164c4e947db911e18144494377941a0ddc04b47d590a6082c43647d386260d0a3e8c31306811c3e4a782870512002435fc0110f41085635f86c70e1e1dd430782148f9f0abc15586170026002410e429387ba0a4a3e6c3ad16811f2e1d68a46812b) (ReplayFast.packedGroup 6 0xc1c17a8a29081218e43544a8791ea331c47c8cc5176a21ec07d811d11a223cc4028407081e0ee40d58a87145231d4053885b01a604b437a86f7137626a43d38c070cde19841a08223198209d2664c02700c5331e66280fb1986103c42d81ab11ea034c29d812d0dee26a43d3816911ee141c3408cc1998223ea662c0fb11de140c47a4cc383ae103a660cbb510f6172c2f28c7f11fa1f144774cbf916a271627b80f9062603644e28b8a997b1b6409549b387ba1b42112c229044a26ca65dc25102512ed607d811d11a20d8c47a88b511f603645da8ab69973069c0894ca7895a196a647c67b01f213f421b8c5909b619bc3358345185e16d262cc67b0f261e3c3a2870d068a19b42da4c538bc22b920fec5ff03fa269a5dbc67b01f210dc58248f18192035c36140fb81f623ba476c22116091a6e285868081f720dc34d887b18b203ec45a48038b462edc22340fb900623b447888f511f6323c47f85e70d0213c4285850d194e23dc47c877f0f0a314c11087b10de226b407d88fc991f23d440286050d6e23e428686810bca321c21f8c8e98ff179c63f88fe996b088c0fc826e98b3240465a86ad18b21a0265accb5120132de2f28680994f142c28688f711f2329c47a4cb58a1a32ce35788f8989f26a42654ae387f6095a4cac67b045a29d422085b48d3720dc08e88d10d3623dc2858ae311f21a0447a85cb0a6213fc45a88fb06b6082c2118cb308e61cdc39a8787135a313c4ca4cb3916a23cc4028383183e0e8c5aa88eb1136073c204840f0fbe04240d484e895c71a6c47b850b0d0223d42e588b511f6082c2118ae30f5e16ac2d386050b1e23fc2f088fc95c7047446888b506b61a042e587390e3e11cc55b8383183e2d5447581d10653103c16d83288d3704744688ae311fa23ec629868111ea178425884f511fe22d4302835b04162a7c3d787ad0e721e1c239869b1329324e2f0868098a7201426a843d0a1a23e435b88ff0bc2324a571c11d11a208b42eb843715c6314a658c425083e2872629c11d11a219f462988f495c710dc2eb852511ea14c429d88f910b614340e884f509620474468867d0b0e16342a6849711f6108c5714caf8d6223aa656cb551169314e47d858f18a616d4655c70d0f09047608e88b4989315346244ca987b628442de834e994f14c46294ca586ce03440da8a8b1561328e35d88f896cf18141058ad10e2e26743d38b67065d3286302820b14b9327e3268a10823b047447a4bc583320d42543c8f90d5e24024f1c1d303862c8c4f1411d91f623bc5e288ff150e047428386b711f104765e288ff0bb2181454384f1100a23dc21e86b711f2143441b8c9510f6047464ec5e514c92f1654384f1100a200c47688f1178a20dc285850d11de23dc21e88f9096214c447d89950efe1e1411087b10de226b407d88fd0bc2299464e887a81f7108c2e7858f0cf210dc3e285a70a9e027c2d785b50c1e17fc1088201058203ea64ec423041617742d3858f11fa324e3578ae512012f166498bc49937108c4774c9391e620141c18c1f16aa0e8c475889b06062f2420381d316452f1647780d9150e2f146498c99084623ea64cc4f113ee134c47b8531192f141c47c4c9588462f325e2c5e710f623ec1b48bc499271e2439c877f044223bc06c8a8709e2201464988eb06ce1aec3588ab1171623e448086630cda19bc18b850711ee10f464a854d09ae10dc64b4c9591e620143548b0f192a325e57288fc992b0264543850711ee1ec411084f1100623b44788437160a03bc64a887b133e0d4c30f82230b71325621b85d7041216bc2da82c10aa5324e11088ef01b2046454384f111e6201447d8423192623e428388f7087a12c453989010d0619d464a854d192e0d441a780ef160a10dc47e823f10f617745e64c9787b22c8c53181df0952196c4e085fb0a4a292a64ac6750d061f9411084d909ae03bc21b835111fa0ee42e0861f0d4129ce1ed86a90afa29ca649c5710d5e143c4808c9187b6321635484e106a12f16105878b176b1cdc39a8787135a2f144774a878d022ed454385e119212a1e47d86810b9623f42c78c930bce321443d88ef11ee082c211867909ea10dc2d38c77160a1e9407787b1150e0d4a649cbb519231ae447f4c8f962e23da5dac68111d62ed447b8c8f12020f6c5088a3b069e23e42de8c850d6e23fa647c681191e17846464c8f976a23dc6428c8d8d5a23fa642c8fb0d02172c2f3887b100a23bc21f8423154220dc2818bcc976b2ed427a88ee98bb0f6c508834f17c7187c5f14bb591d61a044798805190a23e45da85250a76216c0eb858d18ba23fc32884a91646290262ecbb50a4a14ec42d81d70b1a125c25888fb0d02172c3028c8710f6082c62e87ad0eda1e1c4778423089a2a242678047106e322e061814899131ab44804bb5896223ec3408bb511fe1814643887b041631743d687871329321e2f288ef023b047447e4bb591f6172c5da4c8591f6172c29886b711fe2ed62f385e110f623f44778c530416163c5da4c838bb6082c12b4c8194420cda607cc0f0899188e2e6862298ff181447d45a18dd2274c39c877f0fae0cd426885a10d3931f660583db0386278e3ef84068dc7278c3e9406d8dc601b2346c4e30b891a2e345868c98f712c426b4c79888e16bc3d887668d1b1a344f04bc389ae))) (q (q (ReplayFast.packedGroup 6 0x35044ef80a114060f6c1f2834b076209bc13a82a7136d02863f788431aaa179c4ef86811a82211441f835306a208fc11b83db07ca10fc41c83b3076216cc6a880750f86028405586590cb62cd43518619002213bc0ad850f0a82148a050c27701660a9c25486550a1e1a8c2774071909620fc42284231066210c3f78d5b109e179c3408d5d10720e644c988351aaa35042d989df18960d4c1a8823f046e0ee41f2884d087e03ec2e7858f0d120c54050827703f2169c3d287af0e8e1ce41b88af30296030c06f80c1105a1f0c038817a8143098405080ab150e196432d862b0d461874277847f1382143a625c7ef1086179c6aa89df1aba20e441983991a8216cc340884b0846280c1dc83e5069603ec663826f04ea1a2418a8c9d03f20284055884d0cb6173c2c785fb0b4e1e943d787a90e8e1ce43ee837115e61a740a580df0a4a06044164a0381de1a0427886a90d4e0d3c270861f0c5a088c423884d0cf210dc58285cf0b1e312c2d849df93be025a2d9c84b10861fbc2d98a030332025a2d9c5e70d0202bc05386590cb609d44cb861f0bf6088c42685cf0b1e1f143d287b10b6610dc4238d618a0e357e35d88489abb179c6628caf1a42103c67f80af014e196413a8a270c5a092a6adc8430fde1adc42486b9107226ce66284071366103a380c83f0fde13c427a8681108e1794380432b86562a7a322c4230b1e1f143d288030f6219142d74d159a2a20d2681c00b000600346814d598082010c1a94d57817e23526aac23b07d60d3a4e8c9d1120d354e137802704e9354617e805d043209da6a7cbfb09b5353646383671221352e35b89909a931aec45b4ce9871e0e4c44b40bf817e33a2696cd2d1185351e46583671229351646483671225350e11f8cc69a830c2c17b89df961e277c1a84d3f8d1203ea69ec8cf06ba23a216cc40505b223fa69dc6b7119934e646e835d118534de463835d11c134d635789569a6700fc02182749a6308fc21f4d2f8d5e25ca696c367121934ae07d8d29879e101a693c31b01f5349642187ef19fe1c1463a88310756184407d86890d39348e1ed834f081a08ec47f4d2187ba347e31886a69a3b0f6c592c6a906a215345924d1b8d6e212268cc6051a2f163c2e685a49a2b264c41c4d13944e092a589cb13066934462fd865a8c4719cc3114d0f8d5e233a686c6af11d1342e48b83671199342648783671189341e46f835d118933ae5918cea9a0b24641b388ce99eb23041b3890a962f2c5c67a4d038f460d9c3da4ceb99d6025a680c49509261a9267fc0971452103467ec19d0d512c5e1b38b1699f7239c1ae88cc99f3196c32c82d519ef17d431f4cf599da234a679c31b078e0d22677ccef19e225ac27d896899e3140427b897499df211442484f3108d33b645b835d107133ae0868350962f264c459470189e220fc21f8b17108a13fc42446eb8dd61c044f081530d220dc2674c19f0229339e2af86a899cb01940a34ce3828600940a34ce18b7e10fa66fccdf10fa0d9c4174cdf86ca0da441c4cdd99b621f41ac887899b70d941ad88d299b314ec0b44cd7928621244b5888d19ab25fc64ac5030bba3252669c98519a31ab44c14ccf800a003c10e4ccd8bca332e11f8a650d02331e0228cc186a6138c21e4b8581be0344422486590ca2e125b5c3150d122dac5384cbf80a614140964cbb859e0b4c0fb441b8022004c20d879b0ac213bc2738509022532ce65d8344995f0f6c2034cad84160c6406383329947133c64dc66b0b453266111826c952b164454a4c97860e0bd45918097191b041c1aa4c878c6a0f743534c7f820e051a15dc1490332051215bc2bb056e16c2604c32f0cda169a5dac2010d8d2c5610585aa950f0acc1558617051923fe0e988fe94bb18a42e148ff8386025a479c1cf081d1dc61ed8409080e2f143b848eb8ac21a9243dc62d0d4a06a435348058cca1a72240c30d14c6193458a43ef8fb226a426586670d390476292869c81f7047446880fb1812120465788b509022ed443d83ef061232321f7c11d11a20c4c40284810cee0fbc02380fb11fe226c475840f081a0ebc1dc885b01a20cc43978735137626b43e8822311e523fe1f78047176a21ec52e8275044623fa52ec481176a21ec2f38c8c91ff04744688313090219dc1f78047176a21ec07d868104ee07e455d872f13760d1407c88ff11ed23ae08e88d106262014240867707de011c07d88eb10b60344198872f0e6a26ec4d688f304460d1407c88f711ea330434088ff8d5e325a479cbb510f609d413685cb0bca31fc47d81f914ba23f2475c48103ae32ca402cbb510f6307c4758383090222d41d18b5511360bec6618cb289032ed443d88f3100a24042408383183e23ac6628407145231d46564481916a23d408e88d1062603ec06c8b8b0e6e1cd43c389ad19821a0464c8c9b11f50fbe08e88f3100a23fc4758a87190e23dc28386b11202158435486a509d20fbc0d28480990f23fc4758c1f01f6047465f88d0950f23fc65188ea91ff03ec08e88d1150e0e0c47f88f9116a23d447d831301b214c45c587370f0e2a4447748ff976a21ec4028cc70bca179c63f843f11fe23ec3568901187223dc64388f4998f2a1c1c180fb023a2344340850711ee32fe65f88f4991306ac2064a87976a21ec4798805150e0c2447f8c89198b) (ReplayFast.packedGroup 6 0x1a0403881130246141c2c08d3d0d5e34da409c9a9152d16062f386810246141c03884e390a21abc42444e18caa196423c80af0959048e03881130bce0c246998b0b0d02143c21e81230b821714535862904721b4420684e1012e28340d481a101f6138c25185810a462e3c3dd800900220d743e144e3881e0e0c34084f10cb616242fd852508fe187414783af09c621444228833108e20b434784b1170a292a271c3831a7a34e4683868f0962292c06c80d3182113860458abf0952196c30e845708fe15bc2c441238612048c1378275004e018c046899f095218fc2fa865a82470c2467c858309521034169824b000e018c51341138bce0c246998b0b0d02044c2838b63087a2c8c64e84e1095233e41a941138bce0c246998b0b0d02143c089812309c613840888c9d081a0d3c67c823b015e025a270c3091a662c2c1eb8b23069609d42e280ab0cb60c1e67b865882470d4c69884ee8227179c1848d3316161a0427084df14120d441a98c9d07b22c8c67c84310156129c057846304ee103c31f8655054e1872038c12300e2044c68580710226351440985e70d0233d458b89d11a06353427885b31aaa277c6a08d2d1a8e14c421185cf0b1e0c1c2fd86550cb6187c055827704ea07e411185a70f4a1eb43d887870b621984265430780e2044c6a28d030bce1a042d98d470b1e27442e78d2d0846204c6a684f10b46280c6a4411390260c1c2f383091a421a046998d0119fe16cc2878d5d087e29cc32d86591922044c125826f04ea0a9c013821e8227022c0078a270226029c2778c178d461032539c309015602bc13a8a2716f6092a183c813024601c467d8983104e258c4a48989119a0f6c2828d5506a20d3c50886a912e2069c11f856d0846025c4c685f70bea280c18385cf0b1e1f142d3840d160607e405182ad115d204e60b812300e229cc67d882712c60f6c6aa834f16c6204c133868094e7179c1848d210d0234cc68086d119fe13c45398507136610344cf84a9127234e4683838307aa1a8c31585890bf612c407d852508fe1a24525861d01b2034c1d78856982f048c0388d4519ea2c5c4e88d031a16179c34085b30a0e35546a08d2d1a8e34244ef89390b9e163c33c8437133e17ec30f87c517fb26fc2d74bdf87ca1a9a5b4c6b70d722442376c4db0ede1bb2583c40f080e0f7447f4afd896214ec0698a4a8af715f42bd80b295371dbc3d649938c3e2a6a409c3db0d52124c2be8565160e2dea230c2ad0769048e32081231a0201c440f8d4511920d744718d5507b62844354879706a20d3c0d3823f012e15b4183845908c610345b18d23083215ac05180a701ce1384087868108c2098c01941239a0201c4091880d117a27441ae88d71aaa0f6c3548351034e025c1838b630d6e250a091cd0100e2048c4098d2d1a7235541ed86a906a2069c4f7830716c60c9e35b896a8247340403883270ffa048c4c98cc5080e103c1ed83dd0da21adc69b4993864e1fe2091c32700e2048c3fcc6b9116d048e35b86050a06108c3fc83830ffa1764463899310ae075c1d580fb0d1226dc29285390a562e4c462843d024627dc3218ac30efe232c336865f137608842f28c9d0b8a22cc5ef822301f20d240ffc3b90d51048e46388bf0ff622e421185030bb2048c06480d703fe1e943d682210eda11342248497086e16244658c9d17bd07fe21185d9153e2ff40ff89a6936f1a743ee87830f52305a4c9c50308461fe4147838302ca034c29d83b507de134c1ea878d0f0a1aa44d68bdf0f8a333446547f98706225c60883a901a614ec07d84d30d121e0c5b44327884601c428185d90c0a0d9c1ae80d906561f7450187c5153e168c6518327041e197c332866b0efe1a7411086b70a4a14ec4db87f913263474543c859075e22624dbc071162e340c4db891509aa10f464e47f99a021fe2501c07101b20d741b38d010f5e1eb439c878713ee2bf426985250a6214ec4db8a0313721fe63fc8407081e0f6c1ee8d3710021b423fcc2fb0ff233124dcc3a31371280e1c189931373083c19a49b79a0201c44888b171a06342442e8d55038a2e4a4c9cc1301421c062838c390ac21a04022843f076316ec35240a190d20ebc453407190821fb43f7883b107e212c4228833084601c40508835132633b418983b10bca1a0427885b3109e181438086b7109230e4423867d09620cac3ee89b70f4a1eb43c384cb099e14e4295869501c2033c54a89d2936f18142ec838308462a7c2d1820f0cca20c434e83af0a7620b2195c5d908461e0c3d4832b19451c063f7843d0a0e346a2d9cae50c5a10f41d9c4df0d490ec61c1884b107e211421188430fde213421f85cf0b1e19ec1d8884f0bce0c246908cff07661f142d385fb03f226e21d9c3090fde210c6908cff0bce1a04425858f107e173c42287a50f5a1ea43d887870fba0ecc28388490a622a64692882c876720fc423850f086e30744cf43b1909620fc2e786050d6e21243808c390c8a10dc423415b875603ea050c0710142213c0ad83b106a1056e42580710142213c302883f0bb221143f783b30bca213421f858f0f8a1e943d885b318ba056a2d9c679108e1adc61c88488767212c30285d90d0213c41d886a9069e138411f8847109a19e421b864487630f6c0adc6b9107102866aa8845109620fc42187ef0bce)) (q (ReplayFast.packedGroup 6 0x22526ccc287075a0de41bf81a107e2003451b82f31b321f3a6cec6410bbe17644474d9b86262ab21f8c287001a28dc1d6807d00ea004c5068a3d06fe06843e583f119760b5c15485f89b330a1c00683ad042e2c241bf8cbb0342025a6cbc05316cd1f3e15786190f9d364e357888c9b0f0b246c345d59b2636544c385d5131136562e885db1319364e44788930b9a22426c8c6af19a535c61898d7114fd361e1bb83f08bbf361c2ed85df1289361e4c485dd1291361635c884e9b0318142d54d7d8a1610f259dc3c7167528de1d6815d146d1ef606b87bc9aef0f541bc4d0d87a20df2623c65908f2195203fcd851b0201fa5b5c393041e2daa03fc07f061a103a51fc5311b0511ee29884d280ff01fc2074173862a26e203fc8db100228fc4748c4702e6298c20481a103520604014807f08f616246bf4c479002236c6c3817302fe0684204417382e622ca51fcb0702ea070c53147c180f60aca36dc04d02550f4e04387c082eb103c204830d145105ce6c281730a4a200446d88dd1b220f4c51f883501b205d447086db11321abc4748b371af91b6e6c8817511c2361446e81730606081462388d1071e1b6c6864c479002236c506807502f6266c28f847f0f751b6e1dc8d851b1614940b983d3147e20d462e80d91002236c59b8a2911a2311c03a8315139a05ec397814b0db528fe40088db1b1a103c20488e114c60f7c68643d39b1621e440088db0b96235c4718423192a20d4207840914c60c0c6bb83d3113213c46238a3f0c2226da6c8cd8511ba362c43c817311b61164231854511ae238c64a88350a1a050c59381489b1f237446b8c9511c5363628686809b13184421189b69b0b200446d88ff03ae23843578d2111d135f66c288d082eb15042a187ba82e722cc6be889902ea05cc0618d88955f26a45574d8b8612103a6c4c5251002236c4718d8311a20dec1e98d8794c6103a6c2c8e31b070e8c308820f13931a2457989c90d393606181840e9aff1abc4704d7d860605d42074d7b850a0aaa6bcc15d06f5106610d841900652c9e01f840f08120b240548b269aef05240a1803f034a298a597c561165d35d62b085090b0d2bde10b8af6968317745a0499586b6082c2c783130cf608b41a2873d0e821e9c36a870d132a169a6b9c3ad06f535be2e88d6e9ae31d143d74d6f8b1e19ec1168ab7177a16d20c1c15d030535b62868ad69ad705742914cff80c204fa62bc0d318ad2d9e2ed8b66984b0d7c6124c6586ba3192239c35b08e51c2e1b3870a864310441904cb386c632ca5bfc36316fd2fee33e8bfa8c8b340467f45d38ba619124cac5d71329352633c8d48957f104455f49e3875e278a371c35d0dc5089601d82248aa700e42a94c318cf630c22abc48b0aad2e5e1ae8b9698b30d6462c412389fa048a675c00b19d532862ea8ca097470da45d14ca5872e329263ec3af18f930ae20a8c2a8c87174c3214cad86d232b24e2c35d13892ede27a8bb6978b0fb45e24ab786b62ada68ac3631a292dce17e8b728f8b173c3e24cf38cee33ca6b4c1191405185660f86148ddf0ebc377409581160252670c04319c110fe022843e9acf0eb40c2817f00f605643b94d0b92ce00246854621896612d419686209acb07d412446218eca1dec21c8620972f0c4c06c8b970689358e55686e98e8a1ba262bc53b18ad357614283789ab7162c6a6c51d0add1c6e38d832e9957163c258843709ea108c2da8cab099d352627a84370962163c2e784230b4e1e943d682210eda1e1c26d8449099e351e0778047018605126a2c71f04ad350e4e987a49a83313c3b44d3795ae2642698c7b116c534b6144837e98b30e141dd891c97f70d1462c874109b61c345fd4d258df61a7268ac22d1a29347604580611a37045c0a34d17884e08442d34d158bae323a565c4fd1595342e4b3801300221dca684c6bb12310a7e2c785cf0b4900c603980050062009c14f829905420dec059848502e205820cfc381033e3112681c423099d33e61e7834e96e708645b9412581de049267bca0104760bd467b802704dd27766ac89dc887b011421e4cf7811a018c5004b6596462d9404b43e184760f841a74c0f981e132a67ac0bf06a133b644183691179332610786091a2d331e203840905ea23fa660cc5d11660d8c43b4c5d86ba0da443c4c4b911e23241ad88e29737034c54b4b638b9e2e6a58bc5cf0b1e2e7a553c5cf0b1e2a9a08fc33b0b69044e089811f14052afe2108427134d048e2c785cf08462edc54d85a6823f048c2f3868109e2044c0388581157e2d8c17b8b17183a088c08f89d190a21ac441c411f9a8a351c6848d0513a234b421185cf0b1e19cc21b811f0b6930761a981a5069d047e3d987b713521dbc4fb811f16092d8e68187ee962f10fc17b811116ca06a42774abf99ea210a2c0cd431939048e2f38681022634cc0918a03193a08fc66041238bce01c409184970b01280e58b8d148247196c09186588b03179c34085810a0e13c408980711406187c32a85fb16c620fc422884b108e2afc4264b639a1227446a28d471a5a2afe211843714e7173c2c78802940729cc6848d0513a235146a38a031a5929ce41f8851108a212c423884d1407108c33a84370b9e163c63c458180e2044c2718d050d5e3532091c5f50c9618fc67c808d149a332413741138bce) (ReplayFast.packedGroup 6 0x124c4a78c95108614342c5858503a21d32567c10306a51b7e101833680af015c36f86ca946f0b8c53b4a19845a0cfa3e0c2190f811efe18d8b3a88bb124c24a8a3688a707743df42a592b6117422982a50c392816460845b86b62b3a152ca0512c6124424a82a508b6257c2f085c088b717ec22d486584160d6c12d463d8b1e10dc50c87c488b723043fc845b08ba114c358890b060624f431e83a510ca330c69a463d8c7a34d257bc35b16850a962fd82a50ff20e0c24784950d5e255c32c85e112be24f4460863d8d06123c249852f04161ea43ee869d0d6214944858589035618f44a78ba3108528164b18887140a0bfc2f38b0a946f0f6c3554a358752101a502c45d08a61872496c35b16311fe668089668c7b116c22e845303ba073c4ab853710c918ee105852f135e297a31bc20b14a214ba1f8ccc9041e2942188c3ab18ea283466342b186260d6419742298a0e10f2074c22915ee0a8c43b8229054636d407482b1062218643fc88cc87c7336c43b42b18c7608a2143c191024d08a61d682870452217c00683f101d20f8c16c84590c6e0ac42fccdaf1b4110ce4b680d910950dfe35d898285b30bcc30c82ae85630f3c158422981d211641d6800d050e0fc411483771aee0abc30c86371b860ac614383ad07e200341bb82ab03e20b62114c0e9075a003414383f104520dfc2fc8a050866085c51a82b102ae36aa219c00d06fe0eb41f880e9045217e443e8dbd060a28f421945f9850e2be4157887d0c3236ea1bfc3ad0dfd08a61d682290bf21bfa114c37f049a03a41d6800d050e0fc415782ab0bf618640fc85d51312245c66d8229119917e61bf824d01d20eb414383f105b617e415885fb0c32262448b898d11ce37045a68ace8bf30b6c1dc837f03f2336c6cc892c86ff0eb437f83b90d72336c6d140e9875a003451b828707e2004c37f837f0772055c65082b1055e17e40fc82db06ee0bcc1648d7101d218f442f8cdb125a1ae46d1492d931a239c4c48da5119903a66508287075a0dfc0ab80e9125935c614383ad001a0dfc0ab83f119420abc1798377146a36f2650c3ad07e20a1c1bf8157146a36b46b88ca110fa35dc6cf4ca19ae236b41d686ff07720a1c6e288b7054624546d7885f19b632826e2c00d075a0a1c37f83771b8728340e9840e9b7f1ab44c74d719b5a003451b80130c2e17ec1d683f1050e0dfc0ab8a350dfe0ee44c4891711260ddc6da83cf055617544c688e703f2163c46685a506b635c26d6c00d146e004c30b86b9075a0fc4143837f02ae28d44498dc11b7e26242fd88cd05461754114885f1b5937061b288cc9b7f28dc0098617075a0fc4143837f02ae28d46d8c6b916990d1e4c3820b11950cfe1a38663067d18ee46482a39b6a2bdc1518d990c76082c5a68c838d72244a31dcd990c76320c6d3c6b91311320e1d68287001a36d40748af719ba0a8c6cc863b062217ec2ef822987321aec35c86b113062584412893312e2239c4c884730e5e1cd43698379137626b429285390a560ee41f38a3d0b4a16ac6d481c50132197c2c884c904522e4c4f0891d01fe25ea188c3f1050e0eb418882b08c7736641518db5075a0a1c1f88913122e320c16d863b0555320e1438db512260a8c6cc89170c0a03a44868af719ba18ec0fb822319061c5c3d38a9f120d18ee0f88db51b610a8e6da8af710fa366415144338d622252151caf71b7503a61d6828707c6003407482f3048607dc151885f1b6a2bdc6de83111b5e2622074c287075a36d457b8a3707e21f3c07481ab0c7610f412184328c770a1c1f883ad055e28dc1218af70f9e217c31d85c888672a04219890d17a31ae44b8443395ee0a1c12181f703f210cc6de8dbf17a2369a6dfc913109625141cc8ba281d30eb451b828707e22bdc3e780e90867090c5e888cc81d32bdc1d68a37050e0fc415780e916be004c2fa82430f9e36d46de8dbf131210cc4b84dbf850e0eb442f8db51b5d36f643e8dbb8d72224a074c3ad000e28dc143824315ee0fc43e782af10be003c0c280e90c7617241a9810b087936d614383ad001a0ddc6618db49b73325446b4db78d5a233a6dac00d050e0eb41f88377146e35dc57b87cf1b2336446d989908e631cc40934db38d6e334a6d8c3f1075a00340038a37050e0c44151800f1b5e0de41f38a3d1b6236cc0748185038a2da26d9c1cd1b662e4c5b44db3887a17242e2867f0d46161c5b44db196be151400985f50d4a17242b0843c97a30a1c1d6885f19f236ba188c3ad001a0a1c1f882af06ee3664188885f1b5e2f426c3c67511892f46143885f1b4110ce2e4843d12922a0464a884e8623085c14383f1075a0abc00683771b322f44003892d0622245c6d08379147a02c435d89830a8610cc242492d850e0fc41d682af001a28dc00986ff125a361a188cdb11b320eb414381f9001a0fc415783770bb6085c1bc8a0505921ae418888d3016236cc6c0841d090a150c5764db38f5e1ce455b80c3030a150c5b44db1850e00341f883ad055e0ddc3fc4cdb99b622dc1af88b29b5f1ae435689189b5b1ac44c84dab88fe06026d4c66d0cbe0d026d3c84f192a25226d2ca7713ce2d0a1f8c3ad07e21bfa57bc23915ed28d60068af905fa28d25a6c893169a23326d1cca1122936864c886b1122d328645b891311a635c46504d9f8d5a)))) (q (q (q (ReplayFast.packedGroup 6 0x257c4d94df5999a2b7a661c8db1986386c6668d3519eb1ae46d14cc391b61794340858115be246435d8c9d0452261246dce171c362b4470b8e1b1c1e321c6618cf511461d342ef8e0d0cfa014c27e8d010e3635641ed80d90da21aa446d840d0aca1f7c5a34cf587ea385c08c8383074a0e3c1d180fb1bea0f541bd8cf51c29330e08c8cef1bee330c4b88dfd1305330e35b896b198625fa6fbc3831bee384a70dc5e1087a2b92707ce1b1c1e21f270dcad10d721d3270cc6bb1bbd385e2c08df99bf2252a70acd011b4619f44ab80d912d1383e70789169c270e0c1c783a501f630ec1ea837b0d5205740ab856a9c2325a433e88dc9c1f243466189129c1b2514661893e9c1737940388dae9c131adc4b84e07875e2292702cdfd1ba1380e6fe890c9c0316046fe89729bff375c6fec0d91bf714c45804cbf870620ac48c898f0a3e0e9433d887311d2278e4f18bc8995b263c4c5897312b71f14505871088a70e0c2b8866100a61d340d880d91182301c489838f0f1203ec36c83d508a632fa0d8c96d0c0a197c331890d129a247c4b6820b0b4a1ebc39c86d90e3e256c1998cad04be096c46e80d505d606c41124df9912a262c64a89729bef28446ac87709beb244c6e1886d115628940208c7c9be71dc45084df19bae2b046d54def93b21c426f3c6610cc625ac4a78de69bdb1ae46da4deb9286141c6e44ad195a2224a6f4c6b91291373e6eb8dcf1b5d379e4b5871112fd378e4c2898f0a0e378a6f2c98f1bc719e44be4de1817e0dea6efc6b91305377633d89469bb701142d94dd9930219ec4704dd792de19e44b44dd58d7625aa6e9c62d0b852de60d5852516f11c6e4b6871b127d374646e867b12dd1c4628187109b9f372464a8daa9b9b19ec43c4da5930e19ec4714d9d9b3a36925d6c90f0cf2245238dc0530cbe198c105832f0e361cd43238bac9b971aec6d64dc9928e371e33c89409b8b235c33e89409b87238c33e89769b8336f444185cf112136f62ee85d1128d36d64c6867912f536be4488679111536b64c0867912e936ae4bb8679130d367633d8d9c9b4b239433e89789b47239c33e897a9b3f239c33d898c9b3b19e446f4d9992ea19f44704b47963a2d1c43a4cb99972139a188c6bb13090a96152831081d30a9407442d9854a0b62151c2a505452c9e1528b2696230a9458847cf854a1f3a583c2a5160d05d61528174992f0a9464b4cc7854a331a4d9c2a51365106e152841a99d70a946754b65854a2d924efc2a513bd27f615289fc9a470a9469149e3854a278a662c2a519891206152848098fb0a9463e48ff854a23fa5e4c2a51791299e1528a6685ef0a9417b4009854a0022008c2a500211f7e15287de92530a944944377854a0dda009c2a500252496152892496470a945914b0f854a2c3a51ec2a5147928a61528a28966f0a9459b4a23854a288a179c2a505e5298e1528a628da30a943684705854a1c12515c2a514551f2e15287ca941b0a945064293854a0a4a04bc2a5012d071615281c49b27064453649b193620cba6c7c399122935fe469867b122935c642c867b10dd34d6469867d121d13a60d481a509d1147e1d188b082c705ec0c2851f02c5254e10589529a0321e447388e311ba330e06c895696bf01f41558b5f194300b40c24c3b90b219f44344b1987320e8c44e4b0b874a0e6442e4ac18a062e2c4ec87108b0319dc2c08ac10cea237c2838d7e8d1b26b42d14581958219d4339858112f2141c35789808b032b0434686750b02141c1148c9d11151606560858116312b0634686770ce62b044728cb710f12b0634686730cc2197c585889112de261c56b898d0c0a1a044a385cb0a062b025f4c4950d012c2e65b8b0b0d1a324c4494bbb8e722e2a5a1c5011677140c4a14b198d1a364a585c68d199a2b4257cc0ab016209d2568c6410cc2197c4448883111e140c6ce87db15831c442118ac0940b179444149678df204a24b1c7350daa096a4afc0430b89256e10583690cc61ce438f8333065e2b44068838305b6219c207840703a6070c1eb89ee92af197c331820b0bb60ccc39a89ad12a718142d2468d8d5a1a3249ec5411ad51a36358868d127a24324a7c9d9171524f64898887992a241a346c6730d1a25bc44389868d1b19dc6c7874d054a19d42f0868109e2356445185070d1a088c1228b65061a242c357897e92170a946ac83690cc6082c460893f00a6177446d80d110ce096c47f8717133a103c1c1832e8d1b1a341a948db86d2198c19987370e6a1be436a8be90251230610583690cc2198c06c8c950666250c39b8787180d228e4a08969192a25da443cc95128d1d364c4874d1291210e2ed85a48ff32a942d3474d992a25c238dc6630e36097a388c423151112562f3898c892703e4632421380021c441094491886e135a247c1cf0809117618d834088a706ac20442a58ff21ab43a6890b08ba255c15288430a1a114a152c963092a123c152874d1216194c49e85e112be11744ab849112a610dc2f3888712b6195c18188a3040e163c2e5805309fa2eec4a744918922124c61d445d92c6125424782a50e9a242c32985e7110e256c32b83031146081c2f0895f05b6184422e8a0511b511763a6890b08ba1abc4b3474d854a258c24784950e9a179c329474d910e23043a686bb12ad1d36247893d12b6) (ReplayFast.packedGroup 6 0x340257fc2430b89091635a824515fe379c57f81b110722c6c6f28c391abd2c6e0d88d610d012bfe0d88ccd175a2bac57f8d6d1bd92bfe6668b1a8ebb35645878a228763179465b42458d6a1d7412283b115db10fc61c43b18ac206c457f83b10eb620e21d8c5070ac233841d88680848b1d740d882451b5e2eb457583650a1a1a046eb85cb073236ac1058a5308463722122c6b50eba06c4330865f1c362bb448b883910fa243c286890d120e244c2ef842309ea242c30282450f5a2b0c0ed8db18f0e030c26581490a4a02ac2c64aed8d6a386c1cc8aed06ca36ea576cdbb1b62198c1978735135a1ae46f8475d83621d7458d8aed1bc620e2576cb1b1bc62bb2670c50b15412c6e6e58bac95d7211c33c884c8ebb06c43ae8b1b1072244428586810bc22baa58dc75d163617843ad850b19c12c6e3ae869b15db06c46af475d963617843ae8aec9beb108c529c65f0cc6294a6f8c971131227444a44b1b8d6a1d745768ae18c5a2c6c340475d8d6a386c70c44f989f213cc27f894089f325a427c893e848b3564587834f06a2091408380968eb706c46c2442f885e10ec3ad875c8d6b1ad45704deb8d72239a580c661084613fc2654ae1836237ac56f850b0ce637c457086810bc22c02570c6b11be119ce57086730cee23926f8c9190cee234a56fcadf0cee19d446f4deb90a219dc41a4de78a16042c27586811bcb179421f4cb7996e35f453249d18cbe17745cf46b58d6a274428686811bca24643398675122a16fc4874ce1950233845504de58d6a274428686811bce37945804de78a1a17846f34de58a1a19d46f28de79bb633ba6f2c5e11b9a16fe54085bf1541373e07187b49b9b1ae44bd49d1836227426c8c8510cea211a5d8c73508462ec235ac6b51bca37346e78d909bcb33bc6f1c50b1bb7042c21f84ea9b9f1ac41884dcd8a16042c54086810b7e13aa6c8c9190cea243a35ac1b110a220e435a88489ae30e6441c4d0195e21f2a677cde50ce619d44bc4cd790a219cc4264cd58c221b4a661c5670d51171e2f1862d0b8d32fe1c788f4995b0e644864c5d808e11225ddc9af0b51276e0ae89da96cb11b4223435787ca0d5a568c23b012d2b06004801100261e6a4edc0110012004c3e349bd8c5a28424d9c011002600243ca49538c662842485c65f12a5230631688ea8ee3090c4ee4581802611920d8c581023219840d888c10ee2044c03889911316252c3028cac8ee304642c081b111820da470589bd0cc2197462e88951112223c6ac8c9107b6284406c868114761aa41a78771111a159c62082491aca0e0c280853116ca07c452585fb0fb61844315864d10ea0dcc03c82ac918326f40d886610cc62b04460843f121630e46e48d9d1bae36ac3888d550f1233545dd490b937a230456081b1197e26cc48584f1192238141d2838f19aa35c407d80910549242e4d98cbf036210fc4de88c109d6139c46d8681034e2c4448549b3937a230456081b1136637646aa8cd4921723042f389bd158219843318e0901b214042988ad9070633541ee840691832b040d8843f15a230e456889bd158206c44ed890b192237446d288c1180f373444849db92d625fc460888c92172b4446d81b1087e13ac56089bd02321984331890b01b214042988c0715b21e241c183a5071e1ce407d833313f21f545a38c7d13b5242e4de81b1111237444b6893f07b61414340834f0bd2327c1118c41121532fe4de8ac1036204646d68cef1bee37fa560c9bd07ea06c42c086610cc6262c4b9894b0e221e2439c8cbf171526f62c08119158226f466f4ac1836210fc56084f11986335c6bf8bad190a30e41f289110c2a380a66bc1b10cc2198c1cc8cd70ae2141c6f88dea99872b040d8858112321aec6f14ac1836210fc33086631986340461c8bad1b92375c6d58399158134066808cd712222b5c5754cc39a022b5c6614d018362385c21f8ad11872335c43e890d1182244a66bc3990d7626ca568c1b11b9d236e020804509d5114e31880968363160408c81b10bca332c22980711a79114e46d81b108a61794340850709e216045688a6b061234cc2d989851c020e0c1d28d8b11fe21ca568c8db0362114c2f286810a0e13c46c8854b15a2036466a8dfb136533561c1838f01f60f546bb84070d4e17dc17d8cc5001a0a2a568c1b10bca1a0446d8507064f0c9c4b844538362160408c8453137b01c468244538362179446d85810cc233542838ccb15a2114c4de4b1b963616ca4dec97315aa26144de88e895a306c466a85e511b6332c2838ad107322bb266accb70361330e2c08b7992322c0635c899095a319844d98e19121a26f446949b39bce250a0d8c8db0b0204640d8836918ba337c44a8ca90e37324434041b191b626cc1fa8e170e3613c433f8507192206c4229cddb15c906c63308ad10e9a34042ef8e0d00a62c0422989bd03612c0666a896a8e3726cc70b88db0cc2198c34085cb0bc22b443a68e0d00a632a438d8d009367236c70b8e0f076717843168ae507661a024afcc390ac20ec238dc95f0e36036464a8503137a2b345808b7912fd257e08c838f01f60f5451d86b719ad236e2c0811911b6257c0388df492bf236c1b48581112a386c56848db8b02198433188db198637d46668dc31c22257c5c587370f0e1c446e2495f8bca1a041c18df70452)) (q (ReplayFast.packedGroup 6 0x149a696c1591a5a00425bec22d16f935d61068d749b0b08b45534cdd81be26aa1f1ccdd07c535fe0728dce8d1b1e14332868c9aeb10ac2d34d6b9156108c44f4d659a92262a6b0c68913fd357e2b984469437179c50d4d358bce34d226eca5b09b934d617b8274828b00fc0a244dd89ba10dc49f4cf58d5e1ac448849ff862a27fa4d8c6690cca26c266bc6b310e109e613c81f692af055c4ab4cb78b1e17445d540b7897202dc26d4ca9842e09b417782fd012d3206386867098c3038c3ca4c3b8d6625c2603c8c5072e21a2597c6b300292c6e07280e30f8d2c0602f80e515d604fc0e0809695d701840e6813e95bf07045974ad1869a2b441aa4a538b1e108c63085a693ff315452f49df918623244e8c42318ed26f64ce89a913fd257e1bc834f059b0b346b24957838205ea485c43710c11dc601c803d09b9058e0b181a102f51d6e29980df16591ad62a88c7a8ce700e401e8b051029149e21187a71352082c293466387320e7444b465f873221da293c5a70cbe2e642c885930a4d197e21187a713522d3c548460d9afa3272271c20b0846320226fc0e301ca1e6a240c397066d10660d1819d02f50ec600787708653252c33a8940813f02946c388ce80ab112404f8054848b0914354432780be09b215dc009002632da151c497088d099e2068a630ad21aaa122c569012d01ae306806b052d090e11f8c9704e906c60ec81c7012d029612281b1014a090c15182bb04ce2bb46ce426783ba36341ed8b7b1ab20d3c13384810bd10aee12282a30362029412182bb0a1636746d683db0a1636741a88041026e041c35b840d14c636d215dc2a3036202941218681057636946e88dd90a621d6c35b8b011b3e1e142f389ad180e082c4e842bb87b635641a88a11069e1aa4085810705aa15ac04b846303b215b464f840c854706c4052824318762bac1ed8a3b036202945758c3b0486212464881b1108a1a04298884b107e1adc580884f0f0a179c4d689568487335c6778de30ce5029619482a3014a142c340895f0546029428586810bc2179412182bb064e0ec44498b4d130637c42988d348763090c19482a3014a142c34082bb064e108c2f285cb09c6197c30285a30f5e1ce435b88e1111a2adc23980df0832073c43543278546029428586810bc20c9a15dc5e112861adc4a442438546029428586810bc2262435b897e814b0ca415186610486172c2f285e1057613c428680a51b46370c6e28e111636108c48587ad0f0e132c2988d98814b14341ed8c8714221aa42de8cf906aa01040998137020e37cc20680970ad61f7c052851d0a4205f41da42bb848617842f285cb05460ca432e866309c6368c6e18dc51c222c6c64386050846082c4e887af0f5a1ea439c876d0fba0ec40ee841908e60cd434e88010576149426380470b1a117e24b844c88330e0c1c7840907aa03ea1d8c32909c6370c12185e51636082c6e28e1113a21ebc39c85e11b4637dc23986b711c1090e15183291b1a386c1218da30d6e3662121c6811afa17140218c871b1a0f6c1d889df04861aa41a8808b03b2040c09981390ad6103422b845f0fbe029420c42a3865206c442582a3108a137c2f2882f16b220fc4e887af0e7232a433f8c8711b620d42398383071e0e9407d882d07aa23fc20444df8d02141c26f88490c5a1adc42742a383620ca415183db1096197c32e866306a21aa402080bf034e0d3c4de8c871be62e9c04b823f109e0e0c4178b590c0a176c2d287af0f521ce43ee83350d3a2e1435b8525105a21240eb8b7b014a05f2271cca90d010ca60d886b50652141c28584e292af20bc5ac89d086531ad434085e50bc22b7c2df832911ce19dc4c843298d02172c356898b129623a44b9889508460d6c105890b12ae294c3d780df07061c7c43981cf06512b7e0d888510d5a213a35ac1b10cbe2b7c6c88cf50a1a35f435a8c9d0d5e262c4a58973112a108c298820b0bba169c69aca0b160133d60d88d9115be1a042e585e50bc235645338cf5132219d44bd4cf5836236440ec86610cbe36cc356897d1316252c4b988950c0a108c27a890b158636c43d64ce18d6625ea521c10b14491ad64c2867512e9137e35284df0b81091e2b386a4848b091435a82471afe367421f8c39148530ee41a867b1099091e12382450362179461d88390d3634d261dc2470bca091435a8c3b0d3630ec0d886bb10921584352862d1b0932de00887c2987717940d882a30d02143470d86bb196e37aa15dc1b10546030c06f82bb029230ec597c1cd012d0a8e41a867d108d091e1228cdd048e301c151875b1b4a37041058a5308463742521c6bb1bb11d6e6ee88d68547091467a8247848a3374521887d120e091c48985dd041637d4486424794861ad4122875b122e18b42f085c316162c6430a8c410546091a3adc75b19c2142c5858b190c2a0a8c35b8911149e1584597858b1aea1a943da84770a8218cc0044a438d6a091467083990d72357c449862d11d6290a6afcce119ba1aec6af862d11d625ac4bf8943084617741058a529abf25242ef8b4d1312294c21189709a03002400880130ef11f363e68d6a8837002420d4cf5873235fa670cd9d1a6a10f46298cf4996f19f44ba4b1b90f219f4445475b836220d433d867d109a211c0d888390eb6178458d46538ca602c432a4bad875a) (ReplayFast.packedGroup 6 0x215c38387cb16b603a403a8c3f1af207145c787a30a8612946e2802f004a121414e80b287f31ae4466838994761aa435388c50a9a18b427b88cb0cf20e2442b80d30a7631c421b88bc871328ec46284f702ca22f46da878d0f1e1e9c37883890bf61f1446443898d4e18b44658a3b118a10dc3fe845319ce18ac5c7885700ee150c2548e2b090a21dc20e85d70d9100de1fa811914060ee401b8389077622cc70183150d7229e4473403787f21ae401b8e0307820efc1fa811914060ee41bf86bb07fa1aa435388c71036187c318862d062637744c0872f137608845c189750ad2025c04c8b3b1032255436787651bba1cdc37c872f0f620c4c06c80a5159a049c19e80f1088619ac2cb801d15e9110e2dc85b1088610e201bc6b9006d0fde0c48191189900de07d83f7006e19a432e86670d0a1a1c71883f50232280c1dc86a90d4e339c2a685650c5629e44e38467171e106c1fe80d909ee38b253cc6a70c5a1aa42a688b31c4223945c5872f044236d446b49c787721aa42a68a3b07ea046450183bf078231ac71489c70f921e4c39c87451bba29e445f8e1e938f2544711403781f60fdc01b8e30927303646ee84f70fc703e43984037877228ec3f180370a0613dc4a047e387721a9c31682bf077e22cc71088e501b2235c65588e289070bdc2f3865a806f0ee407d8a3b0d4e18b46ce86a90a9a0ff41fb83f50232280c3588037116623643ff88011c42036422984b1189a02646c94037877228ec353862d1b3a18ac30f86a90aca153467383f50232280c1e08e2f08a600dc71a84b101f21f24626878f01b21c3446588770d6a232201bc4a901321f8c6ce8e2f05ee179c49c85fb0d3a14ac29c853b090612c407c87c9006e31343c680d90192035c45f88b91196287461386e68907231420d886901b20c4c24181d5138e2b321fbc3f50232280c1dc83f7073e0e741cc88cd0ffa215c4598a3b08a607540ff88c50d4e339c2a684b109ee03e433e862b171e31342a18e1c9c6b2314719c8a3111538c61fa811914060ee446688e7147603640ff897b1356153439782210f9131ae0058003001a1ff43cd80d90f9231ac4d54e2f8016000c00687fd0f3603642588e2d81f23132715c6a90aca114c17b85e7127138a604c84528fc71f8c39c87d704421f246ee88c49a8b174465b82071a8a1eba713c1c50a862702712c48918f62542229c6a90d4e159422949e58a422792711c923102a2782710ca3b11bd146e343852b0a35387e45c89e09c3b030c06c88571b8a225a70bca950b4d3856254883c83fb2fd454a85a703fa168a6c8c39d1b21384e18a8c551399383e0748794984f309c3724bf58a562fd2240c0df09011f0e00580030f852ae61a08343046208bc55c4a37840e28da706c66d0b512ac61058ab09c1722b40748d2d0f29382635688cc9bdf12c46f7870a9c0b25fc4b58c95118d2fc610585dd177e2a2e1058a5e8efb0344309ca8b066d180e30986030ef51b3636c871f17e204a21bac07506ea2c22250c6cd0efa1282701c6bb11c1380635d88c68ee3186432d4037806e2e943b84dff9a2a22ca289c513096e135a6fec2270aa537ee11189bb0fa137de1b28399014a0b8c10182570e2a1c5c3d8899d0b6a19b41974df588e637264828af69ac3143468446e98b1e1ba453f4c9b8c1e168a1b5c36b06ce21da1cbc0df072e26aa28dc4b30a35181e21486071935188625886208063115c0184a53814a35823adc5cf14a518f633c863c8d6b19ec35a467589e61d6a330c4f30ce9188633086208063022c018411f8cf2047a293c5dd0a4d168605285a09ac719f46b14755872a1d524ffc0a513fd37161d68dc889bb19e426e4a95882e2a522dfc50b0b7d18ee1b2863a8c7b173c31e4d6781d2359a371c0a50dc52476052891c98870eb46e24b7d8632310a580c00316011ad62e88b7c8ceb19d435a4d858cfa3612654c00d1951124e33e849288b7082c22d4c59814a31624cac5d7132932ae33c8caa972f02945cb49c9871e2722632c0a518c905561d681549b6b19e46da4aa78cf22a9a696c3ad1a5933fe0ec8cfe8fa702943e947d1814a1f42276c50909d937ce030826c9be319ac2684ded8082044404b4de7836a034c0934a9389ea26ac4ec8a929bc70c5407d4b6389622a4c3bf8ae9886e08845748b629997179c6654db1835e36c26eec313171537660618dd789ea2a4a2c0c011001216021bac37502f5167e2cf84d09b9f1ce438580fa9b97104420b85a29b9303a40c2817f00f605643d14dc582b205fc0aac5410a8634b2086c10d02aa0302291c14b0a45326e64d84d09b8701840a44b638f622acc5b14db5896213d42484cab8b9e32aa6d9c6050f8936c60dc86e69b5f105c20885a9125536b61718b408eab0d9c171820308021d545584dab896612d40a9472b8e560bb2557c99d155d11c620a8411123e2a2441d446d88da11c42d54d0999ea34244c24c43819e310c60146ed941e0ac211cc5e50471047e21b85cf0b1e1b9437687b3023d36962c789d29903163c6404c378fba1ea43c18baf099508d60f28234944303842158a21186d368e070842b186e27642694c3781c230da601c0cf180508e611c85c485df0bbc6bd4d9f851200226ccc68317a936461c4889a9a8317642118d41088d2e460678b909b0f1dfc265452789fe))) (q (q (ReplayFast.packedGroup 6 0x163c673862b0412128c3548565014a237c4a88817124637741898df508a61cbc39a888b013226ec4d68483157217ec108842b0b5108a64bb849311c5001e3a88e01000e314c2f082290d01001e46483b3118a13dc1c487fd00021ac4465831d01a6215c20f88b308960fb425480070cf212c43fe84830bf622f43e2868795d21e9220fc571031e03ec18f88771a2a22f218fc7fd147a075425483e707d2179c241899f0bea1a8c713831e863b232c1d988c9118a13dc18e88b30cf22d8c45e431d91920ecc46284f7071222e445f87fd0ff615c400086b1083e063c18e885701f6153451e83e717f2389c0ea831f8d922e3a18ec67d01f213dc25880010f92305462687930f1a0c7c18e874513521c0c19f82311b6117ce0778adc8ad3025c51e8d1e87670ecc3808e188767000438c871d076615a435486bb118e249c4aa8981014a03642c784ef01de247447083e50be603ec30786930e160c5408d872f0e6e12cc25a87470df22d0c0008de70d0e049a277c43f09dd15a61d9871d0ad21aec463881b13021cac47085f30bf6184445482f307f2179c20986a30ca917ce06c85f3111a14bc4d78ab08be7104c1f280fb0be6250a395c71d07661aec4c088c7103620644aa89270ad219040008df5111a179c17b8b4304e3377439a89ad0e5e26ec189858f014a000413881b9157208442158da30d3216a2138c0011bba1cbc4dd87d10462088c4d087570e6a26b46fa8c6501ea0c4c2c780d9014a2b342008047013a09c455c872b03f210ac30885a88e3b1aec4bf471991822bb2033c06701650c6618c88e08e0f1d3c4bc43198632231a37ac0d319b117ce3e2855b935e1c2a250c097161e18d4353444b961e114a20fc4b101f2315a1fcc97f128632544464319892625d2146c8a9128625fc140c20f153d08263dd8493158107a6189831511a1046e3448e1281ef1a145fc89b2802f014c06c80a5000210045d18a8d0eaa2b3416f81e904121bd437b86f90cd219b418a83190d8e08844d489bd01f61c8418b8bd90a561a641f282810eea1a9c30f85f2800f19042b8800110ae1ff445f87fb117a21dc46288cb07f2140c02984b10bae10dc33c83eb07ca2c3c0e280990952001c00b84010e321d4c3ab822b04421dac26d80f7083d005e21b85d700a6140c2b886b1035e005c4d4811b0456097438a871d04421db4383411b8cf210dc2588503083e1b3c3b3879d044236d426d855b02362b2200bc5d70e2e1da412e822b083d001e04c8679117a10dc258850310ee22e445f811905b60b7c171889700ea2cd40598067004e001c00b828d055a17ec46489df0c7a37f426d441f8892112c20f84a08f3315346da47719bd600043a884931b991d4635c88cc8e9f232c24988e48837158426a893d147623ac1f4841a8e331c642004707835612c433c84371b6a136c225854d0236125c0b485250b11063e33e818e891729fc6178b9c882f0f941a7418f8d1213dc25884d501f20c6c1a18c151ac61cf43a1848b082e1d244d4876f06de0dc4339818e8e0723c43a846c98a822702343c1af0e05063e28b818f0be207b42ad879911e22f6a0aac15503011a162a18bea883718ac20d43bf862a2b621dec20f12fd0dfe655894886d723e41dd88e085a317dc168856c86af12cc26642878d7a231a000c00107ea0d5c2fc86b100020a1c47483b9119e03646fc8ccb069e263c4c5894b044632aa143c6b10002233c05283f51a0a036425884f7050e1aec56a896510520efc1898ddd01f22b6439787370a56088437c87c9024e156c0dc893086af0004358897d0d62000446786bb130a0fd42fc83218a0e1ac456b8df8806f128c32d85fb0c3222c4107894b0043108c5d78710803b04641b5400180020ee41bf84b109ee008405283670d7603641cc895510320a1c01b8689077a1c2c18a8e130e5e1cdc56c82210f0e14ac29c89f70d72260c35486a70a9a18b452d8c7b130203cc21b859506422fcc0dc801c806f1ae400080210d7623e401b80d906ce02941bf84f7096213541dc89830d521a9c2a6862d0cba0ff462680ef06ae0b3446a81a30a4215aa32ec1190f2e28c407780bf18ae23541bd886b075a2bea1bfc6b9000200dc35d897507720dfc2098471883a2232233ccb712fd10be25383050ee1107670289428827179c642868080433804000c03707720ff435c841d01b20d9c05286a90a9a0f3425884f7189a03bc00083bd146203ea000c3b9006e10741cc86b9079a0d9c354854d014a03641fe84f709623134079811900420a1c1fb8a3b06721ac42098e250f261e3439c89a90f162e2c3858001099d104e1dc8037083a0e6435c83cd06ce1aa42a680a501b20ff427b84b1189a03cc077828707ee159435884130d121c2c18a8e130e5e1cdc5668ad9003a08843c3852b0a722a5463d84cf143a1104217441386720ee407d8a6d06ae02641a68c41012d0f3635386a91476339c08c897b08ce18ac2f38ac10d0225dc2bc894106a2110c21180ef14b221a218bc48b1c490086052841318de11c2000c317079a0084000874e87ef13dc26a8673174a2f02143c19507ed06260c482868b73375c6368db4890b373c3c94467947638d2221c6a90aca28ec2f38681069a15f4229835100ee02fc5d3817c883b0ee41fc436b80e20daa017c7fd07060e7c60f866310be) (ReplayFast.packedGroup 6 0x44448dd5199a2bb201bc00107ea08a465688dd063225a401b81bd09f6048a01bc0770002222411488dd07ea32b418c896901f2316407d89ab0e5e26ec6cd83b912d607fc2b2803702460c7e27e893e806f00040d581b510ce0eb40748c3f0f42000c10c807b05de27bc17e8e15006d0c6600082290d7623744b5856103fe17cc48e42298002230a104c731135507b628c851709b101de000807704522224666896f10ce22941cd896d0412230c068820f066e1cd44d68d1903da25c2143c23f0b8d08a635c80770d760004452800110ce23741ce88c312e203444d5872f13760c4c000828704522ab41dc86a70c5a25ba114c22912d60c464608968850f034418981b5000216b411480f9159624fa114c96b12d2158427781ff01de2472109c43f12d630e44b4407780ee0004452407780ee00044444077800201dc104c61112d901de03b800112da07b40008bd083db0004461820f1baa356446180a50bce1a04666844b133e141c4b7893f0c3e25a42c785cf086e2ff414f40778d7601dc0d5800103da03ec6c888dd000225ac00088a50d120c6c1dd8001118625b430889a30e5e26844dd87dd155a1a744b48525172507b600088dd0002229400081ab07fa25ac00086b911860c4c000897112da268c39789bb155a25a42b0868508350556308820f053d01de00088890002229446e896b0002230c35c80a5062625c403b896d13461cbc4dd8343155a03bc4b48561118213ba03bc001077207fc51d86a719ce15342b289690c6218ac31680f913de1afc4b781d50616150c03b8c2d0af613c426e8047197a1e4a091c969003b1f8c4d5400784222ed2000c6b1000e00041cc88ce800f0074003405d812e071417e8374805f272c04b400780020e7c60f83830732215c0f6800700ba0f94522802f1af215ac354405d8002197c0008399118a22cc45e843d1a2a232c6298750800f00041cf839910ae198c60f838304120f940008399116600043318c1f07321ff41c1839f10ae082451e82fd00ea0f9c00388cd050e03a43fe81c5006e1e8c0ac8154800f07b421e8001073222f446280f9049a23241cf885711721fec331828f183e017462988c7119614c400385cf191e048c06480d7045e084a104c0e90ffa30fc1bc8d7906f61e8c1428289171e055c03d809705fa1f0423c847d107a05b400b41ed80020e7c1cc88570cc6307c10483e503d908260008399073e215c3318c1f00020e640f6875100020e643fe8e01147a0f9c2b08e27083507b607487fd00020e0c61f8a3b06f235e41bd87a3118e0a141448b8f02ae01ec35e8097119a0bcc30c84a700620aca02ec31f071100de10c807b05de071415582b30512186c23c8543107a16242b28096802f017410c8032800f1c240b440018d620fd40038d050d62001c1fa8b79000e1ac41888001000e1ac4467832112fa262c6fc84f7119e03640528ccb131e2d8c4a540018d62001c18880070d62233c6fc80070d62000447488cf092625f463280ef15ba158c2ae850709d6262c6ee872f13761f441118735135a1cdc3c385e7087e20ac17b8a5d006e342a003c01d000d00463b38448800f004400380d9014a0ecc0f68dcd096213dc1fb8da7002e16b4666822904420c5c104831907ca03ec344831502360efc5ea8a210b2214ac29c8a950eea0f36079876308762c1218cc4f7096202945924209992a36ea00bcda70766373410485d50452005c1f280fb1bde37a200bc4f70962029435486a70a9a187c00b82718d72263200bc58f002d08a606c872f156236ea104c4b101b202941148d5509ee029408c86a90d4e0d442a6856d01de02fc2fb8a5b11aa12120f6c01107661dc2008c0070d760ecc0008011063225d438e81ed07ca03ec6f7894283db001c008871d0d760ecc4ba84b100020c6467880d9014a1aa4353854d0c3e18b44c0858f023603ec32e888d0ba22ac4397801784421ec426c8bc70b61004600380d9014a0ecc10480171c3607b4258801104530f9407d8def1466046a008c3b31c36005c0088229128e325444842298766005c00886a90a9a03642dc888315621cdc39a8787135a05a434c852e80231a9c31586a90aca153467384f709620364052811915ae0d442bc80ef022a315c52d80110f1a110c4d48dd710c107b670d8641102e0f3422583ed07ca12a407d855b12f238d440b84830bf61f144a0401781b202941d9800112ee24ac4ac881f096213dc225801707ca03ec344870b062a046c1df872f0a4a14ac29d85390e8e0884436836f03aa07b42f889c10eea25142a68db50b31005e1d9897709ee12c4495881d01b21aa4353854d0c5a261c114888f128a014c2eb8db50f261d6436683ff002d08a667386a70c563404354811915ae0d442bc80ef0886315c4364209800e0ecc0008229041209c425884931c36200406c80a50e0e163c08d80fb07d228f4200841f9b7221e2200c4a91002120c2fd895b11ad09c61d9800111be377439789bb0fa2088c138862d170d09c61d988df000208a4104870704e20c76281894084e30ecc0008df51116179c3208951124620546ee89a10eae1cbc4dd87d1046208bc39b878718ca03d4078881704e20b6c17b82ff08020fa445381b51b6203ec5b586fd1b561c0a104c0d90d521a9c2a6862d0e0e082424985b911ad0826353862d0e0e)) (q (ReplayFast.packedGroup 6 0x1abc4be4333836e1df20c4c615163203a46bf8188846b12c427a84e283130eb4074818502fe01ec0ac87b4810f14844da405981f2036418980a50efe1e244dd82210e721b646cd8345160a0ccc094812703120afc659801b0136016404384370e2608d22bcc0a5062a1a3c4e9457784060b9c19a8725052d15b608284ea8ab70f6c081835089bb137465b4547881e101c0ec8a0c89f7129c4b8896d09f6230a28ccce319c913ee27d89730a320d361ed834d0a4e327c5bd8d210361149e1a6868106a204dc0838a630819146649f888911ba0d6c189851912d210f428b8c5312dd146649f850b0d0217844b7843f16da265227dc889127e13ec46e835b062614642f0896f087e265428b80ef12d2142c27545199b1a1abc4b54517886e122a27dc889127e1a0c27d88a507461abc4b5850d192625bc2c785170a4a06ba28bc1dd1ab2363428689eb0a2e1944591840c8a2f1abc4b584a913d513ee34f830309f6145c0e78c228a2f1abc4b5850d03ba27ac2068a9d09522c8a27dc30305c22ca4207840d075e0f5c1ec854713de14342548d5a835f06bc26ec6111a4912de3d386e51a2e12da188c35b062112de25c84b718562afc64d44a792e2113e18485e71ada24fc69986810d3610ec6be8969089e311c32c8655095a17ec57c8061044609dc0fc82a712da18742428a6912dd121655389bf053d113e6b6896b1a5e179c1848d331a4218b40d882930819112e3088e068887311c2708659081a2d24256443b880e103c0d882d709c104061a283410322040220dc1e9065d106640483990ff910064d78b1484a3014c5f8423584a208d21fec20304ad0f8e2588605014a108c54f84f50f4a1ebc3d689b713a61ce43c385390a5616442c9833518062e821cfc1b70aed0e262c784230bba1fe453a43758d12274a175c62d17bd071648b8809073e179c34084f1038a142c2838907121a20e44888913116e0364211853105d62a442d98785122a1bc44d685cf0b1e1f142d385fb0c220ecc4f880470711071648b839f0bce1a04278890f120e10f445b80a506ea20e40e28c9d121a244c48a80d916c50dd645b8907122e0e7c2f3868109e2143418c890d122224542588437122614c421185cf09961d6c3c283b30de231720e2c90f116e234c4838917073e179c34081191ad2243428780d90ae2244c0e283a506e90e7e1f1891510fa245c48383fd122622dc1cf820b121e243464a8d4910710ff6483891712260f8c48a887d116e0e7c48783fd1072325448643ff8bae2a9c56d825a87fb10dc10580a509e2175c40389091206143448689110962108c4e885270eb6135c3b48d5e87c721f448b85e112261a0448688b70bc2202448385b3192a358441c439f8b1e2434211887d0bba22dc0528c95041620e42d382e10a161ebc46983e3045a0e7a1e9c07119bd0ece0fc820f13e209da1cfc3130e721d1438f8ab5068a351c12d439d81ae2dda1cdc6891b110e2622f865a839b0eb40d181cd15e210bc03a854502ba05ea0d1ca3d0ad21aa40d1837a86eb0c4c05284230a06036440389090962375c07c8c190efe1e2402789bb0db2366c1a2812703120afc0df4361814a163c2e88bfd0a5d0c865d98dd68633179c5708d0886232adc39a89ad0daa1774105858f1ade29d422085a685db283c19a41c58a1a141c0e289071526243a175ccf512310b8628586810bc2376a15ac2eb05c22782141cd1512d1087e139827505fe087a13cc20306260d6c1168b3114e1097e111827884270f446ae41ff862a083c1c5832e83db0a241bb82ae83d70eb447f82851a1907160898cde837b1ac44b9800110a106e622b84630c3906d65058dd6835f17745d54193846e32a20c1c5e315c90516020814482a7064c3e9412383b606c46844121843600b401583af02f50216105825e80ef12341e9862680bb1e4c3dc8bc2806f34c43b340098c2e002200bc077000204644448037002e230c5c2886700ba0fac1f689ef01121aec35c896b12e207142f3899f095210bc351862b0b12150435f405d8002222403b86bb0d7225ac4b88ce700ba179c042842f0d4e18ac35f40859aaa27ba02ec5650d51005e01b80c30002222448f881100ee0a3c1fa811911ba048c4b48e1101f208a46568b8501aa031c1898867002e03ec34483bb1b361cf43a1899d0e921dbc158836f06e2079c02e81af024207b4362405d8776366c39e899d05620c4c344874906de079c36387210d861cb41b883610d720ad414182ed089e02143624017800208a41fa8cad075a00044b481531b361cf435d899d12d60ac40fc801707ce0fa402e808913dd005e00b86a882a70eb407483b903fe30fc3d0807b002e054c20c856a82a72d840c1401781d20eb461f87a1043201ec1778ce70aca005c4f741238002135435d86b912d625c41888212802f01ec10c82fd126a005c584847d0e1d00de00083f5045232b401b8001024625a444480770452029448f8811129a0464666896f127e25b42e784370b1e06f40da81af0372219c18c80fb0d120c544e6811b0e5e1cd425c84b70e8e1ec44d68aa70b5e345c16086e70dfa1b0c0a981ea86330f9451883ad1bc106f6000812312d2222449f896d199a25bc11481bd01f60c544e68acb0e5e03bc3d88ab3154d06f627e80a507ca28c435480ef0a9a2b2c3378c4c8247) (q (ReplayFast.packedGroup 6 0x25e428881d10ac203da0d1c615060e02544c082711ada09c404a8981060e068c0e883f51196363c411889106ca261c1a3850d1b82084c1bc8525148e28f422943798c221b4c56289c2842702544c0830703a2208c45686c5075a084c074817b12ae310c0c2815d05e61e542a18d9f0f9d068e1bc83f503460edc18380951302208c358850d131e0fa451e8271012a260418381db10460bcc254856b148e2cd4351855f16ae26ca1bcc3f510de232c6c78307012a2604138837911ca1ac46b6898f1122261c1a38a3b08e625e439b87350f0e26b44b7894701be13d45cc437984e20c1c04a89810d62143456b834f06a2263c35482cd0206279446a41a387ea232c6c7896f060e1ac44c7886f0a76068c4568095130208741f288e506b2337435c898d1ada22444c383471b7a335210ec6a70d52087457d8378843b003c4f2837a8347068c10e8307012a260441186b1131e28f4286827103b612942c586a3167d087618380951302208c358898f0dfe09c46b686190946114c18281db00f202cc159805b043915ae0ed8a6083471ac44c7809513020c1c286882304e2068c0ed84a9148e1a4c4e74521884631421f0c2d70c7d0c1e290884d012a26044658823060e22442f98915128e15ac331886f12de187429d88fd0bee1e243c187390fba2e2c6ee878b0cd2239434e83cf07c2261c3688605041e27c42064663860e224442685210be6245441182a511fa25bc30ec3071122213429085f3122a15ac04a8981128e232c06c8be10e6e1cd43c389ad130e108c3888dd70cd625e42cc850717d117de28188cb01b2134c21189868ad7232c41183a5071e21bc15288fc8a43213446583691122044c0388dbf1319067e081819e89c313fc4db42ef84320bba221c6cb0886278209bc1b1026e2822221c0070bf910c6003877482db05b40f54319881e10241808a0c8427038c0728e0e812b025435b898c82470c541c7832e805f0ebc5068213005d025618c886f012a23f4465898702462244105894712de037c54c841393b22bca18cc96f1196025447e8315130e048c448820b0d762454411838f0d1214c418c832f13421f7434e86af0c22263c4568303075e2c1a18cc96f0a62025447e868911960e3c0918891130e1aec48a882306b623944a38dc109fe1abc6c4898f18fa22b204ac6bb122a208c1538094860f251c4c388cb109a32544b742a7875604f40e988ff141a198a09ec409081e0c3450640958d762454437809507060ea445689870c2214dc46581231122082c6e08ac50da60cd406f896e812b1aec48a8823012a0c3435781a3131d025618381230d7624542b883d50816208c0d18d7706f6025469086a70d52028c2fb852113ca15ac0078ccf0516187415941238d7624542b88823024604f41c1819d8612179c6c58407054e066c5148a0d012e0b5c221413d82461aec48a83090c8215c44118495027a10340ce8293060f1abc4c7419d82262134465812311ca0c4c4c3894712de14c406c894f152104f634084f111ca0c2441182a7033a04f418c84e100c60b546a9413d8d0204f418c419d8356232c41188ff0362025c437884d022606740cc80d1003a13bc4bc42a7811a022c0538d131a69091651482448247190424a86bb122a0c24209840d07ae2dec091857108620c1c2b886bb130e048c48a830908262dec206840f0862232c1e788fd10462c8c42680ab04ee0a9c456896f01b228fa218c91507b20f5c4118b230612196c32a8af90c7e0d2c23184310d0213bc287441382461aec48a83090c8215c441186c90d861b342708413012e2f1431f84590bea329a209c9150612138432086c90d8602bc32d85f50c7e0f6c34084130a1d1b3632084948d93208c47f849519ed048e4a38641092a1b2443788cb0d76245436683cf11fa0e3418a8823164601841ed83d702460c244c38641076609d41a5813f01860cd439b8787153225ba366c6bb122a190424a85268d93190424a86bb122a0c2441186c91402289c13a86cd16460d2c67f8b0118c11b3635d852712291b2635d8915104601845918526891f0eac1e7848e855f23fc0f5828502de0aba363c50500a61df2362c8ad075a208c03d807500fa382c51e8d7880930b9c02446c3811a024c0f041ad83661b6a093c0f5035a049a327c5610c9d1a4e28e85488c9f162c2548a290c9e10320dac1b517111a1604580a91a35198e17c84068cbf103c20483d91621197611b8df30eb9189e0818aeb0eb9187630b8619198626ca30ac6b1131d18361d681eb030117ce3588017131d17c603880168bc70c2414986dd14de103404b81dd0b8f04f42cdca4d09c10c661848a2704ea092c52682d309c21032139c78d09e2029433983170cfe143421e87690f66250c4ba84b10632260455385cf086e1d6c111844903f2011c139431989e212c426587830fba1e144d687890e721dfc286881b014a19fc3f4873d0c1a17042e288e10c3e0b5411183130b8e260c18c8c5303620c244c28d8b081a1a0c1c183b913a61a7435083490b3a166c307855501fa0cd40708e168b8f132c3c187dd0f0a26b44a1881b0c0a166414686650d3a2da41c181b116a5060e28684f11352060c4b58aa312e9060e28681830d6e25c4253831883071e9c4d4843d09e2132c33584b1128215ec0c1897b0b3318142ec85a28af7) (ReplayFast.packedGroup 6 0x278a017c003005d0a9e00182a6827b000c09e419d80060672122c00304890abe00182ae8c1b000c30641838006060a0f6c00303d907ae00181ea839b000c0e6475380062b7a2a3c0030a8d10ee001843a8ad3000c2b444a180061282241c00309051d3e0018d348e87000c5d641b1800606c2133c00304cd090e001824285b3000c16c42a580060a92398c00316211cb60018b0682eb000c0ba472b8006325a392c003198d16ce00185b28c8b000c3224721800627f238ec0031a451c660018cc48e1f000c63e470b800623fa384c003179116ee00185ba85ef000c17b470780061f7a1bbc00306ed115600184548e0b000c492470380062c8a380c003161d1bf60018a3c8dbf000c51446db80062cda368c00314450bce00182f28d9b000c5314639800618e2364c0030e091b160018a2a8d87000c506424b8006092a04bc003012d1aae4f286a88d270d6c4d5468d87421b7a018c003075a11dc23f807b02ae05c43ef8b5f0566266c1428031012d01fe469885900fe239a334c0d1074a26aa331ccb909d5198631883dd0d55193e29d80df074a16b419a873713421e1c3ee85e3957a1a722d6c6690cde292a1f0c5ad07c106762d6819c830716b42f1409583060252168c5ad05a10bae17580948c7f374c04a44ef8b5a13ba250c4a101290a1e14380948c6b29a404a423984720252319c5ad12bd0ec61d880948c5f16b46e0462d8b5a3742314c5ad19dd18764a980948b7f16fc04a461595fe0252121c243012917de5028094859b16b416645f38b5a36522eac5ad0ba917a65c380948bcb321c04a45b38b6602522f0cccd0129172652e80948b8b327404a45c390f602522e0cc53012916f660d80948b77299c04a459f969602522b5ca6b0129152e2a5809489db299404a44c995ca025211ec23d01291256317809488a716f404a443f8c6a025220cc63301290c1e3148094847f08fc04a42938b5a17a2138c5bb0129092e2d682928493179404a421f8b5a09220a2c5ad049503de2e480948123170c04a408f8b8a0252022c5c10129010e3168094808316b431f403f8b5a10fa01ac997012900362f0809480171a342654003801a000c0058043104e00d435b87c6806b00d428388da806b01143fa8043104e205c07b880f006a0034001800b0f4200fc278850d101a1f0c3fe835d01b20164229403f801a002c00187a1007e0104047880914261a043e1880d0bca025440f864301b21ff2047c00d0016000c3d0803f008200043f78147028a074407540458086209c006800b0006011435c87b4808b01143f78041007e284c006800300161f1c02186b7104d0116022880c81130f5435340458ffa02440478089103e32544f740438086087c3fa880d0bba207a021c091011e02244f78045008609c441185e10b8909c6138882b0d62202440687fd0832030c06c83070fdd106624a87f501ee0c4440f430790561ac440484950fea03dc005800d000619dc01f8041142605143e384f10a16205c21b866113a2207a138c045001a000c005821f0fea314c04a8419101a09c43d0881f0ffa03dc01f800d000601040058307062109c600680030016203410f87f50f8609c43d04419901a011410f8c53012a1fd440f800d0016000c2c787a10846003400580030f6a03dc3fe820b08321bb210fc043007e003400185e7043d12562f38043007e27a2229cdd7103d0d5e2958356876f014c5b7434787020ea414543078186037c09f81cf0f2109c63fe8c95103d068e2f585ae81ef35644004095834622b404a8981060e03dc48a88230a1a09c41d7886f068e14ec4b74347930e232c07b8915034622b4411809513020c1c2868271075223f418a83af10de0e0c6c685cb03ba0edc3208ad7060622444a3840d068e0ee427d80df08462bcc1f4c2ed0e6e19ac3c384d0876f261c07b8915034622b4411809513020c1c2868271075223f434488cb062a0ebc4378383131a0fa4302869d0fba1e0c4b780df096227242cf85a083470c1c04a89810346142426a898711960edc4b780df10de030c07b891503ba029441183a307d2050c3278ad7054e0b84077898f112223f447281e9078e0d6c23989050685068e4658987041e0edc4b780df10de030c147809513020c1c07b891503ba25e41d18611034636340a181490b962c9c1d588fd062a1a242298891092a23941ad847306f21cd42648c66892b25bc4c388cb041e25e41d180f7122a0edc06f886f060e030c0d18095130207740a18149164e0eac47e83150d12114c6c685cb1046041c4a385e914c613d46c48a410a4a291c5914453860e02544c08d8d0b96232c4ae892f104212541f18946876f25bc1db898d130e232c10783e9036a251a1f4c98d012a26044bc86ad15da263a1dbc30701ee245404a89810a1a232c4c381dd10462b5c448843f128e108c1db8dd712f20b8427688e514c613ac1ad840d01de0e8c1dc891c876f0c1c04a89811b1a261c14788cb0f0a26b43088a7c84e30774204840f05f61f7c1808213834a14620d1c307012a14344c040f7930e232c1838095130203dc1b288911ada09c207bc1a311fa0c1c04a898111961ac435c898f131a35b44488a8b0e6e1cd43c389ad12de22441a388cb060e02544c0895d1042251c6e084230b4e2c5433586990c1e134426580e1019e037c27a8e1710de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9b2137c0c1122200841d782fb059e1c2c207421d8042030448883af05f623ca0b1c00501ca01ec0b140c19c32231c060897e8277040c51840c1814a0fd43c888491a120e642f386810d36250c4b584f10b6625d421184b10b1e173c06081f90b4e1bb43d28ae911c103063c8884907ea34242f3868101820e640108a1b098604ec47081cd06260872060c7911092008406086b1118e261405285c71bbe0bfc2f3826f0d021a6c4a1822312fe35f44ba84c906d630bc55345c78f22212406086b1130a166e0108e190987286c22ec0610eb90dae47c88e106d61172060c8f90f22212460f88c7062a377c060821d90d6179c340869b12d613c44ba84b1094d03063c88849183e23e4344802103f2231c091872f0e8e26ec18a80a507ea342410c82170f8e038c31388e106d60d0c1b880ef02960302010c021118d068669081a104390ef610f834e86eb0c6c1ba428d83b2370a143c175080e076436f4239887a0a1a010c2390042238405288a9051a260c17083bd12fe25ac4ba843d1286184427a84b1098626142e08687053d130e1de896b12fe18441708975128613d4327886b0962108c1d180a512aa20643418cf5054e23e418a841d0bc222342ee8b151b121e943d787ad0a5614e42bc87390f0e0ae40b9441d8b1e350c14f428d8042238411c89430c8202946698b6912d60a343d28221083911c634a84ca883b25ac1ed8351151e1aa407789750a9a13d452d4239804222a41d18849083a25fc107823908e21e2c4b544718986334a11cc23913051076470897f0c220ef442483a31286107444681130bc225ac61a829e87c71c5c3d38cb683431c2c36d4021915200841f181a088cf073c20643e3874611c4446892d0e6a26b42cd83e308ce00322cdc3a308e2223449687350daa0d6c1dc89111a121f0c51b897e87c70e8c238888d125a1cbc1ad83e306260294340896b09e235f428589750962129c43582a711f21a241e389d3130a25fc2c785c0894f037c29d8ad888e30f8c1dc85e70d0211c41ac891106121b74537840d0b8e025a238c3e30bce1a6c4ba896b12860e8c2388a9312fd11c61f185e70d3625d4340896b096213c44a1831312aa20644bf8611041e268c21187370e6a1e1c4d684cb17ea16a429c82b88873088c04743e392fe21241d183b90c22083c1f183f912d50f8e1ae87910bce24441848681081a13c40d5896b01b2193c309886b008e166c38541a1862622a44c181a110920d744bf89a304731cd44d6843912d5068645483a3034222344968735135a260c146896a8343260c35c823911510086454802106b20d741ad8849111a068411cc97f041e260c305891106260e8c05282390b1e34643d787a9135a1ce43ee89b912d6037c43582a511f21a2433884c10d3908e64c1860b12220c4c1d1824912d61a044aa8927103213c4285864f12ea250c43585d9054a0f8c34488f883430d6c446835d10920d644888641094e25fc1ac891106ba21241ad888d0bce0ef434d897509621a042788943087a0c2418983390c22193c43581cf054a103447c8689023e08e42b58b1b0b820fcc0d281a1160203043e3402191520c4c3e587c90e6a26b44bf8611041e11c4010829f128500864bf820f0c220c4c3e887c90e6a26b439b8787044609243e7884912d600844a1447191521f2c4bf83130f921cd44d6888d196e18442388a7d1286108c4b544718fa2088c23888490f9f1a046be808e8f930e8c3e447cb862622a41d1873d133a1f263f0897e8f87010c353429b86ee1c1c14d81570c191f06083851882d7108c0b547bb8da60cd23dac4f10a162cb44ba47a1896232046c2479d8a7613723cac53b1b111e4608c86b1130a17c612685f08efb081c5c447718ec6071c366476b80861a92183c3070ca91d960d88146806b08fc01a8353008e2ea21bdc6c306f51d8e34b840707ae06c23acc0610e051d5e381840c8de70e8462d46978812103c186870280af10ac02b43fd85ce0ff2146c28d12fd1a2e2bc87a5199117ce1c683348bd713d4258868f062a029439787370442274c3c38db509962e442aa8cb0898721241b48071111910e6147828d8c0a0a32161c59912850ae660180e1152903ce0798128856f10dc33c8b0515361f120c8c3f5115e27c41d7872c820308843d88d4e815b0f3c694809d88120b1c0cc80ad012d01de5a6889312c220942f98077192a03d203bc8930be6163c1ad8b4d12c2209403b8ab506221cbc39a89bb0daa26b46ba805680ef224c2f98b4d12c220940678101013a11cc39780770e690406116858f06b60c4c052899508460e242d380510f4a1ebc4dd87b10e3e2bdc6c28a7703220ae43798100813b038444985f30b1e0c4c5a680a512c2209404e86d5135a015c29784c30e7a1a5c372409d81c2224c2f9858f06262d340528961104a1d0402b87150e2e1e9c29784c30d2e274a02bc22d06b60c4c052834515ee064453b88650572027402b4077912626ec57b87b10d6a0b0c116835b062602941a281910be6163c5a68961104a24cc36a89ad14ee219429785a7098602742f5846f13a61a2c03b40f5845a163c1ad8313014a03645cb8ab51ade2ccc07c80f50e5e1cd421c87b10daa1d9415b8865009a1b3a32fc3190a8e071c38340038006197a09bc003026d05b6001816c8633000c18c47558006) (ReplayFast.packedGroup 6 0x179c34d893b09f204844a640e79276175c052894d12b2163c073820b0846285a0e0cd8d004106162398bbd0d69058e357896482bf2104052894d12b224ec2818121891a1224243858f0b9e108c63c40e78b1e173c060c489091a16ba031c15d1ae500ce2188450805f0ea432f402182c6260c5b48021038223e4154898507520f5437f802f0f8e27e40af8707080d00be01781c111f20aa44c283d500420ea400280330d560df2019c02f10d6231c1d28121038223e4010828512d614ec154898507aa058c4c180c100c6223459c81b11092039c67e81e1014e028c01981f90f1625fc30285db0da500ce0908021038223e414483a902c600cc159847d0c3504860e088f900420a14154898507aa048431c86a88243070447c802107520c62017c1c111f2008409081850dde00ba0c2c1c111f20084154898507520f5437f8c3f0f8e01ec0908235030a0a7459c423587520ddc15541858752070c38587071af504860e088f90552261401083a907aa1bfc61f87c707ea058c4c1896b00c622344aa881903f2231c4bf85db02420a84139885f149e1c2c47088491c0a03d42f24121804200b414c807b0752018c1578185024200c411a429985320dda161c8ed0e5d0aa60b18cd084e700840e088f901d20a84154837d02b205743e38b45194107361d4831903861c2c38383d1080d07060b18cd312d6018c46381c107f221220e0c16313063864463838f0d1225ac06081c10a76037c4e689a10fba1a74302897e838321ac010828f1222293c0e08c13181907064358021051e24445278c130d89058e0e0816310d625ac03180210586342413988f9075a073417583e50c6507364bf816310d60704010896b04e623e40748b1b118e0b0c684891107320464031888d12aa20644708057001a073202bc4730e6a1b5439789bb0416163c17785d100ae1bb2177c58f0416175c21186ec84e70b0c4888273118e0304031888d128625fc2eb858f04162ec454542c390d600841478303182623ca139c021051e00341398303182610ea139cd0904df00342d98680838325ac42481c1118d08d6010817b03da276a0b1c163118d08762de800f0cc5058e4b58163109225ac0e0c06307f1058e06083a502c6238466e87370f0e037c29d8063111a1ed43408943001a0c444bf416381be0e940608063111a0b844a18975046a25fa060c063111a008414788c706b60da41b288e110922444060816312fe1d8c170820b12d6250c60983a912ea037c47c84131bad058e4b588c700c622341b4884906ca058c527886b074a260c29d80df12fe082c30285db02d72b143dd41638182018c44688c706b623841b2891116f6334a060c063111a231c1ad88e106ca24441b4884900421c1c08383d906a1018e10e80c110d6018c010828f118e05ac0b188e106b224445278c13081d058e0b580c110d600840e0826f02c6342413987970f8e2c6c10c805f00f600cc261826d04761d4c04b883d08ea12aa139c0c110d600840b18d09038209bc1f5870100c2064c3e38b0106962dca0b1c0c110d600840e0826f02d60a3c60981cf091e10140b187030f8e08dc51c426f8206038c5758627012e2b441eb8d08838305ac060886b00420a3c04981c1020e2c0413787c71636189c6848c13145909be0838217140e19741ec8d0882d70084463806305fa0bec4888d0906b21d7447040c1843a09bc684816b0182166c48840c1918e08741378d09074a05ac2f08021042e08643e3897f0276163c47c8689062a25ac29d80df018216844c184b105c225d2137c16b043a008417d826f036204d450482170432040c3e3426f918e05ac2f0821d0042255440c870511f209bc0fc821704321f1c081855b14120d4c1a8898519d609841dc86ad19fe051c27d80c30a1614ec57989430bd625d2137c02102d6087413789830bce149c3ac8a1a84df25fc060896a826b06c411d8135141105ae10e88c702d609244b5853b01be25fc340869b12861ed421189a904e5030646380df0a760e9406086051286108c2ec84d3136e1e1433289ad0b3105ae470897f00c6231c1ac8911043a03042c7816b12d6250c29d80df0846134c3c289ad0b32260c2f381830d0105ae4638313043a03044c286831286334c2f3869b12d625d406f816a843b018c089807119a50306463896b09e2037c29d897f01821a0433286670bce250c4c1842309a2282c2cc419d88461344335859881831a0412485e7128625fc4c184230b1e18142cc86fb13e9018e031886b018223e4463897f1286067427886810492179c4b5858f1306037c21182c3135e27320cec94312fe231c06088f900c621ac4b5853b01be108c26989d913990306463819d0182244401083a905f634a20cec19d00c621ac1d280a50182244401083a905f62384189821d109203444d5872f137609bc04580a7080e0ee41ea834104461d3c669426f8182244401083a905f61b0c203421d8182244401083a905f6151a0cec0c1122200841d48b5280c70084060891105f60ebc03188f9081e008407483af0e1607ac0ac816f05de1f1a031c021018224441d787250182244401083af0e42238418d82fb0772231c052806303f2048c39789bb0682088c396840f130a1c2c16b8cd1033a17a2031c26f0182244401083af043a0bec155807b00ea103c38582d300c6)) (q (ReplayFast.packedGroup 6 0x229436488670a6e18cc0db826707720f541ed88f511ba1aac00e86e30bf625a407786530b3e1a8c277426781160c24203840d075202bc47a84830bf61aaa0f9c11902260c246908645011602640ba896d03420a7c1478611041e03c4203840d0d4e07cc05780a70c560ed4241874f13f606e461e8005188903c60528811123e0ee41ea83db11ea23740f4841b0d121cbc4d089bb0e8e1f741e283430fa20dbc34e80f1057a14dc13341f38342029414f86411022247c0b280c1075e23d44528689062a07cc44483091a4219144b6870b01321c74308820f081a23741dc84fb108a044c091872f134226ec3a387dd078a0d0c3e8836f0d3a03c415e82678a5214d42de41f3875e22940ba864103e6211427d8121039e0ee44b6840d0a4e184416d845b11b907ce06088f5075e229449f820302ea0da40298a830e6a1b544d6896d196e177412d82230c7d068665f83a50182219a0bac1f3114a099c1c181a102ea23d41c888670e160be4396426792da179c44481f3114a081c49f800d0c8234841b081b109f60ee4206864d193e099c46e8969045a1844242436183e622944b6893f0bce22240068845095225a421b8d1511ba230c50886110c3e0d82254c00d0bce222449f896d03e6229402982070b1e172c25488dd0c5a08b41b18a750e2a26ec3d885b11842187c18d808911e912a6690829f0bce222449f896d03e62294122830d040e2dec0d5870b118612a4433450d993e2dea0f9c96d127e179c444800d053e0c0c0f98d210c9507ce1818287081e32bc203884511ba0f5436f83dd1a2a02bc0518969166a07cc286865c8c971b2443383831186082c32581ab036212a4422464b96f6103446e83b91be90a7e69086c50c960a8432e88a5053e1b02325cd210d8a1aa435286bf0dbe192c0dc81df0cbe1a5c43346c58c821b14354876b07721b7c1ef83db09f6077c17f88dd108a008424181cd05062222362c2a90d9a025c0ef82ff182e195a360cd21051e06e435f82a90d9a025c0ef82ff182e196235fc6a917f21a9436f86bf0c96077c23f843085070a0c49f429f92da24fc2f38889001a18444618207053e1ebc39c86c111ea0e2c541892d06d223744228c9f03ba2dea360c3d50d4e18e430f8969086e0d8234bc4310a4a00842fd86970606075c42288c301a20e94355831911e91aae34489d48d2f0c0c320840d0772230c27d8687908a19c608983691111197e07383ad0861197630c86170d7d18e614e86a88c670344461431987520c6420381df0d8515d60e6843c815b243467c80ad1449151604587c08a0f077c0e58506894703442a2442d885a1d7c2b24331814a0c54198872f13760f142ba8aad094627141e1809b037d133625884f50999189e18a838d01be0cd439b87870cea338204ac0410cad00ce04a803280af025402b42b9812a0ae207ac09501e9110e04a844280b3025402c42b5812a0ad225bc095096d127e04a849e83fb02540fe4603812a180a310c095134d17c604a8e168987025426145eb812a2a522f4c0950c41171e04a8abe8b7b02543754225812a08922cdc09518510f2e04a83ca8aa702542a941fb812a07ea0dfc095037d163604a8b7e8b1702544f04451812a114229fc0950a7d162604a8bca8b0f02543bb4585812a1b022c1c0950ec115fe04a877a8afb02543674571812a1b9a2b2c0950ee9158e04a86ca842b025410a456183e2087a2afc1df0e0515764f383b68a8f1efc1a28b75106d024e0498b5c8a8b0da4173820318be1a322a1c7710d2d150603a86c28a1f20c4000889c87f3104c05783f88a1b192412345099a8219ac4014095812a22fa283c0970d9a125432c44c98cf22ba207ac5d101e9130e33d8ab8895b19e45b1405986ba0162255c67b0dd10de6101837889530da4363401d86ba0072104c35d0411129e1d284a6876f175c1db425186ce094202ec67900b912961b28bf08237029408d41a187aa06821cbc359072d124633c84908503182414044a386ba24e2247c1190be112361ae8d9a89130d94545448786ba377223ec5710a8911d62b8850e887715c425640218b160082218c5890041104e2c3802087f3161401043eb8b1a00820edc1db0041077e0ef80208393072401041cb839600821e8c55d00410eb62a0802083bb0774010437d8afa00821bbc50900410dae2c18020862f129401042ff89520082175c57f00410aae2b180208553159401042a18abe008214ec561004109ce251802083c3150c01041d183a200820eac1d50041075e2868020839b141c01040e783ae0082060c6db1a421c2a04ac095110a25640608841127632544a640c18182039c4b0800d024225946c686af0041048600685c11afa1a02073c095110a030435c890912b21ab44b2894d01ce04841ad88d9039a1adc01041cd87b636340b1ca1102bf114c1a741218c0a025444285db0416122424389b112762a7c21187af0f5a1ea439c876d0fba0cdc22384c70d39039e1d2838f0746218c07d81cd114102560608249014a025442089590d0213c44a680d901ce0084283893b12a20c5c6368dd681cf1a0406086b712c216cc0b1409592b203044a68249014a1a0434d893b09e21434211831700421e34298809481832564052858f01ce258430285cd01821ecc3d3893b0f8a2532073c15f01ce22140528d6d0042) (ReplayFast.packedGroup 6 0x76c0e4809682e30e3c419416f897203f426c416d85ea06c20aec70303ba075c2068545012e0b1c1a7408583ba1032028c05105d202120acc5e50361055e1c1840f08121b7c1ea830119d203ea093c9190b1e19ac332866d0492233c4b980ad038214c409384f11afa252c04784230d6e08f4265899103621e243c18d8b0e721f7434e86110b3a22c419a83af1679049e2c7824903821adc69b407d88260fac1e882ab04e60bcc03e40e986c6081c65b8aa5076d035611f8cf881370cf415f80d113561cdc37c81270252082404d83ca815b0e3c1d2851f12020094439407d860e342a03dc0dd085637c46ba40318da611ca012c3a901d2009422c8463051234b4554877300f608d40168027006201f406a885108fa02b206ac97301d2009422c84631a5a1dcc144807b046a086444a88cf131632544a5407d82e207aa018c0e9004a11642318d2d0ee60a2403d8235075207b430b8991005a359c35b80e6804b0ea4018829b01aa05b40128d0b02ba183403a837a804b03a403e818102b2055c3b9802d16be0094159828508f202cc04b40d580620ea46b381eb01ce065c385816f02ba0a1468582d91a9500c61d4803103d60a6423f8d0b0a3a03543e6854102f5035614c847f1a1622ec1d6803103d625cc29280e90186068446788510a0234f445d88e9062602941d48937131603546d18d8b040a22541dc86c304160264557873d0b190a661d482990dde1b0c17c830313220abc68586b707590abe1d486ef0d860be418189910d6e078214cc03103d625cc29280e9075207e414c86c3079e01d4474817b018600b4467877301c6214469e8ab50e6e1e1c1a08d0b055e07821a0c525075a0abe4a58a91131500c60ae80311a150a661d48299055e102a018c0e902b200c43b942f981d20acc03d8c3f0ee50af60528ac6853f082c4674141862621940a08344821b040c0718aeb021a025a0d0c0e501c61dca0c2c971118625cc0c281a11959061646188dd12e606145e78df485230a74141c1cd09cd099e5ef8be319f1095e35382ff0e0108be3158bf90552031a0fdc1cb055600820ccc25715b62a9a0bac29302bd0546398840c829f053c0a8862081e30a7427340d588ae118c30d40c785e6195a05fc1cb03be025a056c13f02920ddc20483cf022d017617f802080830734141401d9186029402e897300820034340896d09e203c40e08575039a2114343893f0c6a023c022896904460b540638867170a035447a80ad11ba0c4c14880f90e7600740298888815b0fd41e78a25015a185405f834681ab219c5c28845014a0db418a89cd0e5e1cd44dd86d50a8e23742f0888900a6082c2ee825a818f0104006868101e215d4022861f011e088c0e6896911860704343884500ba25cc341896d014a204448f8165054e23d465f831502ea23741e387bf01f21cf439f891d133a1d243f580c701aa0cbc1b886a1040215645c04175927e25b42f081f3111222945a380530bba258c0ff404180ba25cc320804109f60ee40ba80410c8213ec02e8973033223741e388f5005e229449f844f1112175c46182db04f10666020864109f60ee40cc89210d990666020864109f60ee402e897302eb103435781dc8083230c422867100820ee442288c300ba25cc00e888902ea23741e383c911ea0a9c4338b85033222941818a3483330c4c48f868d0e5e1cd44dd86d503f624fa0bac041003a2224461896d02ea219c15388f5062a07cc452838b0c2218da0bac93f00820ee400e888912da230c5c2820b074a0cdc39a86d50ba221140298bf704b500761dc88c300ba25cc18485e7080e103434081ab003a23741a88199069e08ec04b86af03bd00762788383108a0f1c47a83ab10ce2e1400e817481e30174697404181e222240898845118624fc0208867054e23d418a896d197e08bc46e8721075e22943f089af02a908be49f805d12e60a9c47a868f11860c542f38681102205d42e7858f014a10dc2468c8f0e7a1d0411784b70e1a1892020c8c3170a03c444485e70d02044c184884500ba25cc14888dd19ee099c32c865b0bea0102148c3a5123a03e40bac17512d1099e2f38681061205d423a81b385fe0dac3ab41758d5e0732078c8451186029402e897306d225b410585d10d0624fc01f8053036623740788867170a0e943578175066e25a43978735039a1f9436a89ad09ce096c042852f0a9a088c16d85fb0d420d3c30f870305fe195a078c05d12e61a0c4618369054e23d465f831501e2112c31b41f3875e1d520d9c3690aba2bda078c31500a60da4052820b01e223743aa88a507162a0c31b872f0e6a1d1c36a836f05222d020bac0530bae230c1b4891f086e13f44b6820b0b1e2ee419b83ff0c26109c39b822b044e06cc2a9896681e308b418d8363076e279c1a0405d918606840f9888904ce0f6c46e805d0c3e0af4021405d84ce1b7c186809903e6222402e884506d206840ba829f0caa17ec4b6820b01e10af60c2896c84cf01740f98889034205d434086a912da34843e186a70c3e061446e835119220d3c0d38bd3043d01760f98889034205d432084fb024224fc34083b90bae13c4285896d0d52149c35389690a9a237430f843708e61ce402e41f38c820c24690864503e6211427d83b914dd07ce0ba868109e20c24690864503420a7c08c811303e6))) (q (q (ReplayFast.packedGroup 6 0x9246f28183112e229406c8643114e0a4410c423f839a229c45284b1113e13c410481830fee22ac302823910ea08fc44c889704870164388423f839a229c45284b1113e15d40c185c512b6225a104c8af0412229c0e68ad7047221d211ec8ab030608f444b4209915e08240c187f7047221d418485e70d0213c444f88a5096208fc12185e1112e22646b580591511090e1048681114a13c40c18679086e2c145db80ef11320d440d983db030108fe10488a50306046408987930f1a1ce44d486f510aa039c1528d8b11360e0c5f08c10847322ac11c8896847b325445242398306229464a889e842f0f6c5bd86cd05521aa2104c1830232143c4524183914a20c40c188750412085c45585db0c0a1ae444e82391ad6225c58a87af0e7208640eb88970d0207740c1887502ae11cc44c83db02c508e610488310306085c0eb8641046b0a4c34042198d5a22c210bc6b7041322944188183115e085c0eb85310a16229c25884f11156227c6be8897168e1d6c10441018bae10dc116867d0962132c3bf878504421ec408086f10a9e16d407e84470892165c2ca849900961882104c5c10411085e45788a51062060c43a8897168e085c0068680842f20c445582171132225c1ad88ab113e0c444ca8d470711085e17088a70d0200346a4889e8307085c0c188b0842f085c2f386ad115d085e0e0818304131abc4584183830609240908681115e1adc0eb4183807e060c45382910d361adc2f388ae8307225c455889f114a081445785e70d02075c0c186bb1139081627a8437014a18142e941f1823e12aa0f6cd571461076605f840c83930e0c1c78405079e03ea0dcc1f904c6344432741a18716083c17641818cb2196c2fa83e082ef06e42b7416d881a101c07383b4827f13dc3088afc82771cdc39a8787135a328a09cc67501be287a09bc14901560faa086c2710d4901ce6a48cab03f23262016c02b0d762324461810d00c2076c01680b300c6052403980c3044608fc65588bc81671aec0eb402d8d7604340ed806101161ac4467802b118612c446484d50d72233411c82f705fe19e42c780b3117a13d42e78437005a04dc09f80ef09b60adc3c785fb0e1a1eaa09bc02b018604cc0148cab142a1e8c1118ace805b076c03080b3029200b40bb83ea821b1ac43ae88ce80e7041c081806116e6064c3d1402b8056142c0158aa100562a0401f823e80c701840ed81468057000c487802b00c60e544624063826e000c487802b027223dc5188107021a04ec3cd875d07ca0e0c4538b5b125201cc10c8c070566137c031874308fe2b0209cc3851189043601581370006243c11b8417021a23dc1c388a6821b04dc567845d0eba30745b981930f3500ae01585e712f6000c35c890e805725dc09b89410eba355404580610272163c2e7802b03260bf46a882770f3607e409d88c511ee0c544b4842305da037c0868868805704dc3ae8061011600ac0b6897b05ee27ea015c0610116000c487816d12f60bdc13b86bb005505b635b81c0827310f427641378006243c358897c82171a8c00c402b8616076c17f802a81031c0c17f83ea805700ac41e406f8d5e21ca016c08107d5000e00181ed127e00b4085850b14121d92016c003128a000c4a084b1117a01bc0e4858f005a04dc23281f1042e28543cb8cf9113e05b41ed894b11de1a2c4a441378392163c2588003117a040c2ad8a09144a04dc4a581b111de038c0a3857910c2075c3bf8674805b07240018dc700de00b410c8137020e1cc40b68139129105b6083874f0bce0d2c2934139800622f444f81c90b1e173466486ad0f4a252c3d883db08ce101c13383b4826f28240d8813e826b0c542f940038006042c504816d0362090a001c135020e000c09b813903b207243988b7b0c52075c27880ef00de07e40d08205030210dc5828a9b162d0766398874f069610320d0c003026e04d4083873116f615ec0eb400383da000c0ec81a0840b262c359898883db01840d0c7030da1000e0018ad700de05240618135020e1cc40fc81c916f606844be8d6512e5068635981a10aa225ea001c149026a041c398820507b60d2c13a85e700de00b406181350206072400180eb02f2104c2a681a112fa25cc2dc898a8343065c356897b0b7225c20cbc6ad131104d650481b102da051c278816d026a075a0b6c06f04c201843818354826b28240d88bd7039204fc06181350612179c00e827504461abc0b6413597ae0d4c1118135030330ec4b941358186289407d8a15039204d40b6c97d1956262a09ac1c900de00b40c0816d0a6618a40618135086e154463841818342038c597416d99ae21ca09ac06f03f225f431388c480df07241048135032e088c11b816d0302051c09f80c3046a08f4037826509be25a443481d703da25dc40987b284cb05b409a81810487142c0a3423d83020c242f38276846b04d40b68181028e08d40eb423b929225c46558988846b1adc0b68197044604d400181c9046a0ee4381840300c233fc13b80c30bce13ec1bf8988846b0d440b6c197047605b20cbc1350006065c3988403191905b6083834b14de025a09ac16d02690816102840c84131d741ed8a6e840b31fc39841ed92f625f4311897683030604132872a8393072403085ba83d7037c0da41c98492090a0cbc26d030304d4030875682f7) (ReplayFast.packedGroup 6 0x22dc02d81dd0d02172c02e88cd0c0a078c124887703e2083445a801b0e7e1ea42d5877d030604344678a7b0a3203bc679824f1491043634085cb117a108c0ab85e5045e26dc27a88c505220a74086422f8a4a14ec209885705521c1c364401b8c0a077421187fb0fba1ab446781570bca1a74292852b0a72104c1f5854d053a0aa424b88c5012e13d4055801b1bb2052210ec5250825083643b88cd0c0a077401781830efa1ea43ee8db707aa055c2f2840d0d3a0c3c058852507d507c621186650cce1a0c3448599119e03ec3d683d50f0e18e446284f508e1078e46488cd0c0a077401f82930f8a1e943d487dd03c61a0c34488cf01f60f54354840d03cf0aa439841e38cf6163c30281e3116a0c6c4e984b1118a0a446db41e3805e0a940c18857074e27ca02ec8b3038e22dc45e805b0d020774461842315ae003443b81e300ba00bc09e82a7119e060c1c188570d061e720f1c8b30d02003456b8877045a19ec2c788bd007e172c21188b90ff622d4344831b03c6231414884eb119e03bc0d283c719e60e0c39e87410e921e9c37283230e1a295c2d18b171aea12cc35a85ef03ce183c31041e38cf61e820e3c8bd11861ac446786bb038e22d4344831b07761ae4466826f007e0a4446284b109ea07c456b8876838f1aec45e86b1119e230c211805d0ea1006e33e86050bb21dfc3c282210de226b40b7844d0b3216ac00d85ea80bb230c45e805d0a9a0a7415488c5087a15a425884f50b820bfc0ed849107d61e342928c4e80bb1aa41f386fd02f601720dbc08b038e069c28c412d85c63512087c2a90a3a1a8c1798b570a91040630b822e81d31c041a740b9885e060a05ac0c90c4100264618001116e2324281805b007e0a4427384eb0d02233c15583d1021e0a4c34186cd012a10341a781d905d60b3416a8241188a195c3d1816d0c32002204ac42307ae1c0c05f82ff081e0fac1c18525019a26dc0f985fb134a025203dc3b91066014c46185031192177421188b90ff60ce41b1867700f6163c01f8d150712231410680dd0cc613ac05a80ef14321cf44d487a704c901ee1dc88331192230c45c87fb001a02e406e807b05ae0b4c04840dd80b6073205cc36300a6140c2ee842311721fec462843d096203e40478c190446035c064833f0e7a26a43d384cb0a7207f203dc3390772014c28185dd049a108c10e843516e201ec04c84e9012d01ee3b38769137626a43d387bd04e61634267866d0172099202dc6b7119a016c43b8ad70bce343c09684750b6603a464888b280b7343c02d883301ba040442b405b825a21dc46188c90d6e233427f85311a4204840d8815700b60c0c0c1820709ba199c3ad405b9192177446186b7119a13fc298842311721fec5bd82d9081a22cc42b83b907aa016c45a8689063612ac53f873d13521e9c03d8272825b1adc466830915ae179c68785b3024b34841258a6f0c89040635b88cd0232040443b830915ae179c687871d08ea16cc07488b28203230c46486b7119a0a9c45a868909fe14c42ee8d0f1a420b6438583030d9a055c0c184dd0b85037646488c300b61e02066c183047e362202dcd0f049a230c46486b7119a13fc298842311721fec09288330242016c33f850b118a040445983db0a4d016e46188c90d6e233412681251066048401f858f1a4206c40ab85dd09fe14c421188b90ff606dc06180dd019a0524023812d0f0a099426587ad0cce12c43b6879509c2231422681830bfe183c2b684e7048a125c18182bf0ace016c59a81e308aa2e3a096c03f0b1e177421186f1135a2dc422687c5175610dc24b85fb03062314181812c836f230c46486b7119a348456b8877024a20cc0d884ff0a6200fc21185cf0b1e134c3c286f1135a1f1458b8bab0bf6093c12981831956113418188c5092e04b6206899909cd049627f80530f0206dc0698b9b19821e245eb86d9024903a646488c3106613c40e68531117a173c35b88cd1a42091418680e900e20b6442b81b701a62e6c3c487850db226b40968b17008e275a16ccd211192230c0b282a70e161cb445a815707363042074c33910ee3304074878103061b2442b42c1858206c41ee82f5080d0696204840f16920694164809681e31c6439640a190da215c1b682d9076a0a3c17d86ad0142176443040a190e60b641c782f710b203c412486810a96219c35b81c1039a076441680a10772124a078c2d9071e163c17c86b710c200fc4338487105a075c10280f101410be61c786890c0a0c54052872f0e6a26844e989ad0fba168c34e84bf10cd0bde4398b7b0d6e355405f42d98d6e1ab443987190582101c0ef86de8583102420783df0e610156378870d00a90afe2658219896a12cc31040558432015437087128567178445942af910618dc4a2429b803a25c214cc20f0b550a261128344850b0a7421e42738cd612d4132cc9b03f9098e07c82bc847b039c20741cb8812072c203409d813a101a0e5c1cb0d9908e6237846b089908ce39881d8843316bc2da82c1046508260038564830708240c18119043222bc452850f047221d456b823d11321abc458826187b6321423a423f870633a4695423d83060464452850f043222bc11c88750226225c06c82090a0235ac23d87890e7226ac4e683a501f60a9442a42198d6e082644f8209047e1a0411e88751156)) (q (ReplayFast.packedGroup 6 0x5212bc3130b96037c1248893169a252455b8423074a14ec1f4423b9312037c0f281d70d0225241498dd70b7e25ea0f2ca991291062e0c5872e80ab245c000884f1312037c12682570f121e1439c839711ce00ac2f089890b1e26b405289490476108c58b85cf09ea10dc68b81e500a9095e000884f01be252412b8a970492070212bc949007e2a5c6eb8253852225ea127c2fb07520c64357899107aa101a120c20f0306086407d83a91a5108663c187dd0efe080410880a50d120c544fa89d30bfe183c10c419586d21a320a9c19502a5051e469802b10f902b60568ad4817b051c05e8148846706c420641f59a4202fa0f6c41717be07b416a81f5043d08be3818406841b355401b42098cd612ec25a84b304120bb2103c4f5086e30944c98c3083b3163c0ec41fb850226bc0ff41f1935e1bca0f3c38b07e107663e281a1823e1e920bbc315034105164c586b1122504ae34186110d390436000884a81bb14c449f40d78cb2311c05ac43b15f2023405580b3944e051203dc1d70a3100de0ec81e70d5100b601b8b70801322f4016883300b6233c46488c30d6222dc059800910ee01ec4668ad70bce0c2408980dd0aea231405a88570dea1dfc4dd80d7056615ac04780f903b2088c1dc833e81af08842588503176e132445940b59186016c46786b1116e002443b80b300f6233456b80dd118a12c40168113061220cc28188c90ff6059415280e7047a22d4206838318220ee430880b511660acc26487a50f8902d6258850308461a0c18d8aad1ac6305439e855513520fbc1178dd680f7016c6db400980b6233c70480b300b6233c35888b71186043429d885701ce14ac29c852500120374462867f005a20cc46488b90ff60a9c45a80b5081e10341d7807b11660f640d9843102ee196a05ac5dd08460b6c181818319d2184410385ab0f5e1eb43948787052a375c13e827b01ae02d2086c05b119e1ac445b800901ba231405985750cfe00b4419805311921774461850308461a0c45c87fb046607c435684970e2e1da44668b71086e141c0478223021a0b6c1818259040e060a086c65b081e17ec1c189b6801300b4419805311921774126805b119e1ac445b80b31186140c45c87fb0d02083411981f1092e1bdc3b48b71086a043446281fb09d603bc35688cd0d9a003400488b3198201ec644812a821b016c4678437021907c62ee8503084626a43d387bd03e108ce02985dd0a06108c607844d0ed226a43d387bd04e5083602985dd0a06108c45c87fb0a4a14e429d885701ce0fac24b844d0ed226a43d387bd04e62fbc0fe41f184e6132a059c05b1a1d00b602d88cf0d6200b445b405b80b622dc0598750831719ec4dd87b10b6e16d430f8bdd1b51047e33c843704421ec46248db480b7047c419802d805a016c45e411f83e222f402d818b118a047c45e81f10166233414e88c30a061aa436f81df07f2008429284970522232421a85d908461814284418b9186047c0f882411192083445988bd09fa02cc46687fb0d02016c124823310ee330439e818a8483083445988bd09fa02cc46687fb176e1e3411988c8841b047c45e81f1016623341ed8681069e28444648605044618f4229411f83e2083445983db0d5207c410688b30232047c0e688bd118a1fec05988cd09e2230c46482330ed20f6c3c6824110ee014c5b884370762187421185d9089a126c24e860511720df41548b7b02ae128416d8707011a060c145877d040e06d40f687af0f5a035c06988b50e521e1c5fa8588848317843cc86a8841b047c0e688c5117a230c2788119016623343fd8339119208cc39e820d00e23302119c423096226a43d38dd709962fd42cc822f81ae032429c85ea841b047c0e688c5117a230c05988cd041a2edc3c687a71b662322106c1f1023e073446280f90cfa083445e88c309e202cc466822910ee062c464422984921aa42a582a90465062e21185d90cfa03e425888b90ff6014c60c80d70192034c42b80e704521dfc3c4878504421b6437889ad09b204ac22685990316127433682888453108c25884cb0a4a14e40fe87a50f5a08843b684d9089a153424b8430842f069c5eb420d87720f541a1831b1169047e69d80b381662b5c059801b106622f443b868111860034000803f116e016c6908291017e231410b8dfe8167230c45e80b3116e0834114811f016622dc26a8475045e21dc184823f9a420762117c22909aa11d445e80b3116e078c21b86791192108c41984f11a2a31dc4598db5042e153433080be845322f40598229116d047e45e80b3116e047c419822980b6075a08fc8c3016622dc1ed88b307aa22d418d8689077222f40f188c909e2047c106c0dd1189047e2c784b1023e358a0f1c00d0b6502ce05981e283e308a445b41e39186000441941c78606060a0aec0430b820a1435241018c56095c080409587c636b2016c1d70035007e1d481828037006c04a88b7005a21dc34085cb119222f4461842311721fec0ae803f0b1e2a844628679096213d421b8d49099212b44e880b7003e1dfc3d2826482bb1a040068750812b006c34088bd0006016c0ee809507b6284410b8174812b006c45e805b0006057434085cb118623244678683038e00fc1498aa1061a231404284f50129071e340810d801a382200dc8c9117a22cc4618423038e) (ReplayFast.packedGroup 6 0x2514203840d00a60e0c0d58ad303e902be04c8ad70bce1034690864509e2016c38580a7015e00744368277037209d204cc233109624ac1dc83d50dbe0f6c07d809911c60c6c120888f15ae044c27881e300b60e3c00e843317c2124c4a2872f0e6e25dc4dd8787039a130c212847a84830f5407d86df046609341208043001a04542cf8c470cb2091c00e85fb05fe3404078853100b610cc58e89c884830f6c47183d501f60c6c1dc884b06c629fc39e899d00b610cc4e6423382420a1c1c1815b077206c41ed888f11c604e402d41b18242179c12541399b9204e20adcd21046504e61ad824d062624b43498473065e071c219801d050e337403987d4822b10f42e04111874a0e3c42980c101f503360e2815b048203341ed81111422003c318852703621432088c71b001a028e5eb871b02221b345bd8caf142218c43248ded0e16028c1ed8b0d0d5227941a782cd0ac22354230400f87b610f450885c10c62003c5eb8115042e1aa2007c00f0779033644a898b041602b44a585dd04c20034340801d09e214c464a88510a860b84293840312fa0f3c4808689062a033409c824e84c3252c105826110a20b8400e897d09f214c4258875a84c3082c05683690a0a014c199887303e60a9c3088901062a18da120c1c502b6000c1848ad7022613c400e8531037621444148937015a262c06c89bd0dee00d42c7894b15221e243c28739135a1e2c0aa8241049f07cc43941bb95ae000c130415b838a23a447181bb02b60c2456b85e703c634842788645003a14c446b85cf03fa237c2858835022603642988a910f121e1439c89ad0f1627340aa83b301f6029c127415b91c623a40e2829b10f2082c0dd8531083e20d409088d70ba22c5c27f875b0f5a199c3c38d891532056a0ddc383074a01fa0adca8700fd056635786bb0d6e264413e88e7038a0a6c29888cd002209ec4c48b4d02b21754619854d0376213c0f2887104ca073c1d184dd18161a240ad41bb8b1e0294298893304f6140406c8369192a2f3455784290f661bdc3cf8267037603ec1c786ab077e360c2ff84b304ca127c1cf887082b30714466829b04f60a044c481c50a62233413d81e502b221c460581571292177c13283ab09fe34fc6c4427d8d6e1abc4c888cd0d76071414d801104f626245a68077050a056413e815708e50a1613d82818e9a213a13ec531131209f434084f10e6a26b439b8787131209ec4a485df16a22a4213ec735135a1cdc3c385cb12922a4421184ff169d06060c0840c84f70044449420791a623740008834821b04344b641fd8962163c211811f1b0d02de2eb8206805b1774211822d1b0a10dc31e8cab0f6600b44e8860f016e26a43d3804b03f9043608689128307108c19041018202060a087c10f030505b6147816c819b0a3c0664025804a060a063c0c7030509ce18c818280fb01f40c141f383e6060a049c28f012500be017818284cb1c3c0c142598e12060a12bc7070305094e49a8182849f2ce40c14237851e29f210dc6c9030501d603a818284330c140c1420d85e2060a0d4c2fb0305064e147830e83230ab40c1407980f2060a099c28f043504be14783b481e3185c0c140d58c32060a064c301030501ce1d7818280e301345f6405581922b9a015c3db0419004603889170d7600ac4b880711b42233402a88711312245c247884f03ae074434081491292172c6f28249008e108c148858f12f6047c27a8437002100ae4b880711b42233402a88711312245c247884f0186038c072801501e2239c0158a1501aa1d74099812f0262149429883eb0162252403985e081e301c448b8da1091e213c4b888cd01860e644c483590d76075c34089491bca2a4c12940d5818608dc50a8c1d082e04c407d81931b06060a038c3f5053601c442780f110e207944664071919a26240c880fb053601c44a4850301b2108c29d83a509a61e243c28739135a121c12788e70306055406a4191853601c44a4850301b224cc4128989084604d6344853b09a61e243c187390fba086409a4071853603641fa882510e201c4152894901f60c540c888e719f6095c1c5833112f607340d4425787ea060c4f883af0479064615280fb12920a6c2f081f31312060c2c784230b9e05da038c119032201c4357899083230a9407d829b01b214c41c786ab0d5e2644581819081e30a6c07883ab01f61a2446683af03060e0c427800311ce0c4c4a481a909e2075c29889891606083c2118c370d3906a634480a50d02262458185cb0492083c211858f083a05dc25e84c11b1103c6427872501e226440e78c7511e61cc40d486af0477075c010841308ee12ba082c1cf01c6142c082814283cb245c12b88e704761abc0f287830fba09620f2c98903ca08ea12cc98913220c4c06f8933104a1e2439c8ab711260b041c18335041e060c01780fb0d12086610c859d13e9095e4c489170006224c105823b01be07943c48739026a03ec521802f12f6060c2798b030c9d08ee06f81d70d02172c12b800304761e243c28989169a0e9439c89ad066a25243368b9e84af262447381d70d02172c0ee80df04ae163c03b8949084609644bd8dd70b7213d421b87850a9a1bc4151802084b3075c3408de511ce0c4c2e581dd0ada0a4427583a502120bb439881f9041e103c206818307520fcc65d82d3064e)))) (q (q (q (ReplayFast.packedGroup 6 0x3401688948083358434040138c82004a00dc01b001100ce0078641003a071435889728057003c47482e112f9006e32086bb0d5e033200cc5d7005a262a00bc6af1315004e35d81c4801f003c32081c50d76016c320800f038a00ac340815d0b96179c01f8291002e006c00988830fe621fc4458889111e13d40b8858f084607640fe8211163a080408f85ff0a561dfc60182148027003c02d802b02ba1a042f3803f052219040e2801700360d94009880b128a24fc4a080190b1e082c258839905420aa4529805701f6235c5ef84170ad218ac318864d0c92088c16685610b0204b403c81908027003c02d802b02ba1a042f3803f052219040e280170036172c009896d12d2204448f8cad041610dc02088dd0066088c20b834f01d2307407d81db05fe18ec01085fb0c221a8c0634033886e082c2c78365014a2a9c0cc848507fe1ee43d987b705d20b7c30785ff00961ce43d3876f065e169c3378881088a155c26b40138c82003c0e2805b06ca00ac0ae86810bce00fc14880170b960294009881512ee0e642c7820b00ae2c5c46f87a50f5e1ec439c812301f62f7c5f184168027190400781c500b60d94015815d0d02179c01f8291002e006c2e580a5086e13d401683990066010447180131bee088c20b835301f603bc1618a5e80830d94116818b056100ce015805b02ba1a042e5800f0bce00fc1488641038a005c00d802d09ea12c421b836503f22c7400988e3062608b45fd84a7016e03bc43683b90776074435380fb0a3219343248252802702940808033188205ec10f8545012e0bfc01083eb0a9a0a84292801318e2078406f886c80670d3c07481db05fe0fac010851d021e0784680402d841605c200dc10d10761fb441f8847108a20bc27a801a802f04641b38001002e04344b4893f0416014c68a84fd012a32941ff820710ce088c4ee80e9000a01d40ea82ff0432019a015c05b014a190400781c509e2075c2ba81cd07a604342e0858f0056123c00080170c5e25a449f8811123e01041058053086e081c5dc83ff03da10842138227045603ec244863b04a21cbc17482210f62154c0d1859a805715d42e0800f03ae04342c7805b07a60734278864110761fb441f8847108a173c6b8842316fa07640fe811f0c1e18442ff852b0e5e1e940198c08803712c4052820b005a2c5c10384c90f49003e05780b5001e0c3436f86cd0d52069c1a888d70612220c0e382db00862514317827900b5003e69080af0d3e003c0518883107e2b5c089801d003600dc05f802b039a0ee41ea815711ae25040c780fa803702bc051883f001e220c00e805b01b2348432281130bce02d402181bb01ba02cc05580a70cb610340ab85fb07aa1aac07d400f849a02d4021861f015e026400d8941001e235c11686b50f72028c3a2883f06c602e2051c0b5015e042c0ad400f87b6056c007401b816a010c057801b0146235a05cc26300b502d669080af0112284435380fb07720f7c36f86cd11ae02d417f86590bce00340578883063602e402d40b58d4e0f7c3668a11015e02d444185e701ae09ba05ac0af14221a9c1ef86cd11ae093405a801b022902d635383df0d9a016c50880af11ae02d441f880b0c82026407a829a81732bdc39e899d06b609340578099003611cc0ff848b12820e3410d890a816b0f7c36683b9015e04840d8828711ae220c1c18138815f016c057826f01320b6c18686cd038e0c2436f888f0bae1aa410b827911c502be05a843d015e082c2ee85c1024a02e400e8171069a237a0b8cb170f5a1db43d28221084610dc6a484f5096236d40eb84470ae61d6a05cc0b9024a02d4057824d001e20d2092c0b5087a02bc2e0812502e2228c4234171816a02bc21e85c1024a0c44061899501de0d6c105801d0712037c0238a2f10d10496116835b062617741058d850a2e06643dc83b905b61ce4203838308e502e605a80af0c82325414d40b584de00fc05a83f51a420914186801b0d3e19040668290816b0c2456b85e704de348412284f10a16073438d801d0b9e022c0898423016a036405980ab014e120c6c5840d0bf60e0c1ea813b03d22e2a059c0b304e902d60898ad709e20c2441a80b501f60a944168a99074a276466e40b58a62108c04585cf0bce05c43448d89136e02e42fd80b5090502be057830915ae179c1378d210c8a173c00e84230342049404585cf08ea211c17f81d90bf6120a0d0c01d1a420c24322808b15ae13c408c80d9022611d401b80bf05fe0f546c5848301f60e0c2fd813b17c102be0d08879001e068443c83db015e327c29341a1887a1704317858f111606e441780af003a071c10781a1162d06e632087f30536044627e84b1048502be445843d0b82056c00e83dd09ea18bc0fe81d90a76184410d885280370264057812102b6142c00e8287007e18bc1dc83d507ba006c1c180fb052204e434485310fe621fc441842309fe362410d88530183037c09a403d81b235bc01e80f4815f0ce400e809900b609bc2c7862f015e3304060880b110603d610580f4818303641898641192a140c21187f310fe04445be89ab05da1cdc09d8b1d0f0e17fc3078357006502be4178b59107e0d6c1888b1701be1ebc41687390182048c07d409980b602641fa869f0c8202bc066823e815f08cc00e80af111e212c1b480990626) (ReplayFast.packedGroup 6 0x16c004809f04e6036407d80651bae1dfc3c482211b321ce43398af317c204d408987d480cb2054491813510d100d601a800900b600b43208017038a071c02e8681039a00f42818029004e1a0c4bb886d09622bf425385fb0096019a01ac641002e071402e8681039a15d401e85030052003c01a881d12ee002406c806510da0a9c07380fb00de238c03c888f061201d42f04079862a014c2eb836904062a0c566808f0e6e1cd411186f90daa095409482e505ba061c0df4067800a044c6604035801201943208017038a017434081cd0aea00a401e8005001e20744bb886d054e039c07d806f11c600d40898369111d00d606c8503139a1cdc39a86f90daa019c184803500eb06cc0c0406792562074281888f163a014c12d8067087101be06c835d0661019606c8641002e071402e8681039a00f42818029004e1a0c40e89770dea2bf43c480590bf61ce4471804b06120654447405d807a140c01480170b96179c006805d111e2074495805300ca0024033c0d906d22c74309878b0e6e1cd437c87870daa04a41ab825b00e2061c115857d037e180c3274065807a179c02e888f00a624ac2e585030052009c3208017038a071c016805b001209cc43680d906d203ec29d84a7137a2e2c56686ab09661da439781ab047211443a3840d0bda0ee452b405d801a179c2e5803d0a0600a43208017038a108c0048c9501b221fc3f98041038e016c1398853026a03ea020c0d90b1e108c107861105da19bc4ad40298c82005c0e2838300ae072c07d86c303be04f2013c03d0c82005c0e28005001e21444c5829b004e190400b81c500820a6c007898b000a2144414803d0d0207344be8009192a044406c889511d20c2401485e08083003c3208017038a262c0028851007a0a6c2988009015a033406c80ed090d009e2f38027112900f6007894b0d5e003c4a586831236202c002883f0c82005c0e28041039a0a6c56b8681128a220c2e5800d007e163c27584e7001233b407782ab01b2082c366803d10c214ec1d28379066e1b4c139802d0e6e1cd42ff860f01f60bb42d086f90dae1e1c104842b096a12cc0d6814d0c42161c113827f03dd00f63208017038a010414d81cd15ae220c340800d000a20fc4a28009007a235c01f84e705561b3467682a701ce016c07d81c90c220c541574041928a190400b81c512820104258801c8083190400b81c5003a01742c7804100b6190400b81c5054e03ec007832912961a0c002883f0012036418a8c5502e50176020805b0c82005c0e282a701f6250400783291236202c4a58005107e003434084f10536002425880d9062a26e46c1872f0e6e14e429582210af21e1c2c8859313ee15fc2b2842b079a0cb202dc641002e07140e38073047901064a0800f0652252c341880b000a20fc3208017038a2184004829b128a03641d284b109ee14ec37a8041027e292c02c800d038e17ec46b8681009706cc32d40418dea1dfc258858f13a600b41d3813e805b190400b81c5038e09cc6f180088053173c2c78cab196a060a013cc950011005e00781bd000b0024002801715ae006635781d6802f006418980a5000a179c0078641131625cc00b81c51a6e049c0e0869b09e214c44a5897d084612c4265877f0f12274c39c868901f60a9c017806f01be26e200bc00f000a179c1fa80408027183c2148539100a16a2002c00f000a004c01380fb0096005c007864100ae002401481c7081e101c0e783b90d5e13ec4148937129600b44394057871e0022025c005001e005c0048383004e03ec0098005001e00a403986af105224dc4a58873003a00b621184ff018100ae6fd872e8053184434486af001e252c44a801d084613fc2ee8531136d009e0098005001e1904153802f05361abc004898b1296225414f887309fe006e308864e8027004c002c019001e19040eb8005038a05143588829126e252c44a85dd0012082c00d800d15aa11cc4b9872f0e6e1cd421189bb0f0e1b544d686ed0b5619ac2c885930bf61844307802304461724048808f092a10f40bd807d0a4a134406780e101be1884439851103c2342a011c35f15c636a200dc641038a003c358894b06722b541778184800b075c00c8339001e0774340800d0056021400282ff169200841f582a70a3a26942a483e116ad001632081d70d0200ac04283b909f6077420783830066003401f85cb00320ce436180970a320b3c0778005022e139c04383d1003600244478c4b15ee247439e80df133a21b44968072803703ec34480050636146432084fb07060ce42c7805d1bea220c211801b0292030c176817703f201cc07580290059006e44180650262008c013801b005b064407880d506e5006e1c18155025e18443d4817d0fba0472002c00500ca02f200cc6410036075c01681dd15ae1a042e5800d003200ac042840f077213ec02b804b0011015e00d81d7005a077456b868100560214019840f07060064006800f011a0bfc01083eb0a4a14742b782e111c6235c43c83f30d06163c0d7802e80970e0c38186c311c6235c43c80fb03d2163c1058423162e0bb43d287a901be15e43ee8a87098204aa019c08b042500ae0ee86cd0ca206dc01040198036075c340800d15ae003c015894b112a00cc00c8008805b003c32081c5028a1ac4015894b001200cc02085cb0bce)) (q (ReplayFast.packedGroup 6 0x212c2ed805a811b14e4307869c8117034c31940898b2218042d2407d8b1e173c211880280f71ae403bc005109d01d606c84f7096216b456c406b8d6e071200ac69f0029008635680408037083c00d401988460cd417687370cd61e1c6814015800a01d4035807d002e1ac448b800903ca00940e78011169a00643408021002a0194207840d07562d2414985be80cb1ac4002891703ca009400c86810b96073c06480a90162184435783a302920fac061852502d5005600b86b1000a01d448b802100d600240f28025020a01f400c8681039e0044044806502661abc0c982c9058e0b2c1628a8f03ee239c00a807719c603dc272823a80cb005c0358075000a1ac448b800903ca009400c81cf002201cc12b80330811008600b86b1000a01d448b806b0012079401281cf00221abc0328021005e01cc0f9807a8043005c035807d00ea1ac400289170012079401281cf00321a0403280890022024c00b86b1000a01d448b806b0012079401281cf00321abc0108065047612bc22b856e81131ac4002891704f6103c206838300e61c0c30888e7125a1cd44d68949084608da032c01700d601d43588005122e01f400481e5004a1abc4bd8019039e022c01080ab016225240a4840f0846030c03980651bad021e05e868480f7069403d408583a20092040c6ad00ff00144c4407d800a01d44c4406180c202f468e40758d5a005a035c01700bf1ab402e402187d63534010405d800a25c200bc973000a056446780ad002e01741ae885106b622541ac8919000a264418980a503ae07740e0898b0b9609246f28aab1296108c09387c5040a1e944be89bb09d615b407781090e6210341dc83490446017c0fc826919160bb202fc8cf002e01741ac891906b62254398835d10a209b4030805f012e32ec3b9405d800a264402e898b0bb2252a02ec973129601d4428805d000a264400b88cf015a01ac48c81dd0382262c211860500fa2254200847280fb108c48c88cf015a00144c880170626049c124859907e21ebc0d48739081e337403cc073004901d646780d9000a264400b80ad090e262c4a586050a06108c09d4041800a09ea00bc041002e001435b827a8083005c44a88e9119e24dc4148075120202b4002827b0bf2262c4b9894b0bc2000c2e6842310a2010406c850303e604d4012407580ea00142fc4075802e225447488cf0006214401e898b12e6019c4a5401791d2017400b88cf000a02b42fc81f3004a25cc06f853b00f201d44808cf9079e007c04e8a2480f3233c056800513221a042e5898b041618140b54075919e13c40eb81cd10a225f41b484b1077d005e00b805d800a352a00bc8cf00ea2144035805d004a25cc06c8919000a264417388cf06d2080c1d180170e6a1b545ca894a80eb25cc035891900ba009407388cf04060934002894b123226440eb81c113160a4c5c484230b7616fc3d6897d0f0e12c427a81b50996030c292813680bb017403a8851119e080c32088cf0c1605640e089730b96016c4c54075919e00144c884a3129501ae1fa800516f10176002899080b70e9429d80df02d5012e173820300d500de0738024805b144c29f846916c900ae34887f0804b0024436802510c200ac429803710590096436804b000a21c4302802b0faa214c0128867005a21642398735135a2a7c430402d809600b41ed802b000a21c435b81c10526058a025c85d000a1ae44384037992a219a015c00510e200ac42e86bd006d001e0038562806f00ac42e86b110e6123c416886d000a21c40eb886110ce1a040048de5049208141488868805700ac01b403d835209ca01bc86d000a21c401a88610bb2028442d887307aa00dc114863901120b2c434886704e618240ec4035800a0562016c8730057001435688708053169442180278bb2220a012c3a3005e2d5200ec0c501e5005e19b89cd04060094480400f87ea0c4c0f48b2100fd003606c853b074a134c4ec8486800b00143208017038a00f40138683003a003c14d884b005600a40e68ad70d0220bc006803f0b1e13ac273800901de0aac10589950d9a2c5c41a87a90fba00b430881af13ea149441682a701ce02040b6402d807a00740028641002e0714007884b053600ac0e68681001a2b5c417800904162c5c3d78739005200b402d8b1280571abc013400f804e1abc00e8005108a0074002800f105e211c01e84f5096200a4002801d10761fb401e8641002e0714425800908461774105802b038e016c139882d018203ea015c03d0846001400e87ed004e1a0c3208017038a18443ca8d89053220b429c852b0f4a1ebc3d682a70e721e1c07d8af3057215e2007c005003a211c21e80270c82005c0e285e702260c24357829b096200d441682a701ce016c07d840d0772002400785e1109620d4047802b03fd003e3208017038a007400280270d5e2b5c14d84b1006a20b418480e700b613c42f3803d001e10dc0c084971096108c3088a72806b190400b81c5003a001401386af15ae0a6c01483090226179c34180090a7613c406f84a714960c4c2fd804b1069007601386af0c82005c0e2801d007a00d402e800900cf184421180d9041e0194388866f0cd62eec4dc4065841e18443c487850e7226b470689b880bb00f401a84230c82005c0e2805d0d0207342818029004e001400781c7005a) (ReplayFast.packedGroup 6 0x9c13d4023800e075c00280850142008c34085cb0732000c14985bf0d7224cc412827b016625ec4a484b109ea108c5be84e314aa030c0708149008e00fc07d8315091227fc252872f0b22164c1fd82df0e8e1c8c1b7403f81ce057c03740239bd6004e1cc80030d7209ec23989a10fba02cc39a89ad00261b5439b87870e5e26ec41289331292024c2118051162a032c34c866b0046134407080cf0be208941e081530fa6063428d4003806a0204001401581d62cac05f400380b200fc00a88c9014a02bc4b689450bc214ec06f8c830006015442589770a0610dc638854d01ed0166471803f002a2324052881d00d225b429d80df128a04a44bb8059099a13d4425877f13da075c0e08221049236d421b854d160a036c0778062807f04f401f80eb07ea223c00a88c901320da442589ed038203fc204834f06a204ac08881070206114c12b8123059a0e040924099827a00fc02a8977002a23244b6800501322c74581864f09ea251204cc03f027a25b402a89770962005446480df0a7603ac1fa83a5023a007c47d83bf09ee212c4f6835101fe041c12b4055813a03da01fc96d1192238c00a83a5189633744d087dd0e6a1b5439b87870df2037c29d80051312223c4958945012613344bb80171096014c281803f016a01545f285e3044a191c12e4017800a0704149801704e2049a012c01f025e03c409b4015806a02040128015013201a44894025806a223c01288c9000a26241b2891306d2212c00a81d70d021ab403fc0eb02ea0442012c081006a0054012807f013300dc075840d0e620424086407f92260094034c6b9015d00964b6813d0276232458e888f074600144c48b0302660b9c47d868915061cbc39a89a104421b5439387dd052e1a740348525004a212c5ca8944804b04cc0028989006e0fd40eb80e50826050c01280a30e650056002819711c6232403f835918960d74489884b0226001400a809903ae07046f28127015a038c08b8d1d0826025c09840ad82920a34135813480ff238c03f80351096232409d83a3062625b45c589a10fba1cdc3c38433015a244c01b881d000a2c0c4a285030bc6149409988fb000225dc0e680cc826700dc076810f081101fe09c896d11c604fc01a807f119204ec1d180c313561cd439386d50e5e0884072c91301ca038c3bc81130276075c0e085cb026600541248de5022e251409384130f3225da099c60b11920e8c4478b1d02660b9c1fe825f052904fe471800513121adc00289891226044c09d81d7038205240a185cb008e2c9c087813f051a09ac04b816c827f23244478b1d01220b9c5df411580f2045209dc0350275040603c8113081e10240808256827704ec09ec139122504ee03c8121000a26243568079006e040412b840e827300146d3413781da0434205810904ad04d604b840c81e303c405f413182120542097c0ed0215016606c8058825b03b4086405980b205a2095c0a301ed047612c855f0241045612c811d022a095c1174121880e102410680be823f077c639411181d6042a021c0430216103407881928087010c08540ff81d6103200bc09d002d03d61078b1e8183108c0604097820203d404b40f781d60432066c09d0825001e00380a080fb082c5288b148063082c018406f81ce042a035c4fd15dd001e0038912807f140c0298bff1519001e035800700de00fc41c81d7000a08d2037c03f1072001c43e81c50bb6181445b820b00b602140eb8681120e108c54f87ad0eda1e1c03785bf121e12c427a8dd70996030c292814907d6011c22f406f916e234c66d83130bb61814105805b010a02944838a9f0f4a1ebc4dd87390e3e2adc19780c3019a0504090811f04462e343568105002e03dc04e843c807f22dc003888710f9001e0e286b7000e01bc01f81c50d5a049a037c007038a092435b81cd0d01001e0958907122622dc0e28903100e243c08888390d6e18140eb800704921a02003c4f500de10dc05e863d00fa03f407f8231093a001a095c907122609340e288d3025620e40a384d5087a18142e280bd17ce18f2095c913120e22dc0e280d90256243c21e86430b8904ae09586ad038904ae0e286b70253073404e86811bca139a093c09d050503ce079810c824b0594097412382ca0582012c17d004904860f08024823f0eb4012411d83860092072c0e50049045e0bc8024822b074c0124113839e0092087c3ab0049038e0718024802f1a9400b410d8d52005a085c6a7002d04261548016820b106400b410187be005a07ac3dd002d03ce1f6801681e310fc00b40ed87aa005a075c3db002d010e021801681d31a8c00b40e787ca005a06ec66b0bd101be2e781708003000403740db800a08ea06bc38f0d5501461b2805081ab0e8c1bc40d389ee2bf202cc4f700b103360c48b0a81970e6437640c9862a079a063c35d0cd100ce0cd803280970e8402540c5882210b205ec4f5056d02e63a6827a812b0da404a40b78cfa05ba05ac503073902ce0088b4c815f001400840a18142243203dc07b015b000405040ab800a2522053c0051049028e15080168077036c0658620807300e401d82bd0ffd02860028bd0813f0294344831517a9027614e801681331adc4c44015802a0b0400b409581a21a32039c02500e605fa049c0050bbd02461d1892c811f0014427882f108a))) (q (q (ReplayFast.packedGroup 6 0x2ab446e400d91be25a408f89410012108c00680788057004404e806f003b0c744b44011813a04240008013000600740088043005605440ee803700ee211441f80470011010e00180010026042400e80110c22027404b80e9008600bc4238835108a20fc21e803f04920112021c01300020274084801d012e03b407d8011000600bc03b8845107e00ee0fd8008805f077c018401f83be13c4030802f108d0076075801502a100460018013000a0044302800902121cc404e801f003a00ac0a881dd06fa1a042e58249108a2e1441f858f1585007e00481090e6209cc0f480fb000a0044302809d012e077c08f801f00f200bc018883b0fda2114060883e8063075c030402f83be13c4030884509ea20fa015c84703ba0542012c38f0d1226743a487d9139a0dc434e80c30296059c2928072803f0024126884712462054080802512d1007601b80790815006e1dc80ed1a4e2ab200bc9bb01f20af424680d109fa026c05289bb078a0c4c246806b0786013c2c58443097200aa000c017001200040098003003e00bc00e888910f2006c02a84f71115007630883a1000a02541b487370e6a1be44d6801d11ce25c402a853b00ea25ea017c0010012005c00f80030c22083c00280130062001442288dd03ba07040758409069e042c1a8812b024a114c168819e803f000c308820f000a007c1ae80c70e6a1b5439389ad005e2224018c02700b500be001820f005e017425185db0092012c6c080d5011214b4062402f800a000c01880b8803f000c308820f003e2224417805b0b96070200fc3130672000c308820f0742004c1ad8637011e07740eb81c10b9601a406a81250a4a03b41f580430162103200bc001001200140098003074a005c017887f0fe6222443c87db0a76037c07580550242222c00f80fb062a1a244e4802501a62d62017c009074a0014105802f06d2022c19b87370e6a1be43c389ad003a239c4b880550a7605a44bd401d86d2082c1d285db0c0a00c46c08b1f0bfa1f9c46e852d00aa25a4408893f00de014c00e85c6805f00141fa802f007300c40f280768063082c2ed860500b500be42288dd03ba03fc0288256802f00241d280050026000c189801710fe1fcc44487db0a76037c012882f06ba01d406b888b01f60274096402581be14ec002827b014a00bc0e080fb0b961a244e489f5040208443eb87dd0f621e0c3d4819d0c0e17dc06e8da4802f002400280130006005c05c835b06720e94239872f137600e439a89ad041602942ed86051a322c7c6e585fd08da009429680fb0b062a141e28571056a01345b340178012001400983f5002e01dc011c1e512e1005e004835b0672000c1d284730e5e26ec01c8735135a082c18980130bb6181468c8843163e01f46e585fd0fce11b402d8025011e19ac29680fb127e005c01d84270b8e25a40a780fd0175000600480010006008c018888900ce220a018c023001200040018369006201741d182e716ce014c49f40318012008c000802d86d20014001820f07461e2c39a89ad0053000c308820f017200b4336802880470024011800100da01c40188005002620bc031887880e30014009884500c62372036c005002601dc03188e6806300140098003026603ec018883f11ae018e03f81c080631a2418a82e70c220e8c10780a508461df43d287af0f5a1ea404f87390e521e1c3ee8173011a1a7407084c1098e14ac2c489d301060ae2011c00900460d740028313000200b60018611041e268c39a89ad1b5e1b5401380b9005a2224634893e805b083c4d18735135a18441d180f508da022414c86d501b2019c295842b11061614038806d0aed008e00080030c2200241d18005062602940098037004e01ec0eb80170266070407d82930046247c444805d127e25a41ad892d00620b9c03e872f0e6e1cd45b382210eda26b42228441180200b2011c6110746001410780630fe609ec44585f7036a13d400581fb01c2033c29585390bd6008a031c61107460c4c052835b125a00c403e872f0a4a14ac29c8423085612fc262822106ea104c405894100c617aa03dc313105e211441f835b084601f2034c01303ae005c204840f012e02a404340018006004c0348001010201ec0044081822a237203dc115083d00060348005001202e4009803700f20ce409b80fb198200240018605000202741c78003004e01ec44481cd043a00c203dc0d901ae14940e6841280030024009803700f20ce409b80fb19820e3c0018e3300f60ee420582db000224fc6cb88888003029406c83f7000101ee24684930e7a22244ce847280df13dc18f4069802601a40808115106901a60098079006e000c004831300d220bc03b884506b6176c302813701f6015c03e8423107d01a6080801280c7153405b4059980a1a72009c01300d2001a028c10901e5011e10781ea807f02f419d863c8047108c25880a51586318c2d183250d2a350a009c013007d002e25884f50015004e0038023000e004c050853b0006002410586b901be011c39b87350f0e26b400180930a4202aa023c20b0901002e308842300163622009c013007f21f435c80408027001c009802386ca0022009c01300f6001a009c009000a001c01186b912e2000c01386b9129209ec308839903ae004c473842300fa1a0418a8293007e03ea013c0030126) (ReplayFast.packedGroup 4 0x34e402180d300f10056094802f00ae1a240ef843d015e181400f8847108a20fc41a84b1007e108c18d824900b20024292832b008a10c43a58105062e0dc429182ba801b03b404b811f002e049400a80970252009400e800c802f005404b811f025201e400d800912d2019c4a0401581da03ec02b8097023e077c0948015001200c45c28847108a20fc5498834802b02bc03c8009019209240e0884503f620fa008c001002604243988011002a03fa008c0110002004c0848731013a000c0158017081a00dc1be80af0d0218142e582490012163c6838d3901160d7456188d6802f00ac00880010026000c0848731013a0fd40578151080e00dc1be83830d02172c12480090b1e022c00b80fb007a07c466440178c0a046c4e680d7082a145439787370e6a14ec29e86f9135a25a446e8811002e24fa015c011000600ac01d80439a7200241ae806711ad00ee00980ed01f600ac0018011000200ec00dc0ed01f60ee4057804311ba230c00d820f120a2aea021c393031e22cc0fd88d680770274057896900762502015c01301da03ec34480970022027400080030056047c1c180790012341c1ae80af11ba1814069402b8026025c008809d0002000c015800d004b03b407d8689012e077c1dc80af00ae181408f800900f207a401280d30e7a)) (q (ReplayFast.packedGroup 3 0x400186b10012002c30886830082004403b809513421f744fa805c8017017400483a300061844020824d041e029c00086b1038a001401a8017001a00b403b8015038202ac013810f0b7e108c07d897b162a0c5400584f509621e943d6852b0a7200642bc87870571003600086b1038a00d400283a300061844126800d001e0d6c04880130e6a26b40e0802900ed005e0048041006a0014126802d00ee075c11a40158002000c0898409081e019438140138b9601f421180aa802300140114001806a0002006c00511cd000600080130006004407b810d077203b404b80fb023e1a2402b800d002a04a405786051a0e) (q (ReplayFast.packedGroup 1 0xe0008021001600043588007001a00240eb800503ba0464001824d007201e420781210066095a006c0010012001435682848017002c35680008017) (ReplayFast.packedGroup 0 0x21abc001805f0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264376 : (runProg 6 (evenMask 217) (s2264376,get4 s2264376 0) p2264376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h58 h62 h64 h90 h92 h100 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264376 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z873,Z1627,Z2760⟩,⟨⟨(R Z298 u69 69),Z3986,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1044 u5 5),(R u101 Z1940 101),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z515,Z4064,Z515,Z515⟩,Z1222,Z2236,Z3446⟩,⟨⟨Z702,Z4148,Z702,Z702⟩,(R (R Z1499 u89 89) u125 125),Z2472,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3929,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z916 u90 90) u114 114),Z1724,Z2807⟩,⟨⟨(R u71 Z361 71),Z4006,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1109,Z2035,Z3237⟩,⟨⟨Z559,(R Z4086 u106 106),Z559,Z559⟩,(R u57 Z1253 57),(R u101 Z2317 101),Z3521⟩,⟨(R u71 Z745 71),Z1517,Z2560,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,Z1822,Z2859⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4024 u90 90),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1148 7),Z2124,Z3318⟩,⟨⟨Z594,(R Z4106 u100 100),Z594,Z594⟩,Z1363,Z2359,Z3577⟩,⟨Z785,Z1559,(R (R Z2641 u113 113) u123 123),Z3824⟩⟩,⟨⟨⟨Z184,(R Z3968 u100 100),Z184,Z184⟩,Z999,(R u101 Z1899 101),(R u57 Z2921 57)⟩,⟨⟨Z460,Z4043,Z460,Z460⟩,Z1189,Z2203,Z3357⟩,⟨⟨(R Z647 u69 69),Z4124,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1400,Z2414,Z3642⟩,⟨Z806,Z1590,(R u124 Z2678 124),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3910,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R (R Z1655 u92 92) u128 128),Z2766⟩,⟨⟨(R u71 Z319 71),(R Z3990 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1058,(R u37 (R u7 Z1971 7) 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z526,Z4068,Z526,Z526⟩,Z1226,Z2256,Z3458⟩,⟨⟨(R u7 Z713 7),(R Z4154 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u62 Z1504 62),(R Z2485 u128 128),Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3937,(R u65 Z66 65),(R u65 Z66 65)⟩,Z922,Z1729,Z2833⟩,⟨⟨(R u71 Z366 71),Z4010,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1121,Z2057,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z570,Z4090,Z570,Z570⟩,Z1300,(R u62 Z2332 62),Z3534⟩,⟨(R u71 Z751 71),Z1528,(R Z2566 u58 58),Z3778⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,Z966,Z1842,Z2886⟩,⟨⟨Z444,(R (R Z4028 u90 90) u114 114),Z444,Z444⟩,(R u71 Z1163 71),Z2135,Z3324⟩,⟨⟨(R Z598 u92 92),(R Z4110 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1367,(R (R Z2380 u106 106) u126 126),Z3591⟩,⟨Z791,Z1571,(R (R Z2646 u113 113) u123 123),Z3839⟩⟩,⟨⟨⟨Z247,Z3972,Z247,Z247⟩,Z1012,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4049,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1199,(R (R Z2219 u105 105) u123 123),Z3385⟩,⟨⟨Z675,(R Z4132 u106 106),Z675,Z675⟩,Z1408,Z2427,Z3653⟩,⟨(R u1 Z819 1),Z1595,(R (R Z2696 u100 100) u114 114),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3921 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z884,(R u37 (R u1 Z1666 1) 37),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z328 71),Z3994,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1080,(R u101 (R u71 Z1997 71) 101),(R u57 Z3123 57)⟩,⟨⟨Z538,Z4072,Z538,Z538⟩,Z1233,Z2276,Z3495⟩,⟨⟨(R u7 Z722 7),Z4164,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1508,(R u57 Z2493 57),Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,(R (R (R Z1759 u100 100) u106 106) u114 114),Z2841⟩,⟨⟨(R u71 Z370 71),Z4016,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,(R u57 Z2067 57),(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨Z574,Z4094,Z574,Z574⟩,(R Z1311 u58 58),(R u62 Z2341 62),Z3564⟩,⟨Z765,(R (R Z1548 u90 90) u126 126),Z2616,Z3784⟩⟩,⟨⟨⟨Z160,Z3959,Z160,Z160⟩,Z973,(R u37 (R Z1888 u5 5) 37),Z2904⟩,⟨⟨Z452,Z4034,Z452,Z452⟩,(R u71 Z1171 71),(R Z2142 u58 58),Z3331⟩,⟨⟨Z609,Z4116,Z609,Z609⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2388,Z3613⟩,⟨Z797,Z1581,Z2651,Z3861⟩⟩,⟨⟨⟨Z284,Z3976,Z284,Z284⟩,Z1019,(R u37 Z1913 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,Z1210,Z2223,Z3401⟩,⟨⟨Z682,(R Z4136 u106 106),Z682,Z682⟩,Z1470,Z2435,Z3661⟩,⟨(R u65 Z840 65),Z1604,(R u37 Z2719 37),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3925,(R u1 Z36 1),(R u1 Z36 1)⟩,Z902,(R u101 (R u65 Z1692 65) 101),Z2795⟩,⟨⟨Z334,Z4000,Z334,Z334⟩,Z1103,Z2022,(R u64 (R u62 Z3172 62) 64)⟩,⟨⟨Z546,Z4078,Z546,Z546⟩,(R u57 Z1245 57),(R u37 Z2294 37),Z3510⟩,⟨(R u71 Z736 71),(R u62 Z1513 62),Z2511,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,Z1787,Z2855⟩,⟨⟨(R u1 Z395 1),(R Z4020 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z581,Z4102,Z581,Z581⟩,Z1341,(R u62 Z2346 62),Z3570⟩,⟨Z775,Z1553,Z2620,Z3792⟩⟩,⟨⟨⟨Z164,Z3963,Z164,Z164⟩,Z993,(R u101 Z1892 101),(R Z2910 u128 128)⟩,⟨⟨Z456,Z4039,Z456,Z456⟩,Z1177,Z2193,Z3339⟩,⟨⟨Z631,(R Z4120 u114 114),Z631,Z631⟩,Z1395,Z2401,Z3619⟩,⟨Z801,Z1585,Z2659,Z3874⟩⟩,⟨⟨⟨Z289,Z3982,Z289,Z289⟩,Z1023,(R u101 Z1934 101),(R u57 Z3013 57)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,Z1217,Z2228,Z3437⟩,⟨⟨Z697,Z4142,Z697,Z697⟩,(R (R Z1495 u89 89) u125 125),Z2462,Z3668⟩,⟨Z864,(R u64 Z1610 64),(R (R Z2748 u113 113) u125 125),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3907,(R u65 Z19 65),(R u65 Z19 65)⟩,Z875,Z1634,(R u62 Z2762 62)⟩,⟨⟨(R u7 Z303 7),(R Z3987 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1046 u5 5),(R u101 Z1941 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z522,Z4065,Z522,Z522⟩,Z1223,Z2238,Z3449⟩,⟨⟨Z703,Z4149,Z703,Z703⟩,Z1500,Z2479,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3930,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,Z1726,Z2811⟩,⟨⟨(R u71 Z362 71),Z4007,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1115,Z2051,Z3257⟩,⟨⟨Z560,Z4087,Z560,Z560⟩,(R u57 Z1254 57),(R (R Z2325 u105 105) u125 125),Z3524⟩,⟨(R u71 Z746 71),(R u62 Z1518 62),(R Z2562 u58 58),Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,Z1828,Z2862⟩,⟨⟨Z440,(R (R Z4025 u90 90) u106 106),Z440,Z440⟩,(R u7 Z1149 7),Z2126,Z3319⟩,⟨⟨(R Z595 u92 92),(R Z4107 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1364,Z2370,Z3578⟩,⟨Z787,Z1564,(R (R Z2642 u113 113) u123 123),Z3830⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3969,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1000,(R u101 Z1901 101),(R u57 Z2922 57)⟩,⟨⟨Z467,(R Z4044 u114 114),Z467,Z467⟩,Z1193,Z2205,Z3372⟩,⟨⟨(R Z651 u69 69),Z4125,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1402,Z2415,Z3645⟩,⟨Z811,Z1591,Z2680,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3915 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,(R Z1656 u128 128),(R u62 Z2768 62)⟩,⟨⟨(R u71 Z320 71),Z3991,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨⟨Z529,Z4069,Z529,Z529⟩,Z1227,(R u124 Z2259 124),Z3469⟩,⟨⟨(R u7 Z714 7),(R Z4157 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1505,(R Z2486 u128 128),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3938,(R u65 Z67 65),(R u65 Z67 65)⟩,Z924,Z1732,Z2834⟩,⟨⟨(R u71 Z367 71),(R Z4011 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1123,(R Z2058 u100 100),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z571,(R Z4091 u114 114),Z571,Z571⟩,Z1302,(R u62 Z2335 62),Z3545⟩,⟨Z758,Z1529,(R Z2567 u58 58),Z3780⟩⟩,⟨⟨⟨Z157,(R Z3954 u114 114),Z157,Z157⟩,Z969,Z1843,Z2888⟩,⟨⟨Z446,(R Z4029 u90 90),Z446,Z446⟩,(R u71 Z1165 71),(R Z2138 u58 58),Z3325⟩,⟨⟨Z599,(R Z4113 u100 100),Z599,Z599⟩,Z1384,(R (R Z2381 u106 106) u126 126),Z3593⟩,⟨Z794,Z1577,Z2647,Z3840⟩⟩,⟨⟨⟨Z267,Z3973,Z267,Z267⟩,Z1015,(R u37 Z1908 37),(R u57 Z2926 57)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4050,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1201,(R (R Z2220 u105 105) u123 123),Z3386⟩,⟨⟨Z678,(R Z4133 u106 106),Z678,Z678⟩,Z1411,Z2430,Z3654⟩,⟨(R u1 Z823 1),Z1597,(R u37 Z2703 37),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3922 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z885,(R u37 (R u1 Z1672 1) 37),(R u62 Z2773 62)⟩,⟨⟨(R u71 Z330 71),Z3995,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1092,(R u101 (R u71 Z1999 71) 101),(R u64 (R u62 Z3160 62) 64)⟩,⟨⟨Z540,(R Z4073 u114 114),Z540,Z540⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3505⟩,⟨(R u7 Z723 7),(R u62 Z1509 62),(R u57 Z2497 57),Z3724⟩⟩,⟨⟨⟨Z87,(R Z3942 u90 90),Z87,Z87⟩,Z938,(R (R (R Z1762 u100 100) u106 106) u114 114),Z2843⟩,⟨⟨Z386,(R Z4017 u90 90),Z386,Z386⟩,Z1128,(R u57 Z2070 57),(R u64 Z3272 64)⟩,⟨⟨Z576,Z4095,Z576,Z576⟩,(R Z1312 u58 58),Z2342,Z3566⟩,⟨Z769,(R (R Z1549 u90 90) u126 126),Z2617,Z3786⟩⟩,⟨⟨⟨Z161,Z3960,Z161,Z161⟩,Z984,(R u101 Z1889 101),(R Z2906 u128 128)⟩,⟨⟨Z453,Z4035,Z453,Z453⟩,(R u71 Z1172 71),(R Z2143 u58 58),Z3333⟩,⟨⟨(R Z621 u5 5),Z4117,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2389,Z3614⟩,⟨Z798,Z1582,Z2653,Z3866⟩⟩,⟨⟨⟨Z285,Z3979,Z285,Z285⟩,(R Z1020 u92 92),(R u37 Z1915 37),(R u57 Z3010 57)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1212,Z2224,Z3427⟩,⟨⟨Z685,(R Z4139 u106 106),Z685,Z685⟩,Z1472,Z2437,Z3663⟩,⟨(R u65 Z843 65),Z1605,Z2722,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z912 u90 90) u114 114),(R u101 (R u65 Z1698 65) 101),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u7 Z339 7),Z4001,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1105,Z2023,(R u64 (R u62 Z3174 62) 64)⟩,⟨⟨Z547,(R Z4079 u100 100),Z547,Z547⟩,(R u57 Z1248 57),Z2299,Z3512⟩,⟨(R u71 Z739 71),Z1514,Z2542,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,Z1788,Z2856⟩,⟨⟨Z410,(R Z4021 u90 90),Z410,Z410⟩,(R u7 Z1139 7),Z2119,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z587,(R Z4103 u100 100),Z587,Z587⟩,Z1349,(R u62 Z2348 62),Z3572⟩,⟨Z776,Z1554,Z2626,Z3808⟩⟩,⟨⟨⟨Z178,Z3964,Z178,Z178⟩,Z994,(R u101 Z1895 101),(R Z2911 u128 128)⟩,⟨⟨Z457,Z4040,Z457,Z457⟩,Z1182,Z2194,Z3341⟩,⟨⟨Z632,(R Z4121 u114 114),Z632,Z632⟩,Z1396,Z2406,Z3620⟩,⟨Z802,Z1586,Z2660,Z3875⟩⟩,⟨⟨⟨Z290,Z3983,Z290,Z290⟩,Z1028,(R u101 Z1935 101),(R u57 Z3014 57)⟩,⟨⟨Z506,(R Z4059 u114 114),Z506,Z506⟩,Z1219,Z2230,Z3439⟩,⟨⟨Z699,Z4143,Z699,Z699⟩,(R (R Z1496 u89 89) u125 125),Z2466,Z3670⟩,⟨Z865,(R u64 Z1615 64),Z2753,(R Z3903 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,(R Z1653 u92 92),(R u62 Z2764 62)⟩,⟨⟨(R u7 Z304 7),Z3988,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,Z1957,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z523,Z4066,Z523,Z523⟩,Z1224,Z2241,Z3454⟩,⟨⟨Z704,Z4152,Z704,Z704⟩,Z1501,(R Z2482 u128 128),Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3931,(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,Z1727,Z2817⟩,⟨⟨(R u71 Z363 71),(R Z4008 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1117,Z2052,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z568,Z4088,Z568,Z568⟩,Z1291,Z2329,Z3530⟩,⟨(R u71 Z748 71),(R u62 Z1519 62),(R Z2563 u58 58),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3951 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,Z1833,(R u64 Z2867 64)⟩,⟨⟨Z441,(R Z4026 u90 90),Z441,Z441⟩,(R u71 Z1158 71),Z2128,Z3321⟩,⟨⟨(R Z596 u92 92),(R (R Z4108 u100 100) u114 114),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1365,(R (R Z2376 u106 106) u126 126),Z3579⟩,⟨Z788,Z1565,(R (R Z2644 u113 113) u123 123),Z3833⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3970,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1002,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57)⟩,⟨⟨Z477,Z4045,Z477,Z477⟩,Z1194,Z2214,Z3382⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,Z1405,Z2418,Z3651⟩,⟨(R u1 Z814 1),Z1592,(R u124 Z2682 124),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3916 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,(R (R Z1657 u92 92) u128 128),Z2769⟩,⟨⟨(R u71 Z321 71),Z3992,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨⟨Z531,(R Z4070 u106 106),Z531,Z531⟩,Z1228,(R u124 Z2268 124),Z3483⟩,⟨⟨(R u7 Z716 7),Z4158,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1506,(R Z2487 u128 128),Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3939,(R u65 Z69 65),(R u65 Z69 65)⟩,Z926,Z1734,Z2837⟩,⟨⟨(R u71 Z368 71),Z4012,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,(R Z2059 u100 100),(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z572,(R Z4092 u114 114),Z572,Z572⟩,Z1305,(R u62 Z2339 62),Z3546⟩,⟨Z759,Z1534,Z2594,Z3782⟩⟩,⟨⟨⟨Z158,Z3955,Z158,Z158⟩,Z970,Z1844,Z2892⟩,⟨⟨Z447,(R Z4030 u90 90),Z447,Z447⟩,(R u71 Z1167 71),(R Z2140 u58 58),Z3327⟩,⟨⟨Z602,(R Z4114 u106 106),Z602,Z602⟩,(R (R Z1388 u89 89) u92 92),Z2382,Z3610⟩,⟨Z795,Z1579,Z2648,Z3841⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3974 u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1017 u92 92),(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4051,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1205,(R Z2221 u123 123),Z3388⟩,⟨⟨Z679,(R (R Z4134 u106 106) u114 114),Z679,Z679⟩,Z1447,Z2432,Z3656⟩,⟨(R u1 Z830 1),Z1598,(R u37 Z2710 37),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z887,(R u37 (R u1 Z1677 1) 37),Z2776⟩,⟨⟨(R u71 Z331 71),Z3998,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1098,(R u101 (R u71 Z2000 71) 101),(R u64 (R u62 Z3161 62) 64)⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,(R u57 Z1242 57),(R u37 Z2281 37),Z3508⟩,⟨(R u7 Z725 7),Z1511,(R u57 Z2499 57),Z3739⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z940,Z1765,Z2850⟩,⟨⟨Z387,(R Z4018 u90 90),Z387,Z387⟩,(R u7 Z1132 7),(R u57 Z2074 57),(R u64 Z3274 64)⟩,⟨⟨Z577,Z4096,Z577,Z577⟩,(R Z1313 u58 58),(R u62 Z2343 62),Z3568⟩,⟨Z770,(R (R Z1551 u90 90) u126 126),Z2618,Z3789⟩⟩,⟨⟨⟨Z162,Z3961,Z162,Z162⟩,Z991,(R u101 Z1890 101),(R Z2907 u128 128)⟩,⟨⟨Z454,Z4037,Z454,Z454⟩,(R u71 Z1174 71),Z2170,Z3335⟩,⟨⟨Z626,Z4118,Z626,Z626⟩,(R (R Z1392 u92 92) u123 123),Z2394,Z3615⟩,⟨Z799,Z1583,Z2654,Z3868⟩⟩,⟨⟨⟨Z287,Z3980,Z287,Z287⟩,(R Z1021 u92 92),(R u101 Z1932 101),(R u57 Z3011 57)⟩,⟨⟨Z499,(R Z4056 u106 106),Z499,Z499⟩,Z1213,Z2225,Z3432⟩,⟨⟨Z691,Z4140,Z691,Z691⟩,Z1487,Z2439,Z3665⟩,⟨(R u65 Z849 65),Z1606,(R u101 Z2729 101),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3927 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z914 u90 90) u114 114),Z1712,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u7 Z340 7),Z4002,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1106,Z2030,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨Z548,(R Z4080 u100 100),Z548,Z548⟩,(R u57 Z1250 57),(R u101 Z2304 101),Z3514⟩,⟨(R u71 Z740 71),(R u62 Z1515 62),Z2548,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,(R Z1813 u100 100),Z2857⟩,⟨⟨(R u65 Z415 65),(R (R Z4022 u90 90) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1141 7),Z2121,(R u64 Z3284 64)⟩,⟨⟨Z590,(R Z4104 u100 100),Z590,Z590⟩,Z1358,(R u62 Z2349 62),Z3574⟩,⟨Z777,Z1555,Z2627,Z3816⟩⟩,⟨⟨⟨Z179,Z3965,Z179,Z179⟩,Z995,(R u101 Z1896 101),(R u57 Z2919 57)⟩,⟨⟨Z458,(R Z4041 u106 106),Z458,Z458⟩,Z1183,Z2195,Z3351⟩,⟨⟨Z635,Z4122,Z635,Z635⟩,Z1397,Z2409,Z3632⟩,⟨Z803,Z1588,Z2663,Z3876⟩⟩,⟨⟨⟨Z293,Z3984,Z293,Z293⟩,Z1032,(R u101 Z1937 101),(R u57 Z3015 57)⟩,⟨⟨Z509,Z4060,Z509,Z509⟩,Z1220,Z2232,Z3443⟩,⟨⟨Z700,Z4146,Z700,Z700⟩,(R Z1497 u125 125),Z2468,Z3689⟩,⟨Z868,(R u64 Z1616 64),Z2754,(R Z3904 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,(R (R Z1654 u92 92) u128 128),Z2765⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3989,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u37 (R u7 Z1962 7) 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z525,(R Z4067 u100 100),Z525,Z525⟩,Z1225,(R u124 Z2255 124),Z3456⟩,⟨⟨(R u7 Z710 7),(R Z4153 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1502,(R Z2484 u128 128),Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3932,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,Z1728,Z2830⟩,⟨⟨(R u71 Z365 71),Z4009,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1120,Z2053,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z569,Z4089,Z569,Z569⟩,Z1299,Z2330,Z3531⟩,⟨(R u71 Z749 71),(R u62 Z1520 62),(R Z2565 u58 58),Z3776⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,Z964,Z1839,(R u64 Z2874 64)⟩,⟨⟨Z443,(R Z4027 u90 90),Z443,Z443⟩,(R u71 Z1161 71),Z2130,Z3322⟩,⟨⟨(R Z597 u92 92),(R Z4109 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1366,(R (R Z2378 u106 106) u126 126),Z3589⟩,⟨Z790,Z1566,(R Z2645 u123 123),Z3835⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z3971 u106 106),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1003,Z1905,(R u57 Z2924 57)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4046,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1195,(R (R Z2217 u105 105) u123 123),Z3384⟩,⟨⟨Z659,Z4131,Z659,Z659⟩,Z1406,Z2420,Z3652⟩,⟨(R u1 Z817 1),Z1594,(R u124 Z2691 124),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z882,(R (R Z1658 u92 92) u128 128),(R u62 Z2770 62)⟩,⟨⟨(R u71 Z327 71),(R Z3993 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨⟨Z535,Z4071,Z535,Z535⟩,Z1231,(R (R Z2271 u100 100) u106 106),Z3488⟩,⟨⟨(R u7 Z720 7),Z4161,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u62 Z1507 62),(R u57 Z2490 57),Z3721⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3940,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,Z1735,Z2839⟩,⟨⟨(R u71 Z369 71),Z4013,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,(R Z2060 u100 100),(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z573,Z4093,Z573,Z573⟩,(R Z1310 u58 58),Z2340,Z3563⟩,⟨Z764,Z1540,Z2615,Z3783⟩⟩,⟨⟨⟨Z159,Z3956,Z159,Z159⟩,Z972,(R u37 Z1885 37),Z2895⟩,⟨⟨Z450,(R Z4033 u90 90),Z450,Z450⟩,(R u71 Z1169 71),(R Z2141 u58 58),Z3328⟩,⟨⟨Z605,(R Z4115 u106 106),Z605,Z605⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2383,Z3611⟩,⟨Z796,Z1580,Z2650,Z3854⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3975,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1018 u92 92),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨⟨Z493,(R Z4053 u100 100),Z493,Z493⟩,Z1209,(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨⟨Z680,(R Z4135 u106 106),Z680,Z680⟩,Z1469,Z2434,Z3658⟩,⟨Z833,Z1600,(R u37 Z2716 37),Z3896⟩⟩⟩,⟨⟨⟨⟨Z35,Z3924,Z35,Z35⟩,Z891,(R u37 (R u1 Z1678 1) 37),Z2783⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3999 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1102,Z2011,(R u62 Z3167 62)⟩,⟨⟨Z545,Z4075,Z545,Z545⟩,(R u57 Z1244 57),(R u37 Z2291 37),Z3509⟩,⟨(R u71 Z733 71),Z1512,(R u57 Z2503 57),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,Z1773,Z2853⟩,⟨⟨(R u1 Z389 1),(R Z4019 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨Z579,Z4101,Z579,Z579⟩,(R Z1314 u58 58),(R u62 Z2345 62),Z3569⟩,⟨Z771,(R (R Z1552 u90 90) u126 126),Z2619,Z3791⟩⟩,⟨⟨⟨Z163,(R Z3962 u90 90),Z163,Z163⟩,Z992,(R u101 Z1891 101),(R Z2909 u128 128)⟩,⟨⟨Z455,(R Z4038 u100 100),Z455,Z455⟩,(R u71 Z1175 71),Z2191,Z3337⟩,⟨⟨Z628,Z4119,Z628,Z628⟩,(R (R Z1393 u89 89) u123 123),Z2395,Z3616⟩,⟨Z800,Z1584,Z2657,Z3873⟩⟩,⟨⟨⟨Z288,(R Z3981 u90 90),Z288,Z288⟩,(R Z1022 u92 92),(R u101 Z1933 101),(R u57 Z3012 57)⟩,⟨⟨Z500,Z4057,Z500,Z500⟩,Z1215,Z2227,Z3433⟩,⟨⟨Z696,(R Z4141 u114 114),Z696,Z696⟩,(R Z1494 u89 89),Z2457,Z3666⟩,⟨(R (R Z859 u89 89) u113 113),Z1609,(R u101 Z2742 101),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3928 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z915 u90 90) u114 114),Z1723,Z2806⟩,⟨⟨(R u7 Z341 7),(R Z4005 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1107,Z2034,Z3211⟩,⟨⟨Z549,(R Z4085 u106 106),Z549,Z549⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3515⟩,⟨(R u71 Z742 71),(R u62 Z1516 62),Z2551,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3948 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,(R Z1814 u100 100),Z2858⟩,⟨⟨(R u65 Z424 65),(R Z4023 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),Z2122,Z3317⟩,⟨⟨(R Z593 u92 92),(R (R Z4105 u100 100) u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1362,Z2351,Z3575⟩,⟨Z782,Z1558,Z2630,Z3823⟩⟩,⟨⟨⟨Z181,Z3967,Z181,Z181⟩,Z996,(R u101 Z1898 101),(R u57 Z2920 57)⟩,⟨⟨Z459,Z4042,Z459,Z459⟩,Z1187,Z2201,Z3353⟩,⟨⟨Z637,Z4123,Z637,Z637⟩,Z1399,Z2411,Z3635⟩,⟨Z804,Z1589,Z2666,Z3877⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3985,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1034,(R u101 Z1939 101),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z512,Z4061,Z512,Z512⟩,Z1221,Z2234,Z3445⟩,⟨⟨Z701,(R Z4147 u114 114),Z701,Z701⟩,(R (R Z1498 u89 89) u125 125),Z2470,Z3707⟩,⟨Z871,(R u64 Z1626 64),(R u62 Z2758 62),Z3905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264376 ok2264376)
