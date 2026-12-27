import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2369028 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 532529) (lf 139103322218715) (lf 1867783)) (node (lf 5435957257) (lf 69823350956063) (lf 7315742763) (lf 123157516910646)) (node (lf 981871590655615122) (lf 119310502125765) (lf 16577650871) (lf 17046683727)) (node (lf 1017906985415508131) (lf 6174711876) (lf 3326221) (lf 1017906985415508131))) (node (node (lf 1351813) (lf 531454995955236886) (lf 69825498701911) (lf 10201194520)) (node (lf 1728659) (lf 105015911309487) (lf 1024109) (lf 138550948364346)) (node (lf 6375596059) (lf 1794255) (lf 17114816731) (lf 139653010145376)) (node (lf 127005338443943) (lf 9076770979996205891734) (lf 3326271) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 12953526425) (lf 53332690051105) (lf 10469629980)) (node (lf 47830836387863) (lf 35738289045536) (lf 1144045712696787118) (lf 1695939)) (node (lf 35736342749209) (lf 15906480269) (lf 2089087) (lf 35736342749209)) (node (lf 102816082649251) (lf 6376104027) (lf 3211615) (lf 102816082649251))) (node (node (lf 9961593105864873607174) (lf 4094124061) (lf 15772442787) (lf 1695912)) (node (lf 17593863946248) (lf 1613893) (lf 2056419) (lf 14228717652)) (node (lf 123708011454623) (lf 1728595) (lf 9408965512754617893054) (lf 123708011454623)) (node (lf 7449468967) (lf 68725718605909) (lf 12482723847) (lf 7449468967)))) (node (node (node (lf 1597573) (lf 105564995961000) (lf 123709890928845) (lf 16912449543)) (node (lf 14026940557) (lf 69823216672799) (lf 15906726115) (lf 139650191573046)) (node (lf 414348759850500108) (lf 7969930299079227113608) (lf 8389615723) (lf 15302557780)) (node (lf 15369281699) (lf 990910679573217476) (lf 3260687) (lf 15369281699))) (node (node (lf 73735) (lf 1107989974287311014) (lf 105785658228184424664121374) (lf 123155503644696)) (node (lf 1286291) (lf 7084410014100092207262) (lf 138554371817700) (lf 13423345728)) (node (lf 3468267126628559306774) (lf 1925339) (lf 2072701) (lf 16913318012)) (node (lf 6715398561535624495238) (lf 119311441764553) (lf 3211591) (lf 6715398561535624495238))) (node (node (lf 6198790635083801870468) (lf 1531963) (lf 53332488618016) (lf 123155772080156)) (node (lf 84023517546408279781031942) (lf 1153027620231119008) (lf 7449747505) (lf 14362894422)) (node (lf 35736342732825) (lf 778319) (lf 572024230268092478) (lf 35736342732825)) (node (lf 7315267627) (lf 4501428942933745877018) (lf 3285391) (lf 7315267627))) (node (node (lf 1302663) (lf 8389140541) (lf 125909249589412) (lf 1867944)) (node (lf 14563877015) (lf 125908377215173) (lf 2023543) (lf 14227767375)) (node (lf 123708011454617) (lf 6107619411) (lf 141304224555201) (lf 123708011454617)) (node (lf 12819243183) (lf 68725987057749) (lf 1597447) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 139103322218653) (lf 85772107743256)) (node (lf 11879587985) (lf 106115691405487) (lf 16040943787) (lf 13423296570)) (node (lf 10537361549) (lf 745549) (lf 8523833435) (lf 123159664394326)) (node (lf 15369281669) (lf 531476438915366934) (lf 3195163) (lf 15369281669))) (node (node (lf 1122439) (lf 1107989974220062870) (lf 123710025195679) (lf 139648178307096)) (node (lf 1745049) (lf 1581121) (lf 1957999) (lf 117660629778496)) (node (lf 10671579287) (lf 6241787981) (lf 68726725247036) (lf 10671579287)) (node (lf 828759099802173604) (lf 119311441666201) (lf 3195211) (lf 828759099802173604))) (node (node (lf 1946263557) (lf 104466155389082) (lf 9445746397716005191840) (lf 139648446742556)) (node (lf 118209782161559) (lf 565315) (lf 974899) (lf 1867971)) (node (lf 35736342700049) (lf 1827023) (lf 141304358887615) (lf 35736342700049)) (node (lf 486421748326416396) (lf 14832853147) (lf 3219847) (lf 486421748326416396))) (node (node (lf 1695919) (lf 35738356244535) (lf 1108016365720846534) (lf 102266795671606)) (node (lf 32437539397651) (lf 7822338331541218279556) (lf 8523800663) (lf 15033172047)) (node (lf 2617548835) (lf 14698602707) (lf 141304157438144) (lf 2617548835)) (node (lf 16040452267) (lf 68725987057693) (lf 1105999) (lf 16040452267)))) (node (node (node (lf 872488965) (lf 34638307680279) (lf 8265136760400524181660) (lf 105563317338136)) (node (lf 1812127763) (lf 106115691372703) (lf 1941613) (lf 117660227125306)) (node (lf 2214846491) (lf 1695949) (lf 16980599019) (lf 139652339056726)) (node (lf 96218610196643) (lf 122609976631495) (lf 3277089) (lf 96218610196643))) (node (node (lf 1122313) (lf 106115288719529) (lf 140202699612375) (lf 105563585773596)) (node (lf 954848893111255172) (lf 292768064666468384) (lf 13503584176538449985582) (lf 138551351017536)) (node (lf 14966579351) (lf 14027432077) (lf 140754468946156) (lf 14966579351)) (node (lf 1400875) (lf 1008925627905638600) (lf 3342667) (lf 1400875))) (node (node (lf 385041) (lf 1126004372998013082) (lf 15772459235) (lf 1376323)) (node (lf 7895918115861830975622) (lf 1614019) (lf 549504032302579762) (lf 16913031292)) (node (lf 87045020344130017658339344) (lf 6510223377) (lf 9445881521099734106302) (lf 87045020344130017658339344)) (node (lf 3288719399) (lf 9224371956933029675162) (lf 10470088732) (lf 3288719399))) (node (node (lf 2214731789) (lf 35738356211759) (lf 1108016365720617126) (lf 12214460470)) (node (lf 102815008792731) (lf 127008023060679) (lf 17114783959) (lf 1884239)) (node (lf 15235063971) (lf 1744981) (lf 3350935) (lf 15235063971)) (node (lf 1450033) (lf 68725718491165) (lf 14362001415) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 4362477585) (lf 123709890977949) (lf 1867911)) (node (lf 3288604689) (lf 69823216705591) (lf 7449960547) (lf 15302311990)) (node (lf 981886983952621714) (lf 110514274869385) (lf 1144050110474928310) (lf 17047347326)) (node (lf 1351717) (lf 14295916741) (lf 3162383) (lf 1351717))) (node (node (lf 1613957) (lf 531458844581478422) (lf 69825498701855) (lf 13892780056)) (node (lf 10403111059) (lf 140200551866551) (lf 8389501005) (lf 139650460008506)) (node (lf 4228112407) (lf 1925327) (lf 17114816699) (lf 1884388)) (node (lf 127005875314855) (lf 9076798002144061472918) (lf 3350935) (lf 127005875314855))) (node (node (lf 110511187435657) (lf 12416524441) (lf 53332622934096) (lf 13892812828)) (node (lf 47832447000599) (lf 35738154827808) (lf 909421) (lf 14227767363)) (node (lf 53328528793625) (lf 8707854109071898083468) (lf 572024230805094494) (lf 53328528793625)) (node (lf 129205167022243) (lf 6241869851) (lf 3277151) (lf 129205167022243))) (node (node (lf 1187975) (lf 8389107771) (lf 8634112179769926238370) (lf 14228455508)) (node (lf 2147688456) (lf 1459208065340948484) (lf 2056403) (lf 14362935382)) (node (lf 106113677893785) (lf 5839167571) (lf 141304359002337) (lf 106113677893785)) (node (lf 7449600047) (lf 51133398294557) (lf 12483354682) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 97318457376912) (lf 139103322218709) (lf 16912539772)) (node (lf 10805715081) (lf 96114251527134608856825886) (lf 16846266603) (lf 105565599039546)) (node (lf 414364153214640154) (lf 972888033719779464) (lf 8389615707) (lf 15436775508)) (node (lf 11342749829) (lf 1761367) (lf 3326223) (lf 11342749829))) (node (node (lf 188423) (lf 1107989974287310998) (lf 105785658223678075989245982) (lf 15302066200)) (node (lf 1745043) (lf 9371810785588751483038) (lf 130307833233612) (lf 12885549120)) (node (lf 10805829787) (lf 1053962173398220994) (lf 68727664902236) (lf 17047535742)) (node (lf 101716705222823) (lf 119311441764505) (lf 3227975) (lf 101716705222823))) (node (node (lf 7379382255801213173892) (lf 4501284810151336230954) (lf 141302345490641) (lf 15302098972)) (node (lf 100615582834835) (lf 1153027620231053472) (lf 60480387940400) (lf 15033172035)) (node (lf 53328528777241) (lf 909391) (lf 572022031244836926) (lf 53328528777241)) (node (lf 4094042149) (lf 14967087323) (lf 3309935) (lf 4094042149))) (node (node (lf 1433735) (lf 68723839311901) (lf 1062975421309026468) (lf 1884328)) (node (lf 7969822190145161576584) (lf 125907571875973) (lf 1040503) (lf 14228774996)) (node (lf 123708011454609) (lf 14430150867) (lf 141304291885280) (lf 123708011454609)) (node (lf 16040468655) (lf 53332555767837) (lf 1105987) (lf 16040468655)))) (node (node (node (lf 1597603) (lf 3959840803) (lf 139103053717709) (lf 11275534360)) (node (lf 14027071633) (lf 106115691405471) (lf 15772442795) (lf 12482895930)) (node (lf 14832345243) (lf 745551) (lf 8523833403) (lf 15302574166)) (node (lf 1026913085091496068) (lf 531472590289027094) (lf 3326235) (lf 1026913085091496068))) (node (node (lf 1237127) (lf 12953526455) (lf 140202833862871) (lf 11275567132)) (node (lf 1286277) (lf 35738356260913) (lf 8523735147) (lf 123158187999296)) (node (lf 12819095707) (lf 6241755205) (lf 139105067180253) (lf 12819095707)) (node (lf 828755251310133384) (lf 123709622493385) (lf 3244363) (lf 828755251310133384))) (node (node (lf 9887797112474236461060) (lf 137451705688234) (lf 9445746397716005126304) (lf 12215189558)) (node (lf 118209782145171) (lf 581699) (lf 1007699) (lf 1884227)) (node (lf 53328528744465) (lf 1958095) (lf 141304358756543) (lf 53328528744465)) (node (lf 486421747923714060) (lf 14967070875) (lf 10200743943) (lf 486421747923714060))) (node (node (lf 927837191354318982) (lf 35738356244527) (lf 1108016365720846502) (lf 105565330604086)) (node (lf 50031738724379) (lf 8412670170696942895236) (lf 8523800631) (lf 15034081376)) (node (lf 2885984291) (lf 14430134419) (lf 3187075) (lf 2885984291)) (node (lf 12819226791) (lf 68725718556749) (lf 1695879) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 279253416822489110) (lf 1826911) (lf 10201096216)) (node (lf 369322658980085779) (lf 140200686117047) (lf 8389501035) (lf 123157785346106)) (node (lf 4228128799) (lf 1679555) (lf 16980599003) (lf 15302656096)) (node (lf 100616656707747) (lf 9076798002144061571270) (lf 3326247) (lf 100616656707747))) (node (node (lf 1188959098322862084) (lf 106115288719513) (lf 8265145767599913156766) (lf 10469531676)) (node (lf 1237015) (lf 35738289143856) (lf 140203773485287) (lf 139650862661696)) (node (lf 14966841503) (lf 14832738501) (lf 140754468946140) (lf 14966841503)) (node (lf 3959808043) (lf 1008925627905638552) (lf 3178845) (lf 3959808043))) (node (node (lf 647185) (lf 4362575931) (lf 15369789603) (lf 1597608)) (node (lf 1253401) (lf 1630403) (lf 2056439) (lf 17046683715)) (node (lf 87046200935750735069642768) (lf 123709085556881) (lf 9445881521099733975230) (lf 87046200935750735069642768)) (node (lf 4228259887) (lf 1810525) (lf 1376263) (lf 4228259887))) (node (node (lf 5435957261) (lf 35738356211743) (lf 9076870067985174806694) (lf 13893025846)) (node (lf 102814874558611) (lf 7896134315035445444742) (lf 17114783927) (lf 1884367)) (node (lf 11476983971) (lf 50583239802948) (lf 3211529) (lf 11476983971)) (node (lf 4362477615) (lf 105180088500219139439820828) (lf 14362402902) (lf 4362477615))))) (node (node (node (node (lf 1204357) (lf 106114751783081) (lf 139103053766869) (lf 1884167)) (node (lf 5436088337) (lf 69823216705583) (lf 7449960491) (lf 15436529718)) (node (lf 1286173) (lf 119310502109321) (lf 2056315) (lf 117661971955796)) (node (lf 11342749859) (lf 14564368581) (lf 3211535) (lf 11342749859))) (node (node (lf 13221798021) (lf 105015642742935) (lf 69825364418591) (lf 116558433779736)) (node (lf 14161240211) (lf 140200551866543) (lf 139104127639781) (lf 12885450816)) (node (lf 6375596055) (lf 1794243) (lf 16846250171) (lf 16913301628)) (node (lf 127005875298467) (lf 9076798001593970114710) (lf 3178821) (lf 127005875298467))) (node (node (lf 110512261177481) (lf 106115288604825) (lf 53332622934048) (lf 116558702215196)) (node (lf 47832447049751) (lf 106115691389105) (lf 7449976881) (lf 14228676692)) (node (lf 53330676293663) (lf 663631) (lf 572024230805094462) (lf 53330676293663)) (node (lf 128654538793122) (lf 8255168603) (lf 3318163) (lf 128654538793122))) (node (node (lf 1302673) (lf 68723570860061) (lf 129757741859012) (lf 14362673238)) (node (lf 10805780631) (lf 117111747322053) (lf 1859795) (lf 1867976)) (node (lf 123705863938193) (lf 6107603027) (lf 141304359002305) (lf 123705863938193)) (node (lf 11879702699) (lf 68725718605853) (lf 12885426183) (lf 11879702699)))) (node (node (node (lf 1335431) (lf 105564995911824) (lf 139103322218701) (lf 17046683655)) (node (lf 11879456905) (lf 96114251522628260181950494) (lf 15906726059) (lf 12482797626)) (node (lf 414364153214640140) (lf 972891882211819656) (lf 8389615675) (lf 138552693194836)) (node (lf 15369314469) (lf 47834326425623) (lf 3227927) (lf 15369314469))) (node (node (lf 319495) (lf 1107986675685179542) (lf 123710025195735) (lf 15436283928)) (node (lf 1286297) (lf 9371810785588483047582) (lf 138554371817676) (lf 13893107776)) (node (lf 10805829783) (lf 1679437) (lf 68727664902204) (lf 139654889193596)) (node (lf 101716168335497) (lf 123709622509769) (lf 3342663) (lf 101716168335497))) (node (node (lf 7379454317793297612932) (lf 4501284810151336230938) (lf 9445746397716005191888) (lf 15436316700)) (node (lf 100615985504407) (lf 1153027619828400288) (lf 1007735) (lf 15033983072)) (node (lf 35736342732817) (lf 1712335) (lf 141304358985967) (lf 35736342732817)) (node (lf 486421748326416420) (lf 14832853203) (lf 3252619) (lf 486421748326416420))) (node (node (lf 1433759) (lf 8389107741) (lf 131407143526599) (lf 16912810108)) (node (lf 1269787) (lf 125908377247941) (lf 974935) (lf 14362001487)) (node (lf 7084274890716363292816) (lf 14698586323) (lf 141304291885248) (lf 7084274890716363292816)) (node (lf 11745452199) (lf 68725987057741) (lf 1597575) (lf 11745452199)))) (node (node (node (lf 873787397950718084) (lf 1507492) (lf 139103053717661) (lf 100065759117336)) (node (lf 14027202705) (lf 140200686117051) (lf 16846250155) (lf 13893058618)) (node (lf 14832378013) (lf 876623) (lf 8255135803) (lf 15436791894)) (node (lf 1368103) (lf 531476438915268630) (lf 3178785) (lf 1368103))) (node (node (lf 1368199) (lf 12416639145) (lf 123710025162911) (lf 100066027552796)) (node (lf 1745053) (lf 35738356260897) (lf 8523735087) (lf 15302393920)) (node (lf 14966579355) (lf 7315628109) (lf 141304224653533) (lf 14966579355)) (node (lf 828759099802173576) (lf 123709622493337) (lf 3260747) (lf 828759099802173576))) (node (node (lf 112710479126669) (lf 137451705688218) (lf 9445746396616225063072) (lf 12483625018)) (node (lf 118209782210711) (lf 680003) (lf 1007667) (lf 1884355)) (node (lf 53330676293657) (lf 1712209) (lf 140203773386943) (lf 53330676293657)) (node (lf 486421748326367244) (lf 14698569883) (lf 10201653272) (lf 486421748326367244))) (node (node (lf 1187857) (lf 35738356244511) (lf 1071983720075411622) (lf 12214362166)) (node (lf 10404368998033204142098) (lf 1630279) (lf 7986667575) (lf 1867855)) (node (lf 11208532131) (lf 14698569875) (lf 3195139) (lf 11208532131)) (node (lf 16040452263) (lf 51132995575837) (lf 14227767303) (lf 16040452263)))) (node (node (node (lf 2483134469) (lf 531458844581576742) (lf 53332690034775) (lf 13087473688)) (node (lf 1237139) (lf 140200686117039) (lf 8389501035) (lf 15302344762)) (node (lf 6375612447) (lf 1794253) (lf 16980598971) (lf 15436873824)) (node (lf 127004935774371) (lf 8191327264458147414166) (lf 3195179) (lf 127004935774371))) (node (node (lf 92919001325701) (lf 101717107875993) (lf 9371954918371161129118) (lf 13087506460)) (node (lf 30238247673875) (lf 35738289143840) (lf 140203773452463) (lf 1638467)) (node (lf 1318945) (lf 15906480325) (lf 139105000063196) (lf 1318945)) (node (lf 3959775267) (lf 977398781112287384) (lf 3277149) (lf 3959775267))) (node (node (lf 647199) (lf 35738222026781) (lf 15772475619) (lf 1638568)) (node (lf 2147688470) (lf 1728707) (lf 2023651) (lf 17047249022)) (node (lf 87046201075363972919820304) (lf 123709085524113) (lf 9445881521099197104318) (lf 87046201075363972919820304)) (node (lf 4228243499) (lf 53332555817045) (lf 1376391) (lf 4228243499))) (node (node (lf 2214731785) (lf 69823350956087) (lf 1925227) (lf 116560447045686)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 16577781975) (lf 16912449615)) (node (lf 15235080355) (lf 6174711890) (lf 3178765) (lf 15235080355)) (node (lf 4362477615) (lf 105181121531399715726917660) (lf 15033171975) (lf 4362477615))))) (node (node (node (node (lf 1335429) (lf 106114751733905) (lf 139103053766813) (lf 1884295)) (node (lf 5436219409) (lf 69823216672815) (lf 16040960235) (lf 138550679928886)) (node (lf 51131384602653) (lf 972891882211819716) (lf 8523849851) (lf 123159530176596)) (node (lf 125905424130211) (lf 14832804037) (lf 3244303) (lf 125905424130211))) (node (node (lf 1105927) (lf 855785096552431766) (lf 105784551419033653416149022) (lf 117657945423896)) (node (lf 1253523) (lf 140200551866527) (lf 139104127590605) (lf 13087801408)) (node (lf 6375858207) (lf 1925315) (lf 16846119099) (lf 17047519358)) (node (lf 127005875364007) (lf 123709622509781) (lf 3227973) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 864792845495894168) (lf 53332622835744) (lf 117658213859356)) (node (lf 84023517438318590189256710) (lf 1153027620231119024) (lf 909361) (lf 14362001475)) (node (lf 18143888220177) (lf 647239) (lf 572024230804963390) (lf 18143888220177)) (node (lf 128655344124075) (lf 6376087579) (lf 3342687) (lf 128655344124075))) (node (node (lf 1433745) (lf 4362575901) (lf 129757741858980) (lf 15033761888)) (node (lf 10268893321) (lf 125907840344261) (lf 137455464104146) (lf 16913072252)) (node (lf 123708011454621) (lf 5704933395) (lf 141304358772929) (lf 123708011454621)) (node (lf 11879702695) (lf 53332555767885) (lf 12886007872) (lf 11879702695)))) (node (node (node (lf 1335443) (lf 3959873587) (lf 123709890863261) (lf 17046757502)) (node (lf 14026940553) (lf 106115691405495) (lf 16040943843) (lf 13087752250)) (node (lf 10805813403) (lf 647245) (lf 8523833451) (lf 139652204838996)) (node (lf 125905424130181) (lf 531476438915366982) (lf 3277079) (lf 125905424130181))) (node (node (lf 581639) (lf 9076653869361651826838) (lf 140202833862875) (lf 138548666662936)) (node (lf 1253509) (lf 9371806279240076607646) (lf 138554371768524) (lf 116561118134336)) (node (lf 12819112095) (lf 5436448837) (lf 68727664771132) (lf 12819112095)) (node (lf 6789194545579406164104) (lf 123709622509721) (lf 3162443) (lf 6789194545579406164104))) (node (node (lf 1946296333) (lf 105015911211163) (lf 8302034753247350751392) (lf 138548935098396)) (node (lf 118208171548823) (lf 1597507) (lf 974931) (lf 1867843)) (node (lf 53330676293661) (lf 1695943) (lf 141304358953151) (lf 53330676293661)) (node (lf 486415150853947404) (lf 16846135515) (lf 3187075) (lf 486415150853947404))) (node (node (lf 1695903) (lf 1564735) (lf 131407143526567) (lf 17047027838)) (node (lf 32437673631771) (lf 125908377182341) (lf 974903) (lf 14362992726)) (node (lf 1335331) (lf 14295916691) (lf 141304291655872) (lf 1335331)) (node (lf 12819226795) (lf 53332555702301) (lf 1638535) (lf 12819226795)))) (node (node (node (lf 1089541) (lf 1499191) (lf 139103053652125) (lf 102264782405656)) (node (lf 7674638256168252833928) (lf 106115691372719) (lf 9224444023324234498218) (lf 116560715481146)) (node (lf 990879889489084556) (lf 12175328519692063703106) (lf 17114833147) (lf 138552827412566)) (node (lf 1324083581831888902) (lf 119311441748167) (lf 3244321) (lf 1324083581831888902))) (node (node (lf 1630343) (lf 12416639129) (lf 140202833862815) (lf 102265050841116)) (node (lf 1745029) (lf 35738356162593) (lf 69826438324271) (lf 15436611648)) (node (lf 12819095703) (lf 6241755149) (lf 1153060609606910172) (lf 12819095703)) (node (lf 828759099802157192) (lf 119311307448473) (lf 3293515) (lf 828759099802157192))) (node (node (lf 112159850864772) (lf 137451504222362) (lf 15504023779) (lf 12886278208)) (node (lf 6715326495144419672198) (lf 811075) (lf 679987) (lf 16912449603)) (node (lf 53330676293649) (lf 6510223437) (lf 9445881521099734106334) (lf 53330676293649)) (node (lf 1433647) (lf 16846119067) (lf 10469212167) (lf 1433647))) (node (node (lf 1140957193) (lf 69823350956091) (lf 1108012517094375590) (lf 13087719478)) (node (lf 10404369013426501148690) (lf 1468216364241534982) (lf 17114783975) (lf 1867983)) (node (lf 11476967587) (lf 8043744303020015894674) (lf 3285391) (lf 11476967587)) (node (lf 16040583343) (lf 68725718556701) (lf 14228185172) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 531458844581576726) (lf 69825498701915) (lf 13423018008)) (node (lf 1269907) (lf 140200686117023) (lf 8389501005) (lf 15436562490)) (node (lf 2080595991) (lf 1925325) (lf 17114816747) (lf 138553498501216)) (node (lf 100617059377319) (lf 9076798002144061571222) (lf 3277119) (lf 100617059377319))) (node (node (lf 110512261111941) (lf 12953526441) (lf 1843297) (lf 13423050780)) (node (lf 30238650343447) (lf 292768064666468384) (lf 1076488969238724782) (lf 1597519)) (node (lf 35736342749213) (lf 15906611405) (lf 140754468831452) (lf 35736342749213)) (node (lf 10994736881380318601250) (lf 1008925627771322520) (lf 3162463) (lf 10994736881380318601250))) (node (node (lf 647215) (lf 68723839311931) (lf 15504007331) (lf 1376335)) (node (lf 1677901832) (lf 1859779) (lf 2023635) (lf 1638479)) (node (lf 123705863954589) (lf 941365585509941392) (lf 9445881518900173848766) (lf 123705863954589)) (node (lf 4228243495) (lf 68725987057755) (lf 12214919222) (lf 4228243495))) (node (node (lf 3288473609) (lf 69823350956079) (lf 7449976939) (lf 117659958689846)) (node (lf 120409073868947) (lf 114912455614661) (lf 16577781943) (lf 16913129596)) (node (lf 15235113123) (lf 5704925252) (lf 3195149) (lf 15235113123)) (node (lf 4362477585) (lf 123709890978005) (lf 15033491552) (lf 4362477585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c05781850029 0x80415d472f842a 0x1cce17483888e63 0x1cd61c884d7043d) (w 0x13d439bc0c30725 0xc9e19380148e73 0x1ca39dc177038a 0x14b20afc16502be)) (q (w 0x19c154473d8a1a 0xdc41d2473f80ca 0x15d42e885848e83 0x64a3a1c00100c2) (w 0x1d1e0028745801e 0xaf21bac37509cd 0x72415d474982aa 0x11120e4c24b0a5a))) (q (q (w 0x15e42c5474b87e2 0x3e412a457980c2 0x1d361b5839a8b17 0x13023a7c13307b1) (w 0x11dc23c845d03ee 0x14f23a8c1a30452 0xdac1cf4753882a 0x1d5e0a482c28eab)) (q (w 0x1d6609880a301ad 0x139a3adc45708e5 0x53c222475d8a3a 0xdac1d0475f87d6) (w 0x1d8e28b85388ec3 0x3623b2c4150a75 0x1d9e114822d026e 0xc5c2c285d10b61)))) (q (q (q (w 0xa0c2a3476980c2 0x1db609a81008ed7 0x1dbe121818d0365 0x1dc612082430cad) (w 0x1a3e34785e30029 0x1dce2fb86eb00e5 0x16723bac6c50029 0x2c4357459d8ba2)) (q (w 0x16462e885908eef 0x11da1c0c3eb0701 0x13e41cf477985f2 0x1df61b1837e8ef7) (w 0x8523bfc18d0429 0x90c3974781830a 0x1e0e10280728e5f 0x7a60f4812f00e5))) (q (q (w 0x8b23c2c29300e5 0xba423447878336 0x1e2e11f82148f13 0xe823c6c4db04a9) (w 0xae23c7c2f909fa 0x68c0d942b984e2 0x1e4e13382c28f23 0x1ca3cac1ef00e5)) (q (w 0xa3c1154797833e 0xa7414f80728f33 0x146428d832a8f37 0x1b142fb872e8f3b) (w 0x1e7e13782be8d8b 0x1e860cf82a1044d 0x95412b812f0f29 0x10842a347958256))))) (q (q (q (q (w 0x1e1614887848f47 0x1e9628e85230e59 0x1e9e21984f90ab5 0xa9c03947a98ac6) (w 0x9a438f42a7854a 0x1eb612d86a08f57 0x1cbe35385e70e5d 0x1d8a2d8c5b1062d)) (q (w 0x140411547638aca 0x1ec617484648f5f 0x1ece2798283043d 0x1ed626884d50a8d) (w 0x15223dbc5130495 0xe42266c54b099a 0xf4c21e454986c6 0x1f41604135826a))) (q (q (w 0x7c4129454b80fe 0x121c26081f70f73 0x1ef6283852c8f77 0x15ce2b985af062d) (w 0x7ae04881eb00e5 0x14b22d7c40b0a75 0x33403947bf84d2 0x63c17784688f83)) (q (w 0x1f1622b87888f87 0x6ca3e3c09100e5 0x17242cf47c9831e 0xa36030828d0b12) (w 0x167e04f83d10201 0x1cf23e5c28f04a9 0x13f43bc473d8942 0x34411647cd88ae)))) (q (q (q (w 0xcf400f82f08f9f 0x63c0d9846708d2 0xbac234401f8f86 0x1f460a480dc85d7) (w 0x15de18b85770b69 0x96c15d45b58b7a 0x66c11447d38402 0x1f5e27084668fab)) (q (w 0x3723ecc2010585 0x110406e47db82aa 0x1f7e0a482bc8fbb 0x1f7a2d9c5b3062d) (w 0x34c11647e184ba 0x1f9613887d28fc7 0xdf23f3c18d0f15 0x1d1405c47e986c6))) (q (q (w 0x53c16147458042 0x1fb60d182288fd7 0x1f5a3f7c1490fb1 0x1e7439384a7031a) (w 0x19bc28b86dd0e06 0x2d4328479d8a2e 0x1fae10087ea8fe3 0x3722c2c58500c1)) (q (w 0x1fd60a587f38186 0x87a3fbc14b0891 0x1d0a3fcc0c309ea 0xdf23fdc0bf017a) (w 0x139423d47fd89a6 0x200624c853c8fff 0xc5a12cc1c504b1 0x99c32845b98b72)))))) (q (q (q (q (q (w 0x14341f8852e9007 0xe8c1b8843c900b 0x117c27348078742 0x17342d3480989ee) (w 0x202e28385468b4f 0x20361b4841d071d 0x712407c0450369 0x178c03948118922)) (q (w 0x204e283852e8bc7 0x11ca01fc03f0f91 0xe4a3e4c1a1097a 0x134c1bd481586c6) (w 0x157240cc52f102f 0x1e0a2aec55f09b6 0x138c2ab455f840e 0xa6414b80728f07))) (q (q (w 0x8a40668796852f 0xd8c1bd47978456 0x183c3c286a29037 0x19fa40ec26f1016) (w 0x95240fc4ed09de 0x1622410c3cf07a2 0xbe41d145898b92 0x137c1d145c989fa)) (q (w 0x173c2ca439d873a 0x1840ac83a38b06 0x165627c856082b3 0x208e2fd841b0739) (w 0x9521d1c3a300c1 0x123412948258202 0x141c29548278a4a 0x178e34a85e29053)))) (q (q (q (w 0xd430784fb0461 0xf2c2ad482b8066 0x35411543cf879e 0xd7422740d58a02) (w 0x7a604881e8905b 0x2417c3e90a55 0x148c2b040018aea 0x12c42b0457589f6)) (q (w 0x16262c480609063 0x20ce1b180c30721 0x20d627e82f908e1 0x14ba41bc43308a1) (w 0xcc3ac48398ffa 0x4d61a881348eb3 0x20422cfc1130b3d 0xc4026481183e2))) (q (q (w 0xbf616d82fc809b 0x10ea17dc2db05f5 0xb7c231443b86a2 0x13061a984c088c7) (w 0xdda179c2d905e5 0xd4421e437785ba 0x6a601a81a8887b 0x35a25fc353097d)) (q (w 0xcc06c40d78066 0xd361a6835e81b3 0x122025c0310095 0xb6417840498062) (w 0x7ae1a981ea85e3 0x31a1afc2a30ae9 0xac06440c78056 0xbde01782f68193))))) (q (q (q (q (w 0x10a201dc0290075 0xd2421344298692 0x10ae1a4842a884f 0xb8a25cc34b0971) (w 0xb40cb42e385a2 0x15d6023876e832f 0x1f223b7c20f0f65 0x1bc3ca47b389ee)) (q (w 0x1f26134873c8f2b 0x1faa3ddc3530f75 0x2400f47eb84ce 0x1fee01587fa803f) (w 0x1d423cbc23d0f2d 0x121c2604751846a 0x161c030483b8aa2 0x1862c180608b0f))) (q (q (w 0x16fa18bc5b7062d 0x173c03045838b9e 0x15fe2e8857e80c3 0x16c2000c5d10001) (w 0x17342d545b18ba2 0x16362e6858c8b57 0x160218bc5c5062d 0x168c2c945818b46)) (q (w 0x166e2d1859a8b27 0x522d0c5a30b41 0xb6400a42df85be 0xc6e18d801485b3) (w 0x5216ec2dd0029 0xb6c00a42cf859e 0xc96192801485b7 0x522d1c5e90029)))) (q (q (q (w 0x1b0400a45b78d7e 0x171632d80148b7f 0x522e6c6dd0029 0x18f400a45cf8da2) (w 0x17a636a80148ba3 0x5231ec6c90029 0x19dc00a465b8d4e 0x187630e80148cef)) (q (w 0x52353c6d90029 0x4419540158d9a 0x26004832a8023 0xcaa009c0130655) (w 0xb4c17b432b8bda 0x17cc2df42f7868e 0xbf61a782fc8b7f 0x20ea17dc34f05f5))) (q (q (w 0x17ac16745ed83ee 0xb6e01b82da859f 0x16da2d1c0270b45 0x17cc19545b78be2) (w 0x17162ee85c48657 0x173a2e6c60f0b99 0x17642e845cf8c06 0x176630385e88ba3)) (q (w 0x1dd22f4c5fb0c79 0x179c32d45f38bee 0x18f62ef86768bef 0x1a9a30ec5d50c39) (w 0x17fc00a465b8c16 0x19de27a8832802b 0x1d42353c0690f29 0x442f946bf89fe))))))) (q (q (q (q (q (q (w 0x1b2607f83248d83 0x11d623a84dd08f1 0x95223cc52304a5 0xbf2364c5270d92) (w 0x1b361ce839f09fa 0x113a368c52707b1 0x171a36ac4550aa6 0x126c3b446d98af2)) (q (w 0x12ec23846dd83fa 0x13cc10e475189ee 0x1e56032820a8eeb 0x11a4233833d05e1) (w 0x99c12d86369077 0x6ee0dd8742907b 0x1742360c0130d81 0x1a3a3a1c0130022))) (q (q (w 0xe6a41fc0130022 0x60c10a484189ca 0xd5e1ab87689087 0x4c00880090bed) (w 0x211e1b3837c908b 0x26e1b380bd0135 0x20fa05ec7ff0749 0x16ac17b47ff8012)) (q (w 0x13c43d1483f8b0e 0x121c0ba84668f47 0x11c40fa84c10352 0x212617c84570f9a) (w 0x11c423b81f50981 0x213628987a29097 0x18f2427c3eb06f9 0x19ec00980090022)))) (q (q (q (w 0x5540a4864890a3 0x4dc04e80d890a7 0x161a42ac229045a 0x37a2c3c27f0502) (w 0x1d0a42bc02b0052 0xd8c42747438012 0x2116356884490b3 0x1b023f0c2770fc1)) (q (w 0x129429e46c18012 0xb9c232485b8a32 0xd941ee837c85cf 0x111c26484cc90bb) (w 0x4c00885c48993 0x12c4239485f8012 0x217e330885e90c3 0x144c14284b50a89))) (q (q (w 0x218e1d1815c850b 0x219608d811d0a8d 0x219e1b283c106f9 0x4960a0812501b9) (w 0xb4616a82d106fd 0xf22434c867084d 0xd9407983e310ce 0x41e083837c81e7)) (q (w 0x1df41be833307f9 0x16ec2e1842706c6 0xd9643380610b12 0xf262bb85bd07f9) (w 0xcce1be833306fd 0xf8e1a28349088d 0xff616e82df09cd 0x38a213c15507c5))))) (q (q (q (q (w 0xa407045bb82a2 0xac42b740298056 0x21ae2a0843f0b7b 0x21b605480b30c39) (w 0xdf41e4c3330791 0x53c15e486790ce 0x5243c9486f84ba 0x21ce09180dc90e3)) (q (w 0x21d605480b30d1d 0x14ea43bc2330429 0x55416148798f3a 0x21f6276854890f7) (w 0x151a360c6eb0d81 0x4432d487f8836 0x220637f80130012 0x1f62441c1410579))) (q (q (w 0x10cc229488584b6 0x152e2a585ba910f 0x22122ddc2770fa5 0x19bc2b1866702aa) (w 0x13023e9c66d0b76 0x13f44248471034e 0x212622b87cd05f2 0x194c11984ff0455)) (q (w 0x152413782830176 0x212433287a30842 0x19ac337851310b6 0x199c275865d0cd2) (w 0x195c2b285690cde 0x11423e9c66d0fa6 0x129c42f4849875a 0x14fc42d851b110b)))) (q (q (q (w 0x19b43e986690a76 0x1f4e32a86630c26 0x1bd436786010ed1 0x215c16887689113) (w 0x2236250852c9117 0x110a447c45708cd 0x14aa448c3450692 0x2cc00a4893893e)) (q (w 0x93244ac6490152 0x98c4464897823e 0xfea44dc50d1133 0x12cc2a243fb8b6a) (w 0x22760a882c28b6b 0x227e2fe86cb0ed1 0x228630686db0ed1 0x125a451c4b70a89))) (q (q (w 0x1ff429548a588c2 0x229e05f80dc8a57 0x14b2424c4331091 0x1da2454c50d04c6) (w 0x932455c5d70c76 0x2a42f941198232 0x46415e48ad8166 0x1f34348411984ea)) (q (w 0x7740e848af8d3a 0x193405485d89163 0x227e378889e9167 0x221a45ac3f71025) (w 0x2cc31e48878ace 0x2cc45948b78c6a 0x164c2dc48b38c9a 0x92c126848101ea)))))) (q (q (q (q (q (w 0x6a207ac24d0132 0x10842a1424b83ea 0x10cc3a6448189e2 0x22e60e181808b27) (w 0x1f0245dc2370459 0xa5c114822b034e 0x13542a241a78476 0x22f609680d68f83)) (q (w 0x95245fc17b0389 0x7b445f40fb81f6 0x9ec0a282bc917f 0x230e22b84769183) (w 0xb32462c14b01b9 0x55416048c7840e 0xd5e1ac83569193 0xe22465c5110ed1))) (q (q (w 0x7f416048cd86d6 0xd8c1c748cf84fe 0x232e28788ca91a3 0x15f6030857d00a5) (w 0xe74403813b01a9 0x4e404e80d68277 0x14f209cc3a10736 0x69411847d78fae)) (q (w 0x9a415d48d389fe 0x1d2e0a5874a91ab 0x235e25a84b30ed1 0x1da446cc5090a59) (w 0x236246dc1fd0dba 0x55c3b4449b8936 0xaec16188c104f2 0x2376285852e91b3)))) (q (q (q (w 0x135c1c948df87be 0x5541f484448727 0x1b7624f86dc91c3 0x238e10a818510e9) (w 0x14bc298850b0db9 0xf7c1f688da8dbb 0x111a36ec27b0dba 0x20d2472c08100fa)) (q (w 0x239e22b87cd0496 0x8fc10a818d0d39 0x1a62474c6550d16 0x21d43be819d0f9a) (w 0x1f1441e82e10d2e 0x115c348818d08d2 0x1a7447486550d3e 0x22bc0d186548d23))) (q (q (w 0x10cc27c839a90eb 0x1e4611e8790915f 0x23720d3c4ff034d 0x33411743e587ca) (w 0x81c102829700e6 0xebc06b40cd848a 0x10cc27c83a50736 0x4c16e82db0bd2)) (q (w 0x1d02117c32b0022 0x17a416d803309f2 0x62410a4245864a 0x13e43c183a48737) (w 0x1d061a7835106a6 0x7ce0f781f30301 0x1e0e28e85271101 0xd84269887f07b1))))) (q (q (q (q (w 0x1f1e09587c69103 0x2376275827d0a8d 0x11da3a1c6430e85 0x115c0c7818705b6) (w 0x6c404681b291d3 0x6c61fb87e8811b 0x362475c1a50459 0x1140db40d98262)) (q (w 0xd4c1a885568263 0x23b614782c6836f 0x23be01880350369 0xb62478c1ef0389) (w 0x1ada479c3890156 0x80435748f58402 0x23e610086b091ef 0x22da47dc3db0a75))) (q (q (w 0x18d40548215030a 0x23fe28e825491fb 0x24062e780a90c95 0x240e0c2818b0b99) (w 0x8a40da8045052d 0x28c06c404591de 0x36625087bc8147 0x23be01980350459)) (q (w 0x2402482c37709cd 0x150a480c64b0166 0x8c17849078a0e 0x8b409b82289213) (w 0xdcc06983a49217 0x117c0ce8472921b 0x67c1508228921f 0x23402581b2833f)))) (q (q (q (w 0xa5c06a80728097 0x35601b82fa811b 0x14e217dc8ef0ecd 0x68c0224767894a) (w 0x1160d1877909ba 0x11410382050119 0xa3c114404589fe 0x4c61038130811b)) (q (w 0x8160d184ff1185 0x81e04280830995 0xca436488f104ad 0x1607f800f000a) (w 0xa4412b81770389 0x4c00885cc81ff 0x102400942918e06 0x126429846c987fe))) (q (q (w 0x23c6269852c8ef3 0x122488c4db04a5 0x137441d4049811e 0x1c0c0048290811f) (w 0x3ec39d82528523 0xdc17e491389b6 0x1e0e292878285fb 0x1d423ffc6950ffd)) (q (w 0x2b4436475188ba 0x22b605a88ac90db 0x1f8a486c5011219 0x19435347e38a02) (w 0xb9e22b82e68d4f 0x26a002c5270009 0x994402409b8422 0x7e01f801e8423)))))))) (q (q (q (q (q (q (q (w 0x228201fc6411155 0x8e402248058e02 0x3ce28a80f2808b 0xd5a28ac4f50e69) (w 0xd2c46b4357868a 0x133e26788808e6b 0xd92433c34910cd 0xacc36e43658692)) (q (w 0x220610188da8dbb 0x82610480670419 0x836254831f095d 0x11d218fc3e91025) (w 0x1ffa254c34f06a6 0x12be291851f0a42 0x12450c4611171 0xb4443340058016))) (q (q (w 0x1b4607e86d090cf 0x56a430c19510c1 0x8ec11543a38746 0x6040f782aa8477) (w 0x18d2455c90b0452 0x3f412a48b9816a 0x149412b45278a4e 0x151c0f1854291af)) (q (w 0x150e07e811683c7 0x60246bc1c311ad 0x6b622d8187035a 0x21e246dc36106f9) (w 0xa5423c48798822 0x23f647e865288f3 0x216c29e84a710a1 0x139423349158a3a)))) (q (q (q (w 0x1dd61418774922f 0x246629c833f0a75 0x1cda3b2c51d0ec9 0x134410d473786c6) (w 0x67c039421b8446 0x8fc3c0419f9216 0x13462b281b68447 0x157248dc2230d59)) (q (w 0x247e14a891d8aca 0x248620b84070025 0x19ea05ec4fd0179 0x1504156492386be) (w 0x249e04e85be924b 0x249a0dbc4fb036d 0x1e0410a822d0042 0x7fc2c24927846a))) (q (q (w 0x1582494c5b103f6 0x24ae1378271095e 0x1c0a496c1ff0ed1 0x143428387ff06be) (w 0xc8c1a8831906a6 0x842df435f8642 0x1384112847a925f 0x1bbc2ae81b70e82)) (q (w 0x13b438186fb0cf6 0xd4c27484eb09de 0x1dd2112c34f06a2 0x9bc15d4741841e) (w 0x24c60e282528eeb 0x24ce037859f04a9 0xd4418c83531255 0x24d613688129257))))) (q (q (q (q (w 0xf04297493787e2 0x6a60bd81a89273 0x14f249dc4210ebd 0x13ec2b0493d8a3a) (w 0x24fe1a883530a2e 0x1bcc210814b0889 0xf6c3f486eb0816 0x152621085488dd7)) (q (w 0x1fa24a0c499039d 0x2474381494387b6 0xd441a9826f0506 0xd441a980bc928b) (w 0x3fc12a40bd869e 0x13bc4918702928f 0x248e1a8835309d6 0x127c1fcc3f90a61))) (q (q (w 0xd7e1af888c9293 0x1cc24a5c49f0a61 0x223428387031256 0x22021afc35f0cf6) (w 0xaec08c852f0786 0x9a41af4119849a 0x634256846686bf 0x14a433083230632)) (q (w 0xd7e37b835f09ba 0xd7c35687e70cc1 0xf0e1fb893486bf 0x16fa26ec4a11051) (w 0x24ae05480b30f02 0x19821afc35f0ded 0x8e437d86f78fda 0x251410e49358cc2)))) (q (q (q (w 0x25361af86ff041e 0x1a543c188bf04a5 0xd7c1918319129a 0x253649a81950cf6) (w 0x88c05380af0b7d 0x2f437d494f8cc2 0x1fe410f86ef0176 0x83c4a2894f0c46)) (q (w 0x24d433d835f0dfe 0x246c0e240bd929a 0xac4038832304a6 0x19841af83190f06) (w 0x247205ec0bd0d2a 0xd7c37f835106a6 0xc643f384aa9237 0x1bea48ec6610646))) (q (q (w 0x190a49ac0bd09fa 0x14f42df86eb0152 0x88c10a891d0316 0xd7c37f8661047e) (w 0x188c49a86ef0dd7 0x136c48d8703129e 0x253c31140bd817a 0x253c37586229237)) (q (w 0x85c15783190f06 0x1bc05e854100e2 0x68c49346eb86be 0x1bac33d86fb09fe) (w 0x24bc43b46eb8cc2 0x88c1a78351121a 0x27c2df434f8cc2 0x1e0c10a818b01fe)))))) (q (q (q (q (q (w 0x8fc111834f055e 0x1c403783230632 0x1bac377835f0cc2 0x246a07fc0bd0a82) (w 0x13e410786ef0ff2 0xa6c26886950cf6 0x3fc3818517123e 0xd441a980bd04de)) (q (w 0x1c0a05ec35f0dfe 0x3fe1378277127e 0x16521a7c2030585 0x1a521a8c35106a6) (w 0x145c28e870304ee 0x1f621a9c35f0dfe 0x99c3cf44d182aa 0x19ea2cac9330402))) (q (q (w 0x1bfc15c82bf01fe 0x97410080ff86be 0x165215cc6430d2a 0x1bcc0a782b90f06) (w 0xc6420a840b0c86 0xae61af86ff0d5a 0x55415fc0ad0c45 0x99c32184110de6)) (q (w 0x24cc13782bb0582 0xd7c37f83190f06 0xaea2cac6ad0402 0xaea1a9c6ad06a6) (w 0x13fc37b45bf84e2 0x1bc2a082ab0df6 0x24ac20c42ab80e2 0xaac38181b70ac6)))) (q (q (q (w 0xd4c2df867b046a 0x165434a820104b6 0x198419083190572 0xd7c37f80bd0d5a) (w 0x55415f86428573 0x6dc2b186f3029e 0xaac07f87030a2e 0x1bfc100824904b6)) (q (w 0x1ab4330823506be 0x8540c684aa81ff 0x1a543c1853d036f 0xc8c18c823501fe) (w 0xaae1af86ff0cc2 0x19841918319036d 0x22fc25486fa836f 0xc8c2a082ad04a6))) (q (q (w 0xc643c1807100de 0xd44377406f86be 0xb0406e826f0186 0x1c0c2b186f302aa) (w 0x1ab433d820100de 0xd7c37f83190f06 0x19840db82430c46 0xc643c1853d0a76)) (q (w 0x1be155835f0dfe 0x19ec03787e50d29 0x2f435682b90556 0x19ec2b280fe80df) (w 0x13ac27786950e06 0xd7c37f8923044a 0x104c3a1406f80de 0x111a038c415080a))))) (q (q (q (q (w 0x1b4205ec4450662 0x6de20180ff86e2 0x89622b885b1095 0x115c474801f0095) (w 0xaae0118388803f 0x57a15cc5231011 0x1bc039415f80de 0xafe03786be80e7)) (q (w 0x201a18cc06f0f09 0x1bc3cb432180de 0xd46037881c8647 0xa9a1a9c06f0f35) (w 0x1bc0f442a780de 0xa5e037829683d3 0x42009c06f0025 0x1bc004401180de))) (q (q (w 0x69e03781a68013 0x8ba09dc06f0275 0x1bc066422f80de 0xd7e03787c6819b) (w 0x157a254c06f0d91 0x1bc022455f80de 0x67e037819e808b 0x952037c06f1241)) (q (w 0xf2c2ab45958146 0x1c8420886508b7f 0x1c1c20886448c47 0xcc01a82268c87) (w 0xcc01b83a08cc3 0x1a5629184e68cf7 0x1762356c45b09cd 0x1afe00880130012)))) (q (q (q (w 0xcac008801305b1 0xbbe17782ed0d93 0x4400480130029 0x1bbe1b584e68dd7) (w 0x2400880130bd1 0x4416d874c8de7 0x10241d384a90012 0xdce1b984e68953)) (q (w 0x1baa37bc2a30461 0x115c27346fb8826 0x101c20b88508dff 0xbe442084768e07) (w 0xffc254474d875a 0x11f623e87688953 0x1ca3c1c43b0ac1 0x69423b40438086))) (q (q (w 0x1e5e41884ca8f0b 0x173a117c009045d 0x1e6e00480110026 0x7f613c81fd0575) (w 0x3ea3cfc0110c39 0x68c06647c78a46 0x24009879e819b 0x8e01184688f3f)) (q (w 0xff2209c4130f3d 0x1e12403c0ab016e 0x614455478588be 0x207611a81a308be) (w 0x22ea07ac89701e9 0x2bc0748015034a 0x14e2418c4ff014e 0x51422248418a3a))))))) (q (q (q (q (q (q (w 0x212e27f88ea828b 0x204a428c31f0c9d 0x20542fc489784d6 0x20fa455c02b005e) (w 0x2bc1fe483f868e 0x23bc475c51d014e 0x21bc347491b846e 0x246c05380af0ba2)) (q (w 0x2144322491d84de 0x22d2428c2bd029e 0x212c48e48b584d6 0x3a411b84ff0456) (w 0x196c1358850923b 0x29c05780b10ba2 0x13fc115826f1096 0x2146056891d046e))) (q (q (w 0x152638b85490e19 0x20c433780e910a1 0x29c05785f69063 0x214611b80d11096) (w 0x9bc48d884d0d15 0x8dc27f822b1096 0x214435880e9123b 0x214641886b30d76)) (q (w 0x18e442889370d71 0x20c435986bb015a 0xb7c0fb84729063 0x68c07488ba90a3) (w 0x94a418c4ff1062 0x10a48fc23102f6 0x15bc29d40438062 0xac01783949243)))) (q (q (q (w 0x1b1c210838e9247 0x1112493c2d305aa 0x562495c80b056a 0x11142218865010a) (w 0xfa449541e383c6 0x5d448d4865863e 0x99c323491b9176 0x854074891a9257)) (q (w 0x9a438b491b846e 0x24ce056864e925f 0x24d605680b10c89 0x78a49fc8310cd5) (w 0x1942083c445020e 0x78e1b180ad109e 0x21fc1d249458e32 0x1a7a43fc36109a6))) (q (q (w 0x141c28987291236 0xb7248dc26f0a8e 0x106c1d2890d015e 0x23bc11582fd1236) (w 0x20c428083b10f0e 0xee248dc93f047a 0x253648d83b98162 0x2bc2e8875f0be5)) (q (w 0x253e11e8781014e 0x21963af88650c9d 0x253e1db80ad129d 0x1e0405380af0bd1) (w 0x253c2108951847a 0x3a44a6893f1236 0xfac43f837c9237 0xbf413780ad0c72))))) (q (q (q (q (w 0xeac1d8822b0d5e 0x20c449f823d0a02 0x2b4427863890ff 0xee41db86af06c6) (w 0x3a448d887f0d62 0x20c0fd83a281d3 0x5243fc2bd0576 0x85448dc1850316)) (q (w 0x24fc11e894d814e 0x2bc2e640e981d2 0x1d7c20d890d129f 0x1c3c17e80ad0ca2) (w 0x3441d583b10f0e 0xeae390823d0a02 0xee41db81e30e1d 0x1aec1d587190e42))) (q (q (w 0x3a60748831127e 0x111a0f1c3db1241 0x9a418f43ab810e 0xe7e46d839e8773) (w 0xb6a418c51d1241 0x13fc068813b1096 0x198c49d8664921b 0x2bc058890d0c66)) (q (w 0x19ac11b80a7015a 0xf541bb490d81d2 0x29c05782da87ab 0x13fc068813b1096) (w 0x2ec48e484b846e 0x24761b184210722 0x141c1f48107063d 0x36c1b1891d0d72)))) (q (q (q (w 0x1ddc21085e50d56 0x243435b884b0d62 0x4ea083c66701d2 0xd841c7413b81a2) (w 0x179622c8496863f 0x1dde391823d0efd 0x62c16d484b820e 0x212c15f8791030a)) (q (w 0x1e1a15fc107014e 0xf411e85e901ce 0x67c426869e81cf 0x9bc11e85d90336) (w 0xf401880e70646 0xbf409d871d0082 0x41c11e82bf008e 0x23a073c0a701d2))) (q (q (w 0x23e023803d031a 0x1c8a09dc7810bb1 0x41c15f80e7011e 0x1cc40e8850811f) (w 0x22ec485819f0196 0x23c27f81a30646 0xc401e80410162 0xf6083823d057e)) (q (w 0x251428080d1073d 0x19441f5875f0836 0x1aec0748721015a 0x2c401e870f007a) (w 0x9f413b8670807b 0x3460c8863c811f 0x39e0c881890b89 0x3a6258819508e9)))))) (q (q (q (q (q (w 0x92a083c0830755 0x5d623b847102ea 0x19b20cdc2690d0d 0x624068419f8772) (w 0xac016821a81a3 0xb613382bc8057 0x18cc0a7865304fa 0x199c32b80ad007a)) (q (w 0xbf620286fa857f 0xb02191c0ad0c69 0x15a1cfc15703fe 0x2b431943ab80ca) (w 0x4ce09981008bb3 0x31e1b18367018d 0x13342a385110e69 0x1cd4465854486cf))) (q (q (w 0x1e1e0a7802c8df7 0x1e460a7826b0579 0x4ce129813304ad 0x1e0405780a70c79) (w 0xf415f881d8486 0xd2c1a484cc807b 0x163c0f085889097 0xdf426980c70a8a)) (q (w 0xfac2e840c79096 0x135c3c080a706fa 0x11222c7c243015e 0x55e0ab82c1010e) (w 0x87a0a2c4230289 0x163a063c21d018e 0x55c063458f815a 0x31e13e802b028a)))) (q (q (q (w 0x2b42e8818b0429 0x90c0a2c0a70f02 0x163c06383eb02af 0x1cbc01e82bf01b6) (w 0x1b1415f403d857e 0x232a01ec0b1007a 0x90c4a6458f83c2 0xf601e82bf109b)) (q (w 0x19ba15fc0a7129d 0x1e0415f4851807a 0xf442882bf8486 0x230449488d8807b) (w 0x144420f854690a3 0x134c2878866883f 0x42bd803a9177 0x13fc0d1875a8077))) (q (q (w 0x230621187348af7 0xb0437d84230991 0x208420c44c9919e 0x150e20385428df7) (w 0x1bee29d89190df5 0x24b2410c8e501c1 0x23042a348cb8936 0x147429d48c18a8a)) (q (w 0x2396253853c91b3 0x18ac30f84571069 0x151431384b10c5a 0x242e1be84d306c6) (w 0x24641e888270f3d 0x147447f85390a76 0xf4613782770c2e 0x14ec282839f1181))))) (q (q (q (q (w 0x242c1ed83e707ba 0x174c30d856f07a2 0x21b21cfc03d0c52 0x101c07f43d18f02) (w 0xb0410184c881ff 0x163406480dc8407 0x211c21083590b0e 0x9f40aa84450892)) (q (w 0x80416043598502 0xe7c264c15507bb 0x163406487da9183 0x211c140827d0b0e) (w 0x554222842107c6 0x32404080e28193 0x23040aa80290892 0x6e44a040c9873e))) (q (q (w 0x161e28e82530a7a 0x238a00cc0190af9 0x163632a857d846a 0x38c00c85870d21) (w 0x9fc140827704de 0xf8c1f383eb07b6 0x20f2423c1550586 0x1dc2c3808f0b1a)) (q (w 0x554161884701c6 0x161e1ed827704de 0x14f40dc849903a5 0x18da0e9c51d04a6) (w 0x640e9808f0b1a 0x161c15981ff01c6 0x9dc137815507c6 0xfac1ed827f0502)))) (q (q (q (w 0x55401480c907ce 0x22fa00cc8c1073e 0xf243fe40c98926 0x74e269850f0a22) (w 0x9fe11a87811129 0x9f41ee42818cce 0x163c26642b38d02 0x134c45d821d0666)) (q (w 0x135c43343c989aa 0xd940f084b7043a 0x7861e485450a8e 0xace15981510282) (w 0x14a4140868104fa 0xe7c2fe86cb0de2 0x27c48d42818032 0x23fc3408235042a))) (q (q (w 0xaf4333826f04fa 0x5243f0869b04ce 0x6600c839f0502 0x18ba140c41711c9) (w 0x6e4129439f8772 0x640cf43c9839e 0x12de264839e833f 0x1f6a2c3c0b30cb5)) (q (w 0x8d4280822b0176 0x85401089128b1b 0x2ec432822b0f42 0x163438b85490842) (w 0x182c34386a1046a 0x9f413b839f0772 0x640cf84b704de 0x15041588379007a))))))))) (q (q (q (q (q (q (q (q (w 0x185411a8612833f 0x19b21cfc2b1007a 0x217a25bc687046a 0x78c1ac454981fa) (w 0x1504158865f03c7 0xd6628e81550052 0xd6411a867903c5 0x55401484b70a3a)) (q (w 0xee4421827d073e 0x78e1588541033e 0x23c1acc2350ca9 0x67c13b884303c6) (w 0xe7e2c3864e83c7 0x31e1be84d7018d 0x144c2a384410405 0xf6c1f388310c2e))) (q (q (w 0x217411a8615018e 0x188430d85d307a2 0x18bc30987870c22 0x150401e81e30772) (w 0x72c46440c78562 0x78c0638155057a 0x21842a240c7833e 0x44c46b419f8e82)) (q (w 0x78e0a885848397 0x9fa101c15106c9 0x210c00c427f916a 0x1a0411a827f0e3e) (w 0x199c2a082b104fa 0x504465427f818e 0xf8446a82bd03f6 0x1bc4134881307e6)))) (q (q (q (w 0xf431486cb0bfa 0x9fc06385410562 0x1924429802c8773 0x8d41598680805b) (w 0x1b2c2fe86f1042a 0x60c333802d020a 0x9fc1dc871f0032 0xac42a0803d0c52)) (q (w 0x13fc3f64019818e 0x31e0c680e6805b 0x39e319818b0ba1 0x94c04f81770c39) (w 0x18bc28e88ff0042 0x1494412427f8c2e 0x8416e42b38652 0xee63ae82150142))) (q (q (w 0x3621f0c3e10a5d 0x61432d40d984d2 0x85405380c687cf 0x193c054839e8883) (w 0xe8e08e83a2873f 0x1d0a2c3c41111b1 0x2464252840104ce 0x14742c385390a76)) (q (w 0x95c04f81328b1b 0x78a2c7c4ab091a 0x14043e741e38282 0x1e8613389328e87) (w 0x15142a384b506c9 0x1f3e06c866c896b 0x15ee316857b0c55 0x8f43f6c02d0e51))))) (q (q (q (q (w 0x18bc137827d0d0e 0x2bc053865a904b 0x1e8441287309063 0x1e863e780d90c5e) (w 0x9f434384b70fd9 0x1d3437347ed84de 0x1d3638b87290836 0x151c1b384d30665)) (q (w 0x1b5c30480190e9a 0x1d3616081410a96 0x1d341c580a905f5 0x2ec3e8864f0402) (w 0x1ca40d184ff045a 0x1e843f680db046a 0x229a116c7cf01b2 0x6421f81e10282))) (q (q (w 0xfd43fe41e18a96 0x170c434854706ce 0x233c06180bf0b12 0x6421f81490fa2) (w 0x8b434381e10a96 0x1b5c30487cf0fda 0x8b606c87a10dfa 0x4962a381250969)) (q (w 0x8520a6c14d0585 0x1cea13fc52904fe 0x5dc192810100da 0x29c3308215015e) (w 0x147447f823704a6 0x9bc116861305f7 0xd9e13b8655020a 0x173a13fc23504fd)))) (q (q (q (w 0xfd60578781014e 0x9bc13f823d0882 0x8b41b3827f84ee 0x110643a869e86cf) (w 0x185440e827d0ca5 0xbea1b3c27d06ce 0x216c2a442fb815a 0x19a420882550502)) (q (w 0x6425ac51d0c66 0x15261b3826f045a 0x152430b80ad0c6d 0x1f5a2a4c36704ee) (w 0x68c27f87bb11d2 0x15ec315841101f6 0x1cee28e86110c5a 0x9fe2a4827f0459))) (q (q (w 0x9fc31a80ad0c29 0x1cc413fc27d06ce 0x7b40d4436784ce 0x152627f87848353) (w 0xbf237bc4fb0ded 0x13ec34a42fd8816 0xbe017883e8d2b 0x3323a6c45708d1)) (q (w 0x13fc37f40cd89fe 0x74e28381d28dff 0x1e160fd82691195 0x18ac150885b0981) (w 0x1044309873b0af6 0x642a083670c22 0x97439842a1845a 0x15ee150861704fe)))))) (q (q (q (q (q (w 0xaf415d80830745 0x174c142854704b6 0x15ec30b85130c42 0x6421f827f0542) (w 0xa861b385d90107 0xd9c150823d0289 0x1ed410f40838106 0x1df208fc121023e)) (q (w 0x20d4234862705c2 0x18ac30f8457031a 0x147429e87bb0c5a 0x6420886130a82) (w 0x48611683670c22 0x2bc05387810ba1 0x4841b386330486 0x18da090c121015a))) (q (q (w 0x185a0a2c6350fca 0x80415d825b015a 0xd9c041827f028a 0x8b2041c4eb0242) (w 0x8c41d412189d6 0x2400983fc8047 0x29605283d4828b 0x8b627987c10ff1)) (q (w 0x89e11a88bf044d 0x147412988270d0a 0x804438808284ff 0xd9e11a87ae8543) (w 0x1984010809f064d 0x8d411382150f02 0x89e28e825311fe 0x2454249817f08c5)))) (q (q (q (w 0x140c20885270eba 0x28c05282270c6a 0xe8e28e825311fe 0x1984069802107f9) (w 0xd9c28082150f02 0x9fc29e40d3846a 0x34c31a87590822 0x9f447f84b50746)) (q (w 0x9fe28e854104de 0x7821d1c7811165 0x8d4342802b0da6 0x9fc425866b0746) (w 0x14a406d83790542 0x48427580830032 0x78610088708057 0xb213fc3ad0b91))) (q (q (w 0x245434143a3846a 0x18d4208852707ab 0x9bc13e84b50746 0xac09084eb0032) (w 0x74c092402b8542 0x6421f81210a52 0x20c275854b1096 0x496041885705a2)) (q (w 0x1f62015c2a10056 0x10443e941d384ce 0x14a406d83790c66 0x13ac04180190242) (w 0x18da00cc2a10056 0x49413b808f0afa 0x6601582a10032 0x1872015c18b07cd))))) (q (q (q (q (w 0xb62047c0b70156 0x3a410d4025804a 0x23ca074c0c3045a 0xe4c3fc41258556) (w 0x67e279819e8437 0x16e210dc0c30435 0xd9a116c4a3093a 0x83c3fc42a18176)) (q (w 0xe4e246825686cf 0xf9e272845f0249 0xaac1c482e50d91 0x1a5c17d867c8557) (w 0x9f43d080190c4a 0x1872172c26f04ee 0x852231c00b0006 0x14643cd40e781ce))) (q (q (w 0xb941338730896b 0x1914056862485cb 0xb9600c82e50a03 0xe4a281c2690f59) (w 0x7cc15643938a4a 0x6660cc818083e7 0x6f610981bd0f6d 0x252a109c50b07c1)) (q (w 0xb4c2d843e187e6 0x30c21488150b82 0xfce00c827b0cee 0x14a2a3c491117d) (w 0x760e881cd003a 0xddc408817f09cd 0x149c07d855904a6 0xcb444540538a46)))) (q (q (q (w 0x10cc2b08491045e 0x17e43b441cd89f2 0x3e40e6422f8d8e 0x8bc293825504a6) (w 0xf8444f803f100a 0x85c13c82130936 0x5040a4826f0032 0x7363ec815502a2)) (q (w 0x16e42c084a10039 0xb44109849b0a97 0x12444088013065a 0x94c0dc84330ac2) (w 0x152a2bdc4f90a4e 0x15f6109849b07c2 0x94c0dc857b0d96 0x2cc2f4457b84de))) (q (q (w 0x19fc05184fb123e 0x95406d80fb0af6 0x18ec2be457b84de 0x5540a881490af6) (w 0x6e40e687d9056e 0x15f20e6c26f04a6 0x94c0dc81cd0db6 0x5440a4826f0032)) (q (w 0x152a0e6c7d9056e 0xf8424d82130cea 0x71405983268af7 0x15ec41584fb123e) (w 0x36c1c580a304a6 0x152a2bdc25501f6 0x52400c857b0c76 0xf8424d821302a2))))))) (q (q (q (q (q (q (w 0x15ec36d854a8af7 0x84c0a881490032 0x75c0ee83e10936 0x126c1f083f3051a) (w 0xe2c27688ab0426 0x9241378019039a 0xadc0aa81510282 0x141444641cd8fb2)) (q (w 0x1320e6c1cd03af 0x1362278097075a 0x20ac0eec0b307f9 0x9a40e643f3916e) (w 0xf4e1e9876c839b 0x132a2a5c4ed11a1 0xd2c1a282010942 0x22743b441cd839a))) (q (q (w 0x84c24d83e10402 0x178429485030697 0x9e413d868d0d26 0x2272265c1cd0ce2) (w 0x132a2bdc7691102 0x126c2bd44cb8f92 0x106c2b8855a8afb 0x46c28187d88b03)) (q (w 0x8aa2ecc1cd0a52 0x10a443e80bb06b2 0x126c1f085b10b82 0x6422086990426) (w 0x10fc346869309f6 0x73429485d90a06 0x23821acc4cb04de 0xac41ac869b0b02)))) (q (q (q (w 0x13ec0e6852904de 0xd2a1acc7c90996 0x97c36d87010c1a 0x9cc13a80190d46) (w 0x73400c83590d46 0x734294850303ae 0x75e376822e839b 0x8be28585090af5)) (q (w 0x48e091812710f9 0x22aa13ac11b10e5 0x148c350434b8716 0x100437943598a2e) (w 0x17f40aa80288997 0x15ee21386f08a13 0x7c425f827f0dcd 0x13e42b082530922))) (q (q (w 0x10cc06d82550eb2 0x7341ac87a70ac6 0x1234265427f84de 0x246429c853b04a6) (w 0x19b2246c7170ac6 0x12440f884bf0746 0x158c2b084cb84a6 0x13e43d3843304fe)) (q (w 0x7341ac826f091a 0x734268871e84ff 0xcb400e458184fe 0x44c0e180131002) (w 0x15fc2ff81b903ba 0x1f1c293827903c6 0x214c37885fd0d02 0x5240a88155056e))))) (q (q (q (q (w 0x160447f82530fb2 0x7341ac826f09f2 0x23e4161401d84fe 0x1c440aa82b10373) (w 0x7613f801d0aff 0x16063ec81550ccd 0xd6413785c181a6 0x199213fc27f039a)) (q (w 0x1c5c47f80a3044e 0x9bc06d801d04fe 0x134434d401d839a 0x7435086990f52) (w 0x760e6835904de 0xe7a07fc43901fd 0x52433682350faa 0x13e4343826f0fb2))) (q (q (w 0x7413881cd0e2e 0x10e6008814484ff 0x1ea42ecc4d10d01 0x9c42e080190f3a) (w 0x9bc00c879d0f52 0x21e200ec27f003a 0x642bf85c18ac6 0x191c0a481b88aff)) (q (w 0xac413f801d0afe 0x30c3ed871e803b 0x3720dcc1cd0d0e 0x10fc43e87d10406) (w 0x9ec13c86090372 0x6e60e686870186 0x5f60be800f1209 0x85c05d84b70455)))) (q (q (q (w 0x9fe26586a08407 0xd921a7c151069d 0x1582139c1cd04e6 0x9bc139835904fe) (w 0x106c0e684fb0c12 0x1f4443e84d1069e 0x6e427d81230406 0x6e600e81cd04de)) (q (w 0x14ec29c84870e05 0x9fe19584388407 0x19dc1acc7ef0c69 0x1e74137855b0836) (w 0x12fa21cc01910f2 0x1574129849103e2 0x19dc3e8841b0c6e 0x13dc1ac82710186))) (q (q (w 0x1e7413788790872 0x1d7c31a43598032 0x643ce86810406 0x156c2ac841b0cee) (w 0x10e600c879d04de 0x18d420d82030ab9 0x55447d884f088a 0x643ce83630d02)) (q (w 0x1a6c42786368407 0x1e741b183790df6 0x1ee43ff44cb8032 0x106c2ae8487097e) (w 0x246429c840710fa 0x9c406184cb0a76 0xd6421c84f70406 0x80e00c879d04de)))))) (q (q (q (q (q (w 0x7c43ae817f0389 0x23fc12980a50922 0x10e642987d886b3 0x30c33b87db06c9) (w 0x22ac09181cd04f2 0x1764276834f0716 0x80c2b18439020a 0xd96243827e8407)) (q (w 0x2ec11582350b01 0x9cc34d44cb84de 0x106c2b0835909a2 0x22ac1a784cb10fa) (w 0xde408285c10246 0x13ec276879d0716 0x9ce101826f0032 0xf3c48c83650a71))) (q (q (w 0x18ca1b2c5590a76 0x2ec11582350fde 0x158c2ad841b10fa 0x10e400c84fb0f3a) (w 0x6e4137820304e6 0x6c1bf401d803a 0x19b2101c0e30373 0x80c000427381a6)) (q (w 0xd840dc87fa8003 0x5fc03984e700ea 0x374071816f0382 0x94c12a80f9073e) (w 0x1a1c13882790d42 0x1b5c37e860b04de 0x9bc1398105039a 0x7427c82b5039a)))) (q (q (q (w 0x193a0dcc1cd0e2e 0x7340dc820384ce 0x148c28141b9803a 0x6e600e81b904e7) (w 0xf3e0e687f30d0d 0x29411880c90d29 0x13ec12982550146 0xde406d83cf0a06)) (q (w 0x741c582b504de 0x32600e82730372 0x1234323825d0d31 0x1e742b187a910f2) (w 0x9fc140871a8373 0x8c62ff81dd0386 0x1d741cc847b0e45 0x71403581dc8733))) (q (q (w 0x22fc1cc81dd82fe 0x14f4413827f0502 0x158420d844507b6 0xe6612985270f8e) (w 0x1d42c282d10001 0x5bc404807306c2 0x7c425f8811001a 0x26c1cc80018922)) (q (w 0x94c47f80f901da 0x94c29387c70462 0x26c00085610876 0x9e413d85090af6) (w 0x742938253056a 0x1e7447f80f901da 0x6064826f0032 0x23fc293811307a9))))) (q (q (q (q (w 0x6e4000823184de 0x9bc0e6801d0192 0x600e86910032 0x427c84f70e29) (w 0x37405d891e8003 0x13ec10b810507e6 0x32415a879d0f8e 0x9bc00e80010032)) (q (w 0xd661ac87828733 0x41cc84410d31 0x11c2000c01d04b6 0xbe43e684570a8e) (w 0x99c326863f0c96 0x9bc00c879d04a6 0x1dc36c439989f2 0x41cc40778856))) (q (q (w 0x1d7a1ccc01d0192 0x38c084885d00ee 0x191c13c827b07d6 0x17e437687110cfe) (w 0xad447f80ed0732 0x640e681b90002 0x1a44137801d0192 0x9c431a4077803a)) (q (w 0x400e807704ba 0x426133864880ef 0x643ce80d30c65 0x4133826f0192) (w 0x744958077003a 0x96c34d40018002 0x3e4293835880ef 0xe2c2e0869111fe)))) (q (q (q (w 0x96c1bc826f0f3a 0x7406480010032 0x3243f982308373 0x13ec00e82b50002) (w 0x1fcc33842318372 0x7400082b50462 0x1a12118c1b909f6 0x13ec27b823104e2)) (q (w 0x250c29d41b98372 0x1e7408482318ac6 0x1fcc31a41098032 0x7b424981c484bb) (w 0x13ec37b8695123e 0x94c05180a504ba 0xde406d863711fe 0x213c1c580190f3a))) (q (q (w 0x9bc15a810906c6 0x400e81b904b6 0x209c14840018192 0x246429c8401003b) (w 0x1cb43ce826f0a76 0x1a2413886a3039a 0x14e2064c0190002 0x1bec07e8919003a)) (q (w 0x9bc1bc80c911fe 0x1a8c0e6872d0f3a 0x64000868904e2 0x326069866e803b) (w 0x1cb43ce801d0e32 0x64000826f039a 0x4260a4810a803b 0xf6c08481130ca1)))))))) (q (q (q (q (q (q (q (w 0x1a8c47f893d01da 0x1cb4137868904e2 0x4260008019039a 0x19ba0dcc6230a79) (w 0x9bc0dc87d10542 0x1c640e6872d0f3a 0x42608480010032 0x4240f6c43f0add)) (q (w 0x42600e82b10002 0x200a12ec2670371 0x9c435188ff0226 0x734396826f0d12) (w 0x72150c0010032 0x42412e843f0b7a 0x40e6872d0f3a 0xa04393401d8032))) (q (q (w 0x1a8c29388270522 0x426137868904e2 0x9bc064825d8ca2 0x1cb400e87190f3a) (w 0x1fbc0008019039a 0x1cb43ce8108856b 0x4260008019039a 0x4221acc25b0d45)) (q (w 0x1c643ce826f0192 0x734000872d003a 0x6400088030032 0xcbc23e401d856a) (w 0xa440ed841d010e 0xb0c40d84450892 0x5541ed8417080e 0x1c0430681b90a7a)))) (q (q (q (w 0x734396879d0db6 0x400c86510246 0x240c10a401d803a 0x32633782350152) (w 0x1e74328801d04ba 0x400c81cd0e5a 0xa8429e401d8fde 0x4396879d0212)) (q (w 0x42600e8019039a 0x194408480c90ca1 0x7413380010032 0x177200ec7310003) (w 0x852084c8ef046a 0x12dc33680a90056 0x48e2e184288057 0x86a097c12f0551))) (q (q (w 0xeb441641b989ea 0x7a404581b4839b 0x11441ae83bc8117 0x9a430541b588a6) (w 0x86e05284e683d3 0x1b9a12ec4890726 0x57c424829184d2 0xa863d382a503d2)) (q (w 0x2a412788a5064d 0x9fc08b825d0166 0x10bc2aa835b0112 0xa940af84510daa) (w 0x19dc0cd425d854e 0xd74229841b125e 0x57c153825d077a 0x14c0f482a50546))))) (q (q (q (q (w 0xa8400e837901b6 0x44c12b4053803a 0x9fc21985570922 0x24ba12ec403081e) (w 0x14c12e83db0fd2 0xbcc1a14053803a 0xe5c461825d841a 0xd6c02a82b9089e)) (q (w 0x1cc13f84bf000e 0x3e4248881102be 0x9542b081f10a8e 0xa8621981b704a6) (w 0x25a154c36109cd 0x116c0d681810356 0xff40c2878104ba 0x45c05980a9049e))) (q (q (w 0x8320d5c35b00aa 0x70c230849708d2 0x2a417883fd030a 0x6ac13f81ad8166) (w 0xa942a882a702be 0x93e21981b70542 0xa9412981f10ac1 0xa9c2c5807283e3)) (q (w 0x93c0f8815f039a 0x124c0ee424f8866 0x94c293837709ce 0x3f40a240fb81f6) (w 0x22408b80a9035a 0x2261de81ab089e 0xb8422d820d0685 0x2943be83fd09ce)))) (q (q (q (w 0x15408b80b30152 0x9a4392405586f2 0x9fc25686d1122e 0x1544044835d00aa) (w 0xa940af80db0aa6 0x93c49780fb054e 0xff40c2805306f2 0x740f480a90166)) (q (w 0xca40be88a080ab 0x2a41fe818500aa 0x14c0f4824f0166 0xff2029c379003a) (w 0x2cc054811311ae 0x103c201827f00ab 0x740f480530113 0x3ee134839e80a7))) (q (q (w 0x15740e181c1097d 0x6d20bec4f704a6 0x5f415282a702be 0x6c01d417d89f2) (w 0xb4c06f877d00ea 0x7040dc809b00e6 0x1e3412980ed01f2 0x106c0b7817d0a9e)) (q (w 0x36c1a5883301f6 0x13a4082800106f2 0x13e449780c303d2 0x7427d819b003a) (w 0x3ec46b80128077 0x103c20181050226 0xee00e80530076 0x9fc039835b0099)))))) (q (q (q (q (q (w 0x70c07c81110412 0x57c0db825304aa 0x72026c43303e2 0x13415381cd0522) (w 0x36c21981f102be 0x2cc05483fd0562 0x2412026c01d03d2 0x14e129852702fe)) (q (w 0x5dc0bc821b04ad 0x14c1518247042a 0x2cc05483fd009a 0x7a41bc82b101b6) (w 0x740f48089003a 0x153c089817c809b 0x106c0bb891104ae 0x66c10a883301f6))) (q (q (w 0x13e427d892f048e 0x36c0f4804d09d2 0x41400e83790562 0x7ec3fd403b8076) (w 0x38c168837f0036 0x42bd82c10fb6 0x13600e87ab02aa 0xd5422380c30855)) (q (w 0x44408785c7012e 0x94c12b8579054e 0x139c10e817f03b2 0xe4026836109ae) (w 0x21740fc807f017e 0x15ec16087db01c6 0x8d40cd84ef0a12 0x6407d816f0f02)))) (q (q (q (w 0x5540f481050002 0xaa01cc01d0f56 0x854123821704d2 0xac406d825302ee) (w 0xae00e810501f6 0x85402681790551 0xa9c123819b00ea 0x3ec0b7802b0546)) (q (w 0x7a408282b101b6 0x1f6a015c039003a 0x13ec497819b0186 0x743d5802b09f2) (w 0xae00e85030076 0x80c01cc2690039 0x74139801d0056 0xee00083dc8057))) (q (q (w 0x17fc20b80550dd5 0xa0442d86ea809b 0x13e402640538e36 0x14c1ed87e90e22) (w 0x5ec3ad871c809b 0x153c2a888950956 0x149c29d893d04ae 0xc74194840701fa)) (q (w 0x1e742e08105009a 0x64015803b02aa 0x158c2c6864a809b 0x13401d814910a6) (w 0x89a026c02b003a 0x14e12a80d30146 0x170401d815500ed 0x13400c802b003a))))) (q (q (q (q (w 0xae00e804d107a 0xee05980a90b99 0x149c2a183ab03e5 0xa0442d845b0026) (w 0x2a401d89030e4e 0xb0409e866f0166 0x415884110402 0x6401c872d0f4a)) (q (w 0x132439040398056 0xac00c80010072 0x200c00c802b0192 0xd64015801d0032) (w 0x6015801d0032 0x6fa00ec3a70b25 0xcdc0e881d502e6 0x1284298852d045e))) (q (q (w 0x24c0b6402b8936 0xee1d388368073 0xb0c0ff86dd0e91 0xaa026c26902aa) (w 0x1cc413c81e30b3a 0x1f24015c7d90282 0x1ba4158867d11ee 0x1c3413486c30bea)) (q (w 0x151c12940558002 0x148c15185590452 0x1cf434b407789f6 0x1c34134823500ee) (w 0x8ba02ac0550002 0x9a401540778662 0x1ba415888f70f92 0xae00086c30bea)))) (q (q (q (w 0xfec14683371161 0x14b4298850b0a1a 0xd3c39881410936 0x23dc25087570fb2) (w 0x1ba42a082b1087e 0xac13486c30bea 0x1c3402a85710002 0x12fa015c0010562)) (q (w 0x139c152848f08da 0x13e429187a70aae 0x4b401c40558866 0xdac3bd803b089a) (w 0x1ca01cc3a70866 0x155c39f813703ee 0xe4254851f0f4e 0x19ec00e80b500aa))) (q (q (w 0x10cc1b5877b09f2 0x7615880db074e 0x30c2c481230721 0xe4201cc6470c82) (w 0x30c28583691272 0xe201dc647007e 0xec18884a311e2 0x235201cc5d70936)) (q (w 0xe4201dc27903f6 0xfe269850b0852 0x8b41b483c10721 0x170c01f852f0a5a) (w 0x72201fc5890af2 0x156286820f04e2 0x22610782710ff1 0x150401d80b50071))))))) (q (q (q (q (q (q (w 0x5440a08149087e 0x207c3ec81491172 0xac00e82690073 0xd1c1a48394803b) (w 0x2d4327403f807e 0x26e3ec81490127 0x26c049c2670125 0x1f6200ec01d0056)) (q (w 0x2d4429409b84d2 0x26e00e802b0136 0x17f438880c3007d 0x1ce436340a38d96) (w 0xa402682d305aa 0x220a064c15507c6 0x32405140d384f6 0x13bc069803b069e))) (q (q (w 0x1c7c04984d08147 0x76015801d0136 0x24e13782b70f2d 0x14c4049803b00ed) (w 0x128429188d50a5a 0x18dc31d85d70402 0x5240a080550c82 0x10cc27c80b50fb2)) (q (w 0xac00e82b10ae2 0xe4051401d84d2 0x74015854104d2 0x2d43ab8634803b) (w 0xac00e819b0402 0xe61198228803b 0x15612f850d0231 0x1f140c4819105b5)))) (q (q (q (w 0x24e282852e80ef 0x26e0c8818905b9 0x201410b801d0cb1 0x128c093828d0afa) (w 0x14c424d874b07c6 0x14a4014821107ca 0x5540ed83f11026 0x76135887b03fe)) (q (w 0xe441c780c5005d 0x28e0a787928053 0x2202062c319104d 0xf9415d82bd027e) (w 0x3b605a86108193 0x189207cc4050825 0x10841ca40fb8032 0x44e27e86ee821f))) (q (q (w 0x151415d84c50f79 0x139a08cc50709d6 0x9b429841238a4a 0x27c12a41378942) (w 0x54628684d88283 0x4416c82dd0711 0x57e19580130012 0x276072809d1179)) (q (w 0x25243b488810299 0x322072c49b07ca 0x7f44a480e504f6 0x3bc07881ba8193) (w 0x396289824d0f6e 0x6ca077c3f1026d 0x128435c4047808e 0x5361f4852a81e3))))) (q (q (q (q (w 0x3c435c80b50d5e 0x405a870a81e3 0x2b4316416d8d6e 0x4316416d82da) (w 0x5be05a80ad0e16 0x19320b9c2a305f5 0x743c841798fd6 0x5ee3bb866a803b)) (q (w 0x8d405b80ab0275 0x5ec316413b8cd6 0x1adc09d870b0002 0x5ee3f387228277) (w 0x157a09dc66b0276 0x5f616682c90532 0x7120bfc5690b5d 0xfac3fb419b83ca))) (q (q (w 0x4de1fb81368357 0x228a0d6c26d0f79 0x1842b9842b050e 0xcbc17185a50b06) (w 0x6ac04080bf0036 0xe0442e87fd088a 0xfac27780e301ba 0x2060a3810c80c3)) (q (w 0xa4c2cf8393128d 0x5ec335410d842a 0xfdc1328812828f 0x148c2b387a682f7) (w 0x47428a41ab852a 0x47605f80dd04ea 0x10042c784a50d7d 0x6d646c88411232)))) (q (q (q (w 0x1a7a0dbc5130ed5 0x1adc09d86850fca 0x5bc32641bb828e 0x32613580c882df) (w 0x51c0dfc16f0d6d 0x1be436986050192 0x51c35b813b0d0a 0x5b60a3816c8393)) (q (w 0x1adc0b682670c99 0x10540bc41cd828e 0x102c38e81470d6e 0xb0a0bcc1c90e52) (w 0x7340a386b711ea 0x7440a7816e83a3 0xaea0b7c1470d6e 0x158c395827d11ea))) (q (q (w 0x5e446c816f0e3a 0x51c35b813b0d0a 0x7340dd81c90e52 0x5b42b181b48277) (w 0x6ec0e487290a3a 0x4ec38580190e56 0x6fa09dc1470d6e 0x4ec38e81d1029e)) (q (w 0x94a09dc1470d6e 0xf4c12a4147851e 0x2044129400f801e 0x148c2ac855b001e) (w 0x53e27e813a801f 0x1d4c12988270389 0x161a0b6c06b001a 0x642f9416f8ad2)))))) (q (q (q (q (q (w 0x34001800b02f3 0x6ee27f813a836b 0x2d42e841bf8bbe 0x73605a87728393) (w 0x4262ef81bf0211 0x17ac2f880270191 0x1fa41ce85fa837f 0x17443af83eb0836)) (q (w 0xdc01985f7015a 0xc05885f3002a 0x11120e8c00d0016 0xdc01987e91046) (w 0x4f40b185d107d6 0xcc0e8824101d6 0x2c42f980150062 0x58e006800b0006))) (q (q (w 0x74633b80c30fb9 0xc840ecc5650a75 0xdc01984df09c6 0x22b42e841dd80d2) (w 0x2c3fa81d103c7 0x746084800d0006 0x34267826f04b1 0x6dc2f1832909b6)) (q (w 0x18c035810909de 0x53c3b041e980d2 0x19ea0f8c0370066 0x179c30581dd029e) (w 0x7c42f9800107d2 0x34001800b002a 0x7442fd41dd87b6 0xc005801503ba)))) (q (q (q (w 0x746006816308c6 0x2c3fa87e903c5 0x776084800d0006 0x1d8409c88db0be5) (w 0x3400180330016 0x7c60848217006e 0x10f41be83cb03d1 0x13e4456860f026a)) (q (w 0x11140a581f10ba2 0x7742fd839d0836 0x5403480370066 0x58c23180030016) (w 0x208209ac1d1001a 0x1fd40f1415382a6 0x541c583bb06f2 0x118c09a80030016))) (q (q (w 0x82a0b1c109001a 0xb240358063047e 0x1f3430341d18596 0x58c2fd80350c06) (w 0x4d41d485ee806b 0xe920b1c1630bf6 0xd41df41dd89f2 0x76201ac163026a)) (q (w 0xc00585cd0f3a 0x11cc09d4163801a 0x7a6058803483c7 0x342e880ad0069) (w 0x17ea0f8c0030016 0xcc1b0836303ba 0xec42f741dd806e 0xd409a87e90bf6))))) (w 0x7a42f981f107d6 0x34001800b002a 0x6b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(2,14698373267),(4,128657491853445),(7,9445881518896952336540),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(12,8523522113),(14,563003284097572889),(15,4990044760014843469300282594361490),(17,1031448573710500004),(18,887299847174111366),(20,35666780058375669298872336),(21,9408974501257543163929),(22,1040435979876753577),(23,39035750039568),(26,1835143),(28,1107991623957405862),(29,68723839262767),(30,1144037463540572278),(31,1405117108298949991719457949668695870227480582),(33,905319193217540233),(34,69823399088026170202333318),(35,7416419872882549883033),(36,941344691298836612),(37,60453080143750191348121732),(38,309514329150460072294183280646),(41,76473782318448895895871640),(42,2535494342074613157980039253737478),(48,16118633946591402169830185374566260742),(55,1139539363417579677),(56,1139539363417989148),(57,95668115996806),(59,8523427203479959560338),(64,3394471141484796190732),(65,69824693149720),(68,391848905669009433),(69,57732997049617275503648902),(70,9076667381809868628134),(71,117108861239320),(73,137997098647612),(77,1031440324218732678),(78,12215132311),(81,53330676416541),(82,117661972979867),(94,53332622811168),(98,8744815142966182150278),(99,15369281682),(100,37781809852305973625200646),(102,69822587350213336656715910),(104,1031424381300129846),(105,292766964819157017),(106,14362935495),(107,819742003801809042),(108,8523849793),(114,1416203499172562525479739253125877114704281604),(115,828751402348199964),(116,69822771565403009414783001),(118,117108189134872),(119,8389402653),(120,1135012669750517824),(121,50033483800605),(122,1360493835177742709519972781489244339184042007),(124,9335106465120168116248),(125,954846692409614360),(127,9408979008708549238941),(131,53332622581777),(132,1105974),(134,75566608478006895086887096),(135,4686004472810408820758),(137,1126026915603996885),(140,572025876515373116),(142,47832447049753),(143,4686004453566807531547),(144,138546988621889),(145,1108014716117729467),(146,8117540287063797284998),(151,7084410014100092207265),(152,7416460413525734752401),(153,9224353924389289558162),(155,8389304349),(156,74356907868128918665347224),(157,230),(160,137451705688211),(162,75566940577960761782059142),(163,1126006022265561258),(166,68726725288021),(167,2023639),(168,4612217497064990793778),(169,436900842579345425),(171,11342651420),(172,1582186419313723367543556622385158),(175,8634067138275356352716),(177,1139531664956907646),(182,76473782422033336861171847),(183,1139534413736403101),(185,1148557005751247001),(186,74357461319984127709348005),(188,7822149150665692143681),(189,572025877857525789),(190,77378373727311667160940678),(191,1139548159779446977),(203,161631296610338),(204,8338716544721338269859),(205,128654740119714),(207,609136323132990185628972310583),(211,8523265057397478129798),(212,100067035119783),(213,1148541614467588283),(214,69827377856541),(216,68725315903517),(218,116557293281345),(219,572022030170808375),(220,391851654649405465),(221,2023607),(222,571991241563529251),(223,608054673534279709),(228,959355790870741020),(229,1058467421017628829),(230,783713207118331988),(232,1153027620230922375),(233,4362338333),(235,529870376669163829950157144080),(236,1148557009979408577),(238,1148539959830552659),(240,4362313753),(241,135255903977638),(245,1076457628526428294),(246,141304291393633),(258,1040457421293019305),(259,60480387555345),(264,68725986779165),(265,68725584339004),(273,12953395363),(274,76776124706042766922842310),(275,9334908288042853015702),(278,15053106174029839581250),(280,9408979025751649738837),(285,9076667383459068715158),(290,77077212341178725563400278),(293,1076460377775333538),(314,4228112409),(319,1126035162478100684),(322,69826907693103),(331,869299743725060230),(341,70730277996751719241498825),(345,8670825501387631329426),(351,139649319379070),(359,89070240825411),(364,887298196832829572),(365,109412279795844),(366,950348591616016516),(367,1022406185653944452),(369,178125984538628),(370,116556755902488),(371,1062976521022054601),(373,1031448572972007557),(375,1053968221517553861),(379,2670663),(381,1139515171880231065),(382,1139539363417989216),(395,14942340130748496445506),(396,869299743993495686),(397,923326993851793540),(399,950324398870159430),(401,100065826226204),(402,986377388634980484),(403,1058434982672908420),(409,5704925261),(422,114912656949392),(424,628931877675074408737221099578),(425,1148524020670529670),(427,262472608100405034160608231430),(431,797232802361991302),(434,9445881522749270048958),(435,391847256401567769),(441,1126035161941205139),(442,1126035161941237907),(457,130307900006554),(461,15369437347),(462,999917878962077846),(463,138549337751580),(465,127006345191593),(476,76473634906625892871848070),(481,69827377668125),(484,75564874330894840216453132),(488,101166412439576),(489,122606016749714),(496,68725181620284),(498,68725584134173),(499,8523418200130002264198),(506,125356674982041),(508,563009332217085981),(510,9224480011433349791876),(527,572022030372397118),(531,53331616079897),(532,12913288357932669026334),(561,89070643503128),(570,130857387475110),(572,140200686084266),(576,572024230268117079),(589,8389484604),(599,140204578537530),(602,1139548709736628428),(604,1648386740300103726),(608,139654017663150),(614,69826371108926),(616,53330676514841),(622,8523849820),(640,116553869918232),(659,120409275457693),(673,9335038892430503157900),(676,127006882062499),(677,51682885673030),(687,869292046204256390),(698,1031434826929193113),(699,14794766178158820032578),(700,15089787958356128956422),(702,170156138857637947955733513027214574297094),(706,14462598659850004201478),(712,3219739),(714,9224335911641188335767),(717,3350823),(720,3350847),(721,89070240825351),(723,3252549),(725,3252551),(728,14499618272979467206722),(729,14610298737421724516418),(730,572024230805069886),(731,89070240825423),(732,15053020595190753755202),(733,8523358267),(735,77380661420849021799080155),(738,92369849565316),(740,8523395679932774949014),(742,1144003375592931454),(743,125355198398596),(744,729668911339962396),(753,837765198806908986),(754,9224444023324234522794),(756,963859390498111574),(758,141303285129407),(761,954852191243370580),(763,864780198695960640),(782,729666712316706840),(798,819744202422255670),(801,9335047913369357680668),(813,1134996176338190460),(827,423386199433338905),(829,1108004270019068039),(839,837758600931737658),(840,12482748474),(842,1148542163887808695),(851,137451504148639),(854,1126035162142490787),(864,1053962173800874068),(866,116559575195732),(870,67103352950441143751065734),(895,1126026915805282487),(919,105564458917952),(921,8449599696438547857609),(922,314470320990737138909272211462),(923,4353823461296977666073),(924,391858252256043033),(927,864796144299327633),(928,69822948237350),(929,968375087236694169),(930,8412670153102609055896),(931,125355601207443),(934,127008962543780),(935,75566055071195379099230367),(936,140203505017030),(937,1139548160517644445),(938,9076798002144061595798),(939,292766964349378585),(940,100065961246871),(941,1108016365720871078),(942,1139545960823275707),(945,140204713017537),(946,1153060607123480733),(947,1153060609606901989),(951,69822948237334),(952,12416393280),(953,954858789118541908),(954,105007723020336),(956,130300517253180),(958,5839167556),(959,15369437353),(960,12349415587),(962,2535524053240387856300673834663942),(963,53330676531229),(964,1031448573777617060),(965,12953395364),(966,135802438246554),(967,8523368657784919367830),(970,97318457376927),(972,9076667381809868628118),(973,128658163056844),(974,16980598910),(975,1053962173263577112),(977,572024229395619902),(984,1062975421309165769),(985,1148544913740521641),(986,69825297104947),(990,69827377856572),(991,68727664902209),(993,1031448573777354885),(994,1040457422299799716),(997,1126006022265561242),(998,1040457422434017446),(1001,8117522257819062173820),(1007,292768064666312729),(1008,571992890763616281),(1009,968375087236694163),(1010,4362559543),(1011,15369511081),(1012,6174728277),(1013,6510092317),(1016,139652271947804),(1017,47832447057945),(1018,436896996301971481),(1020,391847256133091353),(1023,1053962173263855674),(1027,1126035161068355718),(1029,572025880072405054),(1030,531478088451285062),(1031,7416419876731041923217),(1033,69827377725500),(1034,531472590490353686),(1035,67626139820100),(1036,563000536661000252),(1043,130307900031163),(1044,69827377856604),(1047,563017030879158357),(1048,138549337989244),(1050,1071983720075550921),(1052,68725651447868),(1053,8449626715836416032900),(1056,140754468831419),(1058,1053962173263904832),(1061,8523472958),(1062,123156644962400),(1064,17614238560734473457059873700251623430),(1065,1008892082800304153),(1066,9076761955752708718744),(1067,204807),(1068,53332153114653),(1069,139103993372892),(1071,128657491853480),(1073,1947304459941199242945950717706246),(1077,141295767789633),(1078,10872922136),(1079,436884902144073757),(1083,12953510052),(1087,1947304460244021115257156656103430),(1090,9335119983066950090920),(1091,77077323026175908667465888),(1092,68912682833143240375648272),(1094,8389607484),(1095,129757876101284),(1096,6510313551),(1097,68727664771149),(1099,572025878327336989),(1100,8389607483),(1101,1024059),(1108,8389492795),(1110,10872922196),(1111,9408852906269715611846),(1119,15704875175),(1121,1108012517295702182),(1122,53328260309014),(1123,9445602261633785397393),(1126,990910679707459780),(1129,1040435979809480854),(1130,68723839320112),(1132,140754468700347),(1134,572024229194113079),(1135,68725987041340),(1139,69823915659915026832359586),(1141,9335160489620576346246),(1142,9445602263284059660464),(1147,116561118134321),(1150,101167284011036),(1151,139100973129882),(1152,15302148124),(1155,572025880072536158),(1156,116561924391109),(1159,1108016365720379555),(1164,140754468946125),(1169,64877494984711),(1170,7084410011900531949695),(1171,963840147165290563),(1176,9224425983633735925922),(1178,10268344348),(1179,69827377766429),(1182,139104060407995),(1187,9224425985283003293850),(1188,68724644610077),(1192,963870936913879126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369028,get4 s2369028 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369028 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236409ac76f0d1d 0x182c1ed856902c6 0x2c06181b106fa 0xd4084800d0006) (w 0xabc16441e986c6 0x58c2b4854111b2 0xdf40d883db0c16 0x42410b806b00d2)) (q (w 0xd40b4824106c6 0xb8a0b1c1e90baa 0x6c0ae85970b4e 0xccc06e80df00fa) (w 0xac421f811d06fe 0x4241b180c3006a 0x58c2e880ad08c6 0x6e00680030016))) (q (q (w 0xd3208ec1bf0211 0x21b42e8415d8672 0x6c2fb8001023a 0x476006800b0006) (w 0xd42e6879d0461 0x182c006800b0006 0x17dc0008083023a 0x34001800b0036)) (q (w 0x5a412080ea8037 0x3ae0188033075e 0x2c05cc1050171 0x17ec075800306f2) (w 0x1e3a075c0350036 0xb84303837f06c2 0xc4019844b0612 0x17bc0e883ad006e)))) (q (q (q (w 0x17440b3801b0bf6 0xd4001800b001a 0xeb42f7403181d6 0xcc018811d873a) (w 0xd400d85fb006e 0x47620d811c8063 0x13bc01b8033036e 0x58e01a81090bf6)) (q (w 0x17ec01b80330239 0x9bc305880b006a 0x58c2f1803102de 0x13bc035806900c6) (w 0x174408480350036 0xc005800d01d6 0x57444340318bce 0xdf408183db022e))) (q (q (w 0xe740ee8245075a 0xc42e684330356 0x1a403180370066 0xd40b3801b0bf6) (w 0x2c00680eb0ba2 0x183a018c5e70006 0xebc1ce8433036a 0x17ec01880010baa)) (q (w 0xdc01983790036 0x23fc2f1401b806a 0xab428385130c16 0x42410b82b111ba) (w 0xcc1ce83d30836 0x183c00580b5006e 0xe9c1b5867b09f2 0x1ac034801b0ee6))))) (q (q (q (q (w 0x1e32018c03500c6 0x182c0db85e306a2 0x183c01885e702fe 0x136c27c841b07a6) (w 0xdac1d3867b073a 0xdc019800b016a 0x1dcc01a810909de 0x18c03580690036)) (q (w 0x95424a81c48063 0xce035800d04a2 0x2c1eb88ad0201 0x71201bc069001a) (w 0x94c05a80eb8566 0x178c1a88033006e 0x34005860f036e 0x6c3b9810909de))) (q (q (w 0xce031806b00d2 0x178c14a80eb08f1 0x34035806900c6 0x2d4019889b0016) (w 0x1ac034801b0ee6 0x9b4446403380c6 0xc005800d0ba2 0xa2c2d085c6806f)) (q (w 0x88409381df0852 0x135428383c50ff2 0x10fc277889b006e 0x1dcc05884630186) (w 0x18c03580690036 0x17ec084800d006a 0x22b42f380330062 0x1e72019c00d0036)))) (q (q (q (w 0x102c0bf88d9026a 0x30c019860b0ad2 0x2c2f380b108c6 0xd4084800d0006) (w 0x1ac034801b0ee6 0xce01885fb00c6 0xab40b682b31261 0x102c28e88d90ac6)) (q (w 0x1ac034800d0016 0xde1588109042e 0x18c03580690399 0x1fc13e803e81d7) (w 0x38415e80d303b6 0x17440a4826b0586 0x9c006800b01d6 0xdc305843f0bd6))) (q (q (w 0x30c04485e30006 0x42427780310bf6 0x1a400d87730066 0xe01a806300d6) (w 0x1dcc00180b10ba9 0x18c03580690036 0x2e22b813a8007 0x4ea006c45d0275)) (q (w 0x11c409d401b88de 0xc623b813a804f 0x4ea019c4750275 0x13dc09d403588f6) (w 0xfe0d1813a806f 0x4ea031c45f0275 0x12f409d40698976 0x34e17c813a80d7)))))) (q (q (q (q (q (w 0x4ea070c1a50275 0x68409d40eb833a 0x4263e6813a8207 0x4ea08ec7c50275) (w 0x1d4409d41358f66 0x58e447813a82bb 0x4ea0b4c2e70275 0x239c09d416d834e)) (q (w 0x5fe469813a82df 0x4ea0cec8350275 0x11409d41a19186 0x7e00f813a808b) (w 0x4ea0d1c2250275 0x152409d41a58b92 0x6ae37f813a834f 0x4ea0d8c75b0275))) (q (q (w 0x5d409d40cd819a 0x6d63a6813a82eb 0x4ea0dbc2050275 0xe8c09d402d805a) (w 0x736487813a837f 0x4ea074c0e90275 0x67c09d41d187ce 0x1de03b813a833f)) (q (w 0x196a089c1130275 0x17441ed82fd112e 0x10fc19380b5024a 0xb741d388af0b9a) (w 0x17a209dc00305b6 0x13ec27c863d0112 0x7642fb81450113 0x145c18d8325064e)))) (q (q (q (w 0x57a0a2c0030d1e 0x77621f83b505fa 0x187400080b50be5 0x18f43f985e883bf) (w 0x524403869509f2 0x1ffc25781df0ba2 0xb7c18d8325064e 0x42f985cd05ba)) (q (w 0x7220efc0030c3a 0xff428b85cd0fc2 0xb7416f875d0d1e 0x7a600180010be6) (w 0xaf40ed80c10af9 0x5243ab83e501ba 0x1ef419a88ad0ba2 0x16dc2d182cf1026))) (q (q (w 0x9ac0e440c18002 0x30600085f30182 0x4ec00a801d0391 0x3042f480010be6) (w 0x89c2e240158cb6 0x9bc13e80bb0c7a 0x1f8415e80dd0ffe 0xc9c45685d10292)) (q (w 0xc000831b064a 0x99c0384015802a 0xc00085f3064e 0x22b413385d08183) (w 0x77a00ac0150002 0x173406d81450492 0x3dc04481e88277 0x42c06e8099078e))))) (q (q (q (q (w 0x21c2c2859100e2 0x168c16181db0892 0x173406082bd024e 0xbf40aa83db088a) (w 0x42f980150276 0x1c600185b7064e 0x15e4286822d0a59 0x76c13a807f03be)) (q (w 0xf9416182bd01c6 0x22b42e8814904d6 0x36c2db85a3059e 0x196a00ac0150002) (w 0x5e200ac01500e2 0xc6c192832703ba 0x18742758541007a 0xf600182b1002a))) (q (q (w 0xc31e84fb07f9 0x85411f85c480e3 0xca03fc03d0bee 0x984072408781d6) (w 0x2661f485308113 0xc62039c00300e5 0xc0f540c18006 0x396001835281c7)) (q (w 0x1b3207bc003052d 0xc18d410b8006 0x4ee00182dc824f 0xc920a2c003064d) (w 0xc16f41798006 0x76e00182d88393 0x5b20eec00307f9 0xc1af416d8006)))) (q (q (q (w 0x7a6001855e83bf 0x201a022c0030089 0xc06641eb8006 0x7c600188ea819b) (w 0x4920f9c0030771 0xc0e841258006 0x22e001808a83a3 0x312012c0030049)) (q (w 0xc04d40c58006 0xe001817c8137 0x1ca0bec1c10331 0xb240f3812d0122) (w 0x666061876e825b 0x139a0e0c1e503bd 0x6f404441df8376 0x7de17e82aa83cf))) (q (q (w 0x74a0fcc7e70e35 0x1c1a0fdc64910a6 0x1acc3148001016a 0x1acc31481fb03f2) (w 0x7e6333884d03f2 0x139a03bc0ab00ed 0xfdc29841fb8016 0x84c1f080f483fb)) (q (w 0xa0c0bd876f0f7a 0x5ee283820f04c6 0x2320a8c20f02a1 0x34c09c42038376) (w 0xa0c0cf4139829e 0x81613e884a833f 0xc2104c3e91121 0x7da105c14f01a6))))))) (q (q (q (q (q (q (w 0x7de27185190a36 0x4c00880090b6d 0x5a62538168841b 0x7e210bc3b303f1) (w 0x59c0fc421b8ad2 0x8962b381f882cf 0x7e2113c56303f1 0x10440fc42298816)) (q (w 0x5960b281f8845f 0x7e2118c40d03f1 0x10240fc4245881e 0x93621981f88493) (w 0x7e2127c42f03f1 0x10dc0fc42598862 0x99621a81f884bb 0x7e2133c35d03f1))) (q (q (w 0xffc0fc4273874e 0x9e620081f884eb 0x7e2140c40303f1 0x5840fc428b885a) (w 0x5ae0b581f882c3 0x7e2146c45503f1 0x114c0fc429188a2 0x7e622781f88527)) (q (w 0xefa14bc43f0831 0x10fc2b542a1887e 0xa9e1148642854b 0xa0fbc21703ed) (w 0x13c408740038472 0x47e279811e821f 0xa2029c2fb00a5 0x52c030402989ea)))) (q (q (q (w 0x79e13081e680c3 0x16c32f87e71111 0xc4c187805f00ba 0x8a429d42a9862a) (w 0x1882157c1f70557 0xace1db8217084e 0xad615484270d55 0x188415a8227055d)) (q (w 0x152a157c0b10e02 0x1bd215ac349068e 0xdc40ae820d02d2 0x16c15a81d701a6) (w 0xc4c187805f00ba 0x2c37a405b862a 0x1ba402d851709ce 0x1aaa02dc701055e))) (q (q (w 0x5202ec2a90032 0x2dc0558139034e 0x34c1b580b10c42 0x16c02e86e90566) (w 0x139a02fc2a90d56 0x18c21381f7063e 0x2ac058803d0c42 0x1aac1a48347016e)) (q (w 0x17437484eb0552 0x16e02f86ed00b6 0x6ec38082050cf1 0x16c15486ab006e) (w 0xad4374405b8dbe 0x17e118853e80bb 0x1220d3c00b0f61 0xc1c0c681910162))))) (q (q (q (q (w 0x1dc174811d0616 0x1bd436f8049842e 0xfc405a864080ef 0x1dc1a483450886) (w 0x119a03bc05b0dfa 0x1ba20ebc00b031a 0x16c37e80770412 0x99c1f4844283ef)) (q (w 0x33c0398043061a 0x1ba41a48345034a 0x34c02d86fd00ee 0x99c186405b8762) (w 0xec413280730086 0x6740fa805b03ee 0x10e06981090016 0x10c376807700b9))) (q (q (w 0x43f386aa8087 0x1dc37480430c42 0x10e37a86df0cbe 0x17da02dc3e91071) (w 0x4c004803d0fce 0x63423584a70022 0x146c177879d09c2 0x2401e405d8a32)) (q (w 0xf642280110026 0xbbc270888508c9 0x17602e85190a36 0x44009800900fd) (w 0x1de3ce851b0a32 0x1de03b84a702c5 0x68a036c06d0f29 0x44009800905b6)))) (q (q (q (w 0x146426d84a70a66 0x1f4a03fc5170a36 0x9400880a70676 0x1474270852908ca) (w 0x1fc02e851b0a32 0x9603b8189031a 0x6c202ec21b00bd 0x1f8c06a405f807e)) (q (w 0x16ca03bc1b7007e 0x10c2bc407f8086 0x68e02185b8819f 0x15da0d2c0430b61) (w 0x10c18b41f78086 0x8260218862840b 0x56207ac04301e9 0x10c43f41598086))) (q (q (w 0x9960218850841b 0x8b2154c0430f09 0x10c026422d8086 0x1560218054809b) (w 0x182044c0430111 0x10c06440618086 0x79e02181e68193 0x822021c04302f5)) (q (w 0x72c456407d80fa 0x44a0e5c6c102f7 0x9429d41d183a2 0x76628b81d88413) (w 0x9d61b682750e65 0xf2157c2790d81 0x14ea159c2790462 0x6ec02f42b5854e)))))) (q (q (q (q (q (w 0x2bc1cd85f280bf 0xaba15bc241014e 0x145c113853b1232 0xae611382b4855f) (w 0xaee06e80c30e09 0x150c08b84170d81 0x3fc0aa82ba8597 0x41433e82ad0572)) (q (w 0x3fe312851d0562 0x19407f82350cc5 0x2b41a080570d82 0x1c0bb893d042a) (w 0x95c0f781c500de 0x1a5c134870d0a3a 0x70c456400784b6 0x1c3428e8257000e))) (q (q (w 0x1e12d869704d2 0xac409e88f70581 0x5ec08b405784de 0x9a438680570596) (w 0x1e07e8527000e 0xa8c35780c90cf9 0x15e2fa86c3052a 0x1aba032c26b0fbd)) (q (w 0x5840f4406f8fce 0x32611f82c70592 0x3fe07b816b0005 0x149412887810335) (w 0xb240f486a70256 0x14ea08bc23f058e 0x43628e8841021a 0x17ca095c2310a6d)))) (q (q (q (w 0xbac02380a701d6 0x11e005818d0486 0x94a09ec0250a71 0x226c34b417b8182) (w 0x716203853a8337 0x1b040e281d30c89 0x5543868025094a 0x8fc33e86af009a)) (q (w 0xcf42fa86c3046a 0x6340b1800b08d2 0x1c2437080470c4a 0x198c384818d042a) (w 0x5560128766809b 0x14ea0e2c13d0e11 0x129436081d384f2 0x7163848025038a))) (q (q (w 0x7120f7c2090e11 0x71602681ef0462 0x1c340d6c4a10359 0xaba0e2c645038a) (w 0x4f6384813d094a 0x143434b8057001d 0x191413684a10a5a 0x15e0e2870f006e)) (q (w 0x1c3c02b813d0e19 0xad202bc04d038a 0x1ca09ec105004a 0xbfc12e828d02ca) (w 0x121c0ae85570602 0x58c234833d095a 0x1b84331818d026a 0x15c09e800b006e))))) (q (q (q (q (w 0x1ba09ac709009a 0x1284331852d04d2 0x4f438685070e1a 0x1c3c384804d00ae) (w 0x72c0cd406f826a 0x4d638682450502 0x1c3425087bf0d5d 0x4f409a806f0a0a)) (q (w 0x136384804d00ae 0x1c2402687e70cc5 0x8fc3bf8726809b 0xafc31880010d76) (w 0xafc0f0863080af 0x15c38787f10d76 0x1e0405b85cc80df 0x63408e41358156))) (q (q (w 0x1bc11f8134827b 0x80a02bc0570e1e 0x37a037c239007e 0xb1a03ec0dd00fa) (w 0xc07f816103d2 0x49a001c2390436 0x41a06ec0ab016e 0x21422140df8842)) (q (w 0x1e403d8446810b 0x65417a803280f3 0x134c258821d071e 0x13bc3d184cd0f6a) (w 0xf4430840338842 0x8641c8407b82ae 0x54c01740ff89ae 0x108427780c3072a)))) (q (q (q (w 0x41e01982870512 0x2f422183ef02b1 0x49e259873506ae 0xbaa042c0850889) (w 0x14741e44135831e 0x1e426184c704de 0x7520a9c4210066 0x131c03c81530d22)) (q (w 0x108401982830986 0x49e406812682a7 0xa2413e8153005e 0xe2c4938107050e) (w 0x13bc21080331246 0x2f419a820682a7 0x21417b85a9034a 0x1444287838f005e))) (q (q (w 0x249c0a9848109a6 0xa24210838b09de 0x184a05ec033050e 0x8543b88619047e) (w 0xcc13e80bd0306 0xd8c01440bd820e 0xcc14383eb010a 0xa2401740298842)) (q (w 0x9f4093802f850e 0x11140a5838b124e 0x13bc4918287010a 0x41e01982890842) (w 0x241c31780b10e19 0x1084222814b020e 0x41e01484ef017a 0x1c3405887f50c5d)))))))) (q (q (q (q (q (q (q (w 0x2f4014810707e2 0x193c05a870c8053 0x73c0b88196820f 0x6942cd848508fe) (w 0x88417b85a90b5a 0xbdc2d5807e824f 0x49c1c684d90906 0x1e406f83ed07be)) (q (w 0x141c143802f010a 0xcc07f838b124e 0xbe2778421120e 0x18e2019c0ed0c49) (w 0xbc087407981e2 0x41c49a80330186 0x18ba019c029017a 0x152c017864f015a))) (q (q (w 0xcc33b8029017a 0xe6c32540298842 0x90405780a70ba2 0x2c40418644805f) (w 0xce017863901b6 0x1fe0dc82f501d1 0x20e019861104fa 0x14ec1ed87e9054d)) (q (w 0x147404186390436 0x30c3b786370052 0x18ca019c0330c22 0x20e31c864b0fce) (w 0x21613e82690231 0xce019864f0106 0x18e03180eb0415 0x41bc82e50f39)))) (q (q (q (w 0x37e1b7813a817b 0x5140e484c103c5 0x29c0c2818b0536 0x6ec0b68067037e) (w 0x1040b64067807e 0xfc0668067035e 0x6f40444041847a 0x8f401f874280cf)) (q (w 0x166c0d1408992a2 0xd606a8034819b 0x3c625384a50021 0xa6407b81e9101d) (w 0x9cc0e840f78472 0x13c107806681ff 0x34091404f80a2 0x19e13988cc80a3))) (q (q (w 0x3da083c21b0555 0x7040a340f7807e 0x4b4163410f8f96 0x48e01281fa8233) (w 0x42a093c41b03f1 0x4172412d8eb2 0x14b424f80548277 0x1562868271041e)) (q (w 0x2fc08f84230251 0x47e10b8274817f 0x2fa094c36b0271 0x67a05fc1430512) (w 0x106c14941398a26 0xdbc04d84668287 0xa7c0f4414789ca 0x16fa0a5c2c9059a))))) (q (q (q (q (w 0x22c27382970036 0x77407280a102d6 0xcfc111836503d6 0x76408a85170ec6) (w 0x8540c585650296 0xfc00f401b806e 0xfb4449401f80ee 0x127446f826480ef)) (q (w 0x22e13480990946 0xf9411683f90345 0x9a424d820d019e 0x1c12067c8d503fe) (w 0x18aa072c6270002 0x4416d41158002 0x1cca0a5c0130012 0xea4094415386da))) (q (q (w 0x5660eb86128253 0x187a0b0c0d90c5d 0x187a0b2c0fb042e 0x1294253803d02a6) (w 0x3ec114862b0562 0x584315815902ca 0x150415881ed02a7 0x23c0e1813282b3)) (q (w 0x1d4c20280f90156 0x18bc28e80fb127a 0x9bc3c3413381b2 0x1d9407c8611104e) (w 0x3ec099815911b2 0x36606c862f02a6 0x185c13b886f02a5 0x36607d80ed01b2)))) (q (q (q (w 0xbaa076c26900b5 0x8c43cf40f98322 0x97c02a40fb84f2 0x8240aa80fa80ab) (w 0xb607b802c81f7 0x86c31881530c31 0x3ec31540f7844e 0x36430c40f781ee)) (q (w 0x4ce28785b481f7 0xa3c04681190f31 0x45608a86b4811b 0x240a9c0150c39) (w 0x45438440118022 0x19f4000861482b3 0x4c00841618ce6 0x18bc000870c8023))) (q (q (w 0x5b63a2821482cb 0x1ea0b8c38508d1 0x1ee00086110486 0x2bc03881850c65) (w 0x18d411b80a7042a 0x6432880010c22 0x1c605e86370fca 0x6e319823f0035)) (q (w 0x144c325800b033d 0x19440198647029e 0x77c050809a817b 0x60e005802510ee) (w 0x104325802d003d 0x18d40dd86330472 0x18e431b801b017a 0x53c323401b80e2)))))) (q (q (q (q (q (w 0x251c32880510066 0x504050809f052a 0x1e2c11f822301ce 0x6c31c86330a3a) (w 0x5b2019c63300f6 0x106147823305f6 0x4ec30881730ca1 0x18d400d83790002)) (q (w 0x1bc02040518066 0x6c1bc80510c72 0x7c2020c0330c6a 0x430882370736) (w 0x6c02081830c72 0x6e01986350376 0x18e2019c1431015 0xbe00d8121005e))) (q (q (w 0xa54007814d0449 0x193c44d86370942 0x81a007c0370036 0x172c0ad80590972) (w 0x7dc102811b0b32 0x126c46a82c30132 0x9a4100821307c2 0x3c31c40418942)) (q (w 0x184401786510082 0x3e00d864f0c76 0x20a00dc4a10299 0x18fa007c00f0002) (w 0x3c322864b027a 0x2dc00a808e801f 0xa1200ac0b10156 0x3c319402f89d6)))) (q (q (q (w 0x3a020c167001f 0x78400740518292 0x15c3374059816a 0x1be0f2807280af) (w 0x33a038c0290cc9 0xec15e8065027e 0x2524154403b84d6 0xec13d82c307ca)) (q (w 0x19605a800e8077 0x3c05a801b0cc5 0x19f203dc66d01de 0x1ac2041c6730032) (w 0x4331408f81ca 0x53c06a40998cae 0x602043c1cd010e 0x664341409f81d6))) (q (q (w 0x1d3a050c69d0e26 0x59435c40bd84b2 0x2ac05b85e8819f 0xa2c09683d881cb) (w 0xdb428d81de81cf 0x486203800e8237 0x4b622d81890f11 0x83c027808103cd)) (q (w 0x20605a8708809f 0x3c04080ad0229 0x29c11185ce8103 0x93402b40b5815e) (w 0x4ee435804c822b 0xacc29a845908cd 0x19f209fc18d009a 0x1474137827d00a6))))) (q (q (q (q (w 0x1c342dd86970cc6 0x1c3ba852680a7 0xb0402885bb0d2e 0x1b1406c805311ee) (w 0x216c49e84a7007a 0xac4331813b027e 0x1c342dd86970e12 0xac42b6804c800f)) (q (w 0x1e00385290a82 0x15433e805f0cc5 0x1c3434b86c30bea 0x1342a68709004a) (w 0x14600380570a46 0x17cc36083710d59 0xdc069837302ba 0x3a029c00b01f2))) (q (q (w 0x28c2804055815a 0x15c026822709a2 0x1c3447b825b000e 0x17e15886970336) (w 0x22fc0d484a503ad 0x95c2a882a303c6 0x5a402980a511fe 0x14e005803709ce)) (q (w 0x14c01580470c49 0x144370804d00be 0x198c00380570e12 0x86c28d853a800f) (w 0xe408c822a8057 0x89c02b40478466 0x14e127805680a3 0x2240db838b01a9)))) (q (q (q (w 0x22625285e480bf 0xd600580490069 0x1a051c0070d5d 0x9e401540ad8032) (w 0x22628c80888057 0x3e208cc2b70145 0x8cc04640f98016 0xb611c802c811b)) (q (w 0x7a09dc5070a89 0x215c03e401f80be 0x1f61d4875480bf 0x15a09fc52300ad) (w 0x13e402b414189f6 0x53628f80568287 0x15a0adc52100ad 0x159402b4037806e))) (q (q (w 0x5962a6805682bb 0x15a0b3c2a300ad 0xa5402b416d8536 0x1ae035805682e7) (w 0x15a0c7c29d00ad 0x1a402b4195853e 0x66e112805680d3 0x15a0cfc25d00ad)) (q (w 0x156c02b41a38ab2 0x15e2ab8056834b 0xa920d7c5410981 0x15040f641b78a82) (w 0x446088800e8373 0x3a07ec0fd001d 0x2cc00740a98152 0x6fe140800e8167))))))) (q (q (q (q (q (q (w 0x402007c22f001d 0x41414b4101820a 0x34c39b86b0820b 0x2a42fb41c185ea) (w 0x249402941c38166 0x2f60df83d9017a 0x29627380a504a9 0x50c08a807d0215)) (q (w 0x19203ec36b04e6 0x8405c41bf84da 0x42a0e2c2150e8e 0x42e0a580d5079a) (w 0x1ce0ca818f00e5 0x63e23483051075 0x15e08a814300ad 0x1e06c8001000d))) (q (q (w 0x18ba06cc3871211 0x6e429d41c98162 0x72e3fa80608373 0x18240e5813d0e19) (w 0xfc34387250dae 0x3ac373839f0cda 0x196a09ec62f0cda 0x4f40e5c0a701f2)) (q (w 0x1b9c336872501d6 0xc0c01b8030827b 0x8fc34381b30052 0x11a43c480cf005a) (w 0x82c38b8575031a 0x19b4392800b027a 0x3ac0e5402d8dce 0x1b9c33687250aea)))) (q (q (q (w 0x1243f380ce827b 0x4f401686e70e4a 0x15c06a402d8cda 0x12b4034814d004e) (w 0x15e005803702c6 0x173a040c2b10101 0x18aa09ec18b030a 0x20604080b103c2)) (q (w 0x616334824307e9 0x206158808102b2 0x9bc0b983670d39 0xb2426d810e82b3) (w 0x23614788ed011a 0x128404688a90d39 0x1a72046c0810d6a 0x1284454817702f6))) (q (q (w 0xb1c16481930122 0x136c04086b50192 0x1c4a087c2150042 0xfdc409814302b2) (w 0x2404055826d0e12 0x43c3348781027a 0x1a0c04086b5042a 0x5ac463410f811a)) (q (w 0x141c44c869c8287 0xf6c04a803282b3 0x3040b584dd059a 0x13bc04086b502b2) (w 0xce046868304de 0x5cc046c89b0d39 0xce04086b50066 0x14b43de85050345))))) (q (q (q (q (w 0x10407184a104da 0x32416382c900da 0x20435a810f0066 0x5b40a080468067) (w 0x87c25180f4808f 0x83c10888a911be 0x5cc34e82630a1a 0x20435a86cf04de)) (q (w 0x1bc0bd406d89de 0x226c34e813f0d4e 0x1b416382c90122 0x20435a80470d06) (w 0x45c33440478066 0x1b604680810d6a 0x107c09d80770e69 0x3043418075017e))) (q (q (w 0x9bc44d869d051e 0x11c28384eb00da 0x1ad436786010066 0x9b429640338102) (w 0x1b60d6819a808f 0x1be04086b50066 0x240403ac7810cd1 0x2ac384406f80de)) (q (w 0x843fa85cf00c2 0x1bc36786011202 0x2402010c075042a 0x5b411580bb118a) (w 0x1a0c0a080810d6a 0x50401c80e10042 0x1a0c04086b502da 0xcc29481b70042)))) (q (q (q (w 0x1ad4147808c80df 0x38448040758102 0x1a0c03a81bb0072 0x8604086b50042) (w 0x1ad4019806f00d9 0x14b2010c0210102 0xce28384a1037e 0x84036c23f0cd1)) (q (w 0x18aa010c0810d6a 0x1c22037c02100aa 0x8431580b1026e 0x4f4334402180de) (w 0x1c24037c0ab042a 0x20435a806d07d6 0x20403686b480eb 0x1140e2406d80de))) (q (q (w 0x1c4c03086830466 0x61431587e90dca 0x180403a806d0e12 0x11604086b50d9e) (w 0x20435a82231201 0x116022866900c3 0x4cc07980cd032d 0x1c243a081bd005e)) (q (w 0x88c367832d01ba 0xc34184ef04de 0x1a74130814300e6 0x86c11f80c9021a) (w 0x1ad40108725008a 0xbe33480610102 0x53c1b980170b9d 0x14ec1ed80a1009e)))))) (q (q (q (q (q (w 0xbc3cd85190912 0x88c01586cf0c02 0x1a0c05a862b04de 0x9840a180730006) (w 0x8fc064810d0d3a 0x8439280450436 0x19a403080810d6a 0x14e402e84b48007)) (q (w 0x114015821b0006 0x20435a80210e4a 0x1224243819c8007 0x860b98252802f) (w 0x42017c0b302a5 0xa42008c15b029a 0x9cc08a807d013a 0x14c1b78100808b))) (q (q (w 0x6942738255033e 0x68a027c19b027e 0x17601b814d00d2 0x512017c0a9005d) (w 0x78a030c0a90166 0x3601b800d00d2 0x5c10581f5035d 0x542fb406d833a)) (q (w 0x1be1a68292802b 0x3044058267024d 0x8fc329407584de 0x124001407791fa) (w 0x11a4176805680fb 0xc024800b031a 0x13e0b9804e8103 0x13c296850d0ca9)))) (q (q (q (w 0x66c250826d0102 0x1940d6803701de 0x44a040c0030016 0x236001800b027e) (w 0x21632b80850ca5 0x58c0328499008d 0xc2838085031a 0x4408940478102)) (q (w 0xbb403484ac8023 0x6340b18469004e 0x21600180370016 0x195c0c6877902c5) (w 0x76001801d07e2 0x3fc0228165010d 0xbb405580d903b6 0x634042846901aa))) (q (q (w 0xc024800b0f86 0x176c0a4803a808b 0x7402286570ca6 0x204023806504da) (w 0xe0c06c8124803b 0x12c176817101d6 0x63411f8469023a 0x19b4001800b0f86)) (q (w 0xbb4008403b81b6 0x214234811d01aa 0x46001800b031a 0x7401d80590d71) (w 0xee3f38002803b 0x185c03280ef009d 0xdc00584a11152 0x7401980b10006))))) (q (q (q (q (w 0x18640088612808b 0x7402280b101f6 0x31a008c01d0392 0x21dc00ec0030156) (w 0x11e0c68002808b 0xa024c4670005 0x129c001404b88ca 0x2060c48002809f)) (q (w 0xa042c1910005 0x11a40014087830e 0x25625280028123 0xa04ec7c30005) (w 0xe6c00140a190b6 0x2d617780028167 0xa05dc0d10005 0x8c00140bf818e))) (q (q (w 0x26e04d80028047 0xa060c1b50005 0x5bc00140c78212 0x33608e80028193) (w 0xa068c1a10005 0x2c00140d982c6 0x36e0d880028017 0xa071c1690005)) (q (w 0x47c00140f3826a 0x3fe08c800281eb 0xa012c0250005 0x5540014101828e) (w 0x4360d380028213 0xa087c1230005 0x3c400141158d5a 0x3e607c800281e3)))) (q (q (q (w 0xa00fc01f0005 0x4b400141178306 0xd601a80028233 0xa044c0890005) (w 0x6ac001405780ae 0xe0c78002823b 0x1ea022c0450021 0x7410a407b846a)) (q (w 0x122c256401d80f6 0x3e406f811d01ba 0x5203dc10d0232 0x2de05b80158156) (w 0x2c0ad836d03bd 0x6ec11a801e81bb 0x59c2ca817e803f 0xd403581c7027e))) (q (q (w 0x4c05a824900ce 0x2040c080dd0376 0xd206ec0e10016 0x3740a680690226) (w 0x2c07081bb003a 0x760588033016e 0x2c435c80590c5d 0x460088045003a)) (q (w 0x4200ec11503b5 0x24dc03240338a52 0x1ce434686c7011a 0xb5c16a82d302a2) (w 0xcc33a84ef0c36 0xcc03e86bc806b 0x2ac0ed4033806a 0x940dc80358446))))))))) (q (q (q (q (q (q (w 0x25405a8405013a 0x44060800b0092 0x33432e4045808e 0x2ac05d4065808a) (w 0x4a404080e50052 0x2c08986e280fb 0x1f432980250052 0x116008804500ca)) (q (w 0x1961b6827301cd 0x19c03280a10169 0x57a032c229004a 0x3d410b80e3012a) (w 0x3a2033c229021a 0x35437186a904fa 0x2c060809d006a 0x94083403580ce))) (q (q (w 0xd4123821480fb 0x1f4033806501ee 0x19ca01ac011008a 0x1f407b803500b2) (w 0x5201ac011008a 0x1f401a8081010a 0x43a00ac011008a 0xd607c811901be)) (q (w 0x2d41b683750039 0x11c06c80c1012a 0x1974012800b013a 0x4400ec037006a) (w 0x4a435e4015802a 0x5433a80290d8e 0x1f402c86a4806b 0x186c01986d7006a)))) (q (q (q (w 0x5436b801d002a 0x40408e40158066 0x9fa00ec015004a 0x7402780950236) (w 0x760dd80250016 0x54008807b0d79 0x9fa008c015003a 0x4200ac04f012a)) (q (w 0x92c01340118162 0x36a00ec00b0062 0x1c432940278206 0x13c04a803c8063) (w 0x5601280148067 0x2c069817501b1 0x2c0364035829e 0x16602380d8808b))) (q (q (w 0x198a032c0ad0d71 0xd432e40678022 0x11432e40358076 0xec018803b006a) (w 0x1ac402286a88063 0x16404180290032 0x195a014c0110146 0xa401ac0a30032)) (q (w 0x9a014c0110062 0x72013c03700d6 0x14ec090814b0026 0x4e07180250212) (w 0x761f48817105d 0x12b43be80170e2d 0x12404882e1067a 0x30c31740178016))))) (q (q (q (q (w 0xbd438b8815014e 0x2040ba80c90cb6 0x3e4033801b002e 0x5e27780370016) (w 0x12417084990039 0x5c32e401b8122 0x5e01d802900ee 0x76336826d00b5)) (q (w 0x5e01d801700ce 0x1b8a009c0130cb9 0xa8408583a110b2 0x65407c80af01ae) (w 0xf2c08a81a502f2 0x4c0828375079a 0x13429d81091232 0x5c012815d0076))) (q (q (w 0xa401b80110016 0x2c00d80ce8027 0x85200bc0110146 0x11c00b80470486) (w 0x174c04540178026 0x28c00080cf0c36 0x4c03c801100aa 0x6c07686868037)) (q (w 0x4400980a300f2 0x4c00e80a28037 0x5e00d80170022 0x7042fb80eb01a1) (w 0xdd400880a301f2 0x1cbc42286a90c32 0xd841bf401b8016 0x1f940ab86170eba)))) (q (q (q (w 0x28c277801b0002 0x16404a804f004a 0x2c023809105c2 0xc8c0b0401b8022) (w 0x6e008801b003b 0xdc00980170cae 0x2cc0f940318052 0x1f9402a82470c2e)) (q (w 0x28c00580310002 0xa400b80370036 0x4c00e80110026 0xd8408740018022) (w 0x4405183eb06f6 0x195c02380c105c2 0xa400087eb006e 0x31a000c0170026))) (q (q (w 0x5cc01080a50352 0xdc008800b027e 0x1094143805e8027 0x5e061867700fe) (w 0x1ac200dc07300b9 0x3ec0e1801700c6 0x12643de82690e5e 0x8c00880a300b2)) (q (w 0x20c02380110016 0x5e00080110076 0x20a200ec03b0145 0x16424c801d07ee) (w 0x19200bc0170022 0x5e00b80110076 0x44407c8003012d 0x8c1338075058a)))))) (q (q (q (q (q (w 0x85406288270726 0x10c414865507b6 0x124048833d095a 0x128402084eb0016) (w 0x2fa001c6590022 0x19c001801d8152 0x91c05981c28007 0xc0088055000e)) (q (w 0x5c3298001002e 0x2cc4184003835a 0xc33640078482 0x6c2564003802e) (w 0x66c11f80570262 0x2c0238091067a 0x734030401780b2 0xcf401b84ad00d2))) (q (q (w 0x16400580470122 0xfdc13688188037 0x11c04882e10036 0xc00b80a30016) (w 0x195200bc0110002 0x197425088a90026 0x2cc01781c28027 0xc00b8013048e)) (q (w 0xc00980a3026e 0x152009c0170022 0x440cd804d026e 0x4dc02a8012802f) (w 0xc00980170146 0xe01680110002 0x17b405e84df0399 0x5e412a808702fa)))) (q (q (q (w 0x14f401e800501fa 0x9400780a111b2 0x3e00580f301c6 0x4e012804f0255) (w 0x86c009810910bd 0x3a00bc03b0056 0x1401180f90172 0xcc02380110016)) (q (w 0x53c047400580b2 0x1434581390332 0x64005872f01ee 0x5c00880830146) (w 0x52002c0010006 0x27a007c8d904f2 0x3c200ac0470016 0x1ba00cc02506ea))) (q (q (w 0x14c0d2873f025e 0x76c07c800904f2 0x3c0e380150032 0x1401b8051004e) (w 0x164060804f012a 0x5c012800b008e 0xd2002c0010006 0xc00b80050022)) (q (w 0x6a404440098002 0x74a006c069001a 0x3442f8051004a 0x1400480510026) (w 0x184a000c0010006 0x7410a40038132 0x31c42a40058466 0x6ec01f801f046a))))) (q (q (q (w 0x2400280028013 0xe02a80010022 0x1600481ad0cd9 0x66c02684a103f9) (w 0x14008826d01de 0x3609b80a2800b 0x400180050022 0x1600080090cda)) (q (w 0xf0c004c01101fd 0x32c04981dc801f 0x5b401c823b01c2 0x1c13683f7001e) (w 0x3405781bb0012 0x2cc32d40078022 0x1c0578237014e 0xe0008003000a))) (q (w 0x12c04880190135 0x441bf80a2800b 0x6ec005800505c2 0x9408e8361022e) (w 0x10006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h22 h28 h44 h52 h56 h58 h60 h64 h74 h89 h90 h94 h122 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2369028 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 (R u22 Z1197 22) 56),Z2358,(R Z3927 u50 50)⟩,⟨(R u7 Z341 7),Z1563,(R u37 Z2710 37),Z4043⟩,⟨(R Z647 u69 69),Z1846,(R u121 Z3041 121),Z4130⟩,⟨(R Z859 u89 89),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3380,(R Z859 u89 89)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z1365 u28 28) u155 155),Z2388,Z3949⟩,⟨(R u74 (R u65 Z422 65) 74),Z1590,(R u56 (R u22 Z2768 22) 56),Z4063⟩,⟨(R u7 Z720 7),(R u101 Z1895 101),(R u121 Z3143 121),Z4152⟩,⟨Z950,Z2220,Z3612,Z950⟩⟩,⟨⟨Z184,(R u90 Z1432 90),Z2439,Z3969⟩,⟨Z500,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2856 u120 120),Z4084⟩,⟨Z764,(R u101 Z1941 101),Z3211,Z764⟩,⟨Z1060,(R u37 Z2278 37),Z3752,Z1060⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u22 Z1508 22),(R u121 Z2532 121),(R Z3989 u20 20)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1712,(R u121 Z2939 121),(R Z4105 u36 36)⟩,⟨Z794,Z2064,Z3263,Z794⟩,⟨(R u7 Z1148 7),Z2335,Z3907,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1230 u86 86) u120 120),Z2366,Z3935⟩,⟨(R u71 Z364 71),Z1572,(R u101 Z2732 101),Z4049⟩,⟨(R (R Z674 u10 10) u142 142),Z1866,(R u57 Z3110 57),(R Z4134 u50 50)⟩,⟨(R u90 Z899 90),(R Z2164 u122 122),Z3386,(R u90 Z899 90)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1389 u89 89),Z2406,Z3953⟩,⟨(R u90 (R u74 Z472 74) 90),Z1600,(R (R Z2801 u86 86) u120 120),(R Z4067 u36 36)⟩,⟨(R Z728 u143 143),(R u101 Z1901 101),Z3158,(R Z4160 u51 51)⟩,⟨Z964,Z2251,Z3644,Z964⟩⟩,⟨⟨Z188,Z1447,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3973⟩,⟨Z519,(R Z1655 u94 94),(R u56 Z2869 56),Z4088⟩,⟨Z770,(R u37 (R u7 Z1973 7) 37),(R (R Z3235 u64 64) u191 191),Z770⟩,⟨(R u22 Z1080 22),(R Z2299 u173 173),Z3823,(R u22 Z1080 22)⟩⟩,⟨⟨(R u71 Z327 71),(R u22 Z1515 22),(R (R Z2591 u116 116) u122 122),(R (R Z3993 u20 20) u50 50)⟩,⟨(R u74 Z576 74),Z1752,Z2999,Z4114⟩,⟨Z803,(R u57 Z2076 57),Z3306,Z803⟩,⟨(R u71 Z1163 71),Z2341,Z3912,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1251 57),Z2371,Z3939⟩,⟨(R u71 Z368 71),Z1581,(R u101 Z2742 101),(R Z4053 u36 36)⟩,⟨(R u74 Z683 74),(R u37 Z1875 37),(R u57 Z3117 57),Z4140⟩,⟨(R u90 Z910 90),(R (R Z2193 u44 44) u171 171),Z3443,(R u90 Z910 90)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1393 u89 89),Z2412,Z3959⟩,⟨(R u90 (R u74 Z482 74) 90),Z1606,Z2806,Z4071⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z742 71)⟩,⟨(R Z1018 u116 116),Z2258,Z3663,(R Z1018 u116 116)⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z1494 u89 89) u94 94),Z2484,Z3979⟩,⟨Z529,(R u37 (R u1 Z1666 1) 37),(R u57 Z2922 57),(R Z4092 u50 50)⟩,⟨Z775,(R u101 (R u71 Z1999 71) 101),Z3246,Z775⟩,⟨(R (R u22 Z1100 22) u150 150),(R u101 Z2311 101),Z3868,(R (R u22 Z1100 22) u150 150)⟩⟩,⟨⟨(R u71 Z332 71),Z1554,(R Z2641 u116 116),Z4034⟩,⟨Z605,Z1760,(R u57 Z3011 57),Z4118⟩,⟨(R u1 Z814 1),(R u121 Z2102 121),(R (R Z3316 u120 120) u124 124),(R u1 Z814 1)⟩,⟨(R u71 Z1171 71),Z2345,Z3919,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1353,Z2377,Z3945⟩,⟨(R u1 Z398 1),Z1585,Z2753,Z4057⟩,⟨(R u7 Z707 7),(R u101 Z1889 101),(R u121 Z3136 121),Z4146⟩,⟨Z944,Z2207,Z3472,Z944⟩⟩,⟨⟨Z141,Z1425,Z2420,Z3965⟩,⟨(R u74 Z488 74),(R (R Z1627 u28 28) u160 160),(R Z2832 u51 51),Z4077⟩,⟨(R u71 Z749 71),(R u101 Z1935 101),(R (R Z3206 u94 94) u122 122),(R u71 Z749 71)⟩,⟨Z1023,(R Z2270 u124 124),Z3670,Z1023⟩⟩,⟨⟨(R u7 Z305 7),(R Z1499 u89 89),(R u121 Z2519 121),(R Z3985 u20 20)⟩,⟨Z541,(R u101 (R u65 Z1692 65) 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4100⟩,⟨Z779,(R u56 Z2031 56),Z3259,Z779⟩,⟨(R u7 Z1135 7),Z2325,Z3898,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z336 7),Z1558,(R Z2645 u116 116),Z4039⟩,⟨Z628,Z1799,(R u121 Z3037 121),(R Z4122 u51 51)⟩,⟨(R u65 Z847 65),Z2117,Z3328,(R u65 Z847 65)⟩,⟨Z1182,Z2349,Z3923,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z1202 56),Z2359,(R Z3928 u50 50)⟩,⟨(R u7 Z342 7),Z1566,(R u37 Z2712 37),(R Z4044 u50 50)⟩,⟨(R Z651 u69 69),Z1848,(R Z3050 u124 124),Z4131⟩,⟨Z864,(R u74 Z2152 74),Z3382,Z864⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z1366 u28 28) u155 155),Z2392,Z3950⟩,⟨(R u65 Z424 65),Z1592,(R u22 Z2773 22),Z4064⟩,⟨(R u7 Z722 7),(R u101 Z1896 101),(R u121 Z3144 121),(R (R Z4153 u50 50) u51 51)⟩,⟨Z952,Z2221,Z3613,Z952⟩⟩,⟨⟨Z185,(R u90 Z1434 90),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3970⟩,⟨Z503,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 (R u52 Z2860 52) 56),Z4085⟩,⟨Z765,Z1957,(R (R Z3232 u64 64) u191 191),Z765⟩,⟨Z1067,(R u37 Z2285 37),Z3754,Z1067⟩⟩,⟨⟨(R u71 Z319 71),(R u22 Z1509 22),Z2537,(R Z3990 u20 20)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R Z1735 u36 36) u50 50),(R u121 Z2940 121),(R Z4106 u36 36)⟩,⟨Z796,(R u57 Z2067 57),Z3293,Z796⟩,⟨(R u7 Z1149 7),Z2336,Z3908,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1231 u86 86) u120 120),Z2367,Z3936⟩,⟨(R u71 Z365 71),Z1577,(R u101 Z2734 101),Z4050⟩,⟨(R (R Z675 u10 10) u142 142),(R Z1868 u116 116),(R u57 Z3111 57),(R Z4135 u51 51)⟩,⟨(R u90 Z904 90),Z2170,Z3390,(R u90 Z904 90)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1390 u89 89),Z2408,(R Z3954 u50 50)⟩,⟨(R u90 (R u74 Z476 74) 90),Z1603,(R (R Z2802 u86 86) u120 120),Z4068⟩,⟨(R u71 Z733 71),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4161 u51 51)⟩,⟨Z1001,Z2253,Z3645,Z1001⟩⟩,⟨⟨Z189,(R Z1469 u157 157),Z2469,(R Z3974 u50 50)⟩,⟨Z522,(R Z1656 u94 94),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4089⟩,⟨Z771,(R u37 (R u7 Z1974 7) 37),(R (R Z3236 u64 64) u191 191),Z771⟩,⟨(R u22 Z1087 22),(R u101 Z2304 101),Z3824,(R u22 Z1087 22)⟩⟩,⟨⟨(R u71 Z328 71),Z1516,(R Z2592 u122 122),(R (R Z3994 u20 20) u51 51)⟩,⟨Z597,Z1754,(R u60 (R u57 Z3000 57) 60),Z4115⟩,⟨Z804,(R u121 Z2093 121),(R (R Z3311 u120 120) u124 124),Z804⟩,⟨(R u71 Z1165 71),Z2342,Z3913,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1253 57),Z2372,(R Z3940 u20 20)⟩,⟨(R u71 Z369 71),Z1582,(R u101 Z2745 101),Z4054⟩,⟨(R u74 Z685 74),(R u37 Z1879 37),(R u57 Z3118 57),(R Z4141 u50 50)⟩,⟨(R Z913 u86 86),(R (R Z2194 u44 44) u171 171),Z3449,(R Z913 u86 86)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u90 Z1421 90),Z2414,(R Z3960 u20 20)⟩,⟨(R u90 (R u74 Z483 74) 90),Z1608,(R u56 Z2808 56),Z4072⟩,⟨(R u71 Z745 71),(R u37 Z1910 37),Z3192,(R u71 Z745 71)⟩,⟨(R Z1020 u116 116),Z2260,Z3665,(R Z1020 u116 116)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1495 u89 89) u94 94),Z2485,(R Z3982 u20 20)⟩,⟨Z535,(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),(R Z4093 u51 51)⟩,⟨Z776,(R u101 (R u71 Z2000 71) 101),Z3247,Z776⟩,⟨(R (R u22 Z1101 22) u150 150),(R u101 Z2317 101),Z3895,(R (R u22 Z1101 22) u150 150)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1555,(R Z2642 u116 116),Z4035⟩,⟨Z609,Z1762,(R u57 Z3012 57),Z4119⟩,⟨(R u1 Z817 1),(R u121 Z2106 121),Z3318,(R u1 Z817 1)⟩,⟨(R u71 Z1172 71),Z2346,Z3920,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1362 u28 28) u155 155),Z2382,Z3946⟩,⟨(R (R Z410 u10 10) u137 137),Z1586,(R u56 Z2755 56),Z4058⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),(R u121 Z3137 121),(R Z4147 u50 50)⟩,⟨Z945,Z2217,Z3506,Z945⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1426,Z2430,Z3966⟩,⟨Z493,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2843,Z4078⟩,⟨(R u71 Z751 71),(R u101 Z1936 101),(R (R Z3207 u94 94) u122 122),(R u71 Z751 71)⟩,⟨(R u22 Z1025 22),(R Z2272 u124 124),Z3742,(R u22 Z1025 22)⟩⟩,⟨⟨(R u7 Z306 7),(R u22 Z1502 22),(R u121 Z2523 121),(R Z3986 u20 20)⟩,⟨Z546,(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),Z4101⟩,⟨Z780,Z2052,Z3260,Z780⟩,⟨(R u7 Z1137 7),Z2329,(R Z3899 u20 20),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z338 7),Z1559,Z2646,Z4040⟩,⟨Z631,Z1813,(R u121 Z3038 121),(R Z4123 u51 51)⟩,⟨(R u65 Z849 65),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3352,(R u65 Z849 65)⟩,⟨(R u22 Z1184 22),Z2351,Z3924,(R u22 Z1184 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1213,Z2361,(R Z3929 u51 51)⟩,⟨(R u7 Z343 7),Z1568,(R u37 Z2716 37),(R Z4045 u51 51)⟩,⟨Z652,Z1859,Z3105,Z4132⟩,⟨(R u90 Z892 90),(R u74 Z2158 74),Z3384,(R u90 Z892 90)⟩⟩,⟨⟨(R u65 Z71 65),Z1384,Z2401,Z3951⟩,⟨(R u65 Z431 65),Z1594,Z2784,Z4065⟩,⟨(R u7 Z723 7),(R u101 Z1898 101),(R u121 Z3149 121),(R Z4156 u50 50)⟩,⟨Z958,Z2222,Z3632,Z958⟩⟩,⟨⟨Z186,Z1437,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3971⟩,⟨Z512,Z1637,(R u56 Z2863 56),Z4086⟩,⟨Z768,(R u37 (R u7 Z1962 7) 37),(R (R Z3233 u64 64) u191 191),Z768⟩,⟨(R (R Z1072 u69 69) u86 86),(R u37 Z2290 37),Z3756,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u71 Z320 71),Z1510,(R (R Z2588 u116 116) u122 122),(R Z3991 u20 20)⟩,⟨(R u74 Z573 74),Z1749,(R u121 Z2942 121),(R (R Z4108 u36 36) u50 50)⟩,⟨Z799,(R u57 Z2070 57),Z3294,Z799⟩,⟨(R u71 Z1158 71),Z2339,Z3909,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1234 u86 86) u120 120),Z2369,Z3937⟩,⟨(R u71 Z366 71),Z1579,(R u101 Z2736 101),Z4051⟩,⟨(R (R Z678 u10 10) u142 142),(R Z1869 u116 116),(R u57 Z3112 57),Z4138⟩,⟨(R u90 Z905 90),Z2185,Z3425,(R u90 Z905 90)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1391 u89 89),Z2409,(R Z3955 u51 51)⟩,⟨(R u90 (R u74 Z478 74) 90),Z1604,(R (R Z2803 u86 86) u120 120),Z4069⟩,⟨(R u71 Z736 71),Z1905,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4167⟩,⟨Z1004,Z2254,Z3651,Z1004⟩⟩,⟨⟨Z191,(R Z1470 u157 157),Z2482,(R Z3975 u51 51)⟩,⟨Z525,(R Z1658 u94 94),(R u57 Z2919 57),Z4090⟩,⟨Z772,(R u101 (R u71 Z1988 71) 101),Z3239,Z772⟩,⟨(R (R u22 Z1098 22) u150 150),(R u101 Z2307 101),Z3854,(R (R u22 Z1098 22) u150 150)⟩⟩,⟨⟨(R u71 Z330 71),(R u22 Z1520 22),Z2632,(R Z3997 u20 20)⟩,⟨Z599,Z1755,(R u60 (R u57 Z3002 57) 60),Z4116⟩,⟨Z805,(R u121 Z2096 121),(R (R Z3312 u120 120) u124 124),Z805⟩,⟨(R u71 Z1167 71),Z2343,Z3914,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2374,Z3943⟩,⟨(R u71 Z370 71),Z1583,(R u101 Z2746 101),Z4055⟩,⟨(R u74 Z691 74),(R u37 Z1880 37),(R u57 Z3124 57),(R Z4142 u51 51)⟩,⟨Z917,(R (R Z2195 u44 44) u171 171),Z3469,Z917⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u90 Z1422 90),Z2415,Z3963⟩,⟨(R u90 (R u74 Z485 74) 90),Z1609,(R u56 Z2815 56),(R Z4073 u50 50)⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),Z3198,(R u71 Z746 71)⟩,⟨(R Z1021 u116 116),Z2262,Z3666,(R Z1021 u116 116)⟩⟩,⟨⟨Z288,(R (R Z1496 u89 89) u94 94),Z2487,(R Z3983 u20 20)⟩,⟨Z538,(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),(R Z4094 u51 51)⟩,⟨Z777,Z2011,Z3257,Z777⟩,⟨(R (R u22 Z1102 22) u150 150),(R u101 Z2320 101),Z3896,(R (R u22 Z1102 22) u150 150)⟩⟩,⟨⟨Z334,Z1556,(R Z2643 u116 116),Z4036⟩,⟨(R Z621 u5 5),Z1765,(R u57 Z3015 57),(R Z4120 u50 50)⟩,⟨(R u65 Z840 65),(R u121 Z2109 121),Z3319,(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),Z2347,Z3921,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1363 u28 28) u155 155),Z2383,Z3947⟩,⟨(R u74 (R u65 Z415 65) 74),Z1588,(R u22 Z2762 22),(R Z4059 u50 50)⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),(R u121 Z3138 121),(R Z4148 u51 51)⟩,⟨Z947,Z2218,Z3519,Z947⟩⟩,⟨⟨Z181,Z1428,Z2432,Z3967⟩,⟨Z496,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2850,(R Z4079 u36 36)⟩,⟨Z758,(R u101 Z1937 101),(R (R Z3209 u94 94) u122 122),Z758⟩,⟨(R u22 Z1028 22),(R Z2273 u124 124),Z3746,(R u22 Z1028 22)⟩⟩,⟨⟨(R u7 Z315 7),Z1503,(R u121 Z2525 121),(R (R Z3987 u20 20) u36 36)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),Z4102⟩,⟨Z782,Z2055,Z3261,Z782⟩,⟨(R u7 Z1143 7),Z2330,(R Z3900 u20 20),(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1560,Z2700,Z4041⟩,⟨Z635,Z1814,(R u121 Z3039 121),Z4128⟩,⟨(R u65 Z853 65),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3372,(R u65 Z853 65)⟩,⟨(R u56 Z1191 56),Z2353,Z3925,(R u56 Z1191 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1225,Z2365,(R Z3930 u51 51)⟩,⟨(R u7 Z344 7),Z1571,(R u101 Z2729 101),Z4048⟩,⟨Z668,(R Z1865 u116 116),(R u57 Z3106 57),Z4133⟩,⟨Z894,(R u74 Z2161 74),Z3385,Z894⟩⟩,⟨⟨Z88,(R Z1388 u89 89),Z2404,Z3952⟩,⟨(R u90 (R u74 Z469 74) 90),Z1595,Z2796,Z4066⟩,⟨(R u7 Z725 7),(R u101 Z1899 101),(R u121 Z3150 121),(R Z4157 u50 50)⟩,⟨Z961,Z2250,Z3635,Z961⟩⟩,⟨⟨Z187,(R Z1445 u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3972⟩,⟨Z515,(R Z1654 u94 94),(R u56 (R u52 Z2866 52) 56),Z4087⟩,⟨Z769,(R u37 (R u7 Z1971 7) 37),(R (R Z3234 u64 64) u191 191),Z769⟩,⟨(R (R Z1073 u69 69) u86 86),(R u37 Z2291 37),Z3757,(R (R Z1073 u69 69) u86 86)⟩⟩,⟨⟨(R u71 Z321 71),(R u22 Z1514 22),(R (R Z2589 u116 116) u122 122),(R Z3992 u20 20)⟩,⟨(R u74 Z574 74),Z1750,(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4112 u36 36)⟩,⟨Z800,(R u57 Z2074 57),Z3300,Z800⟩,⟨(R u71 Z1161 71),Z2340,Z3910,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1248 57),Z2370,Z3938⟩,⟨(R u71 Z367 71),Z1580,(R u101 Z2738 101),Z4052⟩,⟨(R u74 Z679 74),(R u37 Z1873 37),(R u57 Z3116 57),Z4139⟩,⟨Z906,(R (R Z2191 u44 44) u171 171),Z3427,Z906⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1392,Z2411,Z3958⟩,⟨(R u90 (R u74 Z480 74) 90),Z1605,(R (R Z2805 u86 86) u120 120),Z4070⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u71 Z739 71)⟩,⟨Z1017,Z2256,Z3661,Z1017⟩⟩,⟨⟨(R u22 Z261 22),Z1487,Z2483,Z3978⟩,⟨Z526,Z1659,(R u57 Z2921 57),(R Z4091 u50 50)⟩,⟨Z774,(R u101 (R u71 Z1997 71) 101),Z3244,Z774⟩,⟨(R (R u22 Z1099 22) u150 150),(R u101 Z2310 101),Z3866,(R (R u22 Z1099 22) u150 150)⟩⟩,⟨⟨(R u71 Z331 71),Z1553,Z2633,(R Z3998 u20 20)⟩,⟨Z602,Z1758,(R u60 (R u57 Z3003 57) 60),Z4117⟩,⟨Z811,(R u121 Z2100 121),(R (R Z3315 u120 120) u124 124),Z811⟩,⟨(R u71 Z1169 71),Z2344,(R Z3916 u36 36),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z35,Z1341,Z2375,Z3944⟩,⟨Z386,Z1584,Z2748,Z4056⟩,⟨(R Z702 u94 94),(R u37 (R Z1888 u5 5) 37),(R u121 Z3132 121),Z4145⟩,⟨(R (R Z940 u20 20) u51 51),Z2198,Z3471,(R (R Z940 u20 20) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u90 Z1423 90),Z2418,Z3964⟩,⟨(R u90 (R u74 Z486 74) 90),Z1614,Z2821,(R Z4074 u51 51)⟩,⟨(R u71 Z748 71),(R u37 Z1914 37),(R Z3205 u122 122),(R u71 Z748 71)⟩,⟨(R Z1022 u116 116),Z2264,Z3668,(R Z1022 u116 116)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R Z1498 u89 89) u94 94),(R u121 Z2516 121),(R Z3984 u20 20)⟩,⟨Z540,(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),Z4099⟩,⟨Z778,(R u56 Z2025 56),Z3258,Z778⟩,⟨Z1129,(R u101 Z2322 101),Z3897,Z1129⟩⟩,⟨⟨(R u7 Z335 7),Z1557,(R Z2644 u116 116),Z4037⟩,⟨(R Z625 u5 5),(R (R Z1788 u36 36) u51 51),(R u121 Z3036 121),(R Z4121 u50 50)⟩,⟨(R u65 Z843 65),Z2112,Z3324,(R u65 Z843 65)⟩,⟨(R u71 Z1175 71),Z2348,Z3922,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1364 u28 28) u155 155),Z2385,(R Z3948 u36 36)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1589,(R u56 Z2767 56),(R Z4060 u51 51)⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),(R u121 Z3142 121),Z4151⟩,⟨Z948,Z2219,Z3610,Z948⟩⟩,⟨⟨Z183,(R u90 Z1431 90),Z2435,(R Z3968 u36 36)⟩,⟨Z499,(R (R Z1630 u64 64) u160 160),(R Z2855 u120 120),Z4083⟩,⟨Z761,(R u101 Z1939 101),(R (R Z3210 u94 94) u122 122),Z761⟩,⟨(R Z1049 u5 5),(R Z2275 u124 124),Z3750,(R Z1049 u5 5)⟩⟩,⟨⟨(R u7 Z316 7),Z1504,(R u121 Z2529 121),(R Z3988 u20 20)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121),(R Z4103 u36 36)⟩,⟨Z788,(R Z2060 u120 120),Z3262,Z788⟩,⟨(R u7 Z1146 7),Z2332,Z3906,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1562,(R u37 Z2703 37),Z4042⟩,⟨Z644,Z1845,(R u121 Z3040 121),Z4129⟩,⟨(R u65 Z856 65),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3373,(R u65 Z856 65)⟩,⟨(R u22 Z1196 22),Z2356,Z3926,(R u22 Z1196 22)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
