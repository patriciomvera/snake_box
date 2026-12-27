import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478472 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416622125) (lf 1843353) (lf 140204578824383)) (node (node (lf 7674638256168252833928) (lf 13422362691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723570860061) (lf 6913024035) (lf 3375405)) (node (node (lf 4228128799) (lf 126459138850916) (lf 4228128799) (lf 4228128799)) (lf 565315) (lf 68726792429613) (lf 3424613)) (node (lf 88859811120685952352403462) (lf 15906611405) (lf 1007699) (lf 1105999))) (node (node (node (lf 1368199) (lf 116559775957036) (lf 1368199) (lf 1368199)) (lf 132504104607917) (lf 68725718605909) (lf 3252619)) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (lf 34638576148511) (lf 13208400242012121219142) (lf 3326271)) (node (lf 14966841503) (lf 55531042021381) (lf 9298226494919463764140) (lf 3375473)) (node (lf 11879653543) (lf 12396576851988690042896) (lf 7986798647) (lf 17046683655))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 65425170161687) (lf 139103322218653) (lf 3293455)) (node (node (lf 10330428900450345598984) (lf 14362001487) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015911309471) (lf 1876137) (lf 3490121)) (node (lf 123705863938193) (lf 1477224663142154248) (lf 140203773485287) (lf 3391869)) (node (lf 1053937981860438178) (lf 8043744303020015894674) (lf 17114816747) (lf 125354526933016))) (node (node (node (lf 1433735) (lf 125356808634426) (lf 1433735) (lf 1433735)) (lf 35737953443865) (lf 140202699579551) (lf 3178785)) (node (node (lf 120409073885339) (lf 125358553464916) (lf 120409073885339) (lf 120409073885339)) (lf 35738356162593) (lf 16040943787) (lf 3359063)) (node (lf 1417379) (lf 1925315) (lf 13577380161132188794928) (lf 10470088732)) (node (lf 7449468971) (lf 14430134423) (lf 139105000063196) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 62125695672361) (lf 6376087579) (lf 140204511707326)) (node (node (lf 1269907) (lf 14227767363) (lf 1269907) (lf 1269907)) (lf 68723570745373) (lf 15504007331) (lf 3522861)) (node (node (lf 4228112407) (lf 131956831289446) (lf 4228112407) (lf 4228112407)) (lf 1614019) (lf 132507057873069) (lf 3359079)) (node (lf 100617059360931) (lf 1695823) (lf 679987) (lf 14362001415))) (node (node (node (lf 40133852209157) (lf 126455380754476) (lf 40133852209157) (lf 40133852209157)) (lf 132504104607889) (lf 51132995575837) (lf 3391749)) (node (node (lf 47830836387863) (lf 13422420040) (lf 47830836387863) (lf 47830836387863)) (lf 69823216672815) (lf 108203214782563297027211302) (lf 3440961)) (node (lf 35736342749209) (lf 1630279) (lf 69826572574827) (lf 3482023)) (node (lf 1400875) (lf 123709085556881) (lf 8389615723) (lf 94568200896536))) (node (node (node (lf 112161729937549) (lf 131953610063926) (lf 112161729937549) (lf 112161729937549)) (lf 93696104703966975552176150) (lf 8265136760400524181660) (lf 3375385)) (node (node (lf 10330428900450345598984) (lf 15301640271) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 140200551833775) (lf 1080990369708572840) (lf 3260747)) (node (lf 8264866511433774596240) (lf 745549) (lf 9372022478413690945710) (lf 3506557)) (node (lf 11068316686594672508940) (lf 1531287651155091538) (lf 16846119099) (lf 139648178307096))) (node (node (node (lf 927837191354318982) (lf 139650460008506) (lf 927837191354318982) (lf 927837191354318982)) (lf 94905178124558541550665754) (lf 15101321437) (lf 3506467)) (node (node (lf 981886983952621714) (lf 139652204838996) (lf 981886983952621714) (lf 981886983952621714)) (lf 96716463925156082222497824) (lf 62129722712165) (lf 3490135)) (node (lf 1876141) (lf 5436448837) (lf 16175177905) (lf 11543830572)) (node (lf 11879702699) (lf 999917328870719638) (lf 16980476124) (lf 131951865233436)))) (node (node (node (node (lf 4630618117) (lf 100067101294636) (lf 4630618117) (lf 4630618117)) (lf 35737416572945) (lf 16846135515) (lf 70927023841393)) (node (node (lf 14161240211) (lf 1835075) (lf 14161240211) (lf 14161240211)) (lf 35738356244511) (lf 1603345246266892386) (lf 3473719)) (node (node (lf 10805829783) (lf 139654083887216) (lf 10805829783) (lf 10805829783)) (lf 1613893) (lf 139104396091597) (lf 3506535)) (node (lf 8486285992611741450374) (lf 909391) (lf 16779067602) (lf 15301640199))) (node (node (node (lf 40134926082057) (lf 102266795671606) (lf 40134926082057) (lf 40134926082057)) (lf 3691405331) (lf 139103322218715) (lf 3547567)) (node (node (lf 84023517438318590189256710) (lf 15034024008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115691405487) (lf 16175128805) (lf 3178821)) (node (lf 35736342700049) (lf 98531217821735768159698950) (lf 69826438324327) (lf 3424627)) (node (lf 10994736874783114616866) (lf 5839167571) (lf 8523833435) (lf 10201096216))) (node (node (node (lf 647199) (lf 12482797626) (lf 647199) (lf 647199)) (lf 12752183462) (lf 69825364418591) (lf 3490073)) (node (node (lf 1269787) (lf 16107044943) (lf 1269787) (lf 1269787)) (lf 9371806279240076607646) (lf 7315742763) (lf 3178833)) (node (lf 10699552943005631823907) (lf 12175328519692063703106) (lf 70926084202577) (lf 3408255)) (node (lf 11879686315) (lf 1810645) (lf 68726792364093) (lf 102265050841116))) (node (node (node (lf 2214731785) (lf 116561118134336) (lf 2214731785) (lf 2214731785)) (lf 137451705688218) (lf 15101304993) (lf 3375401)) (node (node (lf 10478164998020239958028) (lf 131955757547606) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 96718788228421268019740704) (lf 59930565189677) (lf 3277149)) (node (lf 56627600613411) (lf 6241755205) (lf 958563) (lf 12483354682)) (node (lf 11745452199) (lf 15101255833) (lf 69826438225983) (lf 100066832859176)))) (node (node (node (node (lf 188423) (lf 13087637548) (lf 188423) (lf 188423)) (lf 106114751783081) (lf 14967070875) (lf 3162371)) (node (node (lf 1286297) (lf 15435874371) (lf 1286297) (lf 1286297)) (lf 69823350956087) (lf 1603345246266892356) (lf 3391803)) (node (lf 12819095707) (lf 46734143692805) (lf 139104127590573) (lf 3211631)) (node (lf 1333091880732508168) (lf 1958095) (lf 8523800679) (lf 16107044871))) (node (node (node (lf 24740957888517) (lf 109963377180726) (lf 24740957888517) (lf 24740957888517)) (lf 31339772698647) (lf 123709890928845) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115691372703) (lf 1892553) (lf 3375433)) (node (lf 106113677910169) (lf 44535120453701) (lf 140203907735787) (lf 3449251)) (node (lf 102815948431523) (lf 5839151123) (lf 17114833147) (lf 13892780056))) (node (node (node (lf 1302673) (lf 13893058618) (lf 1302673) (lf 1302673)) (lf 104465886920854) (lf 140202833862875) (lf 3375389)) (node (node (lf 10404368998033204142098) (lf 17046683727) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 70922862583869) (lf 15906726115) (lf 3424597)) (node (lf 11476983971) (lf 1925325) (lf 70926083956785) (lf 3539327)) (node (lf 1433647) (lf 12618104422856248672278) (lf 114852675792889672121417788) (lf 109961632350236))) (node (node (node (lf 11879456909) (lf 126456722931776) (lf 11879456909) (lf 11879456909)) (lf 35738222026781) (lf 6913040483) (lf 3506473)) (node (node (lf 14832378013) (lf 15436873830) (lf 14832378013) (lf 14832378013)) (lf 106115624206496) (lf 62129722662957) (lf 3342687)) (node (lf 56628540137507) (lf 100344827939109294114897932) (lf 974947) (lf 1597575)) (node (lf 16040452263) (lf 1843413) (lf 115457138711704186097745982) (lf 13087604776))))) (node (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 35737416622121) (lf 1646745) (lf 140204578693311)) (node (node (lf 1204243) (lf 13423370312) (lf 1204243) (lf 1204243)) (lf 35738221912093) (lf 7181459491) (lf 3391789)) (node (node (lf 6375612447) (lf 131956697071716) (lf 6375612447) (lf 6375612447)) (lf 581699) (lf 59930162339885) (lf 3457381)) (node (lf 100616656707747) (lf 14832738445) (lf 1007667) (lf 1695879))) (node (node (node (lf 1630343) (lf 117659287601196) (lf 1630343) (lf 1630343)) (lf 132503030833297) (lf 51133398294557) (lf 3285391)) (node (node (lf 30238247673875) (lf 16913031292) (lf 30238247673875) (lf 30238247673875)) (lf 69823216705591) (lf 13208400242012121219110) (lf 3350935)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 9298240007367613317292) (lf 3408241)) (node (lf 1384615) (lf 12396716465226540220432) (lf 7986667575) (lf 17046757502))) (node (node (node (lf 112710479126669) (lf 15033876534) (lf 112710479126669) (lf 112710479126669)) (lf 93694038668630720082395158) (lf 139103053717709) (lf 3326223)) (node (node (lf 1261025489527685128) (lf 14362992726) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200551866551) (lf 1974473) (lf 3539273)) (node (lf 123708011454621) (lf 1477224663142137864) (lf 140203773452463) (lf 3416479)) (node (lf 1053944579064422562) (lf 1744981) (lf 17114816731) (lf 126454038577176))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 1531963) (lf 8265145767599913156766) (lf 3359011)) (node (node (lf 120409073868947) (lf 126458065109076) (lf 120409073868947) (lf 120409073868947)) (lf 70922862583857) (lf 16846250155) (lf 3408215)) (node (lf 1876131) (lf 1925339) (lf 16175194349) (lf 11274616839)) (node (lf 4228243495) (lf 14967038103) (lf 16980590828) (lf 15033663516)))) (node (node (node (node (lf 1597603) (lf 131952670539816) (lf 1597603) (lf 1597603)) (lf 35737416605713) (lf 6107586587) (lf 140204511576254)) (node (node (lf 1728659) (lf 14228676692) (lf 1728659) (lf 1728659)) (lf 1564735) (lf 8634112179769926238370) (lf 3359031)) (node (node (lf 6375596055) (lf 138553901154406) (lf 6375596055) (lf 6375596055)) (lf 1630403) (lf 139104127639781) (lf 3408231)) (node (lf 127005875298467) (lf 663631) (lf 111830139851395718072385586) (lf 14362402902))) (node (node (node (lf 40134925950981) (lf 131952938975276) (lf 40134925950981) (lf 40134925950981)) (lf 8855234388183685070992) (lf 68725718556701) (lf 3482023)) (node (node (lf 47832447000599) (lf 13893173320) (lf 47832447000599) (lf 47832447000599)) (lf 69823216672799) (lf 15504007335) (lf 3473729)) (node (lf 18143888220177) (lf 56630687899719) (lf 69826572574823) (lf 3539313)) (node (lf 32438747504683) (lf 132505178579089) (lf 8389615707) (lf 100065759117336))) (node (node (node (lf 253969) (lf 138550679928886) (lf 253969) (lf 253969)) (lf 93696104730989123407757334) (lf 1826911) (lf 3408153)) (node (node (lf 1261038684137005064) (lf 15302516836) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 140200551833759) (lf 1925227) (lf 3293515)) (node (lf 1335331) (lf 745551) (lf 1974385) (lf 3539325)) (node (lf 11068532865974057410602) (lf 1531287650685304900) (lf 9372081034554964132026) (lf 92369446043676))) (node (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 138001528610971) (lf 123710025212065) (lf 3522851)) (node (node (lf 1286173) (lf 15034138710) (lf 1286173) (lf 1286173)) (lf 96718788228421268288241712) (lf 68727060930667) (lf 3539287)) (node (lf 125355869667490) (lf 6241787981) (lf 1085498367919390896) (lf 12214255623)) (node (lf 11879702695) (lf 1761493) (lf 2089087) (lf 138548935098396)))) (node (node (node (node (lf 1170973287317045253) (lf 102266124582956) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 62126769446953) (lf 14832853147) (lf 70927023841345)) (node (node (lf 1253523) (lf 1835203) (lf 1253523) (lf 1253523)) (lf 69823350956091) (lf 1603340847750594628) (lf 3506487)) (node (node (lf 12819112095) (lf 139654889193596) (lf 12819112095) (lf 12819112095)) (lf 46734412161093) (lf 139104396091565) (lf 3539303)) (node (lf 1384489) (lf 1712335) (lf 8389566565) (lf 15301927012))) (node (node (node (lf 1155085) (lf 105565330604086) (lf 1155085) (lf 1155085)) (lf 3959840803) (lf 123709890977949) (lf 3178765)) (node (node (lf 118209782145171) (lf 125357748158536) (lf 118209782145171) (lf 118209782145171)) (lf 106115691405471) (lf 1892581) (lf 3211591)) (node (lf 10625473221738958618640) (lf 7896134315035445444742) (lf 61030076833839) (lf 3506547)) (node (lf 10994736881380318609451) (lf 6107603027) (lf 8523833403) (lf 13087473688))) (node (node (node (lf 647215) (lf 13087752250) (lf 647215) (lf 647215)) (lf 12752183446) (lf 12913148743045081579550) (lf 3522841)) (node (node (lf 32437673631771) (lf 16107823216) (lf 32437673631771) (lf 32437673631771)) (lf 1581121) (lf 7181459499) (lf 3211601)) (node (lf 1368227) (lf 1695949) (lf 70926084202545) (lf 3441023)) (node (lf 15906218155) (lf 1761367) (lf 114852675792889672658419804) (lf 105563585773596))) (node (node (node (lf 3288473609) (lf 117660629778496) (lf 3288473609) (lf 3288473609)) (lf 137451504222362) (lf 15101206689) (lf 3408169)) (node (node (lf 10805813403) (lf 138552827412566) (lf 10805813403) (lf 10805813403)) (lf 96718788228420168508112928) (lf 68726792478765) (lf 3211615)) (node (lf 30239724216359) (lf 7315497029) (lf 958547) (lf 12886007872)) (node (lf 12819226795) (lf 1761481) (lf 115457138711704186634747998) (lf 102265856147496)))) (node (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 132504104607919) (lf 14698569883) (lf 3187075)) (node (node (lf 1745049) (lf 15436636262) (lf 1745049) (lf 1745049)) (lf 69823350956079) (lf 1876195) (lf 3440955)) (node (lf 14966579355) (lf 55530236715013) (lf 139104127393965) (lf 3244399)) (node (lf 1333096278779019272) (lf 1712209) (lf 8523800663) (lf 16107233392))) (node (node (node (lf 42334217805837) (lf 12214460470) (lf 42334217805837) (lf 42334217805837)) (lf 34638307680279) (lf 139103322218709) (lf 3211535)) (node (node (lf 1253401) (lf 139651399532616) (lf 1253401) (lf 1253401)) (lf 140200686117047) (lf 1892521) (lf 3408201)) (node (lf 123708011454623) (lf 44535120437257) (lf 140203907735783) (lf 3187075)) (node (lf 129205167038635) (lf 6107586579) (lf 16980599019) (lf 116558433779736))) (node (node (node (lf 1433745) (lf 116560715481146) (lf 1433745) (lf 1433745)) (lf 35737953558569) (lf 140202833862871) (lf 3391773)) (node (node (lf 10404369013426501148690) (lf 17047347326) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 35738356228145) (lf 15906726059) (lf 3473749)) (node (lf 15235080355) (lf 1794255) (lf 13577380161132323242032) (lf 10200743943)) (node (lf 4228259887) (lf 12618104419007622332438) (lf 114852565098911132447113276) (lf 10469629980))) (node (node (node (lf 11879587985) (lf 131954281152576) (lf 11879587985) (lf 11879587985)) (lf 68723839311931) (lf 7181475939) (lf 3522857)) (node (node (lf 14832345229) (lf 16107962480) (lf 14832345229) (lf 14832345229)) (lf 106115624206496) (lf 68727060930637) (lf 3514795)) (node (lf 56628540203047) (lf 14832771277) (lf 974931) (lf 13422362631)) (node (lf 16040583343) (lf 1745097) (lf 115457138711701987074490430) (lf 109962437656616))))) (node (node (node (node (node (lf 1335431) (lf 15033761832) (lf 1335431) (lf 1335431)) (lf 35737416605737) (lf 1008923978503880856) (lf 140203773386943)) (node (node (lf 10109185075051814371347) (lf 1597519) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 68723839311917) (lf 15504023779) (lf 3440941)) (node (node (lf 4228112411) (lf 138553766936676) (lf 4228112411) (lf 4228112411)) (lf 680003) (lf 68726792233005) (lf 3506533)) (node (lf 100617059377319) (lf 15906480269) (lf 811091) (lf 14227767303))) (node (node (node (lf 1122313) (lf 15033794604) (lf 1122313) (lf 1122313)) (lf 106114751733905) (lf 68725718605853) (lf 3326211)) (node (node (lf 47830433718291) (lf 17046683715) (lf 47830433718291) (lf 47830433718291)) (lf 69823216705583) (lf 13208400238163494748198) (lf 3375425)) (node (lf 18144022470681) (lf 117111747322053) (lf 1957999) (lf 3441009)) (node (lf 11879653543) (lf 123709085556937) (lf 2056315) (lf 85772107743256))) (node (node (node (lf 112711552966797) (lf 125356540198966) (lf 112711552966797) (lf 112711552966797)) (lf 93696104730989123407855654) (lf 139103053717661) (lf 3358995)) (node (node (lf 1261038684137005078) (lf 1835087) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 140200551866543) (lf 1974441) (lf 3195211)) (node (lf 123708011454617) (lf 1646791) (lf 8855513644349823500462) (lf 3441021)) (node (lf 1417261) (lf 12544308438262509879364) (lf 17114816699) (lf 131951596797976))) (node (node (node (lf 1695903) (lf 131953878499386) (lf 1695903) (lf 1695903)) (lf 34638576050203) (lf 9371954918371161129118) (lf 3391779)) (node (node (lf 837756402579759250) (lf 131955623329876) (lf 837756402579759250) (lf 837756402579759250)) (lf 70922862583841) (lf 9224444023324234498218) (lf 3424599)) (node (lf 1417385) (lf 1053962173398220994) (lf 16175194321) (lf 11275395112)) (node (lf 7449468967) (lf 14430036119) (lf 16980590812) (lf 125354795368476)))) (node (node (node (node (lf 106663500726406) (lf 138549740404776) (lf 106663500726406) (lf 106663500726406)) (lf 62126769446957) (lf 104576584825608357357961242) (lf 140203706269886)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 35738356244535) (lf 1876069) (lf 3408183)) (node (node (lf 6375858207) (lf 139653412798566) (lf 6375858207) (lf 6375858207)) (lf 1728707) (lf 139104127639725) (lf 3424615)) (node (lf 127005875364007) (lf 647239) (lf 2056419) (lf 1835015))) (node (node (node (lf 22541666230281) (lf 138550008840236) (lf 22541666230281) (lf 22541666230281)) (lf 3959873587) (lf 68725718491165) (lf 3514795)) (node (node (lf 47832446984211) (lf 116561655005256) (lf 47832446984211) (lf 47832446984211)) (lf 96114251522628260181950494) (lf 16040911015) (lf 3522881)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 62129856897071) (lf 3359091)) (node (lf 32438613270563) (lf 132506252353681) (lf 8389615675) (lf 102264782405656))) (node (node (node (lf 385041) (lf 139650191573046) (lf 385041) (lf 385041)) (lf 93696104730988573316399126) (lf 69825364451415) (lf 3424537)) (node (node (lf 1253527) (lf 15435874383) (lf 1253527) (lf 1253527)) (lf 7084410014100092207262) (lf 7449976939) (lf 3342667)) (node (lf 2886000675) (lf 876623) (lf 62129856946257) (lf 3359103)) (node (lf 11068532865973856059404) (lf 12544308438262509879364) (lf 2072701) (lf 94568469331996))) (node (node (node (lf 1140957193) (lf 109964048269376) (lf 1140957193) (lf 1140957193)) (lf 104466155389082) (lf 15101321377) (lf 3227943)) (node (node (lf 10478020867438799962124) (lf 125358687682646) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 96718788228421268288241696) (lf 62129722712109) (lf 3359067)) (node (lf 1368103) (lf 7315529805) (lf 974965) (lf 12214919222)) (node (lf 12819243183) (lf 15101255881) (lf 70927023726687) (lf 139648446742556)))) (node (node (node (node (lf 1105927) (lf 105564659515436) (lf 1105927) (lf 1105927)) (lf 106114751783085) (lf 14967070931) (lf 70927023743041)) (node (node (lf 1286291) (lf 15301640259) (lf 1286291) (lf 1286291)) (lf 35738356211759) (lf 1603345245797105732) (lf 3522871)) (node (lf 14966595743) (lf 55530505183301) (lf 132507057627309) (lf 3441003)) (node (lf 10920724719606218145800) (lf 1695943) (lf 8389566549) (lf 15435874311))) (node (node (node (lf 24740152582149) (lf 12214362166) (lf 24740152582149) (lf 24740152582149)) (lf 3959840787) (lf 139103053766869) (lf 3195149)) (node (node (lf 118209782210711) (lf 126457259802696) (lf 118209782210711) (lf 118209782210711)) (lf 140200686117051) (lf 15504023753) (lf 3227975)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 69826438291503) (lf 3539315)) (node (lf 10994736881380318601250) (lf 5704933395) (lf 8255266875) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282282134) (lf 12913288357382577569822) (lf 3195163)) (node (node (lf 32437539397651) (lf 16912449615) (lf 32437539397651) (lf 32437539397651)) (lf 35738356260921) (lf 109412288176133265261609002) (lf 3375445)) (node (lf 1400995) (lf 1679555) (lf 70926084186193) (lf 3473791)) (node (lf 15906250925) (lf 52232641372183) (lf 114852675792889672658419772) (lf 10469531676))) (node (node (node (lf 5436088337) (lf 15033958464) (lf 5436088337) (lf 5436088337)) (lf 1126004372998013082) (lf 1013431976714698912) (lf 3424553)) (node (node (lf 10537361549) (lf 139652339056726) (lf 10537361549) (lf 10537361549)) (lf 12953567408) (lf 68727060930661) (lf 3277151)) (node (lf 56628003282983) (lf 5167947789) (lf 958515) (lf 1597447)) (node (lf 16040452267) (lf 1761433) (lf 115457138711704186634747966) (lf 105564391079976)))) (node (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 106114751766697) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 1745053) (lf 16107044931) (lf 1745053) (lf 1745053)) (lf 69823350956063) (lf 1941733) (lf 3522875)) (node (lf 12819095703) (lf 55531042086981) (lf 9298240007368016167084) (lf 3285391)) (node (lf 10920724719606218145800) (lf 62127843418185) (lf 8523800631) (lf 16912449543))) (node (node (node (lf 9887797112474236461060) (lf 13893025846) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239992635415) (lf 139103322218701) (lf 3244303)) (node (node (lf 18143619768329) (lf 14227767375) (lf 18143619768329) (lf 18143619768329)) (lf 140200686117039) (lf 1974501) (lf 3424585)) (node (lf 123705863938201) (lf 1477224663142154308) (lf 132507192058031) (lf 3219847)) (node (lf 102816082649251) (lf 14698586323) (lf 16980599003) (lf 117657945423896))) (node (node (node (lf 1695889) (lf 117660227125306) (lf 1695889) (lf 1695889)) (lf 35737953558553) (lf 140202833862815) (lf 3440925)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 35738356228129) (lf 16040943843) (lf 3490133)) (node (lf 15235113123) (lf 1925327) (lf 13577312605488510795824) (lf 10201653272)) (node (lf 3154468903) (lf 12618104422856248573974) (lf 114852675792886373586534460) (lf 13892812828))) (node (node (node (lf 14027071633) (lf 138551351017536) (lf 14027071633) (lf 14027071633)) (lf 33539064438813) (lf 6778806307) (lf 3309867)) (node (node (lf 990879889489084556) (lf 16913268860) (lf 990879889489084556) (lf 990879889489084556)) (lf 12953452704) (lf 68727060930605) (lf 3375461)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 974899) (lf 13422878792)) (node (lf 1450033) (lf 1745049) (lf 115457101795695841518534718) (lf 11274936360))))) (node (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 26941055115281) (lf 6376104027) (lf 140204511707358)) (node (node (lf 1237139) (lf 1695939) (lf 1237139) (lf 1237139)) (lf 68723839311901) (lf 15772475619) (lf 3457325)) (node (node (lf 6375596059) (lf 139653278580836) (lf 6375596059) (lf 6375596059)) (lf 811075) (lf 139104396091627) (lf 3539301)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 811059) (lf 14228185172))) (node (node (node (lf 22541666164741) (lf 125355869110316) (lf 22541666164741) (lf 22541666164741)) (lf 132504104607913) (lf 68725718556749) (lf 3350935)) (node (node (lf 30238650343447) (lf 17047249022) (lf 30238650343447) (lf 30238650343447)) (lf 69823216705567) (lf 13208400242012120989734) (lf 3408193)) (node (lf 35736342749213) (lf 1026937276696404162) (lf 62129856929895) (lf 3457393)) (node (lf 1450153) (lf 132506252353741) (lf 8523849851) (lf 92369177608216))) (node (node (node (lf 94568470151309) (lf 126456051843126) (lf 94568470151309) (lf 94568470151309)) (lf 93696104730989123407855638) (lf 139103053652125) (lf 3277079)) (node (node (lf 1261038683667218440) (lf 1835215) (lf 1261038683667218440) (lf 1261038683667218440)) (lf 140200551866527) (lf 1646761) (lf 3244363)) (node (lf 123708011454609) (lf 647245) (lf 9372026984762365821102) (lf 3473789)) (node (lf 59926672416781) (lf 1531274456545771588) (lf 16846250171) (lf 138548666662936))) (node (node (node (lf 1695919) (lf 138550948364346) (lf 1695919) (lf 1695919)) (lf 94905178124558541550665770) (lf 9371950412022486253726) (lf 3424547)) (node (node (lf 981871590655615122) (lf 138552693194836) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222010417) (lf 1941613) (lf 3473751)) (node (lf 1876137) (lf 1679437) (lf 16175177937) (lf 11543085063)) (node (lf 7449600047) (lf 118211661586583) (lf 139105000063196) (lf 126454307012636)))) (node (node (node (node (lf 872488965) (lf 139649252048936) (lf 872488965) (lf 872488965)) (lf 62125695672337) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (lf 35738356244527) (lf 13134604257418382426180) (lf 3424567)) (node (node (lf 10805829787) (lf 138554572243056) (lf 10805829787) (lf 10805829787)) (lf 1859779) (lf 139104396091621) (lf 3457383)) (node (lf 6715398561535624495238) (lf 778319) (lf 2056403) (lf 1835143))) (node (node (node (lf 40133852274697) (lf 139649520484396) (lf 40133852274697) (lf 40133852274697)) (lf 3691405347) (lf 12839492372788972978204) (lf 3522821)) (node (node (lf 47832447049751) (lf 117661166649416) (lf 47832447049751) (lf 47832447049751)) (lf 106115691405495) (lf 1071983720075411622) (lf 3547567)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 69826572574767) (lf 3391859)) (node (lf 58827831877675) (lf 1728595) (lf 8523833451) (lf 105563317338136))) (node (node (node (lf 647185) (lf 105565599039546) (lf 647185) (lf 647185)) (lf 105015642742935) (lf 52232909938719) (lf 3473689)) (node (node (lf 1319065) (lf 15436734566) (lf 1319065) (lf 1319065)) (lf 9371810785588751483038) (lf 7315742819) (lf 3440973)) (node (lf 3422871587) (lf 876635) (lf 62129856946225) (lf 3383707)) (node (lf 11068532865974057410572) (lf 1531287651155091524) (lf 70926889361469) (lf 100066027552796))) (node (node (node (lf 5435957261) (lf 13893107776) (lf 5435957261) (lf 5435957261)) (lf 137451705688234) (lf 123710025113761) (lf 3260711)) (node (node (lf 10478164998020239958042) (lf 126458199326806) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 96718788228421268288176160) (lf 68726792478821) (lf 3490139)) (node (lf 30239321546787) (lf 5436448781) (lf 1007733) (lf 12482723847)) (node (lf 16040468655) (lf 1843415) (lf 69827243663455) (lf 94569274638376)))) (node (node (node (node (lf 73735) (lf 11543273516) (lf 73735) (lf 73735)) (lf 132503030849709) (lf 16846151899) (lf 70926889525313)) (node (node (lf 1745043) (lf 15302418532) (lf 1745043) (lf 1745043)) (lf 35738356211743) (lf 13134604257418382426180) (lf 3359035)) (node (lf 10671579287) (lf 55531042054213) (lf 139104127590605) (lf 3162479)) (node (lf 1333096279248805926) (lf 1827023) (lf 7852564565) (lf 15436144742))) (node (node (node (lf 24740957921293) (lf 13087719478) (lf 24740957921293) (lf 24740957921293)) (lf 1499191) (lf 139103053766813) (lf 3326221)) (node (node (lf 6715326495144419672198) (lf 131954818023496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691372719) (lf 1974503) (lf 3342663)) (node (lf 123705863954589) (lf 1646665) (lf 110621361574202983892762670) (lf 3252619)) (node (lf 102816082665643) (lf 6107619411) (lf 8255135803) (lf 10201194520))) (node (node (node (lf 1187975) (lf 12482895930) (lf 1187975) (lf 1187975)) (lf 104465886920854) (lf 12913288357382309134366) (lf 3277083)) (node (node (lf 50031738724379) (lf 16913129596) (lf 50031738724379) (lf 50031738724379)) (lf 35738356260897) (lf 16040960235) (lf 3391829)) (node (lf 1859747) (lf 1794253) (lf 62129722499121) (lf 3506559)) (node (lf 1062946280693907596) (lf 12618104422856248672326) (lf 114852675792889672658288700) (lf 13087506460))) (node (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 35738222026797) (lf 1859683) (lf 3457321)) (node (node (lf 14832345243) (lf 15302656100) (lf 14832345243) (lf 14832345243)) (lf 12953567392) (lf 62129722662989) (lf 3318163)) (node (lf 56628540153895) (lf 7315496973) (lf 1007735) (lf 1105987)) (node (lf 12819226791) (lf 15101239497) (lf 115457138711704186634616894) (lf 11274838056)))) (node (node (node (node (lf 1237127) (lf 13892943916) (lf 1237127) (lf 1237127)) (lf 106114751766673) (lf 1810525) (lf 3227907)) (node (node (lf 116558702772370) (lf 16107724912) (lf 116558702772370) (lf 116558702772370)) (lf 34638576148527) (lf 1892455) (lf 3277119)) (node (lf 14966579351) (lf 46734412128261) (lf 8855504637150434525356) (lf 3309935)) (node (lf 1333096279248805896) (lf 62127843385361) (lf 7986798679) (lf 16912539772))) (node (node (node (lf 9887797121270329483268) (lf 116560447045686) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 34638307581975) (lf 123709890863261) (lf 3260687)) (node (node (lf 31338296188951) (lf 14228774996) (lf 31338296188951) (lf 31338296188951)) (lf 140200686117023) (lf 1876169) (lf 3457353)) (node (lf 106113677893777) (lf 1477220814650114056) (lf 140203907735727) (lf 3375485)) (node (lf 129205167022243) (lf 14698602707) (lf 16980598971) (lf 15033630744))) (node (node (node (lf 1302663) (lf 15033909306) (lf 1302663) (lf 1302663)) (lf 31339772715033) (lf 140202699612375) (lf 3522845)) (node (node (lf 102814874558611) (lf 15034122324) (lf 102814874558611) (lf 102814874558611)) (lf 70922862583865) (lf 16846282987) (lf 3539285)) (node (lf 1384611) (lf 1794243) (lf 13577380161132323012656) (lf 10469212167)) (node (lf 4228243499) (lf 14967038163) (lf 139105067180253) (lf 116558702215196))) (node (node (node (lf 14027202705) (lf 139650862661696) (lf 14027202705) (lf 14027202705)) (lf 68723570860077) (lf 7181492323) (lf 3326251)) (node (node (lf 1302559) (lf 17047486590) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 68726792429645) (lf 3391845)) (node (lf 88859811084653856798556166) (lf 14027432077) (lf 1007715) (lf 1695751)) (node (lf 26941189365801) (lf 1843401) (lf 140204578824415) (lf 13892911144))))))
set_option maxRecDepth 524288 in
private def p2478472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171c137467f8362189e1a886270cfd02d605a825288231044207860a94eb0e041c181d694e7007c010825894e328a42eb4a6f89ae181a1bdc37b070215aa536c451089a25ca330c0550c721cec3304a6b80b601641684a6982ee299e29584a68e3b169c2eb463f8e3a18fa532c411082609c2531c5150ad529860a382fc94bf169c2fb4a5d8a7214242b54a5b87620f2252cc2b9056e01a252bc22513192956306860b0732137c12881870a89264e16482cb00d11b7636e89930bb9294e2eb8581078929461128068949f0ec41ed4a4d8a0213f44814a4b89c2070230cc73b0c320002524c0a107b5291e19e83d7148b1b8435c4a43921a16844264a4191ea168c42646cd8d9a0d4251fc0c913ca0bca51ec47913a62804248498f84aa094c0fb898e94771c0c2484a3987620c5c1e58995091d28de2938140946b11fc2408140925b0974146822d05d224b45104a338b020f22518c0a7014618824edc27b13b528be0b6825493eb0c5c4fa4a2d8b120f22515c5950bb628a64dd83c8944f062c4b74a258baa25942b04a23830625ba510c0ab0b46091a50fc32b0949287610f821500d1266e2e9870393361c0a328c9930ca1194e2c984f50ba9193639c864c8c6318c43294a1b8b7223fc48a83f911d118ee31d805494330cac50bc4790941285608d80e894271aa434789de922b16e447f85b9122a19de1ff88ba8c5718ac33b4a1180aa1b4439d8638941f061c1284a0d898e203a505c15312dd24a60038087125209540fb825293570df41bd85e8930b248c0cf46758e7219d248ac5b9130a241c45388db1356145c48a462d8ca2067431686789247248c33a4a0981660952503c279140d1b1e3638350940f04b41764a0584260984018819f0196252e33b87290c9d1b5e4a586d694071264500c6ff0ce526162dc8985122927fe3e4840111fd27d623c848e922b16e446d88a7122a23fa4c2c3170b2e139c24c87030c561b6c4fa88fe8e5b11e41d8859f0796261436a874f0e5927f618b849893d702344f549fb88f227e627c849093ef12542c283ca93eb0ffc1f788bb11ea27ce18b898693e300c406549ef83060942364c27705d5188e1a886230d9127b60b9829f048927ae08b80e893d31bec32849e784aa0944050828b018a0ba44f2c9230c99278e2ed857f0921278621885e4922b17a42f185bb1229277e2d081770489277610684fd0c2e276a4d4c5ad0c220a8c2ce89a90ba9276e2d6828d0baa276649b82ea93af006400d824893ab12442bf85d4933f164c4cf49d382ee065a4a6c5830afa25324e8c1770335273e14c861505d51b863a786e08c37022420980e680eb01d40cb819f03c6015431c861b0cc21b44099803107411a7e02a82ad0c7e1c7434f49cd822a01ec03449cb85320baa4a4c9490d2d2726114821b00d1271e03d81ef00d1271623c84909387169c2ea49c189ae151c0fd81f504dd0f3e2ce82990a560f3a2fdc3b107b117e62fd85770bf126fe2d98266937b15f42c185f693771d1436cc7390db126e62ce82a3048d1b163628350936f09dc43349b591fa0a1441249b3858a0b1c03449b188b6182a4d7c5bf0b8a244a313c6270d99265e1588996934b043c1388273022626924d6c2c304a526ae2dd85bd06c926a62fb89610e7d25de15e82bf00d11c264bb8708934f0abc12949a583e601a232dc7430cb5268e2dc85e09343171413a499f8b4e14042ea499d92621292343c1cf0d0e17524cdc7290e8d266615d8608932f0acc03449958e061ca436d49938df61d224c8c1ed131f044c034465f8c62197a343c7470e521a1a4c6c21900d1262e39186ff8e861bfa342c501039e1a1424c49898a26178a4c3c3b10795195639e86548d071d0c341493992721bfa445c88b001926161d885970b15260e0b388b293031e1c45f8068892f073c24b86858d0a1c0639c870090a7214c3b8800c92ff15c4250466f8e3a19ba4bec56f0ada25364a682ea923b253c44188ad0b2e22cc2ca88b9115625f42dd891c92fb220c45685971166165445c88ab12f9247624e891d0bd125f62f285e30a1624724bdc92b0ce125e608d80e692ef1d3c3904975854617da345c68b0e9e19224b9c05506a218ec4b8c73d0d8925be1288255023a02e24b6c5bf12d711142f249698b72178a4b3c93705e525963a0872292c72584390494d8bea1d364a6874c8e1b1ce438646958c621a524b0c74f0e99257e05588ae92bb1c3439c875292b716fc2c84959825a0bca4abc44b0be525563a9868f8e721a3a4a9c3d912a31d4c372c7390dc9253e1fc88b0929b1d3c352494b8e86192a4a4c74f0e7d251e21585d6928b1cb42c5464380aa189c32149438276051c0344941915e0fbc458493f8c5a1b7249ec3b1115d070e0eb8155038524ee49b82ec92731d0c35349378d4e1d063a18740926b0eb423a49338b4211e40bb8491094624c637e892f8e9e1c22496c6a512571d3c3454929801a0644493c08704a92496003816a92471ce4354492181e203bc01c80d501a6188600080550c3a1cf431d461f8002188430f491f8e521c0a48ec9151161246e36f82e90d5b18c435649198d4e245e3a186d6922b10c421e8364828300041a8861f0e6e1b1a09bc141026e01a22b9c85510c2216c18b83c486c30d8400643cf82ee096c251858704890f1e1e38573079d) (q (ReplayFast.packedGroup 6 0x114a550c4e70ac100ce1028277153e0bac06886a701fa1a0c01981ce953f081413b82eb04d21a643534a9d9256277a4d0c8250d930814364476992c217d2056c237015a1da44d0875c9537277c4bd819695330a8c2ce822d04be26e44518244952f0ffc3744a958bca17a42dd85bd0a362a4e00580090e652a462f285e90b7616f428d8a8d801600244294a898016002438a4a7b8bca17a42dd85bd0a361d3e005874e815b02b43f987f10f962034441886b0fe9220e3d3822d111e0a3450386a51256288440cc8030f070fbc40240ad815a20b43d488110f0621ac40a478384be1f34445888307fe2092056c0ad10961eac41887cf0f0621ac419478384fa0984102812d05e61aa432680cb006220e41ff8842815b206453d87c70f5a1e94056886b0f5d02b644780ad07fe1efa056c28d045a09f410282eb0d4a24ac4ef87c30d2e1e0c35386830f6e1d6c3d887b50f7e0fbc3de83330b460ec41238245015e02b40b6816f151224542f08a8f0c3e2a343144a8f80720c640158624951b139c545c037039d2a264b085b30bea14942578477090a25142cb87c094f720644d089a4914705cc45149a594f629f44d28a8787fe23f253dca7d134a0ffc53d4a7d909e21ac43349a5845a097c4d288b910fa00c447e83ef11e6168c055889f018e244c324892b0dc228841248739051605dc225860d05f6242c23a85650a8601fc11549a594fa2692542c031113d29f643580ab045a097c4368031113e031c48a887f0c9224ac3708a210e720a2c225860a934b26941f78a7b90d621d24d2c86b10e5268644589a107fe0fcc3f1820504be04b417986a90c9a031405588ea93430814445825f11061f44116828d05d61a944958a2112531f841f787e2914f06ac31048a382de28c244fc0c70d1626e244dc319078d225e10485609127165c4fd488f84b609743d3488b91161f3413b87d0911709e41418812910704b4441828d10262154102888780620bcc442c9e50195220e17686a50d4e1aa449586970c9a03140658027006200b444088a9103621543c1822d146205bc0d682450af218e240cc85b0f762004473883f0fbe208440c887110d717a42f282f705fa16e42b481ed05a220de02c822a903309f40968205125a1fe646e87d787de237a3d9c59d04891e0e1168173035609142bb82668a831ff43fb86208873150424384e4874b0b0c4d04325864a0e9421c83868ec317243b082708f030b0c3bcc5c504dd1dde40384f510151dd620987738b9209ca3b0c0e306bd1d3e00487288e8700243974075820201d239ec00312511cee02f89a48e73168c53e400d8f36003239bc78f0e6d1cd63cf87348e671d7439947318eda1cc2397c7730e5d1ca63c3888a8e4f1e2c39447178f2e1c9a38ac7610e2d1c3e3c987148df71e8c38746f78eca1bea377c7690ded1ba63be86ee86cb1e0c1b246a38f021ba21cac0150d450c2e011830a85ff1ddc17f4333872a0cca19ac39506691bb63c186ec86630e34198432f871a0cba196c38d06590cc61818330865f0c0c197432d86060cb21b2c77906c9002e0058364801300241b2400d913e003239bc89300191cd6451800c8e671ecc0064731906e0032397c86b00191ca6447800c8e4f226c00647178fae003238ac89700191c3e453800c8df71fe400646f790320032377c88300191bb6443800c8dd3221400646a38eea00321afc35f00190c2e185800c85ff0bfc006430d861a00321aac35500190c3e187800c80031a8c00046a18d461a8231bc6a30c6d0d4637b835080ab1bdc02a466d8e6e19b235ac7370d691b1639e86c48c3b1cf430e46358e7a18d2317c73b0c5d1abe39d871682a31abc0a840138d5e004a33dc6af0cf51a2635786888ccf1ce4333463d8e7218f235ec7390d7919963a186648c731d0c31c46258e86189234cc7430d31198e37d86628d9f1bec37446c18df61b02365c7290e4d1afe394870e8cd71ca435f440d8e9e1032320c74f0c8102163a780848b171ccc2c546698e6a162a333c7310b151996397858a89ab1c5426a440d8dda1032331c6ef08190de6367837886a31b2c1a841518cd60542322c66902a1190633181508c7b199c0a846398cca0542042c6450109015632080548c5f18e402a46298c7a0152009c62f002518963148012800318940004075871601d2490c27d124124a6004892894630064518472d8b2e1cb24fbc59713ed1a162c9868494c3087c5304a35860e28d251cc597147127061cc89c093bb0a144ee49a580ca26924fec59713f926e611689b88303006c0c0417d803605f20bfc01b02fd14de1c8853688a70e3c2294455871e1152191c30106450cc600e8330865f0074197432d803a0cb21d0c38b07410e8e1c583a288af0e3c22b40b1803202c24e6c2c314f5271e1cc89c68a8b0e5c4e640b9803e02e205bc01f016d0646010819088cb0e642a2418f8042063a1e0c39708c90c9e18683c086130c2419345478732151a245c30f0915119e1cb846688c70e5c231433386160cca2a4c3990a910cd61858334949707d4525461b81ee186a541c47909452a0651985d694ff0aec17d4a7d876202ac1ec463f8c7e015253dc5c50c1d25c6229835112e21bca30ec61d00011a76357869c8d2f1d3c34b499180f626424a2c74f1289085e111821700d129e60dc826e94ef) (ReplayFast.packedGroup 6 0x1b7c3758b47120a12cc48588fd07de23cc1d8832b0b3e2b7a5a3c597062e23f45a2c3ef130e23ca571c8e70f8e2cfc571891316870aec17b4b418322001c05c4b3f83fa0bf2571c5b3167e241425984bf121622e42958599006223f41f788f307620cac5714b3f8b66165c47e83ff07de22e44798031062e0ec42cd83cb0daa1b7c36d89610cf619ac48f8199068627f40b6854d04a20a2c2fa4b3d84ee09e441687eb1677058404a8734830319b40c044e989d22ce623d8490966f14a4274855a966b0c441c34b3392c6156a598c1fb0a8d29ee2dd850b0bcd1d76019875d14f620fa562c293140d29ee3dd885b1662239426188ad0062282c53d882104c2081413b819f0c561aac175829315892cc653d854b13d529ee45f8a7a965f0bf417b82b914392cb625c847910c527ee408884513f6211a595c16d01420962594cac110e92c9e00c8017018d2c1e052861e93430a6c14e86288ebb00cc4d0875d14162c1a592c31716470cfc24a8b1d8dfe1aea55fc6db123e1252505cabf0bd217944f585690a0e14442de849d05fa05ac437800a8ebb1d745058b1c963f2c64588c7070929282e58f85e90bca282c2dd85bd14360a4c59183ff164a2c441028ad10a262abc28d88d30012027a588c26105d61aa433a819f032e00c40b68b110efa02544b74b2584ee09e4568851315f52c8e2028b21898623ea58fc3ef0bd217942dd85bd093a23ec289851102d6231c0054b1d909217a42f285070a2216f457f49a180662684583854b157e27aa571cb1d15c6157a58ec32b0b3e1c8439286e10d7a2b7e1eb8adf06812c6e295832b0b3e0ec436186eb0e260d0419f83d707b612841ce8319089a029451a4b198cf6067a58bc995092127ae2f485e50b7616f424e851f02d60e140038153013e09544f580fc960f20cc435cabf10d526864d08b0710612c5642a8b1387fe217a583cb0114171dc45488a0a96030fbc42f49a18eba2c0458389a0962309843ec812d15f926862f48261042612744d086a90cea065c0b68b0f84a2095408e8acf810e02e24d0c5e514360a4c2dd85e909ce098410989a10d92281c1ff8b0d0062067c33986ff13fa209c28d8ace961b206c3ec8b0b82c202543744b09825a1f8a583c2130bca286c149826107de0fcc4d086a90cea067c582c031116126861308a0713422c0e55587e29603098410985e90bca139c2dd85bd14360a4c57f851b0a2e204442282770d92269435388470dfe12e44fe883895ff20f400580090e612bf60cb816d13cd2bee55787e895f30bc457bc923032d2bd6370864895e7245c1e34af183ee2bbe0a981909317262c2ad4aed84a60954575c1f703212ba60c88ae7800e027a572c5b304c92b8e1cd8475089625462f9895107ad2b860f7846495b30c5c24a49a58b660a4c3a6c2eb0e9a09923aec7ab0eba1eb456d89a5157e282e2f4849d02d6001c50549a58f7a0ec43df83ff0f6a26943e284b7097a1f0c3e0859f0656165c18b8479092a1bf438286e10d820f5c56f833c934b1efc1ff87b50f7a0ec456c89a50f8212cc3e1832b1586167c2d982930a5609943ab87550d9e1b2c1eb855f15bf112c1cd8474934b165c18b89a513fa2b76382893f07952b6e1f787be95b308241098abf0f51269627385e884cb166429585f4806700cc13288e7134a1f1a56bc6290d6a0cba56ac6bd0e492b4e0bb8ab388f2129253ec31713ed269643e8a7d12261e7c46b823705fa0bdc4bb821f13492a160ab859094fb219c47e825f07de0ffc47988b901562a12132c033046e09945488a7c9543144c2f443bb8062067a14fc25f019603140168a3084cb00cc5508ab2810b0a8414f86430c5208b40e781cb007600e413281ad035e1b3430f8a3107760212545c3b501460212103c20715152b4640f882b0a222a9a567c5e5159b16f4565c8cb1593002c004870e958f0ed41e44aa195420a8c562ca1b0bc92a8655f823710d62afc4388aa1158724542f24aa190ea21c412f822d0b662a8443d8ac30d1a1bfc1ff886d0bd2139c28789fd10ed2a8612f8aa115872884560c3ef10e52a8640a82090b3a1a4434786cb0ea617dc225847507362a842f44abf8bd22af40ea82fc957b17942de85e91577146c286874390de002c3a14ab3846e1ebc54a886a806700cc5598866957313e44fe4ab3851a08b43e3888f1566288455bc8f3156b0fbc47e4ab38f8e1a4c4f488fd07de0ffc47988b901562ac601880c6815b19ac3274033806602b4548c859152102b60568a958f722a52557c161155b02540064aab82c22aa604a8736815b223c2f285e90b1a163c2d285b90b7616f450d84e70a36144c0568397072611d446340ad8b3a0a34004800b001a084c056830b0b3a08b44dc8a2113be091405087270e2e05b41f783e9095e0f040318546815b1a4434786cb0ea615842fb839b089611d439b4033815a00cc1a9805d00ca0d6c0248a9f81fa02540744033806617942f485bb0b7a2a341be838501fa0254074811b08ea217a019c88f153e1ea4146822d0bca17a42d284e700652a7e447828d0bca17a42d285bb0b7a286c2ce8a9f12561a3c35287530d9217dc2258aa706fa11d44d04aa78012002c3774a9f8b3a0a341168a211372028c0538a9f154b208c1f78824953f1b2435289610bee16cc0758a9f0812036432a8aa38de6))) (q (q (ReplayFast.packedGroup 6 0x2a3e495824494cf07dc0fc8608914307c44504a37946a29e439a4a3581be09c2493ca2117a21ce2450c1590381155e47e8c0b121e155c40684c70976130445c890b120a303431ac3170b2e11e42cf832b1472261c36a86db125e19ac250854d0679155e0c988fd078603ac05d8557120a12cc25f890b117218d44f486cf17aa21f41f788f30b3e0cac52780a10156212c1298255056e2ba231ac557120a12fc45c8c0b121e18d443e812d140918d63888557120a12fc45c84b31216302c48788fd07de23cc2cf832b114219243708a4f014202ac31a884a914319e43888557120a12fc45c8b3f0aae241425f88b90966242c479832b0762167c0188c0b121e23f446a88a10f3a097c4258169105a18d405080c307b6048c37186e7151e19ac1a0839b124e15c425284a102da14ac6038250924f167c1d880a107b61b8c48b80bb14b60dc420f842308ea047c05c8083146a28da31ac25304aa0aec0b68a671225155e605890f11fa02ec3cf85970c6a242c25c88b900620c5c5a286790e0a29f436f86db0c6219ac5ea834310fa0fbc59f825f109627f42ab819902da249c4b74b3f806227c40918b3f033d2d1649f8b448c6b12340c98c0b11fa127c1ff84c8807f03bc0788105007e18d431d4c0b91fa12dc26184bd121622e44828479181530361f788f298170c5c2cb83ef11e61254604c995130d28de25284a102e228da603c2bb122530160bb89df094e300e35f86909673009c06544f189e22ce2600c3b7077205025ffc3db07ba0ee430f844f8d8e113c3144bfd815202943104a3d841213e451e4a9d845e08c430e4a6393a628f4338857515390eae2d083ab0b0e16144ef8bd107ad0eae2d0817704b6129438987110d2a1b3c4ef858907ad088e11183ab14c52fee4b385dc97f313f427a881302d221825fbc3ef10b92fd612f8be097e7097c5f8c0ab17b52fbe4e18bed92ca156a522ca4506812fae142828710261f440b08b5897d314942504be782c22eca5f2cbdd0a022f8e48f87470ba92f8601889d097bf088417e4bdd8a0212425edc3cb0dae031a5ecc48f0b0a0f125ebcb0310492f56130812d13e12f4e27e820914492f463678692979f23e41f788ee979b12cc5e5c73d013d2b561c5838d168e2b541a04bc98cd61b6a4acc21312b12f1e12f826110650496069812501dd2f1652c82f69787165427a83170baa2f063a28bbf8e0212624aac22d0546277c4aa8ae4977b06bc01d897297771d1436c83c697731d1436c83c4972b23145ca4bb78fce025438b4b9f84262e7c2ad4bb585ee0bf410f8976976702543944bb1846611f43324baf8b5a0a044a349ed845a27b2150c22d014e0a825d6c58509492eae29c85c10c0d2ea604a86a2974f1b1c23e861e974b08fc0ce4ba384060a6c1754ba18d8e1ad44b9845106592e7e5c985d50bba0bcc17585a90b56109c09481e712e52e7637f8917064227da5cdc2a30be92e661d983c4972f1e6444e8972972b1e3444889729727084409882f295532aa43f14b9182d2058c5c7c6ef012a1f325c6c30506020f12593c47d09212076593875d12e5205e40e8767102e25ca5c5c8c9112a1e444b94b8994f616f428b817e970f0efc2c84b858bca2e0e2f485110a0e2e062de817e96ff149c2504b7d8dc20f6a56fc2fd15be0bda5bdcb7716f32dcc30f4b7782de065a451c2451146091a5bac1310c512dce013819e96e301141c34b2b96560672150c2a1048d2dbe15d825096db156c2b081e5142328441d04b6b91ae002c004873496d316f43a7c8bf0e9d143e28785e095932d7c5644b67874e11d25b2c0a1145d2d8e016812b01952d86289851b16b92d7e287851716bb234c005800900192b2648188cb0a222b2255ecabd10292d6e22c847496b302544294b57805a04c40654a938f7216ec2de8a92885f17cc1e48371085d2d5604a873296a720940b488f696a3006400b80c8968f0e2c1c8855e95470dac1b483c6950f0c3418785908de31b141b8c3c906e20f2a217c6230de210ba4f5c3b301ae108c2f9840c910717cc229486b851609923aec30506020f2a337c61d1545195e094810b018917ce1d9840707910a961c8838f0be505361828307128903662d982a50a5e17d2019c0330fe6200440689eb029a2b0c3f8888f0f4e17ac32b88830bd217942dd85bd02fe144428d880b0fde09dc06c4657825a20143e585e90bca16ec2de817f13560e1423a80fd07de046c233417f8ffe2a1a0a6c9eb10d61fd206cc5b30b3a0a3411682ed0d4a24ac34b8961137209144df82690eba17dc2fa80a3014e07940a6840901b205fc337865693d720044f5880b098612f425b87fb100e20242cb831708f22afc505c3cb076220624f5c7f310021e9c2a58a0b169627ac3e5812d168e165c4038b5115852d1e5a5880116a61fec40283ef10062b0c1d885b30526166c5a88807062e0f2c36a86df0db62584356891f0bea0bbc2a7849893d72d1c4f54b5387fe20125a8c293096620243ae87590d5a0bbc5a7c20d169b05a43f74b4b84ee09e45a4c7ef0f962d1e04a8ae382c21bda543c00b00121bda3aec29315c900ce019875d11ce1f1c543890f097a130c25b89051172242c2cb8317006211e424a87050d820cfc1958ab695bf0ae44e44a879096219c3e388e715c621f41308213150e22e40188b190d86) (ReplayFast.packedGroup 6 0xe920c2c185059209424e6c2c318ca273265ac58107b52f8e27a8be318fd27362e282c3139a0944129818507c2119426e8590975b021c12945dd975a0f6a2ecc5dd0ade1762659c4fd138531ee0468c7a9963166429584f5163a156c145872104a224bc0b68a82963b169c58e4caf82be1bea656c2890fbd32ae04a8ca982be1cda653c09502be1c9a652c363089121562c988548dbb165421586dd0791328e0b389c511ed32862158a70993f16542eb85d5085613f45eb4c9d8e1e02543f24c9b8b7e09c264cc7cf012a057c3984c97883e179264aca230e69324e142899e94e316545384c9190e608344114c8f90e208344104c8d90f208344144c8b90ee0834413485589ea215463f4c8990fe097442641f383e60702643c5011455321643a825d1085320e04a873099030af429f860898ff164c27a89c4975f16545d74c7d87320e5c303424d845a0a8c1264c7b822e02e263cc4590b86182a63bc18b04a91da62d385990a56270c5f7873f05b61da263ac42b14b531ce47f88fd0c2223ea638c9170dfe27da544c59b11d51f763ee8a8898af169c2cd84f5166614a429785930baa315c39f839d073e258453685f6934b18544d249cf84ba273a5c3c5c3170d0fc613e82688617277c51087c2816f0d94004800b061a0c2c393845b07d20fc405b4ba78b5213bc2ea4a3b88f62e9a42bca3b133d1ac621288568c33160c2ea43238c321ac419145438a860af43044c67888e14442f34c61827e04d40344c2d85760bdc17a8c69138d309622d86069627277c0bb85870945284e2c085da939716a427985d48fe7184c4e5408f811e1fcc42f84c1142621841f7885d18c230b2580c2250432089c4bb82f70a8a182c30685c10976119242ac703138515ce12f819e811f31c45808b1310c612e442a8031011e20c4055825f0ae6307e31880c690cb1bcc22a45738e0e15cc4338b1310c612dc43284b310c213d460f8c250931314e15e8942984b2c4c43184b310c212e442a885f062e30b2310c17302de1882611c31717b5301e25c840496272c4c047883118e2097c0bb8c0710a9308618c83ca980f2c045fcc5a101560cac5fc83db0b1216141248c0309492fe62d086eb0dce1a5435f82490b0e12925fbc58907b52f262d080ab0656293a599cb330be92e9637f848e973f06744bd824a96b3097c318867b174a032258ec2650a5613d45994b158dc2293a513c48f163a0cf2509c57310ce13142608c5310c9215e2d585d690a7245c1e24851862e291a427c29904b6284c295821312991dc63a086e28edf1afc36d408f98e2023c25b8863097a21842618855098a1fcc018885f07de0fe442e885b06560c5c19f8bc918cd126e2258be8811f2c544328c07066e023c43084c917f2308c24d885b062e27f44ca8c6689371dc41f58097144e3092047c865180e1fcc61187ad00622fe42b98867183e1dbc428885702c605a424d885310260824047884f17a2185c1308c1110be2c6433a83f90e561d2c3548b9f10b5023e0478b590fa1023e2b9886705122fdc5fc857310ce184442f886907de0fe415d885d10b6094c1d8842b011e28ac2d2859097ef30845fc857310ce307c21585dd0e8a1b6442f8a5b17ed31c661187ac980f307c25d8863098e215426088610ae6219c27a8c0710b627d4382893f062e319a637c32b07b531b630685c308c531ae2e085c304a6094423180b90c1a001c2568191098a1192634c11104a5319e60f898716032c0442e4c6587c6094a631c6111385318626384bb10aa30c44314951876e11342cd852b0656254262fc29b053a25ca62ec4eb0b52175262dc52f0a5225ca62cc2ed13ca03225fcc57317f2219a62bc4f5144931561958340942f16642958a169433166c2958a1898a713d44304c51850a0baa627c71107b915ce2b9885e989b09942bf84a092a7094412a828b0142254c2fc46338c5e18cc01e4c4b87620f5a624c33d094224bc35c4c478b0a1282243c4870b21311614582e8988724bc2504c41840a0ba261fc479186d30f62258606987713e42ad4a919522204a61cc0ab04be304c0cf81230ce219cc17b892b0dfe0a2c248858714411c2638484a0986f1b8c5e2c6ff092926366138bc514b204d44c682f4984f04fc607c22505f93026124868b018d2cb61d883c907ae2a3648b86e28ae72a34607886107de21741fc885b07fe302459687050bca24fc20f85729813139c6134a8d90b216f42dd8a8d087a17a4607886109ce0fe442d8c1f07de21741ff8855062e30244fe4c35891e30ce4ca83c4986311e451c4b2d983e27f42488b2d10a930be383867b077530b61fc885a985704b41e48c298dae03122b9c3b10786307c2b94c2790b2178c2f485bd0b7610f45464a1384260a6450989ce984b025c4294b45968a156a611c40110bd2bd61ec8af501893086603885a983f307c42f43ab86560eaa388c6cf0e212bae5758252983f301c42d859710c21654607886698371aa41744c0f90b2306c2de85bb181e2a3460ec43d0bd1306e2f285e30862303a60cc43b0bc9305e26b85e2982b00c4609c19f12960322608c26104260eea5f4cbe90c0d303e42c850b0a2e2a32606c9230339302e4c282f2980f0fe442f4beb906216b44254bd184f62faa5a2c6cb0d5528a62ca842b14522eba59fc20d09fa0bbc574c9370ba9)) (q (ReplayFast.packedGroup 6 0x18443b44bbf8b2a314a5d2c597177d0c061808ba497fb0e4462d462180361882589c5a116252fe600c8bfc97df1684602444f871e113a536c38f14d92cfe30b8b3e97cb164c5f249eb8c222fba2dbc5b713d5294e2cf8c4692a31654529432386020c8a2d8c5b112a10c161828c00972f23445cb4bdd832600ca2a0c7630a81263e00f898e90ab184442a4b1d8c222c72511c0051445213e30a884e97670b2c6344ba78b262f725c9c26117252d5e1308b56951708c45454b6184be2fe2071c5c901c52cf62c98ba6849b167412641a581760692568c27b16792a9e5538ad08e77016439d4b5f813a2eca5aac09916a92a9e2868b60903f142c5af44398b8210e219ac81f154d008e0118334999b05640c84ccb944219a634a8668985710ac615476f8ede0f2a664c67b032d214e42986ba815b02b40644cc7837609ca662c50d0bc5330e38185da998327940624bf982ee2fe265fc6430df2115265bc8db0016002437d4c9f8d520bc2644c095195d256613089588ec314342f441f3856209cc0aa81c081c7038c00383630ec207cc1394c858656311e370892f188e0f6a61ec317079530de1578250868b0d141f44b898bd22e242f24be98a16178a4b7c01f12dd0cce0118332816b296405a80688b1731ec1294225888e17a210cc2f505ee086463041a5898a00842638cb719122fa425d858b0982069464283ef198a286411283f9198108962cb831704492fa6424825d10f5288e0038a2297a3025c39b4a1f88f2287a5d2c315063605025bfc479062e165c61b8bc894730cac18b859708f228e258ac3f90f7d28e611284a4939b095408e8250844b1c2c48b8986834b21dc12e8844804313140d282250f36234c4878cbf044a069448784bb1472131c43d825d004221220d2c1a5044a131447d41a5844a28e426084c7139a131425d83ef034a22dc48183f9121223c442481650b26239423c8bc910560c5c37185011749273611284c1092e164c2608a39044a125c26384c509760fbc43d88b707f22424478825d11ca11e42cf832b10920c5c0d1849504aa1bf40508b14892f13144814225947213042a58497044a21dc12e884511ee0fbc5bf46398ee21752112c497044a12ec2a58a39098e18e41f783eb190a2734458808f0b5a30f427a88f910ea237c4fa8bd10e06327a31cc497147218e41fc8be9190932562e282c30c1130f630b88748c73131c51c84bb092e18e45f4c54b16ff068c64a82550f0f0b2c5674639996e331466086350b1721e412e8846892f089425d854b1472131c0d28c3d092e0fe41f7858b0c722fa446788bf0c6a230a31cc7970f0e18d43c5458b91561df45f44497987a22c425d88c7108623e43c78165104a162c04784970fc6309c663458b856a330a24bc2890f1a231444884f50b2616b45f1849711d60fac46f83170856314a24bc22d0b5a0a2423c85a109ea164c055832b1992176c216858b0c72125c5bf84d51801125e18d8039144e156424b4639845a11e42d08179035a129431c870a8b170f6c367858a89ab149c0d784d496ff1c345bf866699931d143808c7e97c7164c5f14b7f96fe3002663c97719872c0417a4ca585fa0bd415e8c60987b13043c988cb16020bf417a82bd128623da26ec3b1085628aa112c4c1044a1e4c4658905197e130411289050976152c51c84c710ee097442280218042137465c4225897628e42638225187a329465b8cc3198a331c43c887507f218d46604cc78976330c662825d108e18d441f83f919093316439825d1081330e1f78c84998320fc12e8870997316e4528c60b0c0e07ec5284ca58b7212ec2a584c70042061426e8a510c0d13761f181a304a9060e1ac8ca4804316e425d84c1192a0b2c56782550042060c54385b9012e022c20285910916137426c860708d2178264ac18504a62954635c11f159d30f611284bb1472131c45c890b19722adc1e9879f0c6a239c04b8c94982f27d452786cf0e09089651c8225182e1e7c46b8977184e1fac2ab8c64982f152c26085b918fa32fc2f285e30702059428f84d70c0e11a43c7446189420f742928c3c844b152c0d28a39098e089410c82f4844b152c25d8c170bd6118450d85c11172242c42584650b4218342258165105a13e411288f3065602ac1ee86e30dfe27d4632c8e707f223f2112c8d7044911862a584bb182e31f430586090896149463288b91216212c23c8c4f11e608961f5846111ce01a42ab82250fd6318417d4c4f8b420cac0558c4f0941319663e8cbe982f01843cf85b90c12294660b8464834b0aec53982bb030a29541cb81a5030a0aec52a839708da11745288a7e834b319411281a500d2047c12b4c658576295417d8c69198231946354cc185760bec6348a5509762664232836318ca118a629c5db0e8a1b643808bd897d32c0417a8c5305f928e626087c1098e1ed426284bb0f8a1f0c3df847907f20fbc3dd87bd14722fa427a87c693eb165c4fa4be98656167c1d883170b2e16e423c8a390796139c36a85e1125e11a45f44cbf8b7213142608b0112d2179417e82f5070211c40898977184e32fc0b2851e997f0e041b184d70892181c1f58462997b1824303812108c532ee18b859708f227d437e8a27125e15442504a53922e1d04529401f803e008412a4cb99096097443e4cb790da097441c43a598f6) (ReplayFast.packedGroup 6 0x2872630c7e10b3e1f9a5dac8b50b3e22ba597c8450b4623b2580c9090b3e23c256fc8090b3e200a532c8f914b3167c4754a5791da167c48049f38b4227ca50ec8470b4623ba502c8490b4224224d9c9b311e527e6411859f105127ce2cf884093930fac1fc88eb0b46210a4d9c59f1215017602e8ce88433017410c499780ba295a4c5c05d1315264e02e8ca49323017466d40b780ba02da05ac05d0169263602e898c931f0174580497780ba31824a1c05d165d24c602e8bb491b7017456f400980ba002246bc05d1439002e02e800a91a7017452c48cf80ba2642465c05d1325231e02e89b2918701744bb421780ba085a45fc05d131d22ae02e89c890df01744a1485980ba265a034c05d00d104de02e8136907b10dc2868cb68fff0174532800906ca2a1a3dcc4bb0966201a376c4bb09721fea315c62b03351abe2bc856d13f118865008c108733280424a43938d5e1b421adc4c5121101764638cf300ba12ec467839306b50e5e5e486eb0dce1a5435f8a210b0e12821c9c05d11a6130426388cb0c6a22aa1c4ca19126227d202ec05d0ffd0d7610684fd13d50d6e46183ef118d0d4e19583d6849713ec2ec41f384260baa09ec6210491030e27e85d480cf0a1c4ac406583e609c202ec8c700ba21bc032883d07320a64469861506a60d6c1ae80c30fba10043dc812d07fe333c4554065918e0fbc02e886f06a60d6c1ae80c30fba234c68187b9025a064c0338065140a2b3c455825509722bba061c8c700ba21bc061813d0f720e240918a0511a5030e1f788c300ba21bc1c9839708ea0ffc1fc8401088222ac45f87b911ae1654469841f1822092c52d405d9a061ee446383ef118633d445f805d107a02ac06186ed00622d8406388cf0c9612cc48b88cb0eff165c4f946ed918e0e261ff88aa80bb34144638cf111b6064c1f783f907fe230c45f88ab076200c402e40c39a061ee4130825f10de20f467d88c707de230c68187b904c221bc12f883d07f222fc1d88cff115600c40c9805d871212cc4658597062e017409180c280bb22fc0c988d30a96019c02e8393072e11d417e841f03fa08ac1e286ed0dbe021c33d8a2f0331030e1fc88bf062e165c2cd88d3130e1b5436f86db12c218c4335891f01860d0c19f80a107aa094c4d3828b10b216cc2fb855513f90e261fc88bf11560fbc46188d30a961dfc1c4806700ba233c2648b1b02d218c411582fd0246019c06180a104aa341e0b1819099ff0ffc4634c7d8b2a0c5c27a83c5164b26ec2e9464188fa19021ccc39911b5234e46388d308021ee2469c8d3098622ac25b88cf118e0fbc461832b098a1ffc67f88cb08f200c41fc88bf0b2e2c921ccc06700ca0e5c1cc860d18fa17141664d058f72340e20088c69a030a145f24cff897a234a67ec1770485016611680588ddb05843764cfb99e2236a67cc7410ba933c61cb839919e133de37f89f4933b11e4195899d13e933d61fc88c699e70fe445f4cf185761832677c20b12e533b6096892c8fe71fcc49b89c299d708c4051824899d3111c21b800a99cf11042f24219984e265c10c4ce5850a314449b899e99c316542c988e0953f2a7c488861310f510e621c89c499332d8445b497b92f6274a2bec4690c0d092e49f86788487092c2be8242929700c40ce894b018d2d6e2e68c72953f185c308887e8a8f07bc2a3418183022682369c6d3074129ae055845293f7201410988fa9317146c286800a8f6713d424c43818b7209ae2f183810bc9089e2b685770ba9016615187b28087010c04e883e80871db441e80950e6205540ab80591316210c4fd85c70b92089c57f826b04da03f4021899684d709ac17b49fb908609cc07083c30b220fbc1934779856a1de24c5cc6101e60ac4136405999c2016221cc52b1315016607c884901d6025464c8c8310221cc40b188451062165c27c815505fa0bdc0f6822b00b201fc03c8a6b0bd6210c671884b17d60d6413f8a9f083e089c2ed84390e8a1c044fd4a9f96b62a7a671c44115850ebe2c883af079103e607c8ce18286210a07ccbdf01f208a417e437f8a222bfa07cc2fd107a1db407c89c905ee046409080fd00920dfc67046878b2614043434ce188ea210a66fc5070bd1337601680c899b70bf417b822912ed335e2808c87862e2efa113c433087e2bfa07dc22705f903e607d881101f2107c04e80950e62335c425883f0eda20f417e82f713920acc4188beb04fe210c1f78163108221141d88c8699af10dc2238cd681f7336c07d4c83812a058439840fb844203ec0eb81551905336e1c0850915fe10cc4214cd98b9203841384a7789b629da66bcaff0b76319a66ac4370bc9319e2f285e318ce10dc2838afe99a7141c2f14661920e0a6442245cb88560ec4538435f950e0d841af85ca826719840994cd18d16091a667c21300620984442c88505e1306e33a8c1a98d302540af873498b728044fe4c538aae1faa623c28b051a182c2e2808e8e1b11e42ce8177094a1c4c38686950ea630ae4de89de980b00c433d89d09743165c36f83ca96db006c5b6442f8eba10ba59fc30317410eae12d83aa8a47167c51c451d850a2cfa071c00301c50d6628e83590a45021613e808496db2d1c5b649538b36254a217c38f085d2f362608bcc97430e3c5d04b7b84be2dea451c25f114530062ca8c2a8ed3)))) (q (q (ReplayFast.packedGroup 6 0x210c05e861511f6352c42f822d0d660f9e25b88f8832b0ba449686a911d619d41f340bd9086201410287e30f1a224446285cd0bce048c0988129017a217c01985b304ee1b24116841f086e111c35286a71a2624ac34b8961122e132c4f68a9904d217dc1e3864308120c7c36640bd900a081442187e30bce04c409485cd1a960f3c47c89c102e614bc21787590d2a19ec12180bd032910be2fa85f90ade160c547842e9383352c42188050f1a224446286290c7612cc47b859709f227041dd8b73032e2dec54e83b50d1a1a4448b86cb06e22db24e0c6710ce624ac5ce8a9c8bcf224446282f10d4a1aa449589610cea067c016802711462a642f38583011e17d42978d4a8bcf1aa433a86a512c224ac3c68891118a228c54e89bd0c76114447583e787760ebe1f988b080bb201410287e3012a2aa40aa815302ae058c12a896f11ee165c02e861511f612dc1f988f9116211e40188317163d01762cb80a1100a08141f3885f0d921a9c48b85cd096a048c019841f00ba16ec1d743e78b7e352c139895b0a9613e407b83e70872179c47c89c1095d12d666082f0853f18541e788f91122231417886a70d52193433a83bb116212d447b8b9d032e05cc0b7829e9b37057c5544d9982be00326cbc1a50fe136566c58b489a2f02246c8437f9b2a21242de85bb06fe345a6cac84918ce1f3a6c9ca790e61364600f8d8f82aa2a1a64fc64d193d36363ea809505fd362e0af8165171d345e3e78d170bd1362648b8a32953b2a744514d87801e18ca548c5e50b7e2a42519c56f14652a3e54786d49b0b08140cf4d8383ea15226c0c2610c96193432d89170d5203c41e382f305da2e8c5c9801106ea081401f4d7f92f61efa575c08715d628226bec5110bd135ee14582930f5a16fc64d85e30bca09ac2098a771a4935e62df85e499df272c6774d778c261f8c584893b885624ea6bac6bf0c9d352e2df8d4a8b5f13dc51d442f8b0216bc217497b9aea23fa359c97b13bd0cbe359832e989b14ac4978961189935d61d58d6f82be354a6a5c5e51a9a09ac6a54d4d99a623ea69fc11507812fbe0af885381261ca22f7c5930c26096c10984f50fe50f3e12d8299079d126627389fc879f17bc1e74493892615c424c468f84de1a3c1394813905a09ec409433d862e214c19e468f8232039a2f7c5ef0d1e160c4ef47538126058438a468f8a5609942f7895d162517be34787530d221afc0bb85ef04c90f3e14c852b0bf21d643aa86950d7e0f3a4d0c1771505213e0bb80588f1f058c38b43ab87fa0eaa221c43508851c2e0bb8a1e875702646a68843100a21d446f87e307ea100c47588b107561e3c2cb88f7109e35ba1d5c25b0532185430988fb11fa12dc47c83ab02ee0cac2f68bef094e08b4385885f0dfe16fc2f18d4f09ce34123c7c3f511d6237c3c788fd050e34fa3c7c8430532100c46f83f511d60ec4458880504b61e3c42788f9096612dc47b89fb11f60c5c6b9882502c2268442f827905d61a9c48b83ca934316fc4d04d73957224e46b9484f880622c41fa88eb02ee213c51c88f6909f353c427828302d220926b9c20505060baa49dc595050e24ec38e4d7182c61cc26b7c4b311f117462e883c49ac31d2c3568647840a314229ac49d0bc502c6497892b053205dc4ef8c2b19fa2c4c118810b0a6a02c46b086469adb14346b5c0090dd135a628688108a3314646a44d67864212526b2c827062e206a615c92b12c230aa6b1c1630ded20c614c82931061358631f8211032d2df60508b7c999b06dc6664d5d8bf635726afc0f704e535761ee832b1159356e1098cb09ab3084c4d2412f88360c9a093cba3024e0bb409782f29aaf11e45d34d5581422bb23b7c3b1062e1dbc50c4d3f8c2634fa6a9c0930e6d35460af87288bdf15fc2f784a2987f165c61f4af184a62bc412a4d4f897a23ea619c479062e30cc24a4d4d8126033439b815304a9352e21b8d12987f0c5c61f4d498b7e178a6a3c3fd11b907c6137825103e23332038c071026535163f38d4386561f624d0c093150d04be10889a0824f049c097862895af0e3456b4d4180320074527878895bb2b7455c4d3f8b4e172a243c5bb090d34f6474859b11b9343e0038d0e9a7722ec2cd88ae9a731fb42cd87e09a6702546994d37812e2a1a69ac87304c2200a699c6fb0b361c9a692c00b1a4934c62e085c3001534be2e28a349a5b17a428d8a929a5724442cd88f09a53244c2cc890a95132a2447f4d279226166c4794d2580121cca691c8250a1a344a690c5b90c11347e3de859f0f852fb65f685d49487290c68ec5990b3a211a520ca410b3a166c4204ad98af215b456c4d1b8f92166c3de483d8bca09ac2f187ed107a20ba67dccfb0b32166c4774d198b72181a616c5b91859345e21b844715fd110e2218d1284b30b0c12c4d158012002c3934d138012002c39b4d118012002c38b4c258a763092687c18b12dd343600586e8985b30b44cc4d0b99f6008456f4b4394ce064205ac2bb16860bd403d801f04a207ac05a4a0d941a22ea684ca1b12d529961f583f914c9341647b89f511f1340e46f84410fbd33fe45c8989103533ee67d890c84af02840b6828b04ad33ee2cf88f499eb185c47d4cf391f233c62d08842831f054c0c74ce991c6336e2cf88dc999f0fcc1ff8a64994b07744b94a1d93e6) (q (ReplayFast.packedGroup 6 0x2b8c20087a70f8e1f143e18d5b0f81004e01c802900262c42000c0010a62113436642e785a60e24130825d1b2e02ec02e83ef05ce153e0d18b0e85cf0174169838904c209746cb83ff07de34d43fd854f10161854173454f876212dc25e8809100e0bbe19585230efe05b436a8b7d04a90b9e1c4826100ba0b4c12e8d9705ce0ffc3fd83ef1a6a02ec2e587b90efe1b6c48f86df0d5a1b544b08d0f003e2c3c255830d011e16cc1498b4b0bea27f455c8d950a9e04b417745cb8a961fec40484c91376341c58742e785a60e24130825d1b2e01743b484c5098e12ec57185cb116a22dc45c891d05ce260a571c6130c2a243a2e5c38900ba1da426085ca9377094c12880a102da33022e5c05d07121da426284bb0b962424487890319ee059441545cb871201743b484bb07de02ec26282d304c209746cb8a230b9623cc48586351209172e13085a712fa26ec47685cb193926ee2d3859509ea0c5c2ea8ae31376261a3b4c261101a184c2d3897d0ed212dc1ff8bc589662d363fd880b1786201a3b4c5a70c260b4c130825d1b2e02ec4048769098612f41f787fb100e34d418b8523177205b43e58953812a25ba3b4c80912fa165440587690eef202c3bb84fd1699223e23c8bc48bc310f42f043898712185402e8953151e223c26287c492a710043e284c3096e12f41f787b50f861f04205c7bd1afe02844a9438980ba0e2420584010976223a6cfc5b702812ee61d88bb888172a3c2054d9d898e22ba67bcc930a021d1438089f4953330ec27c8cf70e45102e6ce840b00ba1f0c26387b5098a1f141f787bd0656313437e816509822a643d44d9d87122a3c447c88f0f5530ee1068c3a945f24bc5178ab28ee31dc41ed4d6387fe22ba5e0cc930a022f025dcc595177132ce2ca89030fd20c5c5dcc42b1772251a2e5c2870b95315e1428cb2928f1654143894687132a3c1c445d1884e1b121a9c3b106a50b9e65884f505ce1da22d7c5d113e90e2602e85af098a131c3e287b509761f0c0b283ef09821ea43de87c109f20e2251cc4210bad16be205805d07860b4c3d38c5707de0db43e184b71a1e1f1410982cf14720952167c7a70f8e0ffc3da83ef0f7a0ec425b87c509661f0418b85971a1e17ac00f87b70f621d6c1e1816d031a12ac18687ad0b66358c12982cf022600cc20f843d08620f1454986d50dbe1b6c2c889610cf6247c19385f70332124c24a8083089a00ac2d74d63878628e65aa895b810e027a186c95b01160c321b6c05d07fe1ed41f787bd06da1f146bf84bd01421f044a9c2550e2305b451c436d80ba0fbc3de83ff0f6a0cac24f83b10f4e1edc3d8875b0a96084c2958c4d09921c84388825512a602842288cc1149e05d437386bf06d91c46295849f02da1c4405082531a0f07dc6834c57881601742178d630f860ffc25b87c504260fbc3e287b50f6e1ec43ad87bd18ae364625987c09ac710bc2ca840b00ba157c12a80a11afe358c3e24d7f89860fbc25e87b50f7a1f041958c3f149d358e2178213163a1f043b48d4b82d213f43d4455f8b4e16540b6855f0e7e175c21584b50f4916c625e87c08abf24bc4b082650f8a130c1f784bd0f6a1ef450f87c086db0cac29585b10abe156c250836d073e11fc4b94cc18a561c42651c4fd175b14ac4f54b6d8b2e2c82388c32b149e1c442534b2189f210e258fc1671ac5102e547840a95c723c43b488ee95332ae43e0440b87862a6206dc40b076a036a54cc2990f560a2c1298251010e12d404f4a8f88020172377ca8f02ca057c3774a8f95c61fba265c31711ed01762f582d30786132c02e88fc89972a3c2658a99100a17ac169897b0b2a169c3df84c51b3623ec096851c89972a64265880495f304c431d4af3897a23da54cc2d30bd625ec3df8261151e0f0c02e88fd0b4e184c2ca8a99040a191c1428ce50d4e23dc3a085d509fa353a54cc5eb05a60f0c4bd87bf04c22a3c02e88fd1aee03ac5eb4a8f8532210c14589c184a6094404381530e6d26f6579864a86bf02540b0835e92fb0a141438d949107059440187f102c2094c05986f690bf0a2c3308bad0e1d1ace41385f982c232722f3c4bd108912d60a98b54885f0a1c3d282850f5202f60b08b5480bb25ec6bf805d025a10bc05e8261100a13140b284bb11f6209447c8615041a0a0c17786a50d4e25843418ae50bce023a05ec0bd025a12d22f3c5bf1952059c04488f704e613e42b7c1a90395132e0b28824896b059425d84c5104a23e447d82830c2a083429582e912fa1a9c37f8167194613e447b442f85160a641498843053f023c0cac5bf1936345c13740bd900a04b405e8843032a2094141820505d21aa432689f11162132c09686a90c9a1a9c48b86a512c224ac3c68891118a2d5c59c84b5153a228c05380ab0de615d444189bc832b201409680eb085e0a7c30a88fb131216fc42f8279032910be0fe89fb1312144c2df85bd0b7617a42248a7507060dec0fa81c2853f0bc4354864d13e222c414f8b20817b201409680eb017a0a0c10282e90d5219344f8842f1161132e30a8b20885f03ac0e2809f000e12fc0b540bd900a20940b0809f010e094c12a81f702da064425b88fb13f6185457c405d9afe1f8c05e8cab100a098402e40bd85160a641498843011e16fc51a8d9104dd017640287e31afe25ec5eb820500ba) (ReplayFast.packedGroup 6 0x242a000c05d0302000454787c7101a0b9c1ff88b903e307c425e890483e30c5c01884b71216155c3f58ab716760cac416833f040a2c6436140018302017400083ff00ba1fec2d38613096e202425e83ef100e200c18b8cf717722d22000c181096e01741ff8181097a0002058c2051631000605881f100ba1c341f78001120222cc47685af96c22112000c2e70c2624ec2d3859507861aec1428d3508f216bc454883911021dec457817701560ec4121868d0d221a4c34a8b9d0cca1afc3678ba1045e08c44d08d5d063a00022d7c0310b5e0c5c2ca88ef108211e46028b108d77184c35d88b5115220e4440877b0ea11aee3a983b10b2a0b9c01883170d762fc442346bb80622d8435d47538c2623bc46088410f1222343a8470d8bd60a643308847107200c41f786bb90720c5c23c85951082157e1958b2283e302c40f8855e8b5f0c5c2ca83b106560cfc35d89170dfe16ba2afc2e70c2624ec05d805d07de1c342af87e1012a2c3c0a987268abf157c081470d916617e40188827040a2614323455f8b4e184c2af88b508f234044b8455f876201741f7859505ce00c418b80bb161e054c6aa8bda82071f9c3ec87e51a8a040c0188317067e028451786b8885f02540b0872683e30a4c047828b0176017412983ef026731ec12881f104da171c66688a082070ec43f387d91a8a30fc1ed40bd825a19444a340b1830212f40c084b70302130c0588285050e02f404c87528163060421789f700ba0fbc20085a70c260b9c3e1875b0f6e1eac3e087b50f7a02c418b832b05d60bb45d18bb90e1a08440818132885f27dc309805d080210bc3e18d7f0142157c12a49f7897a0a642d3861300ba17ac58684b713ed2c363d5866101321f3c1f784c3108220e418b8bb893ef0a2c02e840104a61f0c0508d7e8cff04a45ba435d862e304463886728303060402e82e706ba20344fb867e929b084c17382eb0d5219d45b986bd0d4a24ac0188317068615341cf894d11452b4e2cb86a70dfe1a944958317073e123c551c587114527de487821309660ffc48288b900620c5c58c86df0e0e27da535c675033d19fe0c08a8f0f8d0a9611685b304260b9c17586a50d4e1aac495869712c21bfc3658b3700b227b413382690bee05bc20489fd09ee13e433f418186ba2b8c0c0880b054a29ac142828715f620aa535c05d096b23443cc859509660ffc48188b7062e2f044158aaf0fd204b42158d8117a90a9654787c483030d74571818100ba169c259897d07fe2d320c0c5a715c6084c1528180853b05846c6418195c60d7425a818109660a7414285a7137629ac27a86b294d70a7414285a713760174508c3ff0d66258c58649719616206a4b1cc5b18210a762d389bb0426165417382eb0d4e1d0462b89c309ea12cc359418195c612d42d389bb06ba0a640c08285053a217e3e78c8310210a76145821305ce0174129825107fe0284043829b82da062c4a586e883030a6424f82e703020a6c259884485370b9c24f81810bd612cc14d418189ea060214dc28b04a2062c42f41818426169c2ca85d50e961ab45c987450e021b6433d829d05360a645938a250fe6067400d81808fe7005c5518388896b260c2ca835d15c60b9c25a8a8f0fe51d4e3a987cc8fe710bc3f940bd8f5202f43d247f384260bac3538741138613d46c844b58532017425a84010f5512d614585a715c60b9c02e825102da12d420082130f4a251c664874a8eb300c40ce47518532169c2ca82e70ea22e8c1768b930252190c37c87770fe61cfc4e185d7084e25cc26685f50eb21d5434a86bf16251fce4958c2b14d633f23bbc421076629c23a8c5a70b2a1a94353892b12c230ac3a08cfd0bea175c05580a70a62109c2108970871300b40188a10854b0a944b18b4686bb2b8c1c4835d101a243c48583cf10950d761c48ae30b2a169c1ae87f11016202414c82650ea21d0462b894716910f5604a86ee86bb0e2457182e706ba212414c83d512761fa465882e7053224241ea893b0fd2169c5b6874d955e20aa1eac2990b4e0b9c3e2809907aa1fa44158d61128d0f56049874c81630a6435286a9125624bc615867519fa2b4c1ea80b086bb169c2ca82e704260d7442387770f8626ec672890102d220a414284fd0fe5339614c821319ca34d64148d0782c22eda3bbc2130b2a1ddc2f787f3120213f40b488288eef0a1c04c87e686bb084c1e7852b06ba20443bb816910891dde27a843887132b8c1c4880d0eee2022328c65101891e76098802f147d1dde405852b0b4e16543bb897d0baa1cfc497896104ca0a2c128816d1506201c0b4835d0fdd0e261c48ae305ce1e7448589090b4e2c6e4dd8213176e058c0b08153120220a4128828b19c91e761c48ae305ce1e7448785a7163524ee096893a963702ec1e18b1b105608145b684bf116e00c458c874b128e33063f48cb182c62ab25b6c903169711e46804b1b955e32c23cec38915c60b9c1098b4b0f3925665ea89e512b11e7646a879d01760f0c6608b6d120a12fc45c803116322c6c55b4cc1905a2cec658c161013e2df60438aec969714ac10985950b4e32c44dd835d17221aca1aec28506b926ee1438959126f24dc4a3474d82c200322e5c2130e990e2602e83890b96260e54787a68b97017420087c70f8a1f0c2ca842f042614ac6a589ea8713))) (q (q (ReplayFast.packedGroup 6 0x1d823eec12d18521dfa3b7c4bb098e22d23b0c05d000212ec48483ef097623bc1d883170b2e059456e88288beb00043b084c500ba0fbc00082e712321dbc6ce85f50c2a131c45b45f5898e20e445b82990a5617d42c18a210fba1a424a6c4d9091517d614c85f50eaa1f760b286cb1876206a3b7c91900021f745bf85970ede212248cc59700ba00041ff8919116e059430a881b041a2c8248cc00105de1f72447c1a304a11f7647886150a5605943ee476180ba1d8400047dd9532208a3b0c4c507fe10043da87c50c2a14ac0b28a990f510bbe1d882ee8e230cac3708a49145d19b60948af882fb19b40be4665897624221e7c3ff116d01664be8bc280030f3c25e83cf00b20004173805d0ec2023c405866509661c4440447618b7e2e242f1826b0862142c0bf4711969e26921e7c05900ba00041e787610f961f741ff87fb100e0b9c1f7871110051d862208b8319cd1c4618b8597025a282c36f8631018a028405587f1096e09543888808879f016402e8001079e023c447827904ee1f2c3f7844119ce2c343b08b80911f017400080590fba0b9c1e7808f0526202c30a80bb100e165c2e683c307fe1fec18b888f0f96110401985e90246139c1768ba50d51223e503891914151d46132895d14310f3e2df83cf0ea2178c2f2826b08620a923eec05913051d462df8d49161a14342f2843102fd016602e83ff00b10a9628f84db04e602243474059854a017400082e700b20db633284bd09660db445a88b704262694047873d8b7e14d2332c16906fe023c44582770882339c53d85e90b7a145c19a437f8b7e0f3c332436d89661cf4047816906da0dfc2208ce714f617a42de8517103e00240058213134a1c5a39ec5bf079e178c2f2826b0a1610c440f87dd0c2a25621bfc7e91ab21f9a1b6c293025a2f544fb864d0c2a1aa4620882a80b30a9402e800100b20db4228808f06fe09dc39e437f87860dfc3ec844119ce17a466f85bd0a221b4a1bfc73d0176114404780eb06fe19bc41c473d8b9a33fc40d85bb0b7a2c34369c0091a190dfe102837e8cdf12dc5e5437f99da0fbc457436d80ba00041738451011e152c1bf866f06da16ec2de8ac9183a2b2a337c22d052600c42a58597062e2b14337844119ce17a466f8a028cdf19bc3e68989161a2c42337c031040a067c338892b07de28843f0437f81760dfc42284b707de1cf458781530e1d0dfe018854b0176165c18b8ac506fe12dc1f78b0f02da054c0cd8bb7111e19ca228c5bf131217942f1826b0862141c005816a80b30174000894d00b21144047827904ee1f6440d844119ce2c342f487610b7a262c6b544518b7e0f3c2f285e304d61f6421882831036262c6b64059916e084c30a877b11020a9402e800105ce114441c8299139e1a9435386a90d5624ac34b89610cb619d43658b730da6023c2d9822d054201644dc85f7144209a40b780a3081219ba369c2130ef6220445485bf079e17942f187d9083e139c096856101e201bc1b78a9d0da5114648e88b704261854459877d0ef6220445482a50176017400082e709920fbc687849f1ac61d441d8875305d6009c01686a50d4e1b844b089bd011e16cc06c8bb10bee2fe42288ad7149d26f6687830d09562c3a4a6c2a500020b9c02e870d13a60174000894d120626f4569808f04f209dc3f288270882339c586876115992b4e2df83cf0bca178c13587e508620a0c565850d104d26f6109861500ba0b9c4ac89cf0fca1a942208d791256023c4dc80ab07de23b24a6c05d00020c5c4a68ad3137a023c13c82770fd220ac2208ce7161a1d842de8b5c95a701740008ad5011e09e4591844115a617a2591c88b161a2c44167c5e5059e178a588c5bb0b7a1f72586c43d0a3617a256ac5bf0bc62b4e2738962929b0c5c2cb803100ba0b9c4a68ac50fd2110467385e90b76280e2de84e7154e0814501819e958b2f5432589170dfe29f24dec5bf079e17943f4841f137a2f524fbcbd513ca2b124a6c317053200c4173861504260bac56a86a70d522e7435e8343067e0c0c4a68ad293a700c405d89d312062114480861504260fbc5358d0f0d521d44178812d1939274e4e988490c2a27dc547808f04f209dc3e788110882339c3b085e90b7a146c57f4a8f8b7e0f3c2f285e304d61f3c2188aff050635a2418c28b106216fc64d826f0bca178c135841309b62bfa4fbc213006202ec2e683c312b21f3c2208d790066048c60549d3806202ec1f78b0f02da0d740cd88f10ce6245c3bf497197aa1b5c3bf47538c2a084c4c282ea8ea3007c145829304a2023c255830c8e1b127c26442a5951e0a9235dc20514c6139c2f1436d8bc61794135850708622b2a152c2a5097a017400082a50d761ea43da82e70f82165c18b836d0f56102c25b87c28d77144c4c485e9087a2a4a205c479040a0e644e9436d8f821ed425b87c307de102a167c50d08621f72152c05d059e0a94259840106d919962f185e504d6142c21887dd05060cd21b6c7c50f560db43e142a5859e0174000840105490f3e2208d7886db18541e742a580ba0b9c3e287b10f6e1ed43d587c10c2a35ec1b687ad054a09e413b87a50f5211046968ce686db16fc2f185e504d6339c21887a51a4a35cc28687a8859f017400085cd05a610043e28615042635ec1f7836d0f860b3c587418196c2) (ReplayFast.packedGroup 6 0x18bc36883a28037006c47e801b05260fe447342938bd600041f78d268037006c260857b0526006c1d584b3100a0a6c1f584b5916223ac4218b6111f10b9e23f84a0853702741738b09096a184c143829b05da1aa4326880513e222c2173c2e7096a0a2c143880504a605a40508825040a09843098b09160a28fa093c0ab12561b8409345cb85a609743b0457b87f20a4e149801b11be01746a744b58fc60b9e04a81630e6d0a6e13088048527006c1d582e7011e0a4c13d84c1053612f425a857b100112d6309805d0002202c2cc84b512110b9e26082e70536172a2f7c16116bd172e25e85cb1002172c2bd828502d220822e5c05d127633022bdc5a70c2623942e584b311c50b9e2f5828b05320b9c41f805d0002188442442e7898202ec173436b814228fa173c3ef096604ce0998252853709843b48800803b327c064401b803623f41fc82e68037006c00e82e6824f2fdc510401d87f223da00dc01b05ce0a1c093401b80360b9c00e83f9053500761fc885511f61314402401b85ce253c00e82e700360fe410185ef1085080e47c84b711f5006e173801b024f0fe4093401b80360fe4448401b875604b401882610c26302c00d8203042201441a3834b069a0fe45ca401b825a00c413086130af602841b580c9003618ac327457b84a60954145816d05da248c0cd453187f2210a1b5c12d04c2164c2d3861318b228fc06482110c961d041b585d4803b0eac17383f907d622c400e8127813a1f8a00ec8c5112204b423c859904c2049c00e8d7516a1049e09388ea86d72cf435884ff18bd0c562c9831509fe0dac513442d880e0edc1eb4127865600c423c82610c2604b460582030422049c212842d0a6219243388b390192066c0b88bf88a631664309892f12c212842988a6d18be297a093c12d006209842c985a70c26281c38e831b0e7e1d2c49786ad0c62198409380c902e22c1a2b6c3a70a2a2dc2173c2e71416237c47b88b1062e15b436d891f15b115b62bd856d0795282e17389c38002237a2fac8df00ba23ea173c2e7098a17d242bc5930a02215a2fac2e70bea0fbc50145f58002238400088e711ca064c25d897d10aa238a173c3ab05ce17ac2fa8621896e0fbc67d45f587560b9c00088ad11ce238440085f5107e0fbc46e8b61096e238a2fac0010b4e184c25b88e3169620840b08b7d0e510b9e57185f50ada15dc2bc857b0b321884472880b1212243c45b84b505ce32ca310c05d115a239c470880109ea188424845f595c6000445688e711c22004472859309ea30443398741138617d4143882117ce1f7a501c5eb1a7a017469549d58a561282334c4790cd2277a4bdc5111525158627c86a70d521aac37f86750d96124c0cf833b0ac10eae4ea8a0307560ff42f582d3100212ec4bd88e28757280c0c989d505a6282c1d5859b07ea351a505c4011405281e2c98479092a1c0c2eb497b8b3210044bd4a0393aa27de58a87ba803b007400d84a493a713fc247412f84ba33442a7405d80ba17ac00085990b3604bc14d429f9012057c5db429b91f212ec402412f87de200c25d8cfa81670a2c149829e80bb0a6c059805d0b3a210a059c29b13aa09840c980b30a9617ac00085990b3a290c25c84b313a620e2048c091025d27660058a86939f18c45ea429b939e0fbc1f988b10166273c1f785eb0c2a275400085991406023c1498261053627dc13b8bd6939f17ac30a89d5016600042cc859b1406023c4ec82610176343c6998d3913ee273a501c01f13b2280c1f783f3140e12140b1830c940f22c41ae88f69407007c05d89bc93b333ec1f788f8816700042ce85eb0166290c4ec84bb0fe1276630a89d5000215dc2ce80b3109626ec2f58a410f9e0fcc04a88391ae217e61ae88448167152c000859b0aee185405985f90976200c40683f312fa2f122fcc0b3000216642bb86150bd634a467d880907e622d402c83978982240214dc9d504c200c43a940b393b2275413080010b3615dc2b686150bd6280c1f980b3053617e404a8a0711721ba41cb81611035281e130803106ba304433c89e9018e028463b84b3193917e630a89d5000215dc059829b04c215b43f583970f9a35dc0b485f909ea284214dc9bb0aad02ce4ec85eb0c2a2754000859b14060fcc13082130516094c12880a101660a6a501c577017623cc68789bb1a6634e24ecc9d504c200042cc85770c2a17ac58d8d2893ab00042cd89d508020fd447549d5800217ac56d8d1a939f358c544431f863e0f1a331c3b30cc513de18e84f717b1080610089ce933b097c602429d81d60a721c4c38b071125661048b20802f005c4ac44ed8b3e267226ac4ed09a926862d089a0939f0a1467749b98b46332a009c31b00250e2600b8388867b165c19e49a58b2e30ca4c1c59313a9146600e8b3e86ff14641bf493b8c2624ea4aec599189925660368d8692330c1c51d45b58b3e321226ac5b509a91ece2cb8d668e17168c385476f8b261eca3b0cbc71b2d0d4e2cf83528cc3167c50f46578b7217922fac6131925110e21d84428a9f04b406244978cae17cc40e4397850a08344ec8c5680e3005c03842e7850a1d32000c001098200042fa839712020b9c24b439789760002173c52b0bea017400082e70bd60fbc26388ed11660cac20087c10a9e211433083968beb00042fa876f098a)) (q (ReplayFast.packedGroup 6 0x18dc01e81cc8c3b190432d826e802f003c10281db041608342ca8001052e191426687450db2296c00b44cd8b2a1da4266857b8a0a176218fc28b1026005c08686430ed215ea00bc74905161904409810d0c8609c437c80d108ae06cc1d1863d0516190413787450db21d2c00b831f0e7e0a2c320827101a22a2c13788130c7604340e2861d0296196e5258608802f1a2431880168c8b0a5c007820503b6082c10685950002108421384cd0e7e1d2c37086310d12134439c8b51197d1346320828b10261342320c5c50c7b203c262891089a3190c21384210516043413783a3002d133e6558804802f06a4065801703991336102820b041a272c5cb84a9040212c62628762895313143fb4483898a200a196c5a50b8a175440785010477059c483410d912208ec452400f8b2a0a2c00080bb021a10ac007825d04c205441bb832d0e890dde2158595128e169413880d101de1974196c6d914b6220a0a8c82f00421fba007c28b021a0544353800f03b60bca007c00f02190546215865b0e8203bc4a380d10b4a09c2039c8251362208a007c42b001e00fe17986a7122e1d045198946801f02f400c842b02a21d2c3a286310cbe1b6406580f1078e01cc0078375007d054605e80190856251c2ec8a330dbe18c432f80cb01e201cc0078377007d02f605e8581180104361458001021a0984099cd8b0ddd04361458001021a076c14a82f30d4e1aa437f87410c9a362c37789f10266094c12889c1010e054c54b413390221f3c41c832d02c2130c556410d851600046c586ef02a203fc14b8109021a04ca196c1690d6613d44c14133800202ec06286490c9a1b8435482f3042604cc1e985fb159e167c1298847096e2122099c83115f6058455483ef096e04cc42042418ed22cf44b9842709fe176211dc9b1111906ce2d584210cc50546000828b1b161bbc131891902a21a7c3b3875f02c202541ca415180020a2c0a88b510f4219243708c471026112c39c415180020a2c6c586ef12462464131859500aa190c33e86b702a21cfc3a58745125e18c436c8701018a2ce44f8875d048208fc055823b14620cb40a58641193a06cc2bf85850906128e3bb837112e506ce0a5863d094a06a45db826f09621714488415180020a2c6c586ef1246246431f86f50ed211541458d8b0dde16540a880c50c92192c370892f122e1ce43ae883109462cf40b08c9d09662edc0bb85a1036505463b4828b1b161bbc1318595048208fc055823b10620544324864b125e245c3ae81b3094725cc2138a8083672cf42d485d5099e13340b08c9d0966128c5db415181561da432186b700aa19f42ca8b3913e222141968a3102a206cc4b984270bae15fc519893f0c8905460a58b3d0b52120c64e85d5099a13442598151176e1c4c25449239232165410982f30d4e1aa448b87410c9a1da462e824b103919063208b2709de06ca48ccb5713ca2e4a442c89d09862202409c7a10f1a204c3c443738e821da448b85950bae17644a88b8d0b520dcc31146ef8f96203c69786ee906320bc4128823102717144d847698b2a1da2125c42704951da62d58a38846708cc0d689be8ec316f400441958b8e0652368c6d1123212523a9c5c7198d1d464098285136d143e2de84310a1d1c762dd8aca8da310845cc466592f617a20bcc245048e05ec0bc8a308c9f054c58746158d762092309c00715d517d65c9897287cf2c3c577836d961e018c0fb801b959e094a000c01b07e6006c1fd836d11be17ac54480008757169c329436d87fe006a160c031075500761e885e48037007400d83f900bb025c654401b803a130400e801b098a0172059c0951aa1017646f805d00021664332401b803a02cc00d85eb07de12ec1608cfb0002237447088e305e2023c2d982990c2a1d42178c5bf0bca09ac2f18d5108620224004819589b609ca00ec01d07d606541b682f0875709dc309436d91be00042cc83e685e300740ca83eb0be906561f7801d8166006c1d5801d032a2014401859b00020a961fc8800832b12f415282f1129e0a940ca82f0854b09841b6401d8166006c1d5801d011e0a944a782a50c9e1b44402826100621c7458487e304f2184c4128aa1131216ec221471d888a25ac66f85e90b7a144468946d18c9e201432782a5032b02740188261032a2c244fd88848d63184c408464f87f20a92317c7e10f9e2d843f342a581760b04152840485e3280c4e142c18bd634ec00088ac854b17ac152861505821884000880104c200c4317882104ee184c09687df1a060bc4673462f961a2624315c5bb16d1184e10285619836067a160ca0300022392152c5eb054a1884000880111ba00c41608ce708820bc62dd85bd0bd214443a742c19002098405d87df025a09e462c80ab0cde20fa152c01d0b9a02ec5018001100223844728261042600c415287df1a06339c5ee85e90b7616f4091874f05e2146c2b08820854b098413c8752832b185447d401d803a16fc0ca85e30bca141c22141958b7e00744b6826b0bc6179421a82a50a1a110a00ec0bb0bd606542e58a410002200446e883f115a02ac01888df100216fc67384510fbe23940968615042600720cac1950582007c5878acf02a626f457640b38166006a14cc4c511c902ce14c80b3106115ee2ec83a38a0a13cc366429b8c6219ec59580c68527) (ReplayFast.packedGroup 6 0x9c4040803f102202246c9403f80020a2c0078123025a0054022808d07860a2c007812d002a0004091804500e60f4c0688a79155200040078123025a0054022828b078601cc1e980d104e202442c8803f052a04cc16e8131025231e462386090896046c39c86eb0d2a036c07fc08901cd036e13781b7037629e42d18a3501b603fc57d846509ea121435940ff898614ec69a8b610dd1036e3b485950baa17642c185a9084e275c14e897281a301343e6408184de09c411b8645010226c42c540458b8a171c2e488ff105e1fb465b8161087e011407e80890df501ce039808d905e1fb453c8a350df501ce0398a7900961f8451a8726809729e44d88aa8802b003c0968001002a02ec02583d3051601540e283c304e209bc63d808104a601343e7404b8516012c02ac5c5109a1fb4128809502a61bea025c1c5051609c41378645010207241288017807a182200ac015038a003c16e82e1026204a40968263051600041e18295002e0f4c01f804b0ebe1e84026c5c519b228d4304826f064e292c0ae8590809716544e587690b4602ac31f80550dea19f422a87390dd61b8c31886950d12245c02585051039012e2ca89cb0baa160c12481cb02de06d200bc8130c7e190c31d86f508ae005c2e2803591fe00961f788f4802f04340464015838a003c1708131025204b4131828b000202ec0688017006a13f401280d1002a1d7c3b58763146a27bc54340258d3e077c0e586830e46009200bc00f05ba0b8409881290b2a0a2c14a804b0b46005c01f87691396092c02686eb0dc618c448b881c807f168c1e98295026204a4000873f0dc21ce46a0863f0dea11541a4834f01b5005e145800f05c20a540258001025a03440988129002e09bc0d4803f0a0a140427980db0ed225cc5c584c10ec5036e14a82dd0262165439f874b0e8a1b8431886d9092e1ce201fc017026204a42ca803f0ed2272c2ec842712e612c45cb404b800204b406881310252204c025866c81a3171440780c199121fb2025c8130c8618fc37a8457018213f4086826f0352012a060c641002e0236138826f01a206a402583a30ed206cc3a4404b8b2a00fc3b489cb0ba2176201fc74b0d12072a00bc4a91139003e000828b001e071400b825d04c2172c00c842b05b6098c01f85a50b8a19044a387a109fa1d2c32f80ef01e2041404680370d3d00fe2158595051600fc1d88a5b19421b7436a86df0aee16a42d585050dc2197c077810504a6028402585fa807f10ac07581c504c60a2c409803f09fa17643a587470cbe1b2c07780f1020a00dc012869e811b10ac2ec87470d96009201fc63d135a0944304803d04ea045c04680e70832182a01ec4e111410066539801904e209bc128808902b20d84450402583ce156a00cc5c50b8e172440787a3109a1fb465b809513de0d5200bc00f0b2a0a2c00b842b004a0ec452d86dd14e202f436f86d90a0a16ac00c80a1021202ac356874503ea08041794025802e10ac01f800f03b6082c00b842b04c60a2c0008813004a133408480bc804b076c215874b0cbe03bc0788105038e18ec32a80db0db9005e0078595002e0bcc3538741004a13f42ea85a50079013600082970e7202ac025c455149e1bcc18186c4807b0bcc3538683051615bc137402581820f4c012800f002e012c2ca82f30d4e1d044e587690d5219343418001039a03fc01e404b8b2a109c2828bfa807b098c14580bb04e209bc63d81a903ea1b3401e86a1009a012c15641f584a620d201ec03d0d99073617986a90c9a2d4435286e100020a5414b87390156115451f86f5005a18fa060c025002e0bcc35486750d4e1d0400785950516000407f827104de0304322808115fa07264d88840807b18dc59c803d0391030614580010b2a003c00b82f30d4e1d0407f827101a20434409802513961da435486750d4a2a2c0608bfb0a0a2dec36340c180021654007801705e61a9c3a080ff0516204c01289cb0ed2109c06040ff8b4a17142ea89110a0203d625e890681830a5c14a828b0002043448c8972804b003c2ca801705e61a9c3a089cb0d4a1b840e2802507a61d043b4828b000202ec06082970e7202ac2d18455149e1bcc37a83030d8a109c1b94025802e0bcc3538741001e07142ca828b000202ec012832d006b09c413780810c8a26c40604025852e0a54000800f0b2a005c17986a70e82272c3b486830d521a940e2828b0c82204c31e810d04e209bc06881a9151618740a5802517f60c7c2828141006a0722012c28b0c8209bc0e2863d0c3a06f400282710c9a1344035806901ba24a200bc00f038a0a2c00080bb041a081400b802507a60306320827104de31ec040865b02b209640af87f08103345c4264025802e003c10281db041608340fe81c500020734131859505160f0c05d8641102618f4322827104de1a7c07f81090c36022432d8005037a06fc04f806901c203d4079800b0752020401280c10c96245c3a085d70bb216042738b35079907360ed82630516107c21084270c82204c31e810d0d3e03fc08486510c8a16544e58271011209bc0d481fd038a0f0c05d80c50c961a0c48b81cd09ce071c3048a4b03ea1384002814b00d2027c66c80f501e6002c1d4838701020c4401283cb0c4a0ed40a046459382210a0e6c595139617542c083cb0c8a00440e646458d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c00d828b007e00f400788fc807b003c00d828b136223cc13585e30bca09bc26d803c807f09bc305860904d6179422f84e100161ffa01ec4311a29006e2dc85c510cd0056460803e801f0a2c000800f0036169400a8869051e0a44146884d000223fc12980a1000221a413d88a50f4623643d085950b9a0b4c02c8911153e0fbc47a83b114521fb41af882f041a13f401e85d50e7e1d2c37086ad05e609844078a0f07fe243467d8c6f117501662618621096e12f404840418f96200c1d88a28802b006c007828b078602ec047828d002a185c16f82e505c6016442188fb098a130c020825080b317042e18059032601d4539825307de028412883ff02da03fc06e88b7006218b406440ff9802252c49e40758b2a2bfc3b68849098620e425b884707de210405e8353089601d43e7842b17aa1b5c52d4075874e10fc03a40bd987e179a02cc05507de09441ff81a301a1015642484c50fe1012e6ab8cc90e0d0056007808f051a0a2c00a86448083101412983e30c1a07e42568aee802b012c00d828b008229cc007808f05220a3c13d85a507de005412980a104a205b41ff80b104c2084c4dd805506ce02f43ea875f0fb61f6402c875880ab084c13085c10b86169469880090dd20e5435182ff006201540ce84fb00b102f62a580bb06ce02f40b484c9012a343c1aa40bd842609842ca80bd163228fc3a581310ed2175462e84fd102d02f61c4803117a6206a058c54b0b2a200c3fd8b4d076212cc5148adf10121f2c19583d507b613f431c401594e6023c13d859504a602841ff80d104c202f406e8799113a234445b87e900622abc415820501621e743a586430ed200544e586cc81bb0ffc12882530b82170c05d84b7097a037407a8d310012064403180b881eb0e9c21f807508ba2b3a06ec7e101b7318408140d19016200c3fd84b7097a2b7c40482ef100d01d630684750a7e04da02cc5950ce619d43a086a90ed231742fa404b8516223c020c00f011e0a34421801b0b820a342e18aff06ce1dac41a883b0b960a44147827b0b4a165402087f107de21041d88a290f9e10fc02c812302620344025876918ba25ca025c28f05c20ec4514829104f6012c3a5867b0b2a13ac03a8a2481a31fc41b3876b1076212414984c3074e20e425b84750062211c225832b148a0d4a02cc7f11076172c49187f106ce1dac41d85cb1092130c41c84b7108e0cac02c88870ed620d441d82110482179a02cc0310e961d1435686bd17260a4c1a04041832613142608849108a131c02c88388037003c145800105a6023c1478291051a006c4268041153e12f447f84c30c4212dc048c3ef120e22ec48682ef11e9010600088ff0002213412980a10f46023c2e683ef11ea0ec451487ed06be20bc020880f040a09841d88001114a23643d0827b07fe22ec018879d147e02c4321803d0e961da41d14041909a09440b68a0f07fe243445d8167120e1404276401b801e023c1468291051e0a2c05d801b0c2e182c0208253011a31aa020c60b0896182441d88430eda1dac0e4884918f2117426284c30a7614fc29c87f11072211c0348aff00620cac1a9806b06ce1b9c149866b0681006e007808f051a0a44147828b078602ec00d8041011a0944129860b0c12299c08f84ad080a118c261836308c9023612983e30c150106145800f051e0a441468843003702ec4d8860b0c1231e4225845d003614942d6827b0b2a20ec41a876b10820ec451487cf011a1fc40488811008221241098bed09f613ac02540418eda14fc29c821700d22bfc02085150385024613d85ad011a1fc41d8876b106a20ec2e58595040a024442484fd0baa00f44b340918b96130c29d8839108e00c41a980b10dd5023626284c10976212442284c7108e194c41c873f0dc20d4a02ac261042616542ea874b0e8a1b6451287f30535012e48c877712e500f62ca85ad04f617543a286d90e961a2409881cb0b5a16540d784a2801f0a2c000800f11b2171401e88c5000223642e2838f071a16541e189b111820ec402587db050e10ac65085771659012e2e2804d14f22ea2007c00105a6003c30b803d0b8a190454f84c311760234000800f0c2e00f432085c511fe0b4c54f84c3117600c42e485c7196e0d9c3d082e305ca0b6414583c301d610fc02a8295052e12f4483831716b21b0c1a1829300de1a1441783090ad900f6145800107860b4c01e88ff153e130c45d84c5101e012c046c7ed08562f543258917078e0c5c07a404b8f46336451a827104de1bec06e81bd037e05740058069026e164421f893507be024201ec2e505be0a2c01e804a810318bc3ec4073883225e2025c2710c16011620c811b01fd00f61458001017603ac51a803d14f20204025872701a21cc201ec26f0786182c304804d149605741ef8590802f022404f400f801e0a14143828b0002005c2e280450f4623fc41787ed026e06dc079826c802f003c142828705160004046828b001e0a1c00080bb00e6005c04087ce802f28d414280010176005c53c80810e61005e138803d07a631ec00b403d807a09ba039c28b001e0b5416b807301a3168c05583b1188e112c57a4073850a0a1c0008072802f09bc408801704b100f641288231022116c307803d04a100fe446878912e50056213857a801f003c09681230516000405d8015008a) (q (ReplayFast.packedGroup 6 0x6e62ca800f00ea22dc484882b0062081458c82e90d861b7c37581a88367003c09b83ff032602ec25b84bd021606e410281b305d21a9c35486ff14d600c445a8d57116506ce10283b10b5a16540d98bb5110222a43bd88b5116611e46ab804b0dfa1c1c0b88175128a19ec33f823516f106ce2ca803116321b0c36f86eb0e0e06a448083170a02124a0d4c12306560d4c1a0844b0736296c20f8474826f0ffc4578031026e23c40b9c21302df261403a413787fe22bc0188193017612dc25e88ef11da042c4118127840a355c58c87068217254c0b080a386da0642040c2c3035100960bd8595001e028c1e980250faa1d7c3ed87cf0156009c3f4861700ea1a9435386a912561d043268a21048631741258769046208bc0b986c70d8a187c3368b38804f130c25b8080804b028c0bd8025004e210c2ca800f11f606fc5eb4027896e0f4c26184b4804b028c0bd85950002003c0128027106a20ec4248617042601d435286a70d561b8434187410d961da462e824b06a21c7c085849f10be13f42ad853703c2072a085c24b0ed220ec41a859518ba188c37a83b107a6287442383ff10720cac1a983db0067042c22a4027804a1654007803307fe127c00785a3096605bc45b888111521dec30b8075026e1a94013802d1256049c54e832e82df02ac1d88595006204dc30b815b9846240a09bc0ab001e04dc354864d018d04de03a86470e9903762d1859502dd00ce055803316c233f449586a5079e01d630b81f2806734d40df8908804b0f4c007854b098612dc50e80330eda20e401880bd01ba170c2e08aff00ea0094300812302b6145435840dd8eda181c29c853f026e009457f84330aca11d205ec4b7108e0cac1e98a1d089602f462540338b2a003c00081b30156003c2e280dd0efa22d467e86930d9e1ce422586070c1614fc4638137006503762e280ab07a60f0c5b080311a6a1e5c0e2804d058a231c09b803308961ce460f86ea814724a40bd80dd014633d447580a31086064c2ca800f1122231447d89fb039a0bac24f86a70d521d0435e8c5d04961da436386b506620ebc01884b309960cfa0e6c19313f623e4175817715ed071e33a81968147130c25b8843112223143c688b119e623e4051820517ad028e0bb80310b2a003c0ce8b9f0ce219cc33a80a3125624bc48b86a913be2c4c1748589045e04c41e483cb06e2108418c8a310a66050206ec17b0b2a003c1e181c707de2104478861704260bac35286a712561a0c3a0824b0ed203742d6822d0ca6277c47684b311dd037644688c118ba1e2c3c4808f085e013441188c709fa01ac2ea82270396160c12280dd048d02b6056833e839316b43648a4d15d1071e1f784b7108223bc0bb842f1046081402584bd11d9061e04a872682f705ec3e5818712521f8c25d87e70b3e0ffc26087d905de1f920dec2c304a1061e0bd87cb098a1fa42ca800f0f9e061c0df81650f9906ce047816f8b5a05ba0c3c92902f702ec0bd81b307a6061a0dcc8291036209c4fc82ee836b0f4c48188b712122c041774187803e02544a98b1f02a62a1c38786f70b4a13146cc81870c2e2f8c14f41b3836a0fbc0d9417b82f606e20b7c3b1015608b4123892713721a341c783070d32245c133816f04d105ee0bd8595001e06f43f8880b169206fe30b820d09fa0bac35286a712561d0430c8a20837b12ec0af84c1098e025438b87310e1e2dfc374417b8b2a152c02a80ab098a0f4c000800f0786130c25b87fb10122f2437586e30c621a5448b8a21048608c4116822f02f6023c0de804d0267071409941bd898a130c3fd87650762231c03580c5025230842a041bb898a1e0c24141b9836a0fbc26741b5994e200a019c033086624d20d9cd9b100906a62e28781146a01340dc8a8682df102408384d308aa1bc4379415b804a0e9c467856a81bb029c65240338c0e14e407f8025887e2d9a007c02501d6000400780331226245414583c3017623fc06e8869051a21344ad8252804b00cc00087ed02b600941e9800f122624541e185e504d610dc65b84d90b220254193415b8002003c0198913122a178a012c0330002009447f411f84ee09e441e40258066000401240dd8bca09ac2f1843114ee32da019c0010176003c0198261007a24542e5828b011a041201ec021101900ce01e80dd0065046e28884471345045e2638404821b18242f28411021309ac2f184d701fd0376000891507a60a2c05d810500022454145860b0c120424047828d01ba210a084cc9b04de106413584e101ff0d9407f40dd98f2037207acbd51071037613580dc81230644003815b0b221054193403f82ce2032019c00f007a0f4c01f80910b8a170c2e08b6b001e0a2c1e980f5121e09440b6825301420f0c05d88fd07fe155c45c87eb167610fc416820d03462034018819d0cf227a4064812305ca00ca07ac0bb04a61e7c1e1855709861fac07a8404812302ec007828b04a2094c47e860b0c12299c22e84ad03462d0201fc00f1096003c1468867003602ac1e9828b0786182c22587390dd618c42a787eb146e013201ec03d051a0a2c00080bb007e24540488841020b094c635860a812300fc01e828b051a0242081c3b3079103fe00489d881bb178c26b8afe8123000448a808d000224544d88842807f003c479800f156900f6047803d11d6) (ReplayFast.packedGroup 6 0x262447c8001122a003c42188f70c2a201205bc4c5007e130c00588f9116212f447e884311ee20142158317133a1b7c1e340a98b2a31d201fc03f001604b400783ef07fe02a425d84b7096602fc06580b70ff6084c17489e70d5205b40e340b7801600fc1ff80a9097612dc25983ef017e032c00080b7122a04dc40387dd01420954256857d0bc904de096800f02e5032e45b890312e2202a05bc12d001e155c0d98595085603d452d88b7139e1b7a054c03f0002007c1ff83ef001602ec05b81370352155c48a8105004e0b2c465808f00d602a4567808081530ec4096800f098205940da80cb123a22d4454881b176a22cc10682e913ce1a9435386a902da24bc48b864d15060dc42db854f0a4e14b4054881c819704b400782d3019618d43bf8c8d1235032e1d8812d001e0b4c3c888951916295c48088c905d2279c19586a50d4e1aa40b686e1125e245c32684a5149e032c2b8848108fe029401483711b3d06d645b890912061f745b2852283530ec4005812d001e03d460080a1010213040da4137816e00fc1ff83ef0002002c096800f017623c445788ef01ea155c48a8105026e0204401824f0426279a09bc2d3098205944768823192204be27c82e9127227d205bc03f001603ac1e180bb098a19ba040c25304aa0b24577403f816e0204005803f09760ffc25983ef017e047441c87f10bf2212208ec001122a003c05585a3025e153c2ba811d0c9502fe47888af10060d74476403f87fe020405b83ef143a002c096800f007e02fc09b88390fe221240b9c21302e504de1d88001122a04b40558af50896294205fc84111e222bc477880302ee084c0188136807f02041f78a1d0016064c260803f017e211c02a88390c6a211205fc001122a02ac0dc854f011e192405e86e10f2e2f243be403f8002287448a800b025a003c42088c10f16223445788ef11da0c5c05e808f045a179420f83c70daa00fc36f40bd82be0c344a685e2816f020400582d3096e000448a80b7143a06a4261854b098a02c404780bf0372015441c8bd50c9602f448b8bab0efe2bfc28788448373003c11680ab025d02fe0dc81ba816312f422840818016155c007800b025a02040588617109202fc1f788f08367202c40680f58c2e02c2040c4b7098613141f780810b2a10ac0d981c90762296c60086df015618c407a41c9801e210447788af17aa1924325892b122e28b44ef41b9801e210447788af045a2f5434589de8367152c02a80bf037502c621582ed01623624353415188561654130812d000202ec1e48a290dba1b6404784fd0e8a0ddc0a8402387d20d14011411d922e325c52d40b79362116c68c81fb175630940d480b7059a0fb408e802307d20efc07f40b78352116c5d589b107a60b1c4f080b6835314442f0403f925618c401f417385d227945ea403f807e032a05fc3b101563002058c93705d9002e00585cb04c2000405d80b1007a245401087cb19c605ca058c00b04c202ec0588021100902c62ca800b0b96098400780bb00420fbc3e583d502160ffc04785ad01a2185c28e80bf0161009e161810c8017009c00587e282f7344c28388fa804b207c56485071205002e01280270016000448a81738bca178c135810d086e0b2c07f810909b2181c2c883df08c5002e013800a82371abc55184908017003c0128001122a002c2f285e304d610dc08d8cab02e620146918001122a003c45884b910861aec47c417391f620140d48d22823723dc00089150bca10dc13585e30a16344a005c54b18ce046c32b85e3098a10dc283817f159200240058aa70d7612dc38b40278002009448a800f19c6009c3f48181041a0fbc3f083ff0fb205cc3e5803103522c6453587e50d861b7c37587130d5212cc17482eb0fce31846a2817a82e70ffc3ec87e1041a130425d87e50fce31846a2817282df000448a8ce30302009c3f4816f0f9605e43f281a907fe1f620c0c7cd07020b3a0bcc7cb07fe12cc3ec83ef0c5d05be3e784c109760fbc26387e50fce1f845bf87d8804f000467183c30176131433784c50f960fbc013403f805e00a40bc4025804a1fac0b7810b1676219c416803f11fa081400783ef156e0ffc45c803103e229ac58c890f0d521b0c36f86eb0e260ba43648181096624140d4c4f912c5060648589b3065605ee62a81a90aa225fa01fc02511fa00943f58b3b105a2034262890f041a003c1f784bb07fe2adc01f89b3121622e4482832b02e713e465d89f512720baa0b7c0250fd6049c47e4137981a0ba2093cc6907de23cc1ff884b01560ec440688b916c200c448584b3120a036e2cb8c22810320344258ab7098612dc0c088b8804b05ec01280810fc6020400783ef07fe1f6401880db02e61fa206dc7e1096e12f406d4081826e049c040410b803e1714161826f146a363a040c01f0326165400783c3017605bc0408405011e12e425f810b104a23ec30b81c882df064c00783f3116223ec4fd803102dd049e25e84b7098623dc47c88b10062049c5eb408d8b8a0b0c0464137803e003c1e183ef07fe020404785ad036604dc25981b90c2e084c03a86a70d521d045358653006222ca0dccaaf116e20ac4818031040a293418b8b190e0e124a09bc00f026e0ffc0c985950176132408581b90d4e1aa43a081cd14d600c445b881b0c2e030a0e6c2051721))) (q (q (ReplayFast.packedGroup 6 0x24840d581ff039503464ca877e817b16fc2de80e8816314044c140ad9a622a12048c111017101660a9825080ab12cc0c8805500c607e4636405589662d0a01fc40707b1003e007880507f2002c400800f82ca003a01ac4f511c100a632984c111c1006e18d80290159003e00d800f007d006e048803f006a02ec511801b0b72007c69b401b803600fc01a83f91612131425d809100b21f8c4128283030a083426383f90982131447e88eb14ca22c447c88f7149a185c195859305e603dc352825314aa1b8402a405980160162048c3eb007f002c00d8035100212ec0688ce911ba238c3ef812d10420a0c05d84c111c211e401f85b9022e0a641ff820d115a0cac082828b05d21a94370892f0cc212840b6852504aa346402ac0a108960f7201fc00b006a2004260801b0fbe04b4410828311ce00fc2608ce10532185c07b888e807b16e460c85e5021a10d41638090806b03d400d8035007a02f4058811d025a002c16980bb107e323c46e805505e2045a08ec3eb01a3002c3eb40bd8036002c08f40b18b72007202ac08f111624b201ec0350b72002c02a84c509761304472879b140a0d6c26383eb120602f423c88b711e2023c01e80ab065608b451086910d261afc3678460806b006c08e800b023e319400580d1001603fc0968287016213f430b8287025a083417986a70e82089c35286e1098e0fe445884c1097623dc1f588f90ca623ac19580348163002c46f80b109760fbc26084c70b8a238c46e88e119c222b423c803d037d047e3ef83f90fc5047600584c500b1042646f83eb11d503fe41083f9104903de14582c305da023c35385ad19f103d6402800b054900fe473850111c1006e005803f00350346298883e81631d44047800b098a016405883f911fa210c41289dd0b2602fe26088f68163002c169883f11be323c1f7892d11b9016647283f911f500fe0058026807b0a2c6238609089614946274035815632d2013c095013a354200dc801001f0fe4402400b8002003c005801b10d209ec4898915023d006e007800111fe0004007800b00361fb41438913050620bc4d780591a91006e000800f0036245467388fe8037003c000800b12260a1441781610033025437d400f8016000405d800f04ba09842e5801904f20a1c047803d0036009a00cc019011e09dc6ca4019858604cc00c400f806a00fc000800f122a002c047827704f206043f14035807e000400789150bca0e042e683c3021a0b0c01a80b107fe06cc3f140b189720fbc2618449081e32e201ac001001e2454086803f078602ec06884050786002c0078001122a00d401f810d01a20b0c1bf816f01622a3c08e80be81a30b142f185e507020fbc224836308262e1c139815d03a6070201fc00f0002245400585e5086e339c2f18381007e023c13b8d228123118c0848606807f003c00089150bca10dc2f1838101fe03dc0ca4035801e00d401f84c7000224541e180bb02ca178c2f28381098a130428f840509ae15f201fc001122a178c2f283810786057c25d84c107de25345c38448806b003c000891519ce32aa00bcc031341003e00583c30176003c568808f135a021c085809e801f003c47e812718a5003e00583c3017609ec04785c5001e042c161801704e1003e01f83ff006a00fc0058091050a0a1c2ca885f1692003c3f087d902f20ec4055803101a1003e42f8b49001e058404a842f0dd20ec40558b61006234d425980d198461aca007c8231036003c1d880ab006234d42598d6517b500d6005828707de2c0c01a4091832625f201fc03500160a1c5814035936a002a007c82310362d843f7400b8002002c0078261101e13142638911117612ec48684c1120e18d401a400f8016000447f800b000200fc48880d1101e003c4898ce30fda04dc33b400f8016000401f891101a2203c109800f00ea1aa4048867681a3002c00083ef11ea00fc48884c1098e12ec48388bb0c6a2432048c03114d501662f28b0d0a1a10c465b403f8016000447f803f0016000402c4041882e119a01fc001001623fc000800b109a130c45d84c5101e0fbc47a8b61096e2432005c001078602ec01f82610122002c020803d180e2454010880307fe1fec3dc877f0db6247c05bc4990bc5010605d803f004209842e58091016e202c30b8040801702ec01f802104c2002c04880d11009010605d803f0042098400580eb0b96024440180b710160ec412e804102a20b0c04740d1817600042e580210102028413088091a16200c1ff87fb0656293c3718917015200f448a8787020902de2a584c301a1024601f80bb004209843c1403f816e003c005812d007e04bc0b980f500020f0c05d88fd122a041408b82c9035227ec25c89e7012232e20b9c03f025e0f0c05d80ca825f04bc25b800b097600fc0da412f82e600fc005812f036b0fcc0d4412f807e23e40978173807e130c05b84c50016020425e80a10a9e192c48b86ff116229f447b40b7816e00fc0058173097212ec0d44173896e02de007800b025a00fc05b817301ea06ce42188eb023a23f20b9c03f11f20fcc0b980b7007e002c0d4c8b1100a04dc47d4173816e00fc097c001001604b400783f3098203d42ab89151972117c45888f711f605cc106812e82e7178c1358d2281eb03d447d40cb8986101205bc4c5007e000405b8915097a) (ReplayFast.packedGroup 6 0x1cda030c2090ab5017e29f82bd0c19007e51985da800b160c2c48a2a8007000c002801f0e6d015e12f82fd05ea048c14589f10d16091200fc01f00c2017c02b800500060fbc1fc83ff08021c9c4c086e90e6602ac1d881bf0dee071c018825f01b61c3a0dfc00500061004399805700c2017c1fc898107fe0fbc0df87268293127c0a4425d893e2b8212cc49f1b05031624f80c4849f127c57840a3893e028a011c49f0045020624f8080849b127c309424b893e12d2123c49f0c5d011e63b80468487121c02342419a1e011a11ac49f199d08be24f8d048453127c68f4227893e318210dc6ed008d08462a18046831b0634023418b8316011a105c53d008d0806256804683ff122402341f58976011a0f9c4b9008d064624f819083e3127c23241e9895e011a0f3c53b008d077e255804683bb127c24541db896e011a0e6c4b3008d071e00f8b6109661e5a0e0c5b907ea32f20dfc01f0efa12ec260804716fe1e4a00fc01f0ed906ee3e2880b11e2326442441b184be03720cac86f11ae0bf20a5c7030ca501ce2e286090c1601cc525826e80e7001c0398270818716b4061414983f615220a2c2fd05ee087c42c412b8b561dda04dc125027e25dc42c809a824b0bdc17e822910b1011e47c83f9008e21e40ed88e2823713f444b40ef8b6625d2061c27f0185016e02d80630291039606a8a8a818f04ac66e40598856335a023c0e51202016402388f880b3025c3c7404781ca051448081bf0176011c1458059108e238c077880904be0ffc5e788b5015600c406386490c9624ac48b830b015208b4485873d10c503be1cb80e581ca20a447c8bcf01de24241fc88e307fe034445a40f1923e2ae2068c0d1157103be47c81c7037e130c45a8059108e2f3c055877f0dbe18c4262880904be2ac2073c25f04122dcc08d40e581ce238c68380f1121610ac02380e50b2e07140df828b00b2211c46688990f2e23e41f780ef179e28744868a6101560ec405488590daa1b64431892b0d2e1b843a2822d0502093439c894504ce176c226847d08f607740d884ff0c4d03c647c8b0d01e217942f184310a1a3442078c5bd0b763442077c2bd10de24c2032c2b30c36065403240e9825603c2073c097037503962d685a710c60ad448640c588061322023c047120203143e180930f1d0316023890105ee048c02c884711f22f3c1ff80ab05ea22d426081fd1012097c60a404785ee1e5c02381e905e9011e023882905ee1e5c0ef821505e9011e404804711c6165c17b812300b2211c3cb80e50f86097c47c886f03b20fbc5e782f5143a02ac1d881fd03de305460980c515ea00b4324864b08961b8448b86ff0c1a293c1b885f309e2146448640e5824a0bda04dc21b05e9011e0778809012e0bdc09180e700b2211c46688990f2e1e5404e809b0e2e1f9c3e1814b02c6058412f8901105205540ab826f10c609f417a81fd00f6011c0e0890b0b26140407488f9083e0734437813b12120d640f780e509ca02141dd88b5064a34441de841d089611644d4890c810b097c33980850dfe1aba0e0c07b183217942f1826b029210d40318d110a0e08aa077c09701dd051648087e7012a1e3a077c15f0e2d039e17b80e70fce050c47c40e785ea069c07582f501ce218c077890b024a1f0c2dd85bd1a22016450d8d1d108e07040fe88cd11321e5440488f9087a2c342f4882909ce145c04289250776027c1fb88b481df03bc3e18125828a23e2077c07b03fa048c2d288cd11321e5c3ca81f11012079c46b88ab00d220a448481d909fa23e40a187e7038e09fc21585950bb61d2c32f868901de03c409281cb040e035c5de41f18f2e07a64cb81e7827623e20e0c1c1034e20220e0c25f019e1f0a073c5c701ce001c044826d05ea03ce0e881e90381039e2e4871702aa09b407380f305ed039e073810f05ed078e17e82f70572265a0efc86f11f1073617a82f7043621ba02cc1cd11c6016443c81db801606fe3e1840111f101660e681bf00b203ac04f808704aa068c5784059837e1e5c3f38bb7131a025402c816302a6234c4b7813f07e6236c26441cd812e026c38b81c982a60fac4b741c787f2238a0dac701036906fe04980cd0e2e057c57841bb82c21c5a0cbc26912921752080c021001d01c633d86ad05d6065c0cf810103c601c20dcc7410dfe02c20dac59309ea123a0d9c6ff0e82278a0d4c419142906062c981811aad06962d98269137e034c06a88a6830b0ff420088de83031404661417987720edc182830113a505d628181cf06ea124a0b9c52d02ea129a0b7c52b13d6156c2b8870882bb16cc5cd415188562eec2e9413d88f20c5c2cb839913a104de11682a1027904be43d812f098621b2097c12f10e904ce55f877e825f049c56083f910e204cc43b887b07a604bc25b84c507cd04ce25e887a825f049c3d7812f10660c5c2cb83b101561dfc5ed86d500621b843fa8bc9097621e2097c1a5178e1fd2093c40110e9047627e82890bb102b62008093015a055439b40ad8126026420085c504e61a3c1ab841b015a1cda08bcb6111b9041e1538269020e17da086c52705cd028e0518b0e820b0004474800b0f9103de2f485e50b7a262a07ac0890ea5021613e86710ce624ac34189ed0542081c0e7863b010a00e454e40e984fa164c28085ad0bb61d2c32f8689040e)) (q (ReplayFast.packedGroup 6 0x23c05b80bf84be213a05bc843053604fc1498644816b17ac01185a7013a173c13f8959011e026c47d409d8046355c38087450a0217340c085d3051209fc63987e30136023a025c023007a237c005887511fe024402a80610b2a1e344628085011e012c14582bb108633c412f822d0cd2277c1d883b50d1a23ac48b86ff173a0fcc458831713ea13fc368404b8046191417a82f704be05dc0fe804b104a088410a82450c1618342e0825c810b0ad43bc85c5010902462d285ad011e0ad43bc808585ea18240aa81d11495018601e88df001621d4011820309ea021402a8595017607cc4588405062e00c44fe87070e0a19ec360833f06860ca4030854b004617346398559016a067c12f8842810b00f446f8023085607cc4588317078e1b6c48f849280ab20140fa880500aa02fa02ec59508562c940544055891a201401e88df0046131426388fb116213d418b822f0e0a24fc26787e308560f1a01ec03d00ba201201ec03d07f60fac05d824b012e25bc0a98bd0807b0fac1fd833311620f0c0848023007a23dc2c980bb03b607d447d880509ea00c45e881ff0482210c4e480ab04be05844128209033e19c4339867512561b8437f87250922161c2c2824907b605b40f4852509260ce42ae403d839a13041e1810907f622c419583eb14b202ec0118805049600c401e887504c202743f18b09050e0b541458055097a27ea02ac2610ac100f64028a590046027425e81690fc623ec412828909fa082401e82bb04a6094402a8189000e024405c883705f500f647d80230b9a23fc639816e8047008c43a88fd0002031c3df800b11be34243f188ff016e12f40428825050602f440283fb116200c44fd8b0904c20fac084803d011e24b442181cd14d6296419582d50d523112063c2db016f008c43a800111fa286c47f88f7016e031c3df83f507fa130c0ed88eb11be22c452c832b0762269461f8c4b083e112c4d185630c0d031e0118875000223f450d80b70a96002c0bd88de816f008c43a8001016e23f447f8a1b0cae178c221843509ae0fac65e40bd8326040205bc8f711be008c43a800b0f7e000420188b1062e23f41fa88eb0762165c47d8085104a286c55c8705127e325c1e24085804621d400088fd143623fc0e286570702178c691843511be002c16e87be8047021420f802305b60fd447b88eb016e076c20183fd11f622c446f83170762165c1e286db123e2ae417040b780460fd447582db11ee021420f83fd0806237c45883b11349008e01184bf11fa021405e87bf019a060c01184c7100a0fcc47587e311be107c44888c511ee165c52d86d50dbe1b6c318891f03e6130c11a847911f61ecc449882502c20774166808f016e028c42140b7925602ac12f80e5018e04da011c0cd11be021420f88b1004613040fa88f708f2165c18b8abf078d008e3df80cd116223f42028805006202f446f8085083e027c043808b004623dc4928597062e082c1e388fb0daa1b6c4b0866b123e0d0c19f8ad9092a27f405b854d065215fc2aa891512ae0fa2011c1cd093a008c4b4840f1a7e0f0407bc12105ed03361e88085817a1f8c47e878d112223146bc86570bca17a4047858f0b7a16ec27380f71a26127441282df11ee033442181a30f7e070404b83fb195222c44028031041202142b941c1813e249404381f5098e069c20282fd1a7e008a0d1c8fd0bd2179424e88f70b7a16ec68982df01ee20941fe83f50806237c47580d11161033647e85e90bca16f42dd8d130a2212740d18d6f019a03140238d52834723f42f485e5093a16ec07b80bd032a057c26381a319522f445048404832b24940b581c9013d02f647e80eb099e02545818825038217942f485bd0b760264273809d1a2612743df8aa911be0b7c1c288f702a60b8c4218645139a0adc05e819485c7165c104825f147a07cc4588259985e27f20e0c8fd01d62c0c41284cf088a111c21b88df1a2616ec6a685e309ce142c26b88f70b2e096442182e3147a24cc12f852b0f7e070447f42e384b2210c47e844511be111c21b8d130b76178c28588f70b2e139c0758b03104a133c6a68209083e07cc458831713fa1c1c382867b127e0f141d888eb07ea1efc12f83ba84b323f422384371a2616ec2f184d9088a03ac04a8cab0b222aa419383e1049e011a105c1830a2608844b485e31a9216f4224838314ea0dec0e1825904150b8616e882485bf35f447d42dd82c2354a16dc1631aa5079e0f3860682f723f447f86570bc609ac21a817a85b308cc0d240f781ee17a42f287370a361d82030c7010e4a1c1449f8aa9130e07fc0a9816103d22a94292806085af0cac2cf8c1685ab094c12880a102da032432482cf8dc224bc2ee407b85ee07ac088807b00d1000e43d800311f5065615280fc8007000c0ca41e38006078a0a2c0030289026e001809a824b000c09242cd80060c32164c003185908660018218858f000c4cb42c58006264a156c00313210a9e001898e854b000c4bb429f8006250a14ec00312610a6e00188da8533000c46b429780060c3a14ac00306a90a4e00188d28523000c467428f8006232a13ac003118d09ce00188c2842f000c10b426f8006271a133c003115509160018544838f000c42c4069800601a20d2c27d034900d601a88e481f320cc3e780f9109106fe005872907f2) (ReplayFast.packedGroup 6 0x195c0e9877480eb23844728075050e2d7c3ef40ad82d2238402285c50c160b0c41f86070a4a059440081e7015a26843dd8713133a130c45640758c2e084c03a84f51689011608b8753027221c410b829b05aa1714022811304e232543a7816104ea20fc1118b5f11ca1f7c30b828702ca200402b86a70dfe1d040b488e1006a260a16ac13904c621c214dc871051609c42e28263800223a210bc263038a239c06f840f152106de10b856a8273045c09c826d036e05140c2c13b028e01a209cc12105320b7206fc8e70b7e04e2022c6050b8a09c40b080df008904e647385e304d614343a740df81be1ca208bc5ef0089044647285e30bca09ac28382d4813b031406681168133130c45684c51002076c04c82f505fa06143dd809d107e2d843fc409985b6216c262880103b60b8c47481fd04ce044414d883f030a02643dd411183fa0a4409c81110f76094c04c883e85b7131425e809b024a0b6c1108267124a04e404f42e385de170c2e0874f02120bb4175882104420b8c2b581470c020bea176c2ef0b860bb2177cc8105de0bc408982ed85ca0bb2177c2ef05e3182c0f382bb030a20fc3dd84c50986033408b880085df04d41338069028e05242b5860505f5045e08b88ac85db2084175c2eb11ce16e44b485630a22141c30381130e9d0bae25e88e1098622b4262880103b6355c37e892f019a2374330870b05cf05b45b7883e85c7088413982e305f10b9628a85090e9d0b8e110813b00d214fc02f8113028629742b585150e9d0b86306828f0c0e2eac11185c30e9d0436086860a85bf352447342dd828a0b6e17a8147038d0b6606280cd066506260c485e480a7060c081805285ab060c3a742d1818e0a6a166c67304260eec160c0a70f750ac624e80cb0b7a16ec2f4811500120404053809e80c3040c0538a92802b0054030402d802a00b20f2c01503c901c600a807081cf00540734179802a05e20d2c0150349050600a8140849f0054180424d802a18ca125c01517fd08d600a8bf8845f0054451420b802a25ca101c0150c4503de00a86c481cb005431d40b582a6064204ec1470525026611682a302ee097c54d408980c620da029c0010e85014604a8099009e01440b0872e80a302640278099001602540b08732809f1ea40058814802b0d341a5834700a60144027808911920314454809d019a005204ec0e511aa032c45e8595071a0e2c05a83170af2167c51381db09ea2342044c4bf039a033445488c10b3e032c45e834d06960d1c0298051009e080c04e808901ed080e06588bd039a02d446440898112080a072c0cd01c9045608185e881cb230410180e50b3e0d341a5834700a6014402780c5019622a445e8089013a03de3fe84c11715010610585e50082045407b420b830604dc07b8466816b0e3c1c6838b0169080e05387b681cb082c46c85b903e622a41a6834b068e014c028804f0cae107c2f184e701ca22f41018597062e0e341c5833d0b0a289a105c20b03e622a41c7838d0716032c06688bd11820ec418b859b148d082e1a6804f00a60d1c1a58051040707345c542018b3e0b520bcc59302f1079613e82d883bb167c388404d809a01ca0e4c59f05dd05be308816e832f16b40cb41078b66041a0e0c261058106ce12d840a8347164c0d9404b8b32012a0cec59913a902f605d80bc82bb16740ae40ef8b3a03ba0c7c611075506260728d02804711d40114147828e008a09dc13b0045060e2188022830311c4011417d88da008a0bdc473004505261d68022828711bc011413788d6008a09ac45d0045044e22c8022821b116c0114109874e008a081c43d00450406220802281eb11a401140e58876008a066c3ef0045032e1fc8022818f050c01140c587fe008a05bc20104a102d61d88850814f1004011409d87220e341c58479062e3122044c38f071a0e2c01883410d721b8449783d70b0a0e341c884a080fb051409a82a505320ac417a406188f2043455984a10d8e07940be401f8e82245c144842b003d00b65bd819d005a18a202ac19104a100f60f5818e804700f43df83fd11be35bc402809300461cdc04c816302c21f8c47b882508560a24280807d116207cc02a806080fb165418b84930e0a1c0449f874514260f32030c03d0f7e23ec26183f5116223ac52c83fd11be018442184bd05de23da030c03d0f7e0fd447588fb098622c4579805b82ee148a02bc25b00e901562a5803d018a1efa025c5a709fa08242958611166500f602588f7039a012c47b8055007a237c0058875004623140b1805b108633c40bb806111f601f447f8085012212fc04788b1155200c4116825f0b2a10ac1408057181207f4053819d0ce219cc33c892b122e1d044f489ed078e040c2ed8b63062613ac40e407d80aa018447d804b11ee00f446f8163004616545a98aa909fa08241448bac80c3012c579405b809623dc0b180550326093c0438736809700f446f802300c2012c2d3809d104a2aac3f1842b0bd6165402d88fb16b613d44cd8c7e80b700f446f800b10ea0154030804b013a20940b0873701122aac2f5819301762f7c110805b05ea044c034807d016a0b4407a8149044615ac68981d30ee502d612680ca813b00f446f800b10ea015403080230096169c2f585950b9a355c37e870112561d1404e842b0fc602d44cf8c730136)))) (q (q (ReplayFast.packedGroup 6 0xbc38387130926285c19c8057898e22b2017c5b303ea14ac007882101661f7c13e84f90f0a222434e86890396073c0d781ab06de01bc01c802f12c200fe0fa85990f0a2224066801b11ba0a2c53685fc805f13e437e89c50aea0794013c28b00350086470800f104223943c2888919c200844748611004e216c13f80570e7e1d2c3a286890e020044400885503e900464b0869704fe169c30884f904122f4c5f286870d5e13c45938175092627ac2c3858500de0364008810717fa09340d28029084a17c4206402791ca008447488e1005e003c41081f5004e32b442a402f801e208447088e519c200844748611009a21c401788ad09f220040b5820902a630dc41f80a7019a1eec46e8031187100be26381f312b22002010c04d10e20084042885a80430314456800f104209fc02688710122338447088e509f2033446e8021041220040fa847919b60cac4e28be30dfa154c6214021809a21c406688dd014e1eec456809119c22394470800f10421e14444803f100207d40108cdb065611e413f84f9138a2f8c37e87070e0a1c0449586e1125e1a24360874509aa12840e585db0aa214b40d68315085a315400a80f7005e0a84072403f915a17ac67088e511c21e14444819300621c3401f83bb0332097c173403f84fe13e433886730cea1b8434186ff03461c940e581cf02ea1abc2498ba709e22c9c0d5831b0b0a01b42ae85370e361c6430f80f7014a00fa036c06f067208d4125404d91c2003c41088e5000223a4026885b04ee029c3dd80bd1002098403688e70c2e06e406282cd115901b605387bb000223a405e880111c223940078821009a216c13b820d09f21e1406288ad182219cc34186ff0396073c0ba849303560c6c03681c1026204b4094824c80db2384026885b000223a405387bb017a0314145828d1a4220fc38680b680af3384061404d800223a42e288e5001e208404e8801014e1eec039804d050a02b2026c00f11ca01cc3ef810b107e1714410805705160434026405784c208343c2888900da015c056c18911cd01b627c86a50d4e1aa449586830dfe19d40e781750d5e124c5bb8b73033e0eec191806d046208ba039c2611042083427c888901d60a0c096807305160b0c13a82e9107e01ac35286a70d5224ac37f86750d5e2dcc0738575045d027600088e9017a2fbc3dd4075801e239c2df8d4900ca1792033c2f505ee0b1c39d810f0b8e09b40af80f2808b0b1c17d40358526051c0f1402981aa035c0a0401b85ea0bdc09d82c6802f0bd417b80c70276027c1638924801f011442d8017013221c4007883f045a0a340ed809910e21314400825b13be1a4435f809d0f760fd420184bd11ba22b438588e0801f005c04c8871001e139c00088e912d2239c26288010f0a2f9c3ef84c303b612f445688e109de11e405387bb01020984096803101420324324864b125e1bfc06688dd06560774330801b02e205e200bc00f002e239c0b48034802f003c2738066801f005c007802910e20264472807511d20a7403bc13b028e0a6413982f480eb18444738067822a18ac2f140298002003c00b88e912d2239c30b88e5098a200405381db098603343dd809d115a2374130883f00620cac5f387df010204b4050820101920a3c1658649029206dc2928a52801f003c014887100ce200413082c080cf000447480a7004100a60148165100100a60b088530f76005c022819304be20fc14f87290116021c1298255117e0a4415b80b503be01dc2c881d709c6070a007c04510b6003c474800110e202640b088e510a61eec014821d0532200409d829f107e25540f988ad0062227c05587f88053003c474800110e2058442987bb0132239400b804510b60bf4091816902ca1ca440080950fbe00a447381810bd100a647085b319c20a046318be30e9618c40f989f11159003e00b804510b625a4473800f10e2026414e88e502ca2004014883f00ea338403380ad05e9019e2d681fd042a091414882a50c1a1f7c292828117d900a615d8bb305320bd2007c01712d2239c014883f00ce239408b800f0581045e022885b042601d467089da80cf011442d8029107e0a34116801712d2239c13d85ad098a200403385d5097a3382033c73f1256277c0ed4029808a216c00b896911ce09ec2d6802911ca076c25e88e119c217543a28701138900a6022885b002e25a4473827b0b5a045c0338028822f011442d8be70fbe09e4400821311ce16b403385d519c212fc0e680a7115a1eec040812d00620daa00bc01711ce146c286874f01bf16f40c185e4802f05a400b408380ea13044004075858202740e6401782c21ca403a8871002e239467088e1008a216c3c28083012a1f7c0ea828105ea0bf414580ad11d2184442a818f0e8a1c040f9876f092213a459388ad0b0e093c06b8196815b051c139407584c63384022885b04f616b400b88e50c2e1754033c74b0d5a185c5f387df014e1eec05e80671001005e1728017107e02644388563000223a408982e0802f0b94022885b098a200411688e1013221c4000828d04b623a42e1811303ce181c4ef8525002d0116022887100ea0acc14c804505ba21c203ac04510e2051417a81d10532043c136404584c602144388165100201142e2860b058620fc12d828b0c0e14940b48161015a01d447380df05be) (q (ReplayFast.packedGroup 6 0x5343e2841f029601841e28cc50db603c401c40f381e6043c0a5414d829a19942f2414d8206052c5498cd2822f27d408b86fc8297060c0818d24829305a401c413f82e2066209ec09911c904e64888001025d04c6483800110ed046e00587c0812707fc14b407d8f7a002c46e406b84be076c0f988af066600c4035858d0b7616e403e8673122e1bfc53e80cb11b901f60cd819f02da07f40f48b3105e901ae45785e5083e0f44007831703020f1c17e86df03fa2c6200bc0170326000443685eb161600e403e808f013601ac17e82f7083e02240e3807900fe03f407080cd012501f648e827f00fa22cc0e684bd116e0824651407d84fe22043bd801110ae22dc23c81da80d7064c48e85a7000221b404d807d116e00e410484fd0ba61cfc3a2874712c21c04365855b023614ac2978529039a22cc357876f06d2031c000886d11021dec17e82f703da08ac145806b14be29b44a04017800221b407587fb0982131410c88b7002e023a06bc4fd023625942ec409d824e1eba03ac08f050201d4308880f036223d203ac08f050216b42ca822d175e1cfc3a2892b0d2e25840a686d90e0209a452d80d711ea200c04e825f039a01d427b88ec825b0a2436e412988fe1352024c0d50092182a090c22d054626fa08cc3170b4e184427a8c7d0ba616140da8744822f167c19586e1125e126c1a941158b8a0ad43044083844200e2025c0310279012609a82c6805b14ac0bb85a109fa0824025855b05520aac390872b125619ec675802c802f005404a815f0e1e057c04a829505a6031c00d8c2703ea045417e828b002e07f410e82c7163a012408c8735020203f200ac1930faa1f9404187eb0b2613d42d684c7019a07d43ec87e108f2089c19580cb0fbe13b418b89f5076232ec37e8a2705ae31f44a2892f073a108411e814f0029020e0af8117001e020c2f485e302062c42041c19301061e940fa87e509ce131c06680350fb21f843e780ab05ad045e04b8714822b0bdc17e82bf058d00a613e85b307e208cc01441118766108c1e2410f8b762fa2085c5bf05622182084c1a901f9041e08085e481ff031c17e40f385621792077c2f701de0bd203dc07b05e903be09d826681cb017c0c2802280af17fc09a82670ad5013e1588534807303fc0e6804f01962084066882301ca20b407f81f50fde00e4062881b006202ec4138d650b2e17940778101032a2042027c0cb019a03cc02780e5105a03fc0fa8039017616e415885bb0b7a177c19a837d0082249402b802281e70394416810701e503fe072882d01fe178c072882d01fe041e2dd85bd022a0cd207fc4e7019a208c0658821018a206c24e8c31104d03ce07285e31059039601c80bb019a03140658823103603940e680f30fde2d844088b9101d62f32079c4c101cb039441380f30fde033441180cb1042031440d80f78c6a07d2079c0e5104e13d4062881b019620846b28595019a208c2a580390176064c01880ef10221c341208b8f01521b6c48f89fc81df0ec45f940e5954a20ac07284c50fdd039641580e5097a209a073cb610399039641581db0986039440d88110196072441040e58072076c2618b611035013e01c80bb009e03fa052c5a90a4e2fb201cc0a70f51004613f8593031e1cfc3a587450d121c040084037807200dc11680a481b30e944d640d5830a0bea067c32b0a5617f43ab87550d9e1afc1eb85850339032628084dc8013145c2858008818303dc43240b588f2164c30b84f50b5a052c24740b3820602b60c18008814b08cc0d2409d91e223d4572885c8127119c011409186ae0424011812108cd020e04987cb02be1c5201ac1e3006a04ec16382f480eb08b415082a301de057451084530a5201ce10186f480df010c3e7406784be355c5008be0809b058c00c4047814e1f2400b800b0099005e43f8047014e019c0b38165006a005a036c5010bb1019e04b8cae808f011c026c0cb11d1011e11d8193008e0c5c5064047808e1b8c05387c9109a131c06681f511762f2447a4047922e03041e3841f08562b0c489402f8a5624bc529895d04ae129a007c02f107e020c007402f814e003c0178bcc807f0aec0f581f914fe05f4306402f82c62d7a010c4bd001f029c0078821004202644388001098a2004470854b0f760984017803f115a00c46c286730dfe355c4738a1b022100fe2618020805f076c010c00f11ca0134438802111ce00bc400803f10b6019c145892502d6054c0ab80a70f76027c03781f3115a01b441f82c90482011c14983e507c204fc0f482430a8e0bf2036c00f10420824116825f00d901be017800f124a029c04f87bb00ce05ac0a9828b10422394400820911c213e438683f312a620fc12f8a6280db0eec338892b14421fe2033c04d10e2003c01782f7124a033c02bc0c7013d00fe02688710042239c0078d490b7e01d41358a770a3d00be0268871004200bc42d807500cd00be01f804d10e2239401788e0807f0134438802111ce23a432b82a703020bf2017c02f03fa0bd4145800f1042083c05987df03ea13e43c28889019a00d446e883f045a00fc37e8493098e22b418d8a1903ca1a74389403f925e286402b402f8b6607d4295800f104202cc3ef827d09f200bc2ae87210e561c8c4b086890dfe072c0e78175035e06ac01b803e805f07d4007882109f2) (ReplayFast.packedGroup 6 0x4f402a8061897a22ca02ac025002e012e14480c8804b152c06c812f0042130c02588b9019a01543ec80a701d6009406584c5091a01ac00b4055818e04040a680ef19be0244369404b804a152c06c812f014e032c066813d0096015407f806103b613144018b7f0fe103fe3e388f3101a212c3bf86d50dc22f240fa40558096152c06c812f019604f4066802503b613140e488028097015401280ff0095046e03087c681ff064c24680fe809700942a580d9025e032c09e80cd014e046c03081db08f2012c09988408237033426180a7028901562a580d9025e032c09e80cd004a130c05380550236050c0a2c03903b5050e2a580d9025e009408d80a700c2076c025806e8237064c24680a7002e0b440ca40558a9603640978055098a1f2c0808b8480ab1fac40680c701f5009625e84c31166152c0ed8905004a1f9402a80a70326033407f80da804b053401285e3044a1c7207fc0eb002e029c0ca40d98042066a046c27f002d020e04680d880d7065c04f40218986008202bc7b5001622b202ac4bd00a900862a58057025e131400b80a701fe046c25e81db019601ac67080cd0042140418b800b13ea1e9c3de86fd03660ec40ee80828237046c053854b00ae04bc098c0e50f8d046e053854b00ae04bc072806081ff029c2a58057025e1ed4072c00b01ab032c007405781aa015a06dc8ed0b5e1f0206ac0d50b8216e400b84bd0ac615a42b3817106f60394301817d05f5035664081850559015e02b82ac80ab13144034007800e0152059c1391015022e4e284390dfa07f44b0886b05e9020e419883f00161eaa035c06b11c100e642580390f8d01de3ec82470f49014e0df8732807323cc5b088b8802f014c0658161001e033406280a7029201ac00b80390e661f1c04a80768073002c097887310da21f439784f513fa025438287d3127e02a200bc017014e032c00780530bd62454030800b007101de3d787bd0f6a1e9414383b1026610ac2bf84791456076c27a800c80d7046c43b4053802e01dc0c740518f6a22bc3fd825f076226e2025c25f0095005e065800f014e0314098808b019a014c06a8017010601443de880311e6097c025806a8107031400b816111721ba40a180a7019602540598152802f036c2d380cb001e029c062808b02c2033402980830006184427a80ff00a205143ec80c7002d03fe2cb88af062e05440c387e08107036c2d380cb001e031404580cd00a6020c0c680ef033a03fc0c2817b011e07ec2b584e702b222bc3f0831708560a045df41598262022c041819d011e08b407f805303b611e406d85a70196003c2cb80a7018a033411b8a41076201444a287d90daa02a206dc0c501b504c606680cb018a029c098884100a220e2098c08b019a03540ac408b83360314436812701960334028887280eb13043fa40538262031406680db01aa052447688071166029c065807480a3003c06d819b0762022c097805300a2152c43e87d3153e169c2158c7d02630524098408b819a003c06d80750312022c06a815907aa1f2c40381790fe207344068bc9151a02a2045c08b01aa05e60a183d502a6060c081817e82a717a42f2809f02a605e43b0408b801e165c04581db03ea00341ea87cb101a10ac08c408b8116003a0c4c0d50f4d01d60b080cd001e064c0ac807500c21f1c3d58b550b2a1e942158a5b0daa24bc0c481490f81062600785950e1604640ed800c80eb03340c9815900e9051630884f500b901d60a4800f00ea2d84422808b88f204ca03ac1490062064c0b0859b05b2003c0ed8075028a0bf4047803d031221143988133011611dc2c881e909be151a0c4c25f0156227a03ac1db02920b64066800f018e06040c28189033a0bd414581f703f607a423b858d0bca003409987e5108a241421580748267165c18b813282b305840ac40db8336011c43f880f1176032c06688e9014e23d40b087c901b605660c880a302b22c3a06dc03107622134073825f0156036c483419b8196029c0824053957a014c0a1c5bb0335018e0e280628073050c01c407780ee00e20cec2dd007102260e28088832b07140ca416182c200e2032c1c500c9066e6628038828b051401c4197838a2492071c1c501c5064614f8038831f0a7401c418d97be00e20c4c215007105e6286803882e30714290416b838a147a0b4c21d0071059e0e2816a82b7071411541538a3600e2043c21f00710036487800391ca000c42485950272202c06680a7018a23c43e288b7076202ac12f803101ce056a001c8e5014e1f14005887b014e033409c8b0f02a6003455680a3010e2f340c68253124a0ae40014165855e30dc03d89a682bb0cac370892f06a617b42534159831a06120a7c2110091052e0fd81f08273052c43d8139017a053a0a5c14b029f029c3e2414b82961304481414b829e1b54370814b03ea0334263803511e222dc5e48848829f052c06684c711e21dfc45b414d8b7a33520a5c0cb027903560b2803880c7018c15f808901a9050e4b485e503062aea02fc2b10bc5015e0c28c8100be050c02b40b78b720aec05b899881b306f464a80d903f205640c841178c9e028a079c0cd0f7903c623c811680c3018407987c080c301840788a95007103c606587bb019a1ef406287b5029a03443e2406181961eec06287b5062e165c06687bd0762))) (q (q (ReplayFast.packedGroup 6 0xdc4828a4d012e238404a8289019a23b426e85a7003616b4059808e80b7005c06580a70036027201bc0b710ee005c06580df014e016c2f28d790bd216ec565837d070a022c04e8027006d022e01c804f812a008c0d48006806f02dc43b805b0bca031445980df0b762b2c1b385e909ce042c50d85a5019a23b4065800f014e1f040108903002e22543c8809d04fa07d401a81a70a56022c42282fd089a02ac5e48123030a16d437586e503b21964340869d025200dc027405b816e21dc06f8103159616ec2f184d70032029c3e080cb001e033c20f80cd11da005c01088950f2203140c088b305ee0bf4145806510c209f406a8089057207d44228bc90dd61b8c34e865f122e226c02d40d5802e0b1c04e401981ea0062069c0a504a503060af870e816f039405387c0816b002c00740af815e0302051c03905f901a605b80b500d102760cb809e80c7018c051407581aa0274097801710ee01d40f9886d01a22ca204ec1cd00eb0314069809d00e9028e00c814b017902760c980d310da027409380cd10e6039c41981630145034e436812f10ee18d4594409f81d6027a003c0fd000d033e0808006812b025400340c981c2001a063c5eb08cd00663038018817b182c00c40bb8c1a006205cc135003102de15f8018816b0af400c40b3856a0062056c2bb0031029616180188137170400c40998b8a006201bc27d006d02462cb8c3481171664067408589d60292041c59902dd011e2cf80468103165c08c401f8b2a007a03dc27b016901de2cc8a6880db165c61e406b827206ea01ec1a10079019e010813880c7044c00c406180421f12027c0ed039e034c027405f84a201ec129405b845a00dc07481e480ab168c1168666809b06b40d781408093015c436404180fa21ca01fc18302063452017c0cb100200fc01780190082203450d89690702195c0c180f514de05fa020c02f0032021404780cb1002005c024827f0b5a033440183b109ba001c04a82c5018e0bdc139807900fe28ac20f8109004500be0658801004202cc00b804d011e16cc0178163100e0104406827f0c220152020c5eb014e00bc0658ae702c6008400b80cd0082041c08080c70b7617a4011837d02d5013e107820a805f013c406801702ce2c7c5c4810f005e02b202acbc3018a1fea027c0cb1002005c026808f004202cc30885b300921bdc04a804f000d01360658801002e012401080b3009a1bdc0b380950012001c40685a70c22013e02e8818809b029c0658ae702aa01344068d790b7e357a026c0cb1002058c4038597002e012401080b30b4e1844045821b01a22062024c0210166139c27e84f9101a017c403404786560b3a01fc7f50016029c3d34039818e001a00cc9ff01760124483803f008e21fc06681cd019623d4062803911d2013c00c89128093005c0108911019a032c47a80c511d2034445d403f8196041200cc0170042244427e804702ca029c06680c5011e23d404685ad09ba001c026895300321c340c5402f856209aa00ac28500d9001e01780070fd6005401080c5009e1c32017c0a700421fa400a87cb039a1f9400b80cb0fbe001c3f581f30fb22ae4383867b041200bc3f687a500160eec3e9825f016e01ba017c1cd0fca032c3ef859703e61f6400a87cb00421fa400087d3002e082427c80cd014e1f843d28195006230e43e7400780921f940e680490fca005c00a87cb00421fa401786170c221f4c3f680cd00c6029c25f807701022dbc15d80b9007e001a017c0490fca005c00a87cb00421fa401780a7019612fc06687df0fb201dc3f082270b2a0ec419580830102023c0508771018500be01087e9002a1f2c02487e5002e13f410487d50ebe1fb40cd85990a561f4c2ad80cd0e421f8405387a5005a12fc0378d43005d012602480c50fb101462c9861112b1012601080150092123419b870c809300543e5801700421fa410487d50ebe07cc3ec80a70f4a00c402481991822067c0b687d304be01bc0b28b6f011e00443f6404980421fa400b86730dfe2ae408f401580a207d426087e500421fa400a87d100aa012426387d900421fa427c80cb0fbe27d437e892f143224a202ac1690339012626087e500421fa426387d9002a1f443f685c5056a01240a7810d019604540f787e10fbe067427c80f080a31f4c00087ed017a029c3d240099a92038c004402d84be00b400b40438a020a240d14039909a203c5b088ba804b00e44064021819a008405389f70042029c26287a70f7a01440ed85b100b607243d540218a960364097805500a200942ca80610042169c2a580d9025e029c25e84c503b616640218807019a036c47682d107620cac3f28ca1085602a459686d50bda05745b28a528087014418b81db098a009401085a70a9603640978017019a14044fa86fd0e0a1b84360805900ce200c3e58bc905a2010a033c03100ce0cfc037832b05a21f82030c0250a960364097808d01de023c0e3814702490166144805880430144012854b01b204bc05380210f9212f44838593019604f418b84c503b6203c23c8031019a157c47a405189860334030854b01b204bc028805581960262028c1db08f2152c06c812f00aa026c04780c701d6009401088bb0b4e247405382d101de03ec07c828b045a014202ac7d9115e008401288bb0b4e152c06c812f0196) (ReplayFast.packedGroup 6 0x1b641eb8173000e2b1c1e2844f067604fc30f4005800601d2000c0010007029c00180cd0051000e053801300060314002806f001a20e400b8009109613f414480cd019627cc420800f065613742ca842b17d62cb40598044800b004c002811b0016008c0178025019a2d8400a85e5003600fa002c013000616840628011002e00cc00580cd005e032c14484fd0412003c2ca80050f621ed401587bc800b004c21581770512168412f801f000a1a3433982490eb2257a00ec01306c6018a008c003007200c406680cb012a025c00882f7001e023c145808d0e66097c06e87268007029c01680031096002600a801b04d6037c57f4003802600d40168031032605dc08d801704be082401187590ce224ac05f808f004a0054004801d0006027a012c013018a03340124023818a22e401180df00361b4a016c0a7002600c401a80c5005a01bc41c8017019a0a2427e820910820cac041402d802600c401a86110a5600b400b84fd0412156c390872b125e19ec03b8bf5065603ca016c0130c220314440877b005a1ed201ac0a70067004c0628021019a01aa018c00b005d009e3708073004d00ae00983b1065613f4215801f007628ac59686e30b5216ac0578a4e804f009c62540298026002c08b40278066293a011c01504d5002600a80a0800f0c6400340038012000a00dc10f00050056158800280270734001401182c6000a005c4c10005001e015833e8003000403a4003802e006c00184f90a96002c0008075018a004c0c980150b4e184406680cb001e010c01c80a305ee02240f6815b00f201fc0088bc3010209fc20f808f000e008c06480c68023002c00080750036004c001801500a2032c00780c5019a13e4021803905ee0a2c05183330c22169c104877b110222bc008859b011e2ccc0b280950a4a00f404981e8802b000c00d8013041200a406680a70236032c007802700622ae4383867b033205b400a8b0f1095005600981930196029c00a4027818a004c0c980cb014e009a014c0030026082400d8193018a13e4053811b0196097c0078259004f22e400ac09d0029004e005800100ea000c01780130b4e18440fa803712c2009c13240138196006c001802f0016000403a81f508f2029c08d80cd09f2011c0078029062e27d431a86fd0e0a23cc3c4888d0d2e24fc00a811100b6004c01a806500da0f1c420808f076a10a40254029801e011c00d802f0016000403a81f508f20334062800311721dec44088af002a0ec402d80350516019441c808f0b6608b402a872d0d3604a401440158016000403a80030a9600e4067808b1af217942dd816b13560052023c01b0b2e003a014c321063a00a201bc01b00061bf463f4015870a00da001c021002a032c0014015801600040978047004204e405380cd01960274010813901be002c01c80cf0146179404485bb018e0052025c27d009a0482023c021121d0116225805e80330254029400d80422122005c00d00160114034814705fa0064043404594360bdc02280bb026e179201bc0cf009d006600680211436179400c85e304d6135c0b540158042033c0458023135605aa006c01b001a005403380cb098e239c06688b901ee23ca00ac00d0016006c00a8036808b0bdc17a813b04dd00de066806709ea131c0658021006e02ec05e85a50132026c0fa808f04ba023417d8039008a1374007404591ba22bc2158c86802b0114006800b01720052022c00d001600de01b8068802b05f4022400d8196005400d8021002e003c05380cd001a13e406280430aae046a021c597008622bc02580a90afe2c5a00ac0cb0016005402e806e802b005c005801b001e00e4010802f014e0334006809705ee13e4104808f0516031400a811b1172097c12c4015841213e413f801504be096406e88ae802b1ef406887b48017032c03a800f002a006c00b80a70016046c280806103ea131c106861700ae03344fa807d0e0e011c27682d70d5a1eac11f823918a1011e005811b00c213d4263805703ea0c5c4fa807b0dfa011c047404388560a2402c85810121005601780cb00ea01c400d800f0016029c030800b0236005c27c8283040a165c21580430c2e035c3918c3b002a1d2c3a286890e02081c0e5817509e22ae444981e107420e4c29b40918a020c5c66b857f012101c6017807500e2005c130801b014e018406587bb018a03343da80d100f901c601780a700ea029409880a700ea005c072801b00c2185c03840a59436028606785e480e30a1410280710e0e1d2c05840718d5a01c41794047814a034c12880a102da011a04bc03901660bda01dc42900760c4c1b8839d0db20de2045c0cf0bd101962df8d7900ca352202fc09901790176056805e806f051c607401b8042005c00d80cd014e031438680370482065c3874037816e21dc01b89050042005c00d88071206029c3e080cb11c20334476884504be0174308808b05ea0bdc044817d04de02ea02ec0b710ee029c3e0801b100e211412f80cd11da00dc4828021002e293406588e107620174045812d00720bda045c28b0166218413f80dc80bb02dc43b80a70f82033447688450156006c403825f165e00dc4828021002e29344818209018a22cc018870d05b2032c47085a700ba00e417b828b16662e7c292816d03d2055c64e401b8182008405b8877002e)) (q (ReplayFast.packedGroup 2 0x3340208229065604ac00387ad0b5a030c5e9873f073a009a003c007012a001400c80cd0002032c0108099150a007419340078006004c0658005016a031402480cd00820cac00783b10452046c2ca8061002e0a141068617001602143d3875b0f6210ac08e80d70e7e1d2c3a2839d073e1b84497867b0d7a) (ReplayFast.packedGroup 1 0x14e000c0098001000a005c065800f016a1ec4030811b041a185c1428595018a002c02487a7010a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478472 : (runProg 6 (evenMask 217) (s2478472,get4 s2478472 0) p2478472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  intro h48 h89 h90 h92 h94 h123 h124 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478472 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1184,(R u124 (R u108 Z2268 108) 124),Z3252⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,Z1510,(R u57 Z2503 57),Z3527⟩,⟨⟨(R u7 Z713 7),Z4153,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2771,Z3778⟩,⟨Z943,(R u101 Z1939 101),(R u57 Z2924 57),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4008,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1223,Z2335,Z3322⟩,⟨⟨Z493,Z4099,Z493,Z493⟩,Z1565,(R Z2615 u52 52),Z3612⟩,⟨(R u71 Z751 71),Z1732,Z2804,Z3826⟩,⟨(R u82 Z997 82),(R Z2033 u48 48),(R u57 Z3014 57),Z3937⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,Z1360,Z2371,Z3388⟩,⟨⟨(R Z567 u10 10),Z4116,(R Z567 u10 10),(R Z567 u10 10)⟩,Z1591,(R u124 (R u116 Z2688 116) 124),Z3658⟩,⟨Z799,(R (R Z1843 u44 44) u52 52),Z2843,Z3874⟩,⟨(R Z1072 u69 69),Z2112,(R u121 Z3142 121),Z3954⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4059,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1411,Z2427,Z3469⟩,⟨⟨Z635,Z4134,Z635,Z635⟩,Z1614,(R u101 Z2742 101),Z3716⟩,⟨(R u90 (R u82 Z895 82) 90),(R u101 Z1899 101),(R Z2885 u52 52),Z3898⟩,⟨(R u7 Z1145 7),(R u108 Z2200 108),(R (R Z3205 u122 122) u128 128),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3994,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1195,(R u37 Z2291 37),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4085,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1520,(R u121 Z2529 121),Z3534⟩,⟨⟨(R u7 Z722 7),Z4158,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2783,Z3784⟩,⟨Z954,Z1958,(R u57 Z2928 57),Z3923⟩⟩,⟨⟨⟨Z156,Z4012,Z156,Z156⟩,Z1228,Z2347,Z3330⟩,⟨⟨Z500,Z4103,Z500,Z500⟩,Z1571,Z2620,Z3616⟩,⟨Z764,Z1765,Z2808,Z3830⟩,⟨Z1023,Z2052,(R u57 Z3110 57),Z3941⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4046,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1365,Z2377,Z3432⟩,⟨⟨(R Z571 u44 44),Z4120,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1597,(R u116 Z2696 116),Z3666⟩,⟨Z806,(R u37 Z1875 37),Z2858,Z3878⟩,⟨(R Z1097 u18 18),(R (R Z2140 u10 10) u44 44),(R u121 Z3150 121),Z3959⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4064,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1470,(R u108 Z2462 108),Z3485⟩,⟨⟨(R Z651 u69 69),Z4139,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1627,Z2754,Z3722⟩,⟨(R u90 (R u82 Z908 82) 90),(R u37 Z1906 37),(R u116 Z2898 116),Z3902⟩,⟨(R u71 Z1158 71),(R Z2222 u123 123),(R (R (R Z3210 u94 94) u122 122) u128 128),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4000,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1199,(R u101 Z2310 101),Z3266⟩,⟨⟨(R u65 Z431 65),(R Z4089 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1556,(R (R Z2563 u18 18) u52 52),Z3577⟩,⟨⟨(R u71 Z736 71),Z4164,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1712,Z2793,Z3791⟩,⟨Z966,(R u37 (R u7 Z1974 7) 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3927⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,(R u57 Z1251 57),Z2358,Z3339⟩,⟨⟨Z515,(R Z4107 u48 48),Z515,Z515⟩,Z1581,(R u116 Z2674 116),Z3632⟩,⟨Z775,Z1791,Z2817,Z3837⟩,⟨(R Z1046 u5 5),(R u57 Z2067 57),(R u57 Z3117 57),Z3946⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4051,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2401,Z3437⟩,⟨⟨Z599,Z4124,Z599,Z599⟩,Z1605,(R u37 Z2710 37),Z3689⟩,⟨(R Z833 u18 18),(R u37 (R Z1888 u5 5) 37),Z2867,Z3882⟩,⟨(R u82 Z1103 82),(R u108 (R u74 Z2156 74) 108),Z3178,Z3964⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4070,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1496 u89 89) u94 94),(R u108 Z2474 108),Z3508⟩,⟨⟨(R Z678 u10 10),Z4143,(R Z678 u10 10),(R Z678 u10 10)⟩,Z1631,Z2760,Z3746⟩,⟨Z921,(R u37 Z1910 37),(R u57 Z2916 57),Z3908⟩,⟨(R u71 Z1167 71),(R u108 Z2256 108),Z3231,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4004,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1213,(R u101 Z2317 101),Z3317⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4093,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1560,(R (R Z2567 u18 18) u52 52),Z3591⟩,⟨(R u71 Z745 71),Z1727,Z2797,Z3820⟩,⟨(R (R Z993 u18 18) u52 52),(R u101 (R u71 Z2000 71) 101),(R u57 Z3010 57),Z3931⟩⟩,⟨⟨⟨Z264,Z4038,Z264,Z264⟩,Z1349,Z2366,Z3382⟩,⟨⟨Z541,Z4112,Z541,Z541⟩,Z1585,(R u124 (R u116 Z2681 116) 124),Z3652⟩,⟨Z790,Z1819,Z2834,Z3861⟩,⟨Z1054,(R u57 Z2080 57),(R u121 Z3132 121),Z3950⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4055,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1393 u89 89) u123 123),Z2411,Z3451⟩,⟨⟨(R Z621 u5 5),Z4130,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1610,(R u101 Z2732 101),Z3710⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),Z2879,Z3886⟩,⟨Z1129,(R Z2193 u44 44),Z3182,Z3968⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4074,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1503,(R u57 Z2490 57),Z3514⟩,⟨⟨(R u74 Z691 74),(R Z4148 u48 48),(R u74 Z691 74),(R u74 Z691 74)⟩,(R (R Z1656 u94 94) u128 128),Z2766,Z3757⟩,⟨Z932,Z1931,(R u57 Z2920 57),Z3914⟩,⟨(R u71 Z1174 71),(R u124 (R u108 Z2261 108) 124),Z3235,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3991,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1187,(R u124 (R u108 Z2269 108) 124),Z3253⟩,⟨⟨Z387,Z4080,Z387,Z387⟩,Z1514,(R u57 Z2506 57),Z3528⟩,⟨⟨(R u7 Z714 7),Z4154,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2772,Z3780⟩,⟨Z945,(R u101 Z1940 101),(R u57 Z2925 57),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4009,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1224,Z2336,Z3324⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,Z1566,(R Z2616 u52 52),Z3613⟩,⟨Z758,Z1734,Z2805,Z3827⟩,⟨(R u116 (R u82 Z1000 82) 116),(R Z2035 u48 48),(R u57 Z3015 57),Z3938⟩⟩,⟨⟨⟨Z288,(R Z4043 u48 48),Z288,Z288⟩,Z1362,Z2372,Z3390⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4117,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,Z1592,(R u124 (R u116 Z2690 116) 124),Z3660⟩,⟨Z800,(R (R Z1844 u44 44) u52 52),Z2850,Z3875⟩,⟨(R Z1075 u69 69),Z2117,(R u121 Z3143 121),Z3955⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4060,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1447,Z2430,Z3477⟩,⟨⟨Z644,Z4135,Z644,Z644⟩,Z1615,(R u101 Z2746 101),Z3718⟩,⟨(R u90 (R u82 Z899 82) 90),(R u101 Z1901 101),(R u116 Z2886 116),Z3899⟩,⟨(R u7 Z1146 7),(R u108 Z2203 108),(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z3973 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3995,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1196,(R u37 Z2294 37),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4086,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1553,Z2537,Z3572⟩,⟨⟨(R u7 Z723 7),Z4160,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2784,Z3786⟩,⟨Z958,(R u37 (R u7 Z1962 7) 37),(R u57 Z2929 57),Z3924⟩⟩,⟨⟨⟨Z157,Z4013,Z157,Z157⟩,Z1231,Z2348,Z3335⟩,⟨⟨Z503,Z4104,Z503,Z503⟩,Z1572,(R u116 Z2624 116),Z3617⟩,⟨Z769,Z1773,Z2811,Z3832⟩,⟨Z1025,Z2053,(R u57 Z3111 57),Z3943⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4048,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1366,Z2382,Z3433⟩,⟨⟨(R (R Z572 u10 10) u44 44),Z4121,(R (R Z572 u10 10) u44 44),(R (R Z572 u10 10) u44 44)⟩,Z1598,Z2700,Z3668⟩,⟨Z811,(R u37 Z1879 37),Z2859,Z3879⟩,⟨(R Z1098 u18 18),(R (R Z2141 u10 10) u44 44),Z3155,Z3960⟩⟩,⟨⟨⟨Z334,Z4066,Z334,Z334⟩,Z1489,Z2465,Z3486⟩,⟨⟨Z652,(R Z4140 u48 48),Z652,Z652⟩,Z1628,Z2755,Z3724⟩,⟨(R u82 (R Z913 u66 66) 82),(R u37 Z1907 37),(R Z2909 u128 128),Z3905⟩,⟨(R u71 Z1161 71),(R u124 (R u108 Z2252 108) 124),Z3211,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z4001,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,Z1200,(R u101 Z2311 101),Z3268⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4090 u48 48),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1557,(R (R Z2564 u18 18) u52 52),Z3578⟩,⟨⟨(R u71 Z739 71),Z4167,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1723,Z2794,Z3792⟩,⟨Z970,(R u101 (R u71 Z1988 71) 101),(R u57 Z2951 57),Z3928⟩⟩,⟨⟨⟨Z247,Z4035,Z247,Z247⟩,(R u57 Z1253 57),Z2359,Z3372⟩,⟨⟨Z535,Z4108,Z535,Z535⟩,Z1582,(R u124 (R u116 Z2675 116) 124),Z3644⟩,⟨(R Z780 u48 48),Z1813,Z2819,Z3840⟩,⟨(R Z1047 u5 5),(R u57 Z2070 57),(R u57 Z3118 57),Z3947⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4052,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2404 u48 48),Z3439⟩,⟨⟨Z602,Z4125,Z602,Z602⟩,Z1606,(R u37 Z2719 37),Z3690⟩,⟨(R u82 (R u65 Z840 65) 82),(R u101 Z1889 101),Z2868,Z3883⟩,⟨(R u82 Z1109 82),Z2170,Z3179,Z3965⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4071,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1498 u89 89) u94 94),(R u108 Z2479 108),Z3509⟩,⟨⟨(R u74 Z679 74),Z4145,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1632,Z2762,Z3752⟩,⟨Z922,(R u37 Z1911 37),(R u57 Z2917 57),Z3910⟩,⟨(R u71 Z1169 71),(R u124 (R u108 Z2257 108) 124),Z3232,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1217,(R u101 Z2320 101),Z3318⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4094,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1562,(R u116 (R u82 Z2571 82) 116),Z3593⟩,⟨(R u71 Z746 71),Z1728,Z2799,Z3821⟩,⟨(R (R Z994 u18 18) u52 52),Z2011,(R u57 Z3011 57),Z3932⟩⟩,⟨⟨⟨Z267,Z4039,Z267,Z267⟩,Z1353,Z2367,Z3384⟩,⟨⟨Z546,Z4113,Z546,Z546⟩,Z1586,(R u124 (R u116 Z2682 116) 124),Z3653⟩,⟨Z794,Z1831,Z2837,Z3866⟩,⟨Z1058,(R u57 Z2083 57),(R u121 Z3136 121),Z3951⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4056,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1399,Z2414,Z3452⟩,⟨⟨(R Z625 u5 5),Z4131,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1611,(R u101 Z2736 101),Z3712⟩,⟨(R u65 Z853 65),(R u101 Z1895 101),(R Z2881 u52 52),Z3895⟩,⟨(R u7 Z1137 7),(R Z2194 u44 44),Z3183,Z3969⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4075,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1504,(R u57 Z2493 57),Z3515⟩,⟨⟨(R u74 Z696 74),(R Z4149 u48 48),(R u74 Z696 74),(R u74 Z696 74)⟩,(R (R Z1657 u92 92) u128 128),Z2767,Z3763⟩,⟨Z935,(R u101 Z1933 101),(R u57 Z2921 57),Z3915⟩,⟨(R u71 Z1175 71),(R u124 (R u108 Z2263 108) 124),Z3236,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3992 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1193,(R u108 Z2271 108),Z3257⟩,⟨⟨(R Z410 u10 10),Z4083,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1515,(R u121 Z2516 121),Z3530⟩,⟨⟨(R u7 Z719 7),Z4156,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2773,Z3782⟩,⟨Z948,(R u101 Z1941 101),(R u57 Z2926 57),Z3921⟩⟩,⟨⟨⟨Z141,(R Z4010 u48 48),Z141,Z141⟩,Z1225,Z2339,Z3327⟩,⟨⟨Z497,Z4101,Z497,Z497⟩,Z1568,(R Z2618 u52 52),Z3614⟩,⟨Z759,Z1749,Z2806,Z3828⟩,⟨(R u116 Z1003 116),Z2048,Z3105,Z3939⟩⟩,⟨⟨⟨Z293,Z4044,Z293,Z293⟩,Z1363,Z2374,Z3401⟩,⟨⟨(R (R Z569 u10 10) u44 44),(R Z4118 u48 48),(R (R Z569 u10 10) u44 44),(R (R Z569 u10 10) u44 44)⟩,Z1594,(R u124 (R u116 Z2691 116) 124),Z3663⟩,⟨Z803,(R u116 (R u108 Z1852 108) 116),Z2855,Z3876⟩,⟨Z1076,(R Z2138 u44 44),(R u121 Z3144 121),Z3956⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4061,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1461,Z2432,Z3479⟩,⟨⟨(R Z646 u69 69),Z4136,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1616,Z2748,Z3719⟩,⟨(R u90 (R u82 Z901 82) 90),(R u101 (R Z1904 u69 69) 101),(R u116 Z2891 116),Z3900⟩,⟨(R u7 Z1148 7),(R u108 Z2205 108),(R (R (R Z3207 u94 94) u122 122) u128 128),Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3997,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1197,Z2299,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4087,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1554,Z2541,Z3574⟩,⟨⟨(R u7 Z725 7),Z4161,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2788,Z3787⟩,⟨Z961,(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z158,Z4015,Z158,Z158⟩,(R u57 Z1248 57),Z2349,Z3337⟩,⟨⟨Z509,Z4105,Z509,Z509⟩,Z1579,(R u116 Z2627 116),Z3619⟩,⟨Z770,Z1787,Z2813,Z3833⟩,⟨Z1028,Z2057,(R u57 Z3112 57),Z3944⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4049,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1367,Z2394,Z3434⟩,⟨⟨(R u108 (R u74 Z576 74) 108),Z4122,(R u108 (R u74 Z576 74) 108),(R u108 (R u74 Z576 74) 108)⟩,Z1600,(R u37 Z2703 37),Z3670⟩,⟨(R u1 Z823 1),(R u37 Z1880 37),Z2862,Z3880⟩,⟨(R Z1101 u18 18),(R Z2142 u10 10),Z3158,Z3961⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4067,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1494 u89 89) u94 94),(R u108 Z2468 108),Z3501⟩,⟨⟨(R Z673 u10 10),Z4141,(R Z673 u10 10),(R Z673 u10 10)⟩,Z1629,Z2757,Z3733⟩,⟨Z917,(R u37 Z1908 37),(R u57 Z2914 57),Z3906⟩,⟨(R u71 Z1163 71),(R u108 Z2254 108),Z3219,Z3979⟩⟩⟩,⟨⟨⟨⟨Z88,Z4002,Z88,Z88⟩,Z1210,(R u101 Z2313 101),Z3273⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4091,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1558,(R (R Z2565 u18 18) u52 52),Z3579⟩,⟨(R u71 Z740 71),Z1724,Z2795,Z3805⟩,⟨(R Z991 u18 18),(R u101 (R u71 Z1997 71) 101),(R u57 Z2952 57),Z3929⟩⟩,⟨⟨⟨Z259,Z4036,Z259,Z259⟩,(R u57 Z1254 57),Z2361,Z3373⟩,⟨⟨Z538,Z4109,Z538,Z538⟩,Z1583,(R u116 Z2676 116),Z3645⟩,⟨Z787,Z1814,Z2824,Z3841⟩,⟨(R Z1049 u5 5),(R u57 Z2074 57),(R u57 Z3123 57),Z3948⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4053,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2406 u48 48),Z3443⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,Z1607,Z2722,Z3707⟩,⟨(R u82 (R u65 Z843 65) 82),(R u101 Z1890 101),Z2873,Z3884⟩,⟨(R u82 Z1115 82),Z2188,Z3180,Z3966⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4072 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1499 u89 89),(R Z2485 u128 128),Z3510⟩,⟨⟨(R u74 Z683 74),Z4146,(R u74 Z683 74),(R u74 Z683 74)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2764,Z3754⟩,⟨Z924,(R u37 Z1912 37),(R u57 Z2918 57),Z3912⟩,⟨(R u71 Z1171 71),(R u124 (R u108 Z2259 108) 124),Z3233,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1219,Z2325,Z3319⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4095,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1563,(R u116 (R u82 Z2580 82) 116),Z3596⟩,⟨(R u71 Z748 71),Z1729,Z2801,Z3823⟩,⟨(R Z995 u52 52),Z2023,(R u57 Z3012 57),Z3935⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4040,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1355,Z2369,Z3385⟩,⟨⟨Z551,Z4114,Z551,Z551⟩,Z1588,(R u124 (R u116 Z2684 116) 124),Z3654⟩,⟨Z797,(R (R Z1839 u44 44) u52 52),Z2839,Z3868⟩,⟨Z1060,(R u121 Z2096 121),(R u121 Z3137 121),Z3952⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4057,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1400,Z2418,Z3454⟩,⟨⟨Z628,Z4132,Z628,Z628⟩,Z1612,(R u101 Z2738 101),Z3713⟩,⟨(R u65 Z856 65),(R u101 Z1896 101),(R Z2882 u52 52),Z3896⟩,⟨(R u7 Z1141 7),(R Z2195 u44 44),Z3184,Z3970⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4077,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1508,(R u57 Z2497 57),Z3524⟩,⟨⟨(R Z702 u94 94),(R Z4151 u48 48),(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2768,Z3775⟩,⟨Z938,(R u101 Z1934 101),(R u57 Z2922 57),Z3916⟩,⟨Z1182,(R u124 (R u108 Z2265 108) 124),Z3237,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3993,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1194,(R u37 Z2278 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4084,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1516,(R u121 Z2525 121),Z3531⟩,⟨⟨(R u7 Z720 7),Z4157,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2781,Z3783⟩,⟨Z952,Z1957,(R u57 Z2927 57),Z3922⟩⟩,⟨⟨⟨Z155,Z4011,Z155,Z155⟩,Z1226,Z2346,Z3328⟩,⟨⟨Z499,Z4102,Z499,Z499⟩,Z1569,(R Z2619 u52 52),Z3615⟩,⟨Z761,(R Z1762 u66 66),Z2807,Z3829⟩,⟨(R u116 (R u82 Z1009 82) 116),Z2051,(R u57 Z3106 57),Z3940⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4045,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1364,Z2375,Z3427⟩,⟨⟨(R (R Z570 u10 10) u44 44),(R Z4119 u48 48),(R (R Z570 u10 10) u44 44),(R (R Z570 u10 10) u44 44)⟩,Z1595,(R u124 (R u116 Z2693 116) 124),Z3665⟩,⟨Z804,(R u37 Z1873 37),Z2856,Z3877⟩,⟨Z1092,(R (R Z2139 u10 10) u44 44),(R u121 Z3149 121),Z3958⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4063,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1469,Z2434,Z3481⟩,⟨⟨(R Z647 u69 69),Z4138,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1617,Z2753,Z3721⟩,⟨(R u90 (R u82 Z905 82) 90),Z1905,(R u116 Z2897 116),Z3901⟩,⟨(R u7 Z1149 7),Z2211,(R (R Z3209 u94 94) u122 122),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1198,(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨⟨(R u65 Z428 65),Z4088,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1555,(R Z2562 u52 52),Z3575⟩,⟨⟨(R u71 Z733 71),Z4163,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2790,Z3789⟩,⟨Z964,(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,(R u57 Z1250 57),(R Z2353 u48 48),Z3338⟩,⟨⟨Z512,Z4106,Z512,Z512⟩,Z1580,(R Z2646 u123 123),Z3620⟩,⟨Z772,Z1788,Z2815,Z3835⟩,⟨Z1032,Z2064,(R u57 Z3116 57),Z3945⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4050,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1384,Z2395,Z3436⟩,⟨⟨(R u108 (R u74 Z585 74) 108),Z4123,(R u108 (R u74 Z585 74) 108),(R u108 (R u74 Z585 74) 108)⟩,Z1603,(R u37 Z2706 37),Z3674⟩,⟨(R u1 Z825 1),(R u37 Z1885 37),Z2863,Z3881⟩,⟨(R Z1102 u18 18),(R (R Z2143 u10 10) u44 44),Z3174,Z3963⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4069,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1495 u89 89) u94 94),Z2470,Z3503⟩,⟨⟨(R Z675 u10 10),Z4142,(R Z675 u10 10),(R Z675 u10 10)⟩,Z1630,Z2758,Z3739⟩,⟨Z919,(R u37 Z1909 37),(R u57 Z2915 57),Z3907⟩,⟨(R u71 Z1165 71),(R u124 (R u108 Z2255 108) 124),Z3225,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4003,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1212,(R u101 Z2316 101),Z3279⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4092,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1559,(R Z2566 u18 18),Z3589⟩,⟨(R u71 Z742 71),Z1726,Z2796,Z3818⟩,⟨(R (R Z992 u18 18) u52 52),(R u101 (R u71 Z1999 71) 101),(R u57 Z2954 57),Z3930⟩⟩,⟨⟨⟨Z261,Z4037,Z261,Z261⟩,Z1341,Z2365,Z3380⟩,⟨⟨Z540,Z4110,Z540,Z540⟩,Z1584,(R u124 (R u116 Z2678 116) 124),Z3651⟩,⟨Z788,Z1818,Z2832,Z3854⟩,⟨Z1051,(R u57 Z2076 57),(R u57 Z3124 57),Z3949⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4054,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1392 u92 92) u123 123),(R Z2407 u48 48),Z3446⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,Z1609,(R u101 Z2729 101),Z3708⟩,⟨(R u82 (R u65 Z847 65) 82),(R u101 Z1891 101),Z2875,Z3885⟩,⟨(R Z1126 u94 94),(R Z2191 u44 44),Z3181,Z3967⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1502,Z2488,Z3512⟩,⟨⟨(R u74 Z685 74),(R Z4147 u48 48),(R u74 Z685 74),(R u74 Z685 74)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2765,Z3756⟩,⟨Z926,(R u37 Z1915 37),(R u57 Z2919 57),Z3913⟩,⟨(R u71 Z1172 71),(R u108 Z2260 108),Z3234,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4007,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1222,Z2329,Z3321⟩,⟨⟨(R u74 (R Z488 u66 66) 74),Z4096,(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,Z1564,Z2594,Z3610⟩,⟨(R u71 Z749 71),Z1730,Z2802,Z3824⟩,⟨(R (R Z996 u18 18) u52 52),Z2030,(R u57 Z3013 57),Z3936⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4041,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1358,Z2370,Z3386⟩,⟨⟨Z552,Z4115,Z552,Z552⟩,Z1589,(R u124 (R u116 Z2687 116) 124),Z3656⟩,⟨Z798,(R (R Z1842 u44 44) u52 52),Z2841,Z3873⟩,⟨Z1067,(R u121 Z2102 121),(R u121 Z3138 121),(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4058 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1402,Z2420,Z3458⟩,⟨⟨Z631,(R Z4133 u48 48),Z631,Z631⟩,Z1613,(R u101 Z2740 101),Z3715⟩,⟨(R u90 (R u82 Z892 82) 90),(R u101 Z1898 101),(R Z2884 u52 52),Z3897⟩,⟨(R u7 Z1143 7),(R u108 Z2197 108),Z3192,Z3971⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4078,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1509,(R u57 Z2499 57),Z3525⟩,⟨⟨Z705,(R Z4152 u48 48),Z705,Z705⟩,Z1659,Z2770,Z3776⟩,⟨Z940,(R u101 Z1935 101),(R u57 Z2923 57),Z3918⟩,⟨Z1183,(R u124 (R u108 Z2266 108) 124),Z3251,Z3989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478472 ok2478472)
