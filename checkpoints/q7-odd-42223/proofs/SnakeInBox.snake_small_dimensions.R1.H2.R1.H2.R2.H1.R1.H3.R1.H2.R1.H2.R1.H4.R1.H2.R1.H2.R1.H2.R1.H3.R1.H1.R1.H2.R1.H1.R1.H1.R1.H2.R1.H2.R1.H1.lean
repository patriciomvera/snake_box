import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2296182 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 14832771277) (lf 3424597) (lf 1161964988953313284)) (node (lf 120409073885339) (lf 139103053766869) (lf 116558433779736) (lf 120409073885339)) (node (lf 1958063) (lf 69826438324327) (lf 139650057355316) (lf 1958063)) (node (lf 106115557187741) (lf 3178765) (lf 138552693194836) (lf 106115557187741))) (node (node (lf 42334217805837) (lf 5839167571) (lf 3457381) (lf 42334217805837)) (node (lf 53330676293661) (lf 52232909938719) (lf 117658213859356) (lf 53330676293661)) (node (lf 132504104607917) (lf 1007699) (lf 12885549120) (lf 132504104607917)) (node (lf 139100905906333) (lf 3440925) (lf 17046683748) (lf 139100905906333))) (node (node (lf 10109185075051814354963) (lf 1540295949585891398) (lf 3449251) (lf 10109185075051814354963)) (node (lf 55528357437477) (lf 1603340847750348836) (lf 117659019165736) (lf 55528357437477)) (node (lf 12617949332) (lf 16980476124) (lf 16912449603) (lf 12617949332)) (node (lf 565315) (lf 3424565) (lf 565315) (lf 565315))) (node (node (lf 116558702772373) (lf 6241869851) (lf 14362001415) (lf 116558702772373)) (node (lf 10920724719606218129416) (lf 62129722662989) (lf 11543560236) (lf 10920724719606218129416)) (node (lf 33539064504365) (lf 8389533761) (lf 15033172047) (lf 33539064504365)) (node (lf 1477224663142154248) (lf 3227975) (lf 1477224663142154248) (lf 1477224663142154248)))) (node (node (node (lf 581639) (lf 778319) (lf 3359063) (lf 581639)) (node (lf 85837127663781805736230924) (lf 123709890863261) (lf 10201382936) (lf 85837127663781805736230924)) (node (lf 62125695672361) (lf 131957436039342) (lf 12482895930) (lf 62125695672361)) (node (lf 103916399599773) (lf 3260687) (lf 14362132566) (lf 103916399599773))) (node (node (lf 647185) (lf 5839151123) (lf 3408231) (lf 647185)) (node (lf 53330676293649) (lf 1144036915530088654) (lf 131951865233436) (lf 53330676293649)) (node (lf 132504104607889) (lf 8523800679) (lf 123158187999296) (lf 132504104607889)) (node (lf 17114341563) (lf 3375401) (lf 138554572243056) (lf 17114341563))) (node (node (lf 46732801122323) (lf 1843415) (lf 3441021) (lf 46732801122323)) (node (lf 55528894341157) (lf 1974473) (lf 131952670539816) (lf 55528894341157)) (node (lf 35737953542185) (lf 139104060407996) (lf 116561655005256) (lf 35737953542185)) (node (lf 55530505183301) (lf 3359035) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 1253401) (lf 1810525) (lf 16912449543) (lf 1253401)) (node (lf 1417261) (lf 68726792429613) (lf 102266661453876) (lf 1417261)) (node (lf 68723570860077) (lf 3187075) (lf 1695846) (lf 68723570860077)) (node (lf 876623) (lf 3457353) (lf 876623) (lf 876623)))) (node (node (node (lf 40133852274697) (lf 1958095) (lf 3539287) (lf 40133852274697)) (node (lf 8117414157133615939724) (lf 139103053652125) (lf 92369446043676) (lf 8117414157133615939724)) (node (lf 106114751783085) (lf 7584211025) (lf 123157785346106) (lf 106114751783085)) (node (lf 106115557138589) (lf 3375385) (lf 15033204832) (lf 106115557138589))) (node (node (lf 1695889) (lf 1531274456545771540) (lf 3162479) (lf 1695889)) (node (lf 123708011454621) (lf 6510321697) (lf 98967321215016) (lf 123708011454621)) (node (lf 3959840787) (lf 8389615675) (lf 138551351017536) (lf 3959840787)) (node (lf 2089147) (lf 3506473) (lf 2089147) (lf 2089147))) (node (node (lf 46732801155093) (lf 1745097) (lf 10200743943) (lf 46732801155093)) (node (lf 1324083581899038726) (lf 7449976939) (lf 102266124582956) (lf 1324083581899038726)) (node (lf 11585104750433446281258) (lf 17114710238) (lf 13422608456) (lf 11585104750433446281258)) (node (lf 55531042021381) (lf 3440961) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 1261038684137005064) (lf 53332555767837) (lf 94568200896536) (lf 1261038684137005064)) (node (lf 90673421238059478307602444) (lf 132507057627309) (lf 13893009460) (lf 90673421238059478307602444)) (node (lf 68723839311925) (lf 3285391) (lf 16913129596) (lf 68723839311925)) (node (lf 1794255) (lf 3195211) (lf 1794255) (lf 1794255)))) (node (node (node (lf 109962438312073) (lf 62128917192777) (lf 3514795) (lf 109962438312073)) (node (lf 35736342749209) (lf 53332690034775) (lf 105563585773596) (lf 35736342749209)) (node (lf 106114751766697) (lf 16175194321) (lf 138550948364346) (lf 106114751766697)) (node (lf 139101174472861) (lf 3490073) (lf 139653010145376) (lf 139101174472861))) (node (node (lf 5435957257) (lf 14832803989) (lf 3391859) (lf 5435957257)) (node (lf 864779649611399312) (lf 195720318328900) (lf 109962437656616) (lf 864779649611399312)) (node (lf 11363464596172608782356) (lf 2072701) (lf 14362001475) (lf 11363464596172608782356)) (node (lf 1581121) (lf 3457325) (lf 1581121) (lf 1581121))) (node (node (lf 46732801122309) (lf 1646745) (lf 12482723847) (lf 46732801122309)) (node (lf 31338833174537) (lf 62129722712109) (lf 116559775957036) (lf 31338833174537)) (node (lf 35738222026805) (lf 8523751521) (lf 14227767375) (lf 35738222026805)) (node (lf 98530627489893313900199942) (lf 3195205) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 32437673631771) (lf 68725718491165) (lf 10201096216) (lf 32437673631771)) (node (lf 129754989961356) (lf 1957999) (lf 12080414772) (lf 129754989961356)) (node (lf 68723570810909) (lf 3482023) (lf 123159530176596) (lf 68723570810909)) (node (lf 7315497029) (lf 3440973) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 78582687194285503361908741) (lf 15906611405) (lf 3473749) (lf 78582687194285503361908741)) (node (lf 14631010459) (lf 139103053766813) (lf 117657945423896) (lf 14631010459)) (node (lf 1450033) (lf 69826438291503) (lf 105565599039546) (lf 1450033)) (node (lf 139101174472891) (lf 3162383) (lf 139652204838996) (lf 139101174472891))) (node (node (lf 9887797112474236461060) (lf 6107603027) (lf 3506533) (lf 9887797112474236461060)) (node (lf 35736342700049) (lf 105785658228184424664121374) (lf 123155772080156) (lf 35736342700049)) (node (lf 132503030833297) (lf 1007667) (lf 13893107776) (lf 132503030833297)) (node (lf 7084401006900703232156) (lf 3440927) (lf 16107044966) (lf 7084401006900703232156))) (node (node (lf 1220629) (lf 1540295950055694406) (lf 3187075) (lf 1220629)) (node (lf 55528894308389) (lf 1612353545167495238) (lf 123156577386536) (lf 55528894308389)) (node (lf 1540277) (lf 16980476092) (lf 17046683715) (lf 1540277)) (node (lf 581699) (lf 3473717) (lf 581699) (lf 581699))) (node (node (lf 116560313385109) (lf 14967087323) (lf 15033171975) (lf 116560313385109)) (node (lf 11812544648) (lf 62129722662957) (lf 131952938975276) (lf 11812544648)) (node (lf 33539064504349) (lf 8389402689) (lf 15034081376) (lf 33539064504349)) (node (lf 1477224663142137864) (lf 3342663) (lf 1477224663142137864) (lf 1477224663142137864)))) (node (node (node (lf 22541666164741) (lf 909391) (lf 3408215) (lf 22541666164741)) (node (lf 121506572230805) (lf 139103322218653) (lf 131951596797976) (lf 121506572230805)) (node (lf 62126769446957) (lf 1974385) (lf 13893058618) (lf 62126769446957)) (node (lf 139100906021037) (lf 3326223) (lf 131955757547606) (lf 139100906021037))) (node (node (lf 647199) (lf 1744981) (lf 3457383) (lf 647199)) (node (lf 106113677893785) (lf 1843297) (lf 138548935098396) (lf 106113677893785)) (node (lf 7084346957107568115856) (lf 8523800663) (lf 12885721152) (lf 7084346957107568115856)) (node (lf 1581231) (lf 3408169) (lf 139654083887216) (lf 1581231))) (node (node (lf 15944596496389) (lf 1761481) (lf 3473789) (lf 15944596496389)) (node (lf 55528357404677) (lf 1974441) (lf 138549740404776) (lf 55528357404677)) (node (lf 35737953542169) (lf 2089087) (lf 117661166649416) (lf 35737953542169)) (node (lf 55531042054213) (lf 3350935) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1261025489527668744) (lf 53332555817045) (lf 17046683655) (lf 1261025489527668744)) (node (lf 59926672416811) (lf 59930162339885) (lf 105565196386356) (lf 59926672416811)) (node (lf 68723570860061) (lf 3195139) (lf 16107044943) (lf 68723570860061)) (node (lf 12175328519692063703106) (lf 3490121) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 40134926016521) (lf 1712209) (lf 3277149) (lf 40134926016521)) (node (lf 1288081172622204954) (lf 8265136760400524181660) (lf 94568469331996) (lf 1288081172622204954)) (node (lf 132503030849709) (lf 7584210993) (lf 12483067962) (lf 132503030849709)) (node (lf 139101174472885) (lf 3408153) (lf 15033221216) (lf 139101174472885))) (node (node (lf 1695919) (lf 1531270608053633044) (lf 3285391) (lf 1695919)) (node (lf 106113677861009) (lf 6510223393) (lf 102265856147496) (lf 106113677861009)) (node (lf 1482805) (lf 8523833403) (lf 139650862661696) (lf 1482805)) (node (lf 17114292399) (lf 3522857) (lf 17114292399) (lf 17114292399))) (node (node (lf 29139004465157) (lf 1745049) (lf 10469212167) (lf 29139004465157)) (node (lf 1384489) (lf 13355992209000642732074) (lf 105564659515436) (lf 1384489)) (node (lf 11585104750433446281242) (lf 8523849841) (lf 131954818023496) (lf 11585104750433446281242)) (node (lf 97926090784102505085681668) (lf 3522881) (lf 97926090784102505085681668) (lf 97926090784102505085681668))) (node (node (lf 10330428900450345582600) (lf 68725987057693) (lf 98966247473176) (lf 10330428900450345582600)) (node (lf 103365905588364) (lf 139104127393965) (lf 116560312827956) (lf 103365905588364)) (node (lf 35738221912093) (lf 3326211) (lf 17046683727) (lf 35738221912093)) (node (lf 14631420108) (lf 3244363) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 1155085) (lf 101553901350691461298487312) (lf 3375461) (lf 1155085)) (node (lf 53330676293663) (lf 69825498701911) (lf 109961632350236) (lf 53330676293663)) (node (lf 97318390276241) (lf 1085498367919390896) (lf 139650460008506) (lf 97318390276241)) (node (lf 103915996946589) (lf 3522841) (lf 835684) (lf 103915996946589))) (node (node (lf 11879456909) (lf 1761367) (lf 3473779) (lf 11879456909)) (node (lf 1008911880453062808) (lf 195720318328868) (lf 11274936360) (lf 1008911880453062808)) (node (lf 11363446580124630417428) (lf 8389501021) (lf 15033172035) (lf 11363446580124630417428)) (node (lf 4362477601) (lf 3522861) (lf 4362477601) (lf 4362477601))) (node (node (lf 99516339658901) (lf 1008923978503880856) (lf 12885426183) (lf 99516339658901)) (node (lf 10920724719606218145828) (lf 68726792478821) (lf 117659287601196) (lf 10920724719606218145828)) (node (lf 35738222026797) (lf 8523751489) (lf 14228774996) (lf 35738222026797)) (node (lf 1646665) (lf 3227973) (lf 1646665) (lf 1646665))) (node (node (lf 32437539397651) (lf 105181121531399715726917660) (lf 109961363914776) (lf 32437539397651)) (node (lf 3288719399) (lf 62129856929895) (lf 12080431156) (lf 3288719399)) (node (lf 68723570745373) (lf 3514795) (lf 14227898452) (lf 68723570745373)) (node (lf 5167947789) (lf 3178833) (lf 5167947789) (lf 5167947789))))) (node (node (node (node (lf 73735) (lf 663631) (lf 3490133) (lf 73735)) (node (lf 14631256219) (lf 139103322218709) (lf 123155503644696) (lf 14631256219)) (node (lf 35737416605737) (lf 110621361578709332567638062) (lf 12482797626) (lf 35737416605737)) (node (lf 103916399665325) (lf 3211535) (lf 123159664394326) (lf 103916399665325))) (node (node (lf 95118293082253) (lf 5704933395) (lf 3539301) (lf 95118293082253)) (node (lf 53328528744465) (lf 140202833862875) (lf 10469802012) (lf 53328528744465)) (node (lf 106114751733905) (lf 679987) (lf 116561118134336) (lf 106114751733905)) (node (lf 1581243) (lf 3473695) (lf 16912449638) (lf 1581243))) (node (node (lf 15944596496403) (lf 1827031) (lf 3219847) (lf 15944596496403)) (node (lf 55528088969221) (lf 1612353545167495206) (lf 11275108392) (lf 55528088969221)) (node (lf 12617949332) (lf 16980345020) (lf 13422420040) (lf 12617949332)) (node (lf 680003) (lf 3506485) (lf 680003) (lf 680003))) (node (node (lf 1761433) (lf 14832853147) (lf 819207) (lf 1761433)) (node (lf 32438747504683) (lf 68727060930605) (lf 138550008840236) (lf 32438747504683)) (node (lf 68723570860085) (lf 7584096321) (lf 819279) (lf 68723570860085)) (node (lf 647245) (lf 3375433) (lf 647245) (lf 647245)))) (node (node (node (lf 40133852209157) (lf 1712335) (lf 3473751) (lf 40133852209157)) (node (lf 103914654638229) (lf 139103053717709) (lf 138548666662936) (lf 103914654638229)) (node (lf 35737416572945) (lf 7584211053) (lf 116560715481146) (lf 35737416572945)) (node (lf 139100906021021) (lf 3490067) (lf 138552827412566) (lf 139100906021021))) (node (node (lf 647215) (lf 46734814781461) (lf 3506535) (lf 647215)) (node (lf 106113677893777) (lf 53332690051153) (lf 139648446742556) (lf 106113677893777)) (node (lf 3959857203) (lf 7986798679) (lf 12885737536) (lf 3959857203)) (node (lf 2089153) (lf 3424553) (lf 139654889193596) (lf 2089153))) (node (node (lf 29139004497941) (lf 1761433) (lf 3383707) (lf 29139004497941)) (node (lf 55528894275589) (lf 1646761) (lf 139649252048936) (lf 55528894275589)) (node (lf 31339638497305) (lf 8523735135) (lf 123158724870216) (lf 31339638497305)) (node (lf 55530236715013) (lf 3375425) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 1261038684137005076) (lf 68725718605853) (lf 85772107743256) (lf 1261038684137005076)) (node (lf 59926403915789) (lf 139104396091597) (lf 109963242962996) (lf 59926403915789)) (node (lf 35738221977645) (lf 3227907) (lf 16107823216) (lf 35738221977645)) (node (lf 1695949) (lf 3539273) (lf 1695949) (lf 1695949)))) (node (node (node (lf 40134926082057) (lf 53331750395977) (lf 3244383) (lf 40134926082057)) (node (lf 1318945) (lf 9298154428528259072156) (lf 98966515908636) (lf 1318945)) (node (lf 106114751783081) (lf 16175194349) (lf 12483084346) (lf 106114751783081)) (node (lf 106115557073053) (lf 3424537) (lf 131956428636256) (lf 106115557073053))) (node (node (lf 13825851536) (lf 12544200348022960848916) (lf 3482023) (lf 13825851536)) (node (lf 123708011454617) (lf 15101304993) (lf 105564391079976) (lf 123708011454617)) (node (lf 93089501971846011145191444) (lf 8255266875) (lf 13422362691) (lf 93089501971846011145191444)) (node (lf 2089135) (lf 3391789) (lf 2089135) (lf 2089135))) (node (node (lf 46731190509573) (lf 1843401) (lf 11274616839) (lf 46731190509573)) (node (lf 31338833174565) (lf 1941613) (lf 109962706092076) (lf 31338833174565)) (node (lf 12617998490) (lf 8523849825) (lf 138551887888456) (lf 12617998490)) (node (lf 97926681079912863791333380) (lf 3547567) (lf 97926681079912863791333380) (lf 97926681079912863791333380))) (node (node (lf 1253525) (lf 51132995575837) (lf 102264782405656) (lf 1253525)) (node (lf 129754989985965) (lf 131957301805228) (lf 117659824472116) (lf 129754989985965)) (node (lf 33538661785629) (lf 3350935) (lf 17047347326) (lf 33538661785629)) (node (lf 7315529805) (lf 3260747) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 24740957921293) (lf 132506252353741) (lf 3391845) (lf 24740957921293)) (node (lf 35736342732825) (lf 53332690001951) (lf 13892812828) (lf 35736342732825)) (node (lf 132503030833321) (lf 974931) (lf 12885450816) (lf 132503030833321)) (node (lf 139100905971885) (lf 3277083) (lf 16107044964) (lf 139100905971885))) (node (node (lf 14027202705) (lf 12618104422856248672326) (lf 3506547) (lf 14027202705)) (node (lf 29140078370853) (lf 1603340847750348836) (lf 13892911144) (lf 29140078370853)) (node (lf 11363464594523139899412) (lf 14020088513050138345532) (lf 819267) (lf 11363464594523139899412)) (node (lf 11806208974138999439392) (lf 3375413) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 117110136316053) (lf 1794139) (lf 13422362631) (lf 117110136316053)) (node (lf 10920724715757726105608) (lf 59930565189677) (lf 123156845821996) (lf 10920724715757726105608)) (node (lf 35738222026781) (lf 8523620417) (lf 14362001487) (lf 35738222026781)) (node (lf 1477224663142154308) (lf 3162439) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 32437673615379) (lf 139103322218715) (lf 10201194520) (lf 32437673615379)) (node (lf 7449485359) (lf 69826572574827) (lf 131953475846196) (lf 7449485359)) (node (lf 106115557187765) (lf 3522821) (lf 14227914836) (lf 106115557187765)) (node (lf 6241755149) (lf 3375445) (lf 6241755149) (lf 6241755149))))) (node (node (node (node (lf 319495) (lf 647239) (lf 3539285) (lf 319495)) (node (lf 1286173) (lf 139103322218701) (lf 10201366552) (lf 1286173)) (node (lf 26941055115281) (lf 140203907735727) (lf 109963645616186) (lf 26941055115281)) (node (lf 139100906021045) (lf 3244303) (lf 14362116182) (lf 139100906021045))) (node (node (lf 112711552966797) (lf 6107619411) (lf 3359079) (lf 112711552966797)) (node (lf 53330676293657) (lf 1008928926708973774) (lf 10469818396) (lf 53330676293657)) (node (lf 132504104607913) (lf 1666398940255895602) (lf 117660629778496) (lf 132504104607913)) (node (lf 12953542831) (lf 3211559) (lf 17046683750) (lf 12953542831))) (node (node (lf 29139004465171) (lf 1761493) (lf 3416479) (lf 29139004465171)) (node (lf 29140078338053) (lf 1612353544697462822) (lf 11275124776) (lf 29140078338053)) (node (lf 1482900) (lf 139104060407996) (lf 13893173320) (lf 1482900)) (node (lf 46734412161093) (lf 3522869) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 1753240) (lf 14967070875) (lf 16107044871) (lf 1753240)) (node (lf 58827831877675) (lf 68726792429645) (lf 139649520484396) (lf 58827831877675)) (node (lf 33539064438813) (lf 3162371) (lf 1695844) (lf 33539064438813)) (node (lf 745551) (lf 3408201) (lf 745551) (lf 745551)))) (node (node (node (lf 22541666230281) (lf 1827023) (lf 3490135) (lf 22541666230281)) (node (lf 121508719730837) (lf 139103053717661) (lf 139648178307096) (lf 121508719730837)) (node (lf 62126769446953) (lf 62129856946257) (lf 117660227125306) (lf 62126769446953)) (node (lf 106115557138605) (lf 3522835) (lf 139652339056726) (lf 106115557138605))) (node (node (lf 9961593105864873607174) (lf 1531274456545771588) (lf 3457387) (lf 9961593105864873607174)) (node (lf 123705863938193) (lf 6510338129) (lf 94569274638376) (lf 123705863938193)) (node (lf 3557187603) (lf 8523849851) (lf 131954281152576) (lf 3557187603)) (node (lf 17114341551) (lf 3457321) (lf 17114341551) (lf 17114341551))) (node (node (lf 46731190542357) (lf 1843413) (lf 3473791) (lf 46731190542357)) (node (lf 56628003282983) (lf 16107765928) (lf 98967589650476) (lf 56628003282983)) (node (lf 35737953443865) (lf 14093884496544902529118) (lf 13422592072) (lf 35737953443865)) (node (lf 55531042086981) (lf 3408193) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1261038683667202056) (lf 68725987057749) (lf 92369177608216) (lf 1261038683667202056)) (node (lf 90673421238059478307651620) (lf 139104396091565) (lf 12080242740) (lf 90673421238059478307651620)) (node (lf 35738221977629) (lf 3252619) (lf 16912449615) (lf 35738221977629)) (node (lf 1794253) (lf 3162443) (lf 1794253) (lf 1794253)))) (node (node (node (lf 92919001391241) (lf 62127843418185) (lf 3342687) (lf 92919001391241)) (node (lf 18144022470681) (lf 1826911) (lf 102265050841116) (lf 18144022470681)) (node (lf 132504104607919) (lf 132507192107217) (lf 131953878499386) (lf 132504104607919)) (node (lf 139101174472877) (lf 3473689) (lf 138553498501216) (lf 139101174472877))) (node (node (lf 1187857) (lf 1531274456545656852) (lf 3359091) (lf 1187857)) (node (lf 123708011454609) (lf 1013431976714698912) (lf 11274838056) (lf 123708011454609)) (node (lf 11363464596172608782372) (lf 8255135803) (lf 14227767363) (lf 11363464596172608782372)) (node (lf 139650863153326) (lf 3440941) (lf 139650863153326) (lf 139650863153326))) (node (node (lf 46732801187861) (lf 1843353) (lf 12080021511) (lf 46732801187861)) (node (lf 22542605918217) (lf 62129722712165) (lf 13892943916) (lf 22542605918217)) (node (lf 1548349) (lf 8523849793) (lf 139651399532616) (lf 1548349)) (node (lf 56630687899719) (lf 3178821) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 10805780629) (lf 68725718556701) (lf 105563317338136) (lf 10805780629)) (node (lf 1062952877965025420) (lf 138554371571884) (lf 123157382692916) (lf 1062952877965025420)) (node (lf 68723570810925) (lf 3449251) (lf 117661971955796) (lf 68723570810925)) (node (lf 6241755205) (lf 3342667) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 24740957888517) (lf 132506252353681) (lf 3424613) (lf 24740957888517)) (node (lf 53328528777241) (lf 69825364451415) (lf 116558702215196) (lf 53328528777241)) (node (lf 106114751766673) (lf 974899) (lf 109964048269376) (lf 106114751766673)) (node (lf 139100905971869) (lf 3391773) (lf 16912449636) (lf 139100905971869))) (node (node (lf 7674638256168252833928) (lf 1540295950055694418) (lf 3252619) (lf 7674638256168252833928)) (node (lf 24741763391493) (lf 195719848296484) (lf 116559507521576) (lf 24741763391493)) (node (lf 11363464596172608667668) (lf 139104127525053) (lf 16107044931) (lf 11363464596172608667668)) (node (lf 106115489988768) (lf 3391797) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 117110136348821) (lf 6376104027) (lf 14227767303) (lf 117110136348821)) (node (lf 10920724719606218145800) (lf 68727060930661) (lf 11543543852) (lf 10920724719606218145800)) (node (lf 68723839311931) (lf 8389533793) (lf 14362992726) (lf 68723839311931)) (node (lf 1477220814650114056) (lf 3211591) (lf 1477220814650114056) (lf 1477220814650114056))) (node (node (lf 10404368998033204142098) (lf 123709890977949) (lf 13892780056) (lf 10404368998033204142098)) (node (lf 7449468967) (lf 69826572574823) (lf 138550545711156) (lf 7449468967)) (node (lf 106115557187757) (lf 3547567) (lf 131955623329876) (lf 106115557187757)) (node (lf 100344827939109294114897932) (lf 3391829) (lf 100344827939109294114897932) (lf 100344827939109294114897932))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16be141829103e5 0x14342d8c1cb045d 0xd22d9c5070a26 0x111c1df45b5815e) (w 0xdde1bb83c08b6f 0xd022dcc1930685 0x10fc1f945bb850a 0x16f600081eb06da)) (q (w 0x16fe13e828703e5 0x7ca2e0c44707fd 0xf4a2e1c281051a 0x10d421043d386fe) (w 0xaec2e3c3c30b8b 0x41b7836c8b93 0xdbe22083d086db 0x106c2e5c44d084d))) (q (q (w 0x173e00b80e28b9b 0xada2e8c05d028d 0x4b409c45d3843e 0xdee1bd84048bab) (w 0x512202c24d0a95 0x2dc01a45d78086 0x176e05e81368bb3 0xdd601783750715)) (q (w 0x10dc193438b87c6 0x17761bd83c487c7 0xefc2efc4470725 0xf1e1bf83c6877f) (w 0x1786144827f03e5 0xd122f1c2d50685 0x11141f845e5851e 0xfc601781eb070a)))) (q (q (q (w 0x107a2f3c24700cd 0x156c01a441f8882 0x17ae11083268bd3 0xf3a2f6c11901c5) (w 0x49c27145ef8b6e 0x474297412789a6 0xeda08cc1270232 0xed208ec3c10882)) (q (w 0x9dc19e4127888e 0x88411943b582f2 0xf061778342876f 0x10722f8c1930285) (w 0x45401a441d888e 0xee621a83b8822b 0x100a2f9c3790785 0xafa2fac421086a))) (q (q (w 0x10d422545f78b8e 0x17e60ce81428897 0x17ee16a82690681 0xd121cfc447073d) (w 0x65c1a145fd832e 0x4f2300c2ef0bff 0x177411946038bba 0x181e0d780348c0b)) (q (w 0x18260b6815909a1 0xa3c305c1990689 0x183e0cf83448c1b 0xa2c1a246118516) (w 0x18560c683448c27 0xd20d3c1a70069 0x67c0a241b38366 0x20604081548c2f))))) (q (q (q (q (w 0x50a30cc2d50681 0x1104200461b833e 0x4da30ec4490803 0x188615f861f8b8e) (w 0xe60ef803903b9 0x4da311c221047d 0x7aa312c12d02b2 0x7ca1b4c36907de)) (q (w 0x45c01a43ef85da 0x64c1a246278252 0x20e13280828c53 0x4fa132c44d0811) (w 0x4b42ed440980a2 0xdbc1ca462b82c2 0xe6620c839886df 0xdc60f5837107e9))) (q (q (w 0x139a05fc0bf01c1 0x14411943f5832e 0x18be00a80728c5b 0x72c11b4631813e) (w 0x18d60e583b68c67 0x18ca31bc2e30575 0x18ee02b863984e2 0xb0231ec0a700d9)) (q (w 0x113421b463f8396 0xcb411985eb07fa 0x177c1ff44378442 0xfce1f981ea87ff) (w 0xeb22efc04f0c61 0xde41d743ad8882 0x17ae2e3813c86f3 0x1ca320c1d70585)))) (q (q (q (w 0x53409a8643877e 0xba09ac12d0186 0x52c2994385870a 0xdfe1bf839a8c8b) (w 0x10821cac4410729 0x108615c839b8896 0x44608f81110069 0x1682220c1d7058d)) (q (w 0x112e16585ab05be 0x187619e861d0461 0x8c21d7c5f3075d 0x191e09d85f3864a) (w 0xae2324c19b0285 0x52c09f464b8396 0x17560b285d48c9b 0x8c2327c3210461))) (q (q (w 0xbec2de465184de 0x194e2fa82b885f7 0x195611081cb0466 0x4e232bc1910281) (w 0x4e232cc12d02b2 0x1976039865b877e 0x197232fc0c301c1 0xfdc0f5466180a2)) (q (w 0xfde026865c83d7 0x198e09c85dd0461 0xd02332c5cb0751 0x9941f2466785da) (w 0x19ae0ee823d0cd3 0x10fc1ed466d83ae 0x110c1b3800087b7 0x89c14c823c86cf)))))) (q (q (q (q (q (w 0x4b40b2813c8533 0xc7c18e86628cdf 0x19ce06485908ce3 0x19d617482e50b39) (w 0xd233bc2210481 0x49408a4679836a 0x19ee02b846c822b 0x13122f0c5e10921)) (q (w 0x4da33ec0c9017a 0x6ac01a467f8b92 0x1a0e0d2851a8d03 0xafa342c2210461) (w 0xa6c287422d845a 0x137a343c5110a36 0x10cc1c446898186 0x7b40f882948713))) (q (q (w 0x72c116822e852b 0x5e40b28496845b 0x1a2e16f852a8867 0xc6a346c0c30b39) (w 0x121a100c2010406 0xb0a347c46f0186 0x4e2213c44d084e 0x44c01a45f38be6)) (q (w 0x11341f141138246 0xf221f1c3bd0247 0x5c2f643c9889a 0xdae1b58000889b) (w 0x12921c4c389005d 0x22c04145ed8186 0x22e10782a68107 0xc22153c20f0551)))) (q (q (q (w 0x81410d42a98422 0x76600481d88437 0xa8a0e9c1c103a5 0x7040ea42a38412) (w 0xc16105830483ab 0x1782068c00701a1 0xcb43364309897a 0x61b980008bc3)) (q (w 0xba001c37d0005 0xe0c0174373870e 0xdf61c68040805f 0x24a020c38f0081) (w 0xe8c0494383874a 0x7fe1fc81fe8127 0xc9a169c42f05a5 0x10f419343878872))) (q (q (w 0xc9e21d8326871b 0x10aa1c7c43507d1 0x10d416943a3886a 0xe9620c83ea85a7) (w 0xdf21f4c419081d 0x111c1c3437d8832 0xeee1ea83ba870f 0xa1d9c3d50765)) (q (w 0xf54020400387aa 0xf5622183dc8083 0xba1eec4430861 0x11141ec402f8886) (w 0xdae222836a87b3 0x21f0c43f07c1 0x70c0ec40018796 0x17b424841c3840e))))) (q (q (q (q (w 0x4be097836c83b3 0x3821bac375082d 0x5cc26843cb8182 0x56c24b43eb82ba) (w 0x18da1f5c3eb0926 0x30415d43f98182 0x105e171863e881f 0xd1220cc0510271)) (q (w 0xfbc271442b82ae 0x74078442f89ae 0x54070401d820e 0x3c0528072820f) (w 0x10c61778346814b 0x72c15f4435832e 0x13c13882308873 0x10f613283908877))) (q (q (w 0x10fe053809d0945 0x110e0a3804300dd 0x110a222c4f103e5 0x1704319444786fe) (w 0x109415f45ed8726 0x100c2e282be8cdb 0x1a4e20e83e68d23 0x72c34ac1df057e)) (q (w 0x9c42f685de8d2f 0xe8c1e145ed809e 0x4bc0e1813b0586 0xebc070412f87c2) (w 0x1a6618582ce87c3 0x1a22002c00500dd 0xefc3174689817a 0xb24283469b8812)))) (q (q (q (w 0x7ca34fc5170d3b 0x1ec1be46a18a46 0x39c1f9836d044a 0x6fa1bec051025a) (w 0x171421c46a38222 0xe02353c3c30d4b 0x3bc01180e706d2 0x7c1be436981e2)) (q (w 0xf1407880ef0042 0x53420483c30772 0xc94316437d817a 0x108c1e3837b0276) (w 0x8c2354c2bf084a 0xaea135c22304d6 0x2f431b46ab85ae 0x63c27246378b8a))) (q (q (w 0x10e2356c0c10286 0x55c0a146af883a 0x1ace0c781428d63 0x10e235ac043028d) (w 0x111c1f646b78186 0x1a8a1f6c1d703be 0x17dc09e46b9832e 0x1aee06682be8bef)) (q (w 0xb0a170c2e107e5 0x7ca227c44f0746 0x14432c46bd897a 0x88c12f82308d7f) (w 0x1b0604c806c84bf 0x1b0e0e281c10465 0xdc61b8841304f5 0x7de11881f70465))))))) (q (q (q (q (q (q (w 0x124a0eac3db03a9 0x1262362c19d033e 0xdc2363c193033e 0x28c039437183ee) (w 0x30c15d46c9801e 0x1b3609684188d97 0xfba367c2ef0b39 0x7ca1f7c59d0ace)) (q (w 0xbbc17986d18ada 0x1b5610e82b68da7 0x1b5e35082ed0a5d 0x7ca36cc55b03e5) (w 0x4c41b646db8ae2 0x2c06280e08dbb 0x1b7e0518372818b 0x6fa05fc00b017d))) (q (q (w 0x99412046e18c4e 0x14f423283f08dc7 0x1b0c1f846e58aca 0x70411746c3800a) (w 0x63c24946e7838a 0x66c26e46e98322 0x195c25646eb8946 0x57c0b284ea8ddb)) (q (w 0x1bc616f85128ddf 0x181a36ec0bf0db9 0x100a379c1bf023e 0x92426e46f5871e) (w 0x9242c446f789b6 0x133a37dc5930df3 0x128a37ec495032a 0x1bca37fc4dd032a)))) (q (q (q (w 0x27431746f3831e 0x50a380c14f009e 0xba420746eb8dd6 0x9ac0e383f08e07) (w 0xbe41614705846e 0x1c260a184e88e0f 0x782385c15702e2 0xa7431146698cd2)) (q (w 0xa841b9429d87e2 0x8a41b682a187e6 0x16f21f9c2410486 0x103a386c2270452) (w 0x6b42d6470f85ba 0x16a41b283590a62 0x14c435682be8e23 0x5340a785c509fe))) (q (q (w 0x18cc0e585ed0806 0xb2426585550b3e 0x1c44138804f0596 0xe2c0e147118b2e) (w 0xbee17d82c28717 0xbec0e1836b07bd 0xb0c067838a85f7 0x17d41db438b858a)) (q (w 0x924356858d057e 0x53c27f853107bf 0xf7c27f46ad829a 0x1aa606186a887bf) (w 0x163438083ff076d 0x1aa41ef82490a62 0x167c0e5804f0d5a 0xb2c16484cb0aaa))))) (q (q (q (q (w 0x95416743df8e22 0xffe06983df0e22 0x772354c14d0d51 0x172c1c782c3061e) (w 0x19541db83fd0806 0xc3e0e5832d03ae 0xc3c356c2490b19 0xb342aa85a50b3e)) (q (w 0x16a41ff84cb0e27 0xf7e027871107be 0x72c31985f50581 0x11140a486bc87ff) (w 0x126432484d28e23 0x140c0b586ef02d2 0x1bbe0af870a82d3 0x57e0b8815f09d1))) (q (q (w 0x172c383c70706a1 0x53c08781068e17 0xec41cc80708e2b 0x1c5e00a83b181c2) (w 0x1b238cc3d10379 0x142c2e1471b813e 0x16ca38ec3450b87 0x145a38fc2210456)) (q (w 0x1454259830f0596 0x101c027837f0e02 0x9a4145871f092e 0x141c124850f0a26) (w 0x95c12a84750682 0x1c8e02886a88e43 0x1432390c7210a05 0x106a390c7210b76)))) (q (q (q (w 0x8840e582b90dc6 0x41a392c1d7065a 0x17d41174727875e 0x1c9412a85068e53) (w 0x93c28685130a2a 0x1c8416a82490a1e 0x40608082a88e43 0x16fe28585bf0bf9)) (q (w 0xb2c27487230965 0xb8c1a185170326 0x1c842df84d105aa 0x141c0e5825708ea) (w 0x93c286851304aa 0x1c8639285148b7f 0x143412a85070b7e 0x144c124850f049e))) (q (q (w 0x1cae14181f28b7f 0x8f4396c5c10815 0x9c4397c2210462 0x1cce06182be8e63) (w 0x144a2ebc1930bad 0x1cd62df85110bda 0x144c0e586a90e11 0x1aa639a84970332)) (q (w 0x175e02885d709d1 0x91c283850d0d52 0x4940df46a98496 0x1c263408125815a) (w 0x100c2e285e30571 0x1c2424b82710c66 0x72c2df85110a16 0x175c28982cd0a0e)))))) (q (q (q (q (q (w 0x32434886328e6b 0x65c24b84d104e2 0x17c427487350332 0x72c2df85110bae) (w 0x175e28982cd0a0e 0x1aa425982470a1a 0xd440d782a88d53 0x5342f884e8835f)) (q (w 0x91c28685d70966 0x19423a45d78d52 0x1c2c34345d78bae 0x7742f083e5052e) (w 0x72c10c832d03ae 0xb2c28985170a2a 0x96428385bf0a22 0x143c129850d0442))) (q (q (w 0x17042d945e18bae 0xb0c1a0842904d2 0x1a1c1a882f9062a 0x143411085bf052e) (w 0x141c0eb832d04a6 0x96416785d70a1e 0x35c16346a98bc2 0xe3c1d182bf03be)) (q (w 0x35e205840d083a 0x75c354870b847a 0x175c2878221065a 0x141c0e585e10966) (w 0x1454129850d04b2 0xd6428d45e18a26 0x1aa62df81ad0a22 0x53409f83bf0c61)))) (q (q (q (w 0xb24259867d0a0e 0x13435485170596 0x65c274849709a2 0x14440ab81930332) (w 0xefe2f084750b7e 0x50a354c1db059d 0x178c15d4735877e 0x1cde1df84030b8a)) (q (w 0x1a1439cc2690689 0x13a406180510e6e 0x175c28785130e6a 0x14341df85e108ea) (w 0x1cde166825a8e6b 0x16fc2f087350966 0xefe1df871d0bae 0x140c2df83650a21))) (q (q (w 0xbcc39545d7877e 0x125c1a1850b068a 0x140c0ab816f0c12 0x4041a845e1877e) (w 0x9a41fe871e8e57 0xc5416183410b96 0xa5c343835105f2 0x75c11080d7047a)) (q (w 0x934259850f065a 0x76c2eb85170596 0x1a1e28981cb0b7e 0x145434382530a19) (w 0x1a1e2eb85170d3a 0xd0428982d50d95 0x16fc1ae85108d3b 0x18c238fc3bf0a06))))) (q (q (q (q (w 0x14434d4631809a 0xf4c08281bc8d37 0x1a74177842509a2 0xd4404582810682) (w 0x11d405385d70a2e 0x140c2df85110d0e 0x106a045c5e1077e 0x170c34e83d3884e)) (q (w 0xcb40eb808b05f2 0x1a1c2df850f04b6 0x145438f851b03b6 0x175c28b82cb0966) (w 0x140c34384750296 0x91c1288507077e 0xec606083b08117 0x141c00a81050a26))) (q (q (w 0x29c16582510966 0xb2c25945c38a22 0x170c26845e1829e 0x1c7404584e9033a) (w 0x1a1c23a85e10b7e 0xefc28185d70a2e 0x144c2f685068117 0xd0a2e1c4b30592)) (q (w 0x1c76177869d833a 0x13a22e1c2cb0b85 0x141c0e587230c36 0xb2425984970a26) (w 0x145c2f082cb0b86 0x14341df85030bae 0x144434384750116 0xb5c170408b8b7e)))) (q (q (q (w 0xb0c2e583e485af 0x88411e42e183ba 0x16fe0e5850c877f 0x8e01783810045) (w 0x134406186b309d1 0x22c28c87030576 0x90c15781e08703 0xe441cb8265071e)) (q (w 0xcb40a780a700e2 0x146a1cbc01503ae 0x22c28c81ad06aa 0x16fa1cbc3970a06) (w 0x19022dfc51304a6 0x146217fc32b05fe 0x125a2e1c08b0de2 0x14402784e90cae))) (q (q (w 0x181409f45d78086 0x1adc16f869e8bc3 0x10241e185c50576 0x53404585190186) (w 0x181616584b30a26 0x1442343c1cb0e45 0x8dc287826f0492 0xede0458519076e)) (q (w 0x1a8c34fc0ad0d01 0x10cc0bb850309a2 0x146428581570dde 0xa72219c6050116) (w 0xb1c17382db01fe 0x192c14c80390586 0x14540e5832d03ae 0x9942e5838f0b8a)))))))) (q (q (q (q (q (q (q (w 0x144c2d983fd0806 0x143c288822104de 0x96412682570a0e 0x1414284843308ea) (w 0x8ac045851908b2 0xb7c390850e8073 0xe428b808b0a32 0xa661af851081ff)) (q (w 0xe428b80ff0492 0xa6207fc08b0a32 0x146407f850704aa 0x144c01c85170116) (w 0x22c1aa85188073 0xe4286824f0a22 0x3fc0d6851a81ff 0x22c1b1851881ff))) (q (q (w 0x93c28880ff0a06 0x274321864c81ff 0x143214cc14b009a 0x179a01cc03901fe) (w 0x1ad41db40ff84a6 0x108c1bd81cb053b 0xb7c07f850d0c96 0x141c289808b0a32)) (q (w 0x10ce01c84e9059a 0x1aa222cc6b309a1 0x140a282c5170866 0x100c2e2838106c2) (w 0x9bc0a380430d0a 0x144428685130a1e 0x141c12a82510496 0x10cc25985c30a0a)))) (q (q (q (w 0x13a404585190a2e 0x5422343818072 0x12cc0a782c90a0e 0xe427483810596) (w 0x10cc203829c8867 0x144c16485070396 0xa7601c84e90702 0x172c219c2970e0d)) (q (w 0x14261b185108a0b 0x146414e847504ae 0x93c284429d8116 0x22c28c829d0a1a) (w 0x11663818458853b 0x11621cbc3970a0d 0x9bc31984030b8a 0x143c123850d0bae))) (q (q (w 0x12cc0458519072e 0x145416485070596 0xe427483810a26 0xeda01cc29d0a06) (w 0x72c2eb81df0dea 0x93c287850d03ae 0x5401c85110492 0xb2428382cb0966)) (q (w 0x140c1c085150a26 0x35c33b4039853a 0x143428781d7065a 0x11d4129824d0b7e) (w 0x141c28985150072 0xe0416582c90966 0x22e1d184028073 0x8ba14ec1cb0cd5))))) (q (q (q (q (w 0xe5e21483818b82 0xede15c869303b9 0x6fa22cc1d70485 0xe9c06844b38162) (w 0x98c0d740d186d6 0xa441768348835f 0xb0606182c0874f 0x3ee07e80fb0589)) (q (w 0x3f61b383d703a5 0xb8c1b3c0c90575 0x59e0b381528a0f 0x5ae28d816b0959) (w 0x1402284c49d03e5 0x16842ab85830c76 0x15c02684808a1f 0xd8c1b285a88a33))) (q (q (w 0x165c1a985948b67 0x9dc34245bf8b32 0x12e40a4851e8b87 0x5240a684768baf) (w 0x12d40a5846e8c0b 0x70411a46058c0a 0x83c1a84235838a 0x66c0a0466b8422)) (q (w 0x191632285008d27 0x1ade297814b09f9 0x1bc6293810b09b5 0x1bd627d814b0a59) (w 0x18ca383c1cb0a55 0xb0a38fc4010d6a 0x106c1db85cb0622 0x192c19681d70623)))) (q (q (q (w 0xc4432547218396 0x6b423b43118396 0x50c239473586ca 0x5dc064813c8e77) (w 0x1086210833c8e7b 0xaea39fc04f061d 0x17ae17180c90bd6 0x4f406481a109a5)) (q (w 0x1d060ab84eb0932 0x6d412282a906a1 0x18723a1c0670553 0x1d161108277009e) (w 0x14a21c6c3e90719 0x1d0a3a3c35f06c2 0x7342de47438596 0xca424447498392))) (q (q (w 0x99411e474b891e 0x1d3e02786388e9b 0xd1a3a8c1990e11 0x19a3a9c1990522) (w 0x9a4319475580d2 0x1d660e582328eaf 0x64c0a2804300d5 0x1d6e2ba81f280d7)) (q (w 0x1aea32dc65b00d9 0xe6c19e46bb839a 0x1d7610c81dc8737 0x36a1c0c38107cd) (w 0x22c119475f8766 0x8ce1d781368117 0xbea3b0c269045d 0x137a17dc223044a)))))) (q (q (q (q (q (w 0x1ba437e46cf8d9e 0x10be369842e8dd3 0x1b220b4c6ef02d1 0x71438646c9829e) (w 0xa660b782988ddf 0x1a6a07ec1c101f9 0xcb4213469b829a 0xa8610482a0884f)) (q (w 0x1d0237ec1c10e91 0x5d41be470d8d8e 0x8d611a870486fb 0xd0235fc14b0d7d) (w 0x88433147058502 0x1b6a3a0c27100ae 0xf7c25546db85e2 0x1c661d687188e93))) (q (q (w 0x10823b1c5c10c8d 0x1cf2210c2e90396 0x144118473d825a 0x2060c480808ecb) (w 0x1d9e1a182030689 0x7ca3b4c3550b7d 0xd64299476b85e6 0x7ca3b6c5290a5e)) (q (w 0x13f2013c081004e 0x3ca346c4c90d1a 0x1dbe0c480270222 0x1dc60c4802701f1) (w 0x3e607c876b0db5 0x126373804906d5 0x16b21b5c6870aad 0x14c42d481b106b6)))) (q (q (q (w 0x2043b8876b0222 0x3e40c4802701e6 0x3ce01380810312 0x3e61b083530a65) (w 0x16fa373c32b09e9 0x1da42d5833906be 0x20604081f28ed3 0x16aa3b8c0f90a5d)) (q (w 0x3e607c877106ae 0x1dbe0d880f30ede 0x1dbc08982f101ed 0x9e0c480270102) (w 0x2060c08125034d 0x3de3b382f50685 0x84410783510ae9 0x6261ac8562824b))) (q (q (w 0xada3b7c3590a51 0x1b2a3b8c0b10516 0x189230fc0c30c3e 0x30c36585c78b8e) (w 0x158c13985088ee7 0x7c40f680b50156 0x41405e80ee816b 0x20e04181448eeb)) (q (w 0x1dde25e82cb0ad9 0x2d42ad869b08fd 0x148c15b824f012a 0x112419e835704d2) (w 0x83c36580c3083e 0x148a05ac32f041a 0x2d4278818f06ae 0xd542b182c90a8e))))) (q (q (q (q (w 0x1b6c16a812502ae 0xd542b1441f83e2 0x1a6a05ac0b50d37 0x2d40bc85090966) (w 0x148c09082c90a8e 0x4940f881ed06ae 0x12ce0a184f0816b 0x1b6c20f82d5016a)) (q (w 0x1ddc2b681f10da6 0x156c110855e816b 0x53423f8253049a 0xccc315812d0246) (w 0x1a6e12b847e883f 0x3841ae80150ac6 0x69429181050e22 0xf1c1d9841f0072))) (q (q (w 0x13c4365841b084a 0x30406981f103da 0x55220fc5690652 0x20e0c383450106) (w 0x20c0a18193036d 0x151c3358575083e 0x2d426b82f70592 0xb542b6803303da)) (q (w 0x195a05ac5670eee 0x60c1a1405f80be 0xbde04a82b682ab 0x4fa20fc05b0281) (w 0x1a7409546db817a 0xc410682110636 0x1c4605a856d0066 0x6da3bbc3630ac5)))) (q (q (q (w 0x50a0dbc1b90066 0x6e409581b7030a 0xc6c33580310066 0x83405a82110ada) (w 0x156c343869a8067 0xb242a38567049e 0x13c43bb812b8ada 0x15d2019c4bd0066)) (q (w 0x1c2a3bbc66b06ba 0x72c110829b03ae 0x158a3bcc55f0e17 0x1c44278812b0eee) (w 0x6e425e80330ae2 0x1de2019c56d0596 0x159c129855b049a 0xb242a382cb097a))) (q (q (w 0x15a433585750652 0x27c1fb412b8ada 0x13c4284814d025a 0x7b40ab81930332) (w 0x694285834303e2 0x12f42a3847f002a 0xcc29182c90596 0x15c4095856d016a)) (q (w 0x148c0d6857506aa 0x1a5c2ad412b8066 0x135c0608015049e 0x12f42b3831b0242) (w 0x9242af81d70596 0x151c2b4812b0ac6 0x2d401985230592 0x1a6c2b68211041a))))))) (q (q (q (q (q (q (w 0xd6c019c12b0ac6 0x9a417b40b5824a 0x58c00a86630cba 0x156c28582210a8e) (w 0x93c0d2855f04aa 0x95c23f804d0492 0xd642b187710a12 0xd4c2b8820f041a)) (q (w 0x2d429181250066 0xe2095c1ed03e2 0x4ac09681ed834a 0x62205ac0b50a46) (w 0x53423f812b84ae 0x2d60198125016a 0x34c12a86990065 0x6b42ba80330312))) (q (q (w 0x50c047814683e3 0x13c4106820f056e 0x2340a3408f816a 0x2d4278808f0286) (w 0x23e1b28562811b 0xcc0f88523011a 0xcc12b808e811b 0x84605a84b2811f)) (q (w 0xbde0f887770a45 0xa540c3866b036d 0x158c12782b70422 0x83c04780b905ee) (w 0x2d42788031041a 0xc604681f10a46 0x502046c1a10691 0x75c11e408f80ba)))) (q (q (q (w 0xc601884bc816b 0x192a05cc35f0065 0x6de16f82ff0b9a 0xcc127855b0ace) (w 0x157c16685470ad2 0x49405c85630492 0xbf416940b98062 0x626124818883e3)) (q (w 0x156a108c35b0a45 0x62409242958c96 0x107414a41898066 0xbfc2b18429049e) (w 0x151c0c4855f06b2 0x49401982cd0ace 0xa5616a80310ad2 0x156a169c41d0a0d))) (q (q (w 0x1dc424e873f0b76 0xb342a383590ac6 0x834107847f0ace 0xc42b481250066) (w 0xcc09580b90ae2 0x6242af4031824a 0x49410882950062 0xb2c2d140318066)) (q (w 0x2e60e5862c8067 0xa3c140828d0a11 0x4ae1948592824b 0x62618f823301c1) (w 0x165a106c6870afd 0x1a1c2cd420f8d5a 0x8ce04e83f68423 0x8362ce820d0aa5))))) (q (q (q (q (w 0x161a14ac5dd0275 0xbde2a585770d0e 0x15341e2837b0ca1 0x144343813b0aaa) (w 0x30c0a6831d063e 0xd262ee841885fb 0x154217ec2fd0b3d 0x15f42cd86870496)) (q (w 0xfde19583290b12 0x1ba23fc2470b11 0xca423f449d8732 0xca1fbc3f70656) (w 0x164c1fb84c706b2 0xca419585890492 0x11fe16a865287ef 0x2e2259c18d0bc9))) (q (q (w 0x52c31e44bd8bba 0x12f420c44d780a2 0xc401384ac897b 0x142e141875a89e3) (w 0xe40b781b109e1 0x139a291c3f702b2 0x56401c85230362 0xe2291c3f702da)) (q (w 0x6c42a3c49902c6 0x1d9c1a286a10506 0x14222adc1570a66 0x564298455f84fa) (w 0x16b20b4c03902d2 0x159e273856382ee 0x15a62d281710a59 0x9a2b6c3650b55)))) (q (q (q (w 0xc42da40278062 0xd601880348ae3 0x181a0d3c031034d 0xc42ec45758062) (w 0x16ee01886268b6b 0x6ca089c0310225 0xc433c41b38062 0x181e01886808bb3)) (q (w 0x4420f9c03103e5 0xc435c41118062 0x18f601886e08c4f 0x1a8a328c0310de5) (w 0xc434f46538062 0x19e601887088cd7 0x3ca340c0310ea1 0xc43b540f38062))) (q (q (w 0x45601881148d2f 0x16ba040c0310101 0xcb42d340318062 0x1a2425745af8b1e) (w 0x6842f246898cfa 0x1a6e19685a48d33 0x138234fc28d03e5 0x1632350c4db065a)) (q (w 0xcb42c9469b8d36 0xcb42cd46a38b0a 0xcb42c246ad8b0e 0x131c19684c08d73) (w 0x1bce196858a8dc3 0xcb42a547098b46 0xcb425347118aa2 0xcb429647518942)))))) (q (q (q (q (q (w 0xc7c119476b8a4e 0xb541a0869a8467 0x1dc635680c30576 0x1dde12582550d45) (w 0x1de62be832d0aed 0x62605e81050311 0x165230cc6190c3d 0x6c40b4477b86c2)) (q (w 0x1dfe196858e8efb 0x160a3c0c2830d79 0x163c123824b06d6 0x13342d385a1065a) (w 0x9a43b8436b87ee 0xf0c1bd85c50462 0xd8c061813b078a 0x1de437086ad00a2))) (q (q (w 0xc7418f824b04a2 0xcb42b447718296 0x55c0b885e50b1a 0xd8c34d47838372) (w 0x62435086990f0b 0x30c14c87510f06 0x1b8438886ad002a 0x1e0e3b8814b048e)) (q (w 0xc54217826306a1 0x1e1e1858343068a 0x1e1c2c082fd0995 0xbf60ab817102da) (w 0x14433185fb0c3d 0x12e42a4854f0aaa 0x1e1a3c4c31d063e 0x160426c849f0342)))) (q (q (q (w 0x5433082330312 0x626053814b063e 0x62426284bd097d 0x52c18e831f0f12) (w 0x1e0c17e8363059e 0xaac1b58771059e 0xb2c1fb856c8313 0xd9438442338312)) (q (w 0x624165824705fb 0xe40d882328ee3 0xd942a9423382b2 0xd1414186d88f07) (w 0x1e2e0d087898ece 0x1e3e24f878d89b2 0x4dc2bd804d0192 0x4e618f84190272))) (q (q (w 0xdec2ce80b90afd 0xc7409c83c506ca 0x1dc411987830296 0x16cc0c482cb059a) (w 0x12b209cc1890596 0x16420c4c5990516 0x9243bf42338c96 0x1a8a20cc5990b4e)) (q (w 0x16423b8c247049e 0x1c423bfc5790172 0x1dde3bb854d0492 0xc7c2bc83490efd) (w 0x12f4356477f863a 0x1ddc3bf82490ef2 0x52c09c85230ee2 0x147a09cc31d063e))))) (q (q (q (q (w 0x155c09c84bd835a 0x1a1c2c1452387ee 0x1dde26687718b42 0xa52291c2510a45) (w 0x1b8402882310186 0xc7418f87790d5a 0x8c412584bc8463 0xd14134813906d6)) (q (w 0x6bc33c82928463 0xb2c166851f0aae 0xaac09c85230462 0x55c1fb83450ece) (w 0xa560b181ec8463 0x91c2f2876b0ea2 0xdaa25ec1570272 0x17d405c436b835a))) (q (q (w 0x16842c180b98c96 0x6bc34082928a47 0x8c41b582cb0a46 0xd143b382ab063a) (w 0x12f40ab834305aa 0x6be1fb81390ab6 0x8c62ab82cd0999 0x1d0c25c824b0dc1)) (q (w 0xc74291436b8462 0xdac0d6852387ee 0x12f42ad81af029a 0xfdc034834305aa) (w 0x194a0d7c1570272 0x5e425684bd8cd6 0x55c29985ad0ace 0x156c0d6877c8ab7)))) (q (q (q (w 0x6be0d783f70272 0x5433882b10cc1 0xc7c266814d0ab7 0x19861fb858300a2) (w 0xb5417183f50685 0xb2c29185ab0b42 0x91c12585570cc2 0x14cc2d3832d0b1e)) (q (w 0xfd61fb81af0272 0x149428f80510ab5 0x12d43b582470496 0x4e4034831f0c0a) (w 0x6b41fa455b835e 0xfd403487430ab6 0xb8c064867e87eb 0x14413786708ab7))) (q (q (w 0x4e40d6876a8cc3 0x160a335c3f70b5e 0x19c61fb85ad0cc2 0x6b429886610a49) (w 0x4e433582470ce2 0x1b820d7c3f5035e 0x148a330c5af0e86 0xfd42d684cd0896)) (q (w 0x534330824706d6 0xdae03483f7035e 0xdac3a181ad0969 0x4e403481af029a) (w 0x167c3438580835f 0xfd60d6852886d7 0x6bc20c866b0492 0x155a09cc3f70272))))))))) (q (q (q (q (q (q (q (q (w 0x30c29541af8eee 0x1066140875a87ef 0x1602291c2830689 0x125a0b8c52502e2) (w 0x151e2a3816f02b2 0x16bc194832b0b11 0x11c401384748b5f 0x5bc0b6815908da)) (q (w 0x19ae09c874a8cc3 0x19ac338c24d0b5d 0x16c618e85b08cd7 0x122218fc31f0c41) (w 0x1e1a310c483065a 0x72c18f815702da 0x1c4416786ad0186 0x52412982590ef2))) (q (q (w 0x1e1409c86210dc2 0x120233cc76b0d46 0xb2423d81cb048e 0x1a3c18f83650916) (w 0x18142428661090e 0xc7e33c813900ca 0x11da330c3630919 0x19e418f86ad80ca)) (q (w 0x188218fc66b0272 0x19e618f813904ae 0x19e23adc5ef0379 0x7ca18fc31f0492) (w 0xb2c17e46798506 0x188412b876b0d46 0xa0c34b42fd8272 0x18860d083450686)))) (q (q (q (w 0xbf434bc24d0e85 0xeda17ec66b063e 0x62c1a1431f8432 0x16ac195858a8cd7) (w 0x19c6338874a8d47 0x4e617e8139035a 0x137201ac0b30069 0x6841a142fd8192)) (q (w 0x1b9c280477785de 0xcac2a546e78272 0x5bc09f477d8aae 0x30c0e585e08eff) (w 0x1e0e1aa85548bc3 0x57e0af816909fd 0x1824274815b099d 0x72c20e87328c13))) (q (q (w 0x2433b84608f0b 0x1e4e14d83be8f23 0x1e5613880570d09 0x126a3bac16d0ee9) (w 0x14aa3cbc4a703ae 0x4b409147998f0a 0x17042f9479b8666 0x94c24f45f38b6e)) (q (w 0xd143b3850a8f3b 0x8f23d0c18d0f3f 0x102c1f381dd055e 0x75c2d087850396) (w 0x163c2ab85830442 0x169c126825904a6 0x35a157c35d099a 0x13cc27c87a38396))))) (q (q (q (q (w 0xa6c11081d7047a 0x94c27a84ed09e6 0x13ec258824d04b2 0x1372157c2af0a02) (w 0x5bc0b684a301e6 0x1d9c33c40f38672 0x1e9e0c687a5868a 0x128c02b85e10b21)) (q (w 0x8840a480f30f4e 0x9342c282530af2 0x3ce26182590a9a 0x18923d3c35b0b29) (w 0x164406187a987c6 0x3cc01c8333025a 0x161411084c30292 0x3ce1298579049a))) (q (q (w 0x3cc3d5c3570b2d 0x3ce15784f70b32 0x75c11e87990815 0x147c292829b0442) (w 0x93412c82530a4e 0x14cc25a85290a5a 0xafa079c0f309d6 0x51a157c1cb0e52)) (q (w 0x3ce079807580ea 0x1e660ae81590929 0x1cc23d6c35909f9 0xb2c3b6473180ae) (w 0x16523b6c0f306ba 0xe8c3d7c2cb05fe 0x94c2bc8677081a 0x161412c854d03ae)))) (q (q (q (w 0x22c17f47b1849a 0x164a045c2210396 0x1db6079876d0f62 0x1ec62d5850709cd) (w 0x1d723d9c2290481 0xb2c2d085ab0396 0x160c33b840d071e 0x9642ab81d704a6)) (q (w 0x1ed616585aa8ebb 0x1d742c747b786ca 0x1db42cc85a700ca 0x17e42cb40f381e6) (w 0x1db61ac84e28ebb 0x14c23dcc3590951 0x4b43d447bb86aa 0x1ef6013851a8f53))) (q (q (w 0x4fa3dfc2ad03b9 0x72c26a47c18192 0x74415f47c389be 0xd143b387808f8b) (w 0x1f1e3bb84dc8f03 0xb5413487290581 0x1a7a160c343068a 0xa0c222469f8502)) (q (w 0xe9e1d383450e53 0x1f260cf81a1099d 0x13f230bc05b0c2d 0x1f263e484cf0782) (w 0x772218c1a10861 0x12621c0c1cb0702 0x176a3e5c28302ea 0x16402445db82da)))))) (q (q (q (q (q (w 0x16602d86928093 0x70429b862d08f1 0xd742cb41c5838a 0x1f361ae85788d27) (w 0xd123b1c5b70ec5 0x1f1c25147cf8cf2 0x1f460b7816d0f8f 0x9860fb826104f5)) (q (w 0x130c34382c90a99 0x9ee24285910596 0xb2c26147d38b2a 0xd741ad87d28fab) (w 0x89403f47d381e6 0x17bc326407f8446 0x52c08280bd037a 0x1e260c687888bdf))) (q (q (w 0x12123e9c7d30f99 0x12d23ebc0f306ba 0x1f2c36b47d98596 0xd141e0834309a6) (w 0x147a36bc1570a5e 0x14411b82c90e0e 0x10241e2837b0a5e 0x1c1e07984770dae)) (q (w 0xe6438382b100d9 0xd6436b8409078a 0x3cc23b852900a2 0x1ada36bc7d30a4a) (w 0x4cc1ac86050596 0x1f4c3b746b788ee 0x14bc1fb87d88e0f 0x14a435b86d70e0e)))) (q (q (q (w 0x4ea1fbc0f30fa6 0x1ade199812d07c6 0x1f4c1fb87bb0a51 0xfdc1ae84f687ef) (w 0x1c1e1b284fc8daf 0xd0a3b7c1050795 0x1e0424847bb87de 0xdc61b8864e8f03)) (q (w 0x128a3e5c5f909b9 0x1f4e1ae86d70c36 0x1f661ad82c90b29 0xf441ca862f0a9a) (w 0x1f2c0b98105037a 0x18be261804f013a 0x18bc3e5c2cb0f4d 0x53c3e584c28c5f))) (q (q (w 0x1b5c1ae87d30c5e 0x8ac1ae87ab0fae 0xe12317c34b0372 0x1e8c33b46d78146) (w 0x11ec241848703ae 0x2d233bc2c90492 0x19dc24447ab8442 0x95c24582cb08de)) (q (w 0x19a33bc35b0c5e 0x1f4e03487cb8492 0xff2317c6770c5e 0x75c31a86778dc6) (w 0x34001866c8faf 0x110a001c01f0196 0x26436f400d872a 0x1e5c3d18240803f))))) (q (q (q (q (w 0x129411084a70936 0x16941f6820e8197 0x167c0e580150556 0x18521f6c2550aaa) (w 0xa2c04644438516 0x1d9c13e81f2811b 0xd1230ac187068a 0x3a417a466d8abe)) (q (w 0x1f6e3b382f48dbf 0x1b8a36bc0990dad 0x8843eb47dd83ae 0xdc235ac6b50faf) (w 0x97c36143718642 0x13c03646c38d82 0xa1c2af47df813a 0x1da619c87688abf))) (q (q (w 0x11020afc1b902bd 0xcb43d54441865a 0x1e4e19587928f57 0x176a3c4c4b30f11) (w 0x5243b945db8292 0x1ea609c87a88ee7 0xa2f7c16d0bdd 0x4e40974003839a)) (q (w 0xbee18e82fa825f 0x1cc218ec35d0f6d 0x12c00147318272 0x12e11082fa8007) (w 0xbee0a7814b0961 0x19c6317834b0ce1 0x260048007058d 0xb1e33885e70901)))) (q (q (q (w 0xca43dbc25701e5 0x15f23f0c34b0372 0xb1c33887e10ba2 0x95c37380f28fc3) (w 0x19c427947e3849a 0x6e43db46718fc2 0xb1c33881390696 0x232163c2c704a6)) (q (w 0x4b401c408d85de 0xd2c1ad86a28ce3 0x18bc1ab85808d47 0x1f8612485ae8f6f) (w 0x1edc19483570b49 0x1f96165857e8f6f 0x1eda05ac2650169 0xd5e1ab8693049e))) (q (q (w 0xb1a349c2cb098d 0x1a42f347b78eaa 0x1fa616882c28fcf 0x86a3f5c35d0985) (w 0x127a10dc02f07f6 0xfdc00a84430532 0xfde1a581b9097e 0x130a1fdc643027d)) (q (w 0x30c1fb4643849e 0xb2c27e43f78af6 0x13cc1fb85488fdb 0x20c373862f097e) (w 0xd743d343f78696 0x1fbe1fb824f0f4f 0x30c1fdc04d07f5 0x164425187d1002a))))))) (q (q (q (q (q (q (w 0xbec1ae84c309ee 0x1fbc1158789087e 0x20e1fb8083049e 0x20c3c4c35d0a99) (w 0x15fa041c3f7049e 0xf2a1fbc6a30c5e 0x127a351c1050e32 0x56c351809d0c22)) (q (w 0x53c00a871d09b2 0x1f8431784bf0af6 0x1c661a5835b07ee 0xd2c3be862f0a91) (w 0x16bc31787cc8fa3 0x1c663e887190696 0x1f463d387cd849e 0x13722f2c19f0bc9))) (q (q (w 0x128c0ae86a30e3a 0x179421f835d0b22 0x1f443f5814f002a 0x1e223e6c7190f9a) (w 0x1c643e68789849e 0x93c1ad83f68e33 0x1f2424a43f78f4e 0x1f3606186248f93)) (q (w 0xde407081bb00e1 0x1f341e283c30732 0x54279857b0186 0x30c1f087cc81c3) (w 0xbec12780e087c3 0xd2c38c86e70c5e 0xa6408287c681c3 0x13dc2c880c307c2)))) (q (q (q (w 0xbec00a80e106ba 0x190a070c3f70e32 0x38425f87eb0556 0xd2c38c86e70c5e) (w 0x3843c4854881c3 0xe438c86e70c5e 0xd5c163834b0106 0x1a8a070c2490107)) (q (w 0x4ac31742c782b6 0x386070835d0af2 0x16442bc868709ed 0x20c12380e08257) (w 0x18bc1ad87e48107 0x20c1a582490b5e 0x38416587a681c3 0x8e41a240838106))) (q (q (w 0x20c12387b681c3 0xd5e00a82c68107 0x20a1adc0c10579 0x1f6404143f784aa) (w 0x1932041c35d07ee 0x1a7c1a2435d8186 0x16be17681f287ef 0x19b2321c0c1057d)) (q (w 0x15c3bf466d8ece 0x134406485128dcf 0x125c274808d0812 0x1d0c257408d8a2e) (w 0xb2c26044e989ce 0x14e423083f08a2f 0x1dfe35a858e8e33 0x1e2610383bf0ab9))))) (q (q (q (q (w 0x1b8426386b50989 0x1092370c4c10972 0x1d7e38180c10ebe 0x169c124877f0b41) (w 0x1dfe16487e10aae 0xbde27a82f70981 0x1eaa38cc55d0e31 0x12396c6350e5a)) (q (w 0x10f611d8791087a 0x15323c8c2090f11 0xbea095c2c90256 0x165a17dc0690e86) (w 0xd9427b47a78b66 0xbb414883408f6f 0x1f463a184ca8f8f 0x16423ecc35d0b3d))) (q (q (w 0x1f861e185c50a0e 0x6be16582c9035d 0x198a148c2910a15 0xa2436a450b825a) (w 0x15c42e9827f03e6 0x145c1b0858a84ff 0xb2c3bd42898492 0xa261b182890986)) (q (w 0xb2c28bc2c90dc1 0x168c38486b48dab 0x1c2611d859d0aa6 0x135426f86a10d69) (w 0xd8438447eb89c2 0xa2411d86d504aa 0x8ec1b186d50ef6 0xd8c3bd42898512)))) (q (q (q (w 0xc1c13f81b28dab 0x111c21241b386a2 0x192426d827f8e06 0x9542a580150b0e) (w 0xcb40eb82408e13 0xba41ad477b8442 0x10943bd859b0396 0xd6e00a84470822)) (q (w 0x48c1d986dd003d 0x1d7c20d8425019e 0x11742a8854f0e06 0xd6c38885350a8a) (w 0x7e08282210662 0x3400a87030a9d 0x6f41e783d1083a 0x19243f58105003e))) (q (q (w 0x6c401c870904aa 0x9fc375400d8492 0xd8c2c8854d002a 0x3600686d50592) (w 0x95425087510195 0x128a00fc00d0492 0xa24006801f06c6 0x7e1718310801b)) (q (w 0x16942aa859f03ae 0x92412a820f0d36 0x132c16585a90556 0x34255864909ca) (w 0x3426582cb0f4e 0x10741fc859e8197 0x41405381bd079e 0x542aa82c90b52)))))) (q (q (q (q (q (w 0x6f41e8839500e2 0x4141f68597014e 0x12ac32484e50196 0x3ec1ba400d801a) (w 0x1cc12f80110546 0x172c1cc837b0f56 0x1441de83c504ca 0x441cc86c08023)) (q (w 0x71c10d4011878a 0xbda039c1df03c2 0x6401f40cb8456 0x41426780250033) (w 0x9625880690206 0x88403986e307c9 0x1dea01fc32d03ae 0x33c06f83a904ca))) (q (q (w 0x541558099007e 0x6f437183cc807f 0xdc10f8025007e 0xcb40da85d90ae2) (w 0x13d427d822103ae 0x13bc22b84ed0962 0xe2012c30b092a 0x37e35f80738362)) (q (w 0xaac04181bd0022 0x4609c8051087a 0x3ee18485d30bb1 0x1cbc19d80b90989) (w 0x4404a80fb052e 0xb2c25d84c703ae 0x4611080510272 0x14432e812d00e5)))) (q (q (q (w 0x19a43c840fb802a 0x540eb803f040a 0x6ec2cd803f8146 0xc2c008868701f6) (w 0x4e402880cb087a 0xb241658249004a 0x3ee028806c8023 0x6d62db835d0a9d)) (q (w 0x3ee02880fb0726 0x6ce35f81b30071 0xa8c36581d50829 0x1d940fb825f0676) (w 0xf0c1bd85c50c5a 0x188c14b81b3078a 0x4e415580830016 0x1bc04c822100a2))) (q (q (w 0x12e4028840b0726 0x3ec0da82c90596 0x144008849b0972 0xb2c12480250196) (w 0x16dc06f400b8592 0x924012800b079e 0x13f2005c2c90596 0x1f5c2c5401186c2)) (q (w 0xd842d1859d0aa6 0x14409c82550492 0x2e006800b0022 0xb2c261822b0255) (w 0x3400586d506c6 0xb2c1b584ca8017 0x4616485550456 0x1c4c265822b06d5))))) (q (q (q (q (w 0x9602880110b52 0x264025823f0715 0x6f4067830d0d86 0x1b2406d82bb0d56) (w 0xdec1bc85c507a2 0x74413285cb0732 0xf141e18377039e 0xd740618723077a)) (q (w 0x11a4012859f0b4a 0x43c09c85410ade 0x16a402887130996 0x1f62008c4ff0022) (w 0xe6426b402580a2 0xb2c2658025078a 0x13fc00885970b66 0xfa005c00d0016))) (q (q (w 0xe436282c7020a 0x1d4425286150286 0x5412484a1094e 0xb2c16484910936) (w 0x3630884530616 0x7a008c6c50cd9 0x129425387510f2e 0x92412a849b0942)) (q (w 0x184400684a90022 0x186c005400d8016 0x1a8c3628786803f 0xb24252849b002a) (w 0x1caa012c2cb0922 0xd94254403f84c6 0x10fc00580250097 0x36006801f0946)))) (q (q (q (w 0xc1c18b8571056d 0x1f1c22282a506a2 0x13e200fc28b0682 0x95427684fb0e42) (w 0xd0416a824909ea 0x2c00f84fd0516 0x13e200fc00d092a 0x10741a082d5081e)) (q (w 0x12c408281bd079e 0x1f2439484fd0596 0x125400584fd0f8e 0x3400f84f7014e) (w 0x3400f84f706ca 0x7e064863e801b 0x9609986bf0119 0x176415280af0ba5))) (q (q (w 0x1be14587c703e6 0x23619a833706e1 0x32e3c880af8246 0x15ac2c58221015d) (w 0x4b4124806f0a7e 0xef41e2837b0072 0x14409c8339004a 0x2c22182ab001a)) (q (w 0x1fc1308662804b 0x3941c4839d0826 0x4b4046815102a6 0x6f4037c0990146) (w 0x14e426d86f100ff 0xce40dc84610aba 0xf2415580510016 0xf441e2837b077a)))))))) (q (q (q (q (q (q (q (w 0x23600686bf06ee 0x23411081c50195 0xf14132837b0492 0xe435f812d077a) (w 0x184c22181a1004a 0x2c19c822b00d2 0xaac00680510272 0x126c34384a4804b)) (q (w 0x12a416582c90922 0x1caa046c025001a 0x68c1798509054a 0x6e41a283410362) (w 0x234185855f0266 0x96006800b004a 0x16442a686870985 0x1ddc03784dc811b))) (q (q (w 0x135c03685610b2a 0x8ac0348005038a 0xef41e480510672 0x1afc1e2837b0732) (w 0x6c4012800d0072 0x42c03f40058016 0xdec1de83c900a2 0x118c2b0853b078a)) (q (w 0x1afc1bb83d106ca 0x1be31084dc80db 0x1401c836500da 0x3400583390362) (w 0xe4c26b4005804a 0xbbc1a082690be6 0xb2c24885ef0926 0x128c21f804b00a2)))) (q (q (q (w 0x340058025000a 0x2e12a86e0800b 0x1a43a182fb0492 0x130a006c005029e) (w 0x343a1802586c6 0x36002814f00d2 0x1d0c17d861b0921 0x53c034800d0fa2)) (q (w 0xdbc3804005800a 0x3604e810f037a 0x96a036c04f0b85 0x9dc3ae407f8592) (w 0x4140e584dd046e 0x13c2a684c30b22 0xd4418c8018815f 0x9c4044801b0bb2))) (q (q (w 0xf440de8103015e 0xe4c1ca839f0b82 0x13c04e82450fbe 0x1404380690176) (w 0x1f4c16482cb0372 0x6e04684f68033 0x13e2057c3930fbd 0x17cc11b84ed0396)) (q (w 0xb2402780af0b82 0xb2400c801b04e2 0xaa43e980050596 0xd8c3e840198eaa) (w 0x3b40a184e9033a 0x171404482bf0572 0x72c38f84030742 0xb2425c84c50c72))))) (q (q (q (q (w 0x1d0c12484c304e2 0x27402782fb0552 0x640a78083000a 0x53c005400580d2) (w 0x2e034874305f6 0x2c00dc3650985 0xbec00285170992 0x1a400c8743029e)) (q (w 0x140411581ae800b 0x2e00280830efe 0x14005831d0b31 0x192427340198106) (w 0x542f686a3095a 0x29c16485570b42 0x20c002800b0b32 0x2c0d785008017))) (q (q (w 0x141158019099a 0x6e407c400b8106 0x226002800b0033 0x16842ab873f0b4d) (w 0x16b430882cd095a 0x163c00585ab0112 0x2be00280830492 0x12b400682550aad)) (q (w 0x133404485ad0c22 0x20c00585ab015e 0xc3c2d0400d800a 0x16ac12a85a70aae) (w 0x3428080510016 0x20c00282490b1e 0x341b28598801b 0x14041800b0b56)))) (q (q (q (w 0x133416580188017 0x14041800b029e 0x3604180050b5a 0xd942c782490b31) (w 0x13c2d385a1061e 0x155c006861b095a 0x133416582cd0b56 0x14005814f0c8a)) (q (w 0x1ac4002c0830372 0x2c0d8815e8017 0x55c3d2400d800a 0x128a00cc00d000a) (w 0x5741e080110096 0xe41f5879902b6 0x64006800502ae 0x1ef4273400d8362))) (q (q (w 0x5b40ac84ad0023 0x14005850102de 0x1652002c083001a 0xd9a005c57f049e) (w 0xd842bf400d85d2 0x160416580050033 0xd84005404b800a 0xb2c12780050b2e)) (q (w 0x2e16585b30096 0x94002824f097d 0x141a005c00b0996 0x13cc012c0c90b8e) (w 0xaea025c57b0fca 0x167427e80c90b8e 0x164401284f68113 0xd0416a808906ca)))))) (q (q (q (q (q (w 0x14025828f049e 0x93c1b284dc804b 0xb2c01284d909c6 0x960d88039000a) (w 0xb5426286890cfd 0x12c4147812d0682 0xe43048025097e 0x1400581b10c36)) (q (w 0x15e41238584804b 0x2261b285788097 0x1425f82490fca 0xd4414b8242815f) (w 0x9942e582c305f2 0x15240eb81bd079a 0x1cdc3f282550216 0x27426c817300d2))) (q (q (w 0x1de42bb857d093e 0x1401284bf015e 0x2be14086bc804b 0x963aa82470049) (w 0x1b6205dc0050fc9 0x6743b38345007e 0xb0c18981bc807f 0xef41bb85cb07a2)) (q (w 0x15f4065c65903ae 0x92412a85770a92 0x146409c815d013a 0x142798069093e) (w 0x6c401c803f0112 0x143c580bb0616 0x942fc87ec807f 0xa0436940898016)))) (q (q (q (w 0x2ee0c5866b068a 0x12a421f804d0cb5 0x151c09682cb049e 0x6e404480bb0072) (w 0x2c012803f0d32 0x67407081408113 0x37c12787b681bf 0xd942c240df807e)) (q (w 0x153402680ca81c3 0x10fc09c84a30b26 0xe42a380e106ca 0x93c16682470362) (w 0xfc34c808901be 0xfe00580250372 0xd04382828d0d79 0x93c00d408985de))) (q (q (w 0xfc25f80890992 0x2e00280250016 0x14ac26980c10969 0xfe2fa86348037) (w 0x123a044c1ef05e9 0x32e0418583000a 0x4da06fc2cb0c09 0x38609680c902c2)) (q (w 0x149a076c29b0485 0x934296876b0d6a 0x3ee12c851f0a56 0x3ee07d85d10a49) (w 0x6c28f82e907fd 0x9bc16582c90a56 0x12741e2410389a6 0x54095c0c3027e))))) (q (q (q (q (w 0x57612b87ca82a7 0x18a0afc25300cd 0x1d5c1a2406380ca 0x14c421186c706f6) (w 0x192400d8103057e 0x12d42f680610037 0x19423b80630596 0x57429480430a5e)) (q (w 0x18e07f85250396 0x1fe29780fb00fd 0x12d2081c2cb0a5d 0x1fc27581030e66) (w 0x149c31a84030b8a 0x3fc29281cb00c6 0x18e295815d0086 0x149c06186910c69))) (q (q (w 0x72c07d824d09d6 0x184043801a80ff 0x12d403f80df09d6 0x3fc29281cb0596) (w 0x57429480630a56 0x147a00dc0430a5e 0x6e297801b0592 0x18e09c83d30d95)) (q (w 0x181203fc2c90a5d 0x1a1c35640df8e86 0x91c29284b509d6 0x8f41f387be8207) (w 0x72c3d18785055e 0x95c29285290442 0x75c061813904a6 0x110433280dc82bb)))) (q (q (q (w 0x68e3ee841a81bb 0x40c293815d00cd 0x14ac29684b509d6 0x40c00d81468207) (w 0x14bc165807f0a3e 0x1fe0eb86948037 0x134281818d0931 0x55c09b813f025a)) (q (w 0x57600a83e08207 0x1b5c150807d0125 0xb0c10381c3005e 0xf6c1ea83dd060a) (w 0x3f40e983d707b2 0x7e40e0800f019e 0x197c38780c501b6 0x187c28382bf0012))) (q (q (w 0x584064812d0272 0xde41de85cb06ee 0x1407083c30b8a 0xaf2004c10502ba) (w 0x3e17580f103f6 0x7341de86ef0e99 0x5d42fb813d0392 0x113c1a7402f8192)) (q (w 0x11042e682ba80fb 0x31612987e48127 0xe6a06dc2530afd 0x15e207ec70305d2) (w 0x6be2c0835504ae 0xba0d9c1ab0bd1 0x6d609681d70272 0x11c07686fd01ad))))))) (q (q (q (q (q (q (w 0x127c149825d036a 0x8040c181990a1a 0x6cc0598129037e 0x117c2ac82f90602) (w 0x15f40eb8139097e 0x13642bc829b0a92 0xccc0aa850c81af 0x4e4031807d05aa)) (q (w 0x97437e86948377 0x24c30f86d901b2 0x117c2ac82d505da 0x11c1a081d70186) (w 0x143424f812d036a 0x10ac1a281830332 0x117c2ac84d901ae 0x15e414d8549097e))) (q (q (w 0x6fa023c57d0602 0x65c09081b30166 0x75c14d81bb008e 0x6bc12b857d0af2) (w 0x1942bb84bf0a92 0x6b42c140478592 0x45c2f44047808e 0x1dc0a240938252)) (q (w 0x160203bc193037e 0x95c2bc807706aa 0x13cc0d685830126 0x36c129857b008e) (w 0x2cc0d34047818a 0x4740784077837e 0x24e05e8109027a 0x212059c1390f35)))) (q (q (q (w 0x39c0f8408584ce 0x8842f040c58666 0x36604f83fa81af 0x169a073c2df0571) (w 0x1d0c26341178362 0x20c00585a6823b 0x6ce2e785d8835f 0x46e0d9811b0bb1)) (q (w 0xd940198643098d 0x72c11784030b8a 0x15440ce84e10b36 0x185c253827104b2) (w 0x122412685890442 0x16920d9c52d000a 0x14b40d981b586c6 0xb2421085508367))) (q (q (w 0xd7c2d141bb8b36 0x138419882710376 0x63c28a84a70b4a 0x6cc0be81910326) (w 0x6ce0ab80ff0afa 0x6ec30e82e50b45 0x1694270833104ee 0x5f40c9818f0a2a)) (q (w 0x1402782210a5a 0x95c12484890b12 0x6ee0d9859302ae 0x1425381910a59) (w 0x164c12b84890376 0x93c2be41bb8366 0x6cc2c981bb0383 0x6440a141b38286))))) (q (q (q (q (w 0x70e08a81be8377 0xb3a0e2c1ab0b69 0xfc20b41d384b2 0x2fe08480be807f) (w 0x15a40b683c109c1 0x6e40d984fb02ae 0x45e041811683ab 0x47606982530239)) (q (w 0x166a0dac6990369 0x45c28a848902ba 0x13ec0a482510aa2 0x6d427081050366) (w 0x20c2d3811d098e 0x1a9c31241b584a6 0x131c2a880c30292 0x13ec01982c90b36))) (q (q (w 0x15f408b85150616 0x1a4a019c1b3036a 0x45e0d984fb0292 0x131c11085e10aa1) (w 0x19416585890592 0x15c00284890b36 0x129c0ea81b309f6 0xfea0dac1170066)) (q (w 0x94c24441df802a 0x6cc27d80c303be 0x45c01984a70142 0x47426382510aa2) (w 0x20c2d381b50afa 0x181a019c59b03aa 0x6942964017802e 0x94c2be41178066)))) (q (q (q (w 0x4a40d3411d8912 0x6d617687528253 0x69a094c129037d 0x2b60c08129015a) (w 0x4a601981ad0a59 0x4a609483550b4d 0x169a055c0ab037d 0x6d43e74181835a)) (q (w 0x4a42d281b58332 0x19ba019c0330a5a 0x180c31d41298bba 0x1544129857d00ae) (w 0x30c0a682c90912 0x4b42cd82cb098e 0x13ec01984a702c6 0x75608b85150366))) (q (q (w 0xe64318863b0239 0x75409b83c506f6 0x4b401984a702c6 0x131c06181170a2a) (w 0x6cc27d859b0596 0xcc16485508067 0x4b40b281368067 0x4760c18344822f)) (q (w 0xd941ac81810a59 0x69a019c0330b46 0x131a08fc1bf023e 0x65425e41818422) (w 0x138417182b883ab 0x7c40e2862683e3 0x1bec31a84030b8a 0x1440e583530b4a)))))) (q (q (q (w 0x15f42cd85a30b4e 0x93c16587430aa2 0x1bd40a684c7059a 0xcc2c981b309f6) (w 0x58c1a441c58912 0x166c28a8635025a 0x71434081a5094e 0x12240d984fb00a2)) (q (w 0x13ec0c080330df6 0x95424485510366 0x164c0e080330b26 0x140e041818066) (w 0xcc2c981810a5a 0x93c2c941818912 0x84427d41c18066 0x9542a841f18366))) (q (q (w 0x164c0e0857d03e2 0x10220f8c4890066 0x20428a41fb8b92 0x13ec0bc8165094e) (w 0x18d437c42018366 0x1b341e2837b0b36 0x15440d984fb00a2 0x8040198593059a)) (q (w 0x12240e281af0a5a 0x6042d281f1098e 0x6040d285148303 0x6bc29681c10afa) (w 0x95c0e2848903e2 0x19c0330b26 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008532686258180),(1,3726571090403085459461),(2,5704785945),(4,20937430271885136277472212436948164633),(5,1148453642865803289),(6,1603350193599062061),(7,881503981134250965965486792740),(8,1144000625471078444),(11,106114214731913),(12,1080980467190759489),(13,12885819456),(14,742796666782169733297973993489),(15,107598382897332214319980589),(17,1582216129874555527191914881269764),(18,9408614132465665376281),(19,12550774941),(23,88307766495646741090722326645668543122496989486546950),(24,16980353181),(25,102),(26,106114550341785),(28,1523770),(31,279804977465557526442846486548),(32,15975249690491451768851),(35,106113140654164),(36,118789505977485337429188614),(37,123151745466452),(44,99517413433497),(47,117110941851805),(49,33249445000048515221987369),(53,84634142294819575295057928),(54,12544348967910376710169),(55,1139533861563924524),(57,2089018),(58,1482905),(59,869298094726316185),(62,38387896309803697509744710),(63,31133566489232894897455112),(64,106115422822557),(65,1040449),(66,14966800539),(68,131957301928108),(69,314470925933374893679555715092),(70,67707225352706237265256473),(71,117110606307481),(73,2292179698396967274341391570993164),(82,84628386293598462681448465),(85,869298093987963033),(86,132504104689821),(87,9335047913926361940008),(89,1860056470595788853),(90,124825944770734302247403593),(92,32644723754748930249105433),(93,1139527816263868528),(95,89464679867869538182963205),(98,128453054316015210740539437),(101,139652205051969),(104,19948973304261589440970756),(107,2048738797228021530678903909457940),(108,240178503574932039596926771208),(109,131951663906900),(110,255041944922841813697035534344),(111,1148523468296757301),(112,11363649245406799765549),(115,1603350194404761668),(118,12618144968447705669702),(121,1144037463540572278),(123,139104328581292),(124,139654084427901),(125,105565264224320),(126,37783433323425290766360617),(127,213),(128,1966319),(129,6247608613620005392018080983711769),(131,89463204128345290686365721),(136,12953460909),(137,16174686381),(138,12953460905),(139,11363757331797856657444),(140,797230050293841964),(141,140199343759513),(142,139102986444987),(143,869298094726291616),(145,1860053724232826930),(146,139103053717532),(147,3416365),(148,12581242440662485598228),(149,250082023889215084544630358024),(151,4426847663265328817758784868633392896798670852),(154,2048671940607144337304432400302088),(156,974901),(169,250085953045716302076150226964),(170,139104060186811),(174,2048704128861775915107948880535577),(175,1753301),(179,94905178111042244170719258),(180,1135012671696379957),(181,9371783744745506840637),(184,9298113881829370470453),(196,9372085521654668328988),(209,13171506750015337545801),(211,12953542800),(218,139104395731101),(219,314474553079777633937241317449),(221,12953493661),(225,106115489931424),(233,16107503769),(234,12953428125),(236,756690502862282780),(239,1480764470798203200725136976355353),(245,15053020595190753755202),(246,1581114),(249,1786060),(251,1531270608053706772),(253,267425576998804148063020810265),(255,126941195970631135958433804),(262,72543371497146505014616089),(263,138546787385430),(278,881516070392514679997217406997),(280,139646433034280),(281,13135090646177802788937),(282,3791270979592536053018604915250385118984011782),(306,3383639),(309,1531277205727518740),(317,8892339533413861728309),(328,1144053408405364862),(330,106106966155293),(332,2398315440155648008200),(334,2393574425531799634104970014957638),(339,139652943790294),(343,3726656680789795217444),(352,626454483118549460612364541993),(361,1878063173798895661),(363,119687825596956837415600194),(368,35667370426242523738980420),(381,1148516865388519449),(382,8264916019689566937125),(383,13208440776058034905161),(391,34155954888303855178162196),(392,292188005410714504364303130694),(398,139649318920257),(399,34156139355750089026486340),(403,1909593320133902386),(427,2048704128861775915103550364188697),(435,1603340847750225965),(436,224496517633718386492145986908729745885438107503951876),(438,1787965337157812228),(441,14610172612439680614406),(443,3449141),(444,3481897),(445,3514709),(446,9866139701226494640779349021149481066978768789510),(447,3547417),(448,30528771529030002891366470),(449,1909577921199333402),(450,14462598659850004201478),(451,1878068122742308914),(454,1544801750316892210),(455,3481929),(459,1616842849465811012),(460,3514649),(465,3481959),(466,3514697),(467,9335137972173403299892),(470,3449129),(471,2531625),(472,250080814668211535939553665032),(473,3547433),(474,114852565098906732856778781),(475,3984951627468992200772),(476,3481901),(477,3547437),(479,12618104422856248696902),(480,139104395690157),(483,3547445),(484,3383611),(485,89464237146013418689732616),(495,1134975281522778137),(497,1391679362986295346),(500,3514711),(503,1139541012483276900),(504,2150158270771006118235229424582662),(505,3813588059839958947084633850673338594862612484),(506,140202765713472),(507,16980287676),(511,32644723786275776908001300),(512,3449173),(514,109961431138376),(516,93090424327065744601022489),(519,1603340847750160425),(524,9372085521660507684990),(526,3416421),(527,103366241001625),(531,1860047126156468294),(535,1139541012483276844),(536,1139543211641249949),(537,13209017239559117463622),(538,1139543211641413805),(539,36876037919385275385397268),(540,1603336998385950756),(541,12544222866021097381913),(543,1008892082800304153),(544,1612345297286537254),(546,119860459110452),(549,1144007222541394029),(550,869289847180959889),(556,12618104427804520800329),(575,187482638164036),(601,139102516633757),(606,106115489964189),(628,774702707247513640),(632,1144017121300168732),(642,15238159087667168141382),(643,1603343596529295405),(645,227806659927713057956761608212),(647,841876001325924422026825310237),(652,954846687443263509),(657,139102919295133),(685,34155880916662931039862829),(689,9372080965823876210733),(691,9372080991117005791285),(694,1144046255203950657),(698,17114341520),(727,139104396091610),(728,12544321954009664102473),(729,138554572021825),(731,3416373),(732,139104060186805),(733,16174817457),(734,262470492037476332790507159556),(735,1144052859925168224),(736,3416405),(738,3481957),(740,169881795076132),(741,3383655),(744,14295670937),(746,11363757331797856657428),(747,7379562412976084820021),(748,2089104),(749,11363487112521276825641),(751,693275741587213894793495289881),(753,16980082797),(754,139102516584605),(755,1745048),(757,34155880916661281571053588),(760,16980123829),(762,2924885),(763,30527885972708529216454676),(764,16980025517),(765,16979435613),(766,139102986444973),(767,139104060186797),(768,139104395731117),(769,12580949703387970306068),(771,1581200),(773,139102986444957),(774,139102516682909),(775,139102986346653),(780,626464154524993773360420110377),(782,309521886043754412736338427924),(783,32644723642144644571480105),(786,11363487115820214427684),(787,139101174341792),(788,139102986444981),(789,11363460092572981370921),(791,69826907906113),(793,12544240884268099248148),(794,12544240881519320178708),(795,15680241424939906080809),(796,102762421346442267177754644),(797,102762421346442267177951261),(798,132504104698016),(800,13208400242012121129033),(803,841892317396752659698623479828),(804,12148121757),(805,1603340847750488137),(806,93089686457301145810575380),(807,1531291499445788692),(808,1148524019999678624),(809,106115489964192),(810,3984951631318088228884),(811,106115020071060),(812,11363487115820214427668),(815,89464237146016167670128648),(816,1134990675491168280),(817,227806659927713056307292815380),(819,139104395952333),(821,139104060137645),(824,12482682931),(825,1008859096646262821),(826,131949784834093),(827,1535792349958520902),(828,139103053643933),(829,5756068744873541566485),(830,92362533871653),(832,139101174309021),(833,139650929770554),(834,1531274456680013844),(835,3726625148993387438105),(836,94569274712101),(837,864759855516065856),(838,1080962877890625573),(839,756688303839027224),(842,3726571104149598142472),(843,17114521769),(844,139102516519069),(846,139104060088493),(847,16980353237),(848,117659287871532),(850,1914085372674514980),(851,1391667815899537444),(852,16107503689),(855,1878056575655551012),(857,12953493677),(858,54708247233089658405167177),(859,314472436315696992641295351828),(860,1008923972261961824),(861,1603336997580480517),(867,1139514621720789020),(870,93090424327067394069930009),(871,1139541005369638956),(872,131956026736752),(876,119860996178004),(877,93089501971846010809688084),(879,131957301805101),(882,32040223973968166032490512),(883,93090424349583742737874973),(884,869298635421351964),(886,9371815283688270184476),(887,32039744327098153717252100),(889,1080981566299963495),(891,94564443144236),(895,8265010643660253265948),(897,1603350193598996521),(898,139104060399829),(899,1080962873125511220),(901,2576158204646600027862766000349225),(902,6247608613620005558655665041539092),(906,89464679944441726964629529),(907,22064962459498562426503193),(908,529870376669163829950157144080),(909,10330613561229475782676),(910,139104395632813),(913,3726625146244608368665),(914,3984960646214058680393),(915,93392213042092835504160793),(917,17114726622),(918,31133566520765790011596820),(920,29319919505400516405796893),(922,1148501475447283736),(924,16980082781),(925,103364293984280),(926,93091900251240875354857492),(928,240186664894157130813128720413),(929,17114144920),(930,309521886043731894736724926489),(931,123158188236913),(932,1134992876326527001),(933,139648178249752),(935,102762421346442267177754649),(936,117658214129692),(937,1139540461855711389),(940,12544240880419607224340),(941,11400380604517389303840),(942,1008905833944154208),(944,1531345375045763140),(945,126033911278571412229750804),(946,12544200348022960726041),(947,16980222140),(948,139654084690045),(950,1080958477092528172),(951,89464237186550213382578184),(952,76774611532509894223929369),(953,3984951619221715329065),(954,90673421260580225223573545),(958,1144031966519025736),(960,1139514071092363292),(961,1135017065783763016),(964,12618536781615085559887),(966,1139527264494059564),(967,1139527259594784796),(969,12618144956902162473030),(970,12544222867120810532893),(974,85772175310876),(975,1144053406190772350),(976,1144053406123663486),(977,849262534061933689622128803881),(980,36875263057040693325635620),(981,12618036868861838139465),(982,1080962875139039284),(983,886432774209802206759352983625),(984,107603769972649918026522677),(985,1540295949585793043),(986,139649319157872),(988,1080949680999505948),(989,1139530565109547108),(992,93091014622876103306747924),(993,900814489178906668),(994,1603336998385647621),(995,139104395829405),(998,93091014645395750912434217),(1002,132506184319016),(1003,35667112162822141646544916),(1005,1139542663026409644),(1006,15237542086270807326793),(1008,11401096705997883744301),(1009,139650863104153),(1011,1744921),(1012,13208400241462633881670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2296182,get4 s2296182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2296182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60619183250c39 0xdec224864f0679 0x60409e83c506ee 0x60613b805702f2) (w 0x1b6a0d7c04d0e35 0x44403b41b382ea 0xa6c123858a80ef 0xccc181807c8223)) (q (w 0x70612484f680fb 0x10240a682cd0985 0xde432f41c5890a 0x4140d980150786) (w 0x94426e854d0b22 0x12cc251804d0176 0x94c242814b0016 0x1f840d941f18b32))) (q (q (w 0xfda100c14b009a 0x80401242118316 0x121429480df03e2 0x137425984a304a6) (w 0x16640d485990422 0x5343a184c283e3 0x242c84201890a 0x6b429480250066)) (q (w 0x7c401c848509ba 0x16642cb82530402 0x153400a8134804b 0xfda09ac43f0b22) (w 0x4d40054211832e 0x58c12882110a52 0x9434c84a3009a 0x12140f880390402)))) (q (q (q (w 0x962cb859904a6 0x141c2ca81530fa9 0x32409f83c30b8a 0x16541698428826b) (w 0x130c02582cb0f5e 0x5d42c88135029a 0x94c2424135809a 0x5840968619029a)) (q (w 0x47401c85fd09ba 0x54e04185290d3e 0x128a0f8c2cb0b29 0xb34340854d026a) (w 0x17f426e822b090a 0x54c26180330d3e 0x164412980830a52 0x1532012c597004a))) (q (q (w 0x8840648259055e 0x4f209ac0650b0a 0x2cc1fe415382c6 0x161411081cb045e) (w 0x65c03b803900ca 0x1644134813509ba 0x4d412c854c826b 0x15c3018634826b)) (q (w 0x66426e84a30192 0x15341a28157032e 0x47401c812d04b2 0x16440328585026a) (w 0x65c17e85f6826b 0xe4096834502ae 0x1372108c1cb023a 0xafc16a80c90bfe))))) (q (q (q (q (w 0x8dc20185c50466 0x14a40e5821104d2 0x712108c0510b22 0xe40b180b3077a) (w 0x88425e81a50946 0x30c2bc824b0b0a 0x164426e82cd0986 0x4d424282110a9a)) (q (w 0x141a0e2c5790a52 0xe42ca80b30836 0x161411081a50592 0x16440e2821b8496) (w 0x4d424282110a9a 0x13720e2c5790a52 0x15340e281970436 0x164409a84850422))) (q (q (w 0x166209ac5290af2 0x165c012813507ea 0x7163128072826b 0x153411087dd0065) (w 0xef403282590b0a 0x71400284850272 0x4e431785990292 0x8840d141c58192)) (q (w 0x16542a685850a0e 0xb2c12c80650066 0x4e42c881c50986 0x15e409a8005090a) (w 0x14141fe41c5804a 0x16140eb86350e5a 0x194019854d0b22 0x1bc251805704b2)))) (q (q (q (w 0x142cc8485038a 0x165c09c81350c5e 0xd1a012c0250af2 0x1be0cc87530cf2) (w 0xd209ac1750f81 0x6ae31e80358356 0x23a0e2c1b10a21 0x1d7427b408f833a)) (q (w 0x17c427b4211804a 0x106a10dc597004a 0x1cac1198297016a 0x8842a680330d72) (w 0x1214032858504b2 0x20c2cc8579000a 0x1374171821b0a52 0x2d62c885950422))) (q (q (w 0x8ce05a83f70b2d 0xe412883570a99 0x179421f8233030e 0x12143a184c3029e) (w 0x84426e80b50ba2 0x16642cb802509ee 0x164410d85290106 0x142f38578816b)) (q (w 0x61e10d852900d2 0xa5c1a0831506a1 0xabc3d183bf04d2 0x153435c81d70442) (w 0xb2401985850af2 0x61c242806504a6 0x1c7426184dd0182 0x13dc2c880b50596)))))) (q (q (q (q (q (w 0x20c2cb8599004a 0xfd2012c21b0a52 0x2d63f38579000a 0x2d401282cb0ed1) (w 0x5f40a140b58986 0x8461988039030f 0x128c26e827701f9 0x50c0ab8191031e)) (q (w 0x1429480250422 0x164405a87e70af2 0x15e435a8590816b 0x15342c286b90ba2) (w 0x12142ca82c900ca 0x34c1674211816a 0x121412c82110616 0x1942c24211816a))) (q (q (w 0x96416f854d0caa 0x2d424280250b22 0x51c02e80430af2 0x130c0f880b5090a) (w 0x10da02ec0330422 0xc943ee40b58396 0x53420d804b0c3e 0x1c0c2a6808d05d2)) (q (w 0xcc16485910986 0x940bb81390596 0xb942e4408d890a 0x8462ca80c9004a) (w 0x166410080e10389 0x1654108802506a6 0x23626e808d0b22 0x16fc070c1ad0e8d)))) (q (q (q (w 0x806012830b0672 0x88401981a30575 0x15e42c2854d05d2 0x19433982c90b22) (w 0x1374100859504a6 0x23604680250272 0x13da0d1c3af027d 0x236046820180ba)) (q (w 0x39a108c3390b7d 0x1d0c2df40e78bea 0x86e01283390596 0x15340e580e7046d) (w 0x15c0128277059a 0x3ca073c05d09ee 0x94c2bc411b8236 0x7c42c8821b01ce))) (q (q (w 0x234226860681cf 0x16427b81390236 0x86c07384a3011a 0x14a40d6821080b3) (w 0x130c02e84f70292 0x18d2073c02500b2 0x161402b85110252 0x15e42a686ff02fe)) (q (w 0xb240d580650186 0x14a4073859104a6 0x13dc0a68149090a 0x234074802500ba) (w 0x1642073c0590986 0x1942a6858501ae 0x39c02c84c30592 0x9ec012817900ae))))) (q (q (q (q (w 0x128a06bc2010af2 0x1429486ff097a 0x3a406b8579090a 0x1bfc055411b811a) (w 0x128c04680e90242 0x30c35387cc811b 0x130c164854d0b22 0x17427b80e700b2)) (q (w 0x3cc0e2808d0a52 0x17427b8139011a 0x23608d80d70af2 0x9404680e10b29) (w 0x23401283390b7e 0x1f72055c251011b 0x187c1de82db0dde 0x14440b2812d022e))) (q (q (w 0x1a540d281c9039a 0x20c2c2852903ae 0x15842318599048e 0x4e4012808d01ce) (w 0x164402e84f70186 0x153402c84c3002a 0x1aec377804a81af 0xb9c16d81230b8a)) (q (w 0x45c30f83bd0786 0x118c1988165025a 0x9411580e70ac2 0x13dc0618139011a) (w 0x71402c84c300ba 0x1644129848501ae 0xcc04680ab0a9a 0x12e0bf8076804b)))) (q (q (q (w 0x12cc27380090071 0xd1202cc0830d32 0xb0a02ec7670832 0x172c03bc2070416) (w 0x23600a81e107ca 0x12ea055c207040a 0x11f42a280ab0596 0x15ac06bc25304a2)) (q (w 0x93c012813906b2 0x39e0d6852081c3 0x15cc129847d0016 0x2ac129847c81e7) (w 0x9442a241178272 0x38607080f3022e 0x11f2079c24d08f9 0x4e42a28065011a))) (q (q (w 0x2361258207040a 0x1e2420683a300ed 0x2361048139011a 0x81c10281cb05c1) (w 0x15142b281178416 0xb3407085590272 0x3842ac808d0976 0x3861af856a811b)) (q (w 0x9412781170ab1 0x15ac2b9854506b2 0x12ec1658743059a 0x23409c847d029a) (w 0x95c012408d8aca 0x96408b85448237 0x159409c82530ab2 0x4a6019808d811a))))))) (q (q (q (q (q (q (w 0x920e2c2210539 0x2c401241f184aa 0x80612780248163 0x92105c2490049) (w 0xa2c0124211850a 0x8ce14380248437 0x9210ec21d0049 0x87c012423f854a)) (q (w 0x90e15a8024843f 0x92124c27d0049 0xadc01240b7816e 0x93e155825a804b) (w 0x1d0a12ac1490f99 0xb8c00f425780d2 0x3b619580ec803f 0x3420aec14b02b9))) (q (q (w 0x53c1ab4007800e 0x260a4800881a3 0x1f20efc14d03bd 0xcb43eb407d865a) (w 0x97619687dc84b7 0x7ca017c129005d 0x986119825f8492 0x97e1a2876704bd)) (q (w 0x82410382050389 0x156408b86e4838b 0xa40f882010a8a 0x79c0f2802d0056) (w 0x1574019832d03d2 0x82410383be84c7 0x82406b85588413 0xcb403b842d07d2)))) (q (q (q (w 0x39a03bc0330aba 0x15ac1ac857306ca 0x16e203bc26300ee 0x141db852105aa) (w 0x159423e85590396 0x81c1028065048e 0x13bc03b82c90a8a 0xb3a06bc033011a)) (q (w 0x35e03b80d70496 0x20c2b9825701e5 0x148203bc0d700ee 0x23427780770be2) (w 0xcb401940778066 0xcb41238718811b 0x794016802b0052 0xcc05581e903ce))) (q (q (w 0xb2c23e85450976 0xd7c2b585d104a2 0x15bc100812909de 0x2340e240ab80ee) (w 0x382046c0ab0ab2 0x1dc2b781f10592 0x16c408b803281af 0xf9c10585c104de)) (q (w 0x72c04681dd0e32 0x8142b280d70a8a 0xb40158029040e 0x15bc0f481e703ca) (w 0xa6055855900ee 0xae238800509a5 0x4f2016c05b0c92 0x16e028814d0e4e))))) (q (q (q (q (w 0xdca03bc0b70c0d 0xa41c2408d8052 0x35e01481ea8157 0xfc2070c02906d1) (w 0xa41be40e78052 0x45e014823481e7 0x1bba094c02907e5 0xa401141c58052)) (q (w 0x79601485bc8047 0x232014c02905ad 0x64c0a0408d86da 0x80406c84ac83cf) (w 0x2f40a685330c1a 0x7a61288557002a 0xeac02685b70365 0x41402c83cb095a))) (q (q (w 0x12b202cc015029a 0x14cc0f4860d02ea 0x7a402c803283d3 0x16612885a10aae) (w 0x1643b882c90aad 0x2c431e40598b56 0x92436c41e98322 0x8160d2852483d7)) (q (w 0x5fc08f80b7034d 0x5b40b7878e823f 0x1b620b8c52502e2 0x61c27941a785e2) (w 0x81e0a184f2830f 0x120403c80970705 0xc041a6804701ce 0x75c22082c3019e)))) (q (q (q (w 0x172c1dd8577003a 0x171413682790416 0x3f41aa841b084a 0x127c060870305d2) (w 0x64c0c884d90b02 0xccc1038157031e 0x15242bd81870a1a 0xca416582c9097e)) (q (w 0x117c29b84f30066 0x760d685830616 0x740a6812b0af5 0x120400e8519002a) (w 0x1714006857a812f 0x160426c862b0786 0x2b40cc81950a1a 0x5340ab8097093e))) (q (q (w 0xf2a006c481003a 0xf241bc815101d6 0x18ac30f83bd0786 0x53425e84d902c2) (w 0x25a073c12d002a 0xccc073849f02c6 0x342bd82050a1a 0x6b42c181b90a92)) (q (w 0x361648481003a 0x3600682cb097d 0x34023c30b008d 0xd143b381ea801b) (w 0x39e089831a812f 0x160c1a88363047d 0x3429283150106 0x160a00cc019034e)))))) (q (q (q (q (q (w 0x1acc29240eb86a6 0x17e42c040198032 0x63c07a40198032 0x4ae06a82ba8227) (w 0x87c07382f9084d 0x27403885d90722 0x540eb8649093e 0x12042a48577029e)) (q (w 0x46c01982c90416 0x15fc16584bf06c6 0x160c34e858106c2 0x1602073c0830032) (w 0x15d20c3c3530686 0x16041af81a7816e 0x61c2c1869d0ca2 0x14940c7801d0afe))) (q (q (w 0x66099801901ce 0x2de30380b70385 0x39e04181b10b05 0x15fc0c3c3650235) (w 0x27404c80228387 0x3940e680d10146 0x3bc078800f057a 0x1c541d58127083a)) (q (w 0x117c1b281f10a92 0x14340ad810b05c6 0x6426c80c101ce 0x95c25f857b0afe) (w 0x70c24080830b06 0x3c0d68524801f 0x1602011c57f01d6 0x3c29280230be2)))) (q (q (q (w 0x8e3ed8154801f 0x1c5a04cc2c9001d 0x1c5a051c14f014e 0x25c0cf849f013a) (w 0x12fc240814f0146 0xeac20e87030b02 0x2642a480150ede 0x15ec0608481029e)) (q (w 0x149416584bf020a 0x6426c800f001a 0x8441a0400f80ea 0x25e1af811a8033) (w 0x16ac0eb82e3063d 0xb2c019858f0236 0x9642ab81cb00ca 0x2662d085d10b06))) (q (q (w 0x6742d680970f69 0x2660a1809909ce 0xb2c2d5835f0401 0x18a411c81e68147) (w 0x1ed2051c0a30b5a 0x112c3a240d186be 0x82c051800f0b1e 0x123c0b5833101a2)) (q (w 0x146c25685330132 0x3462f885328147 0x3442d681a50145 0x28e29981bb0a66) (w 0x142c1831d0401 0x26604c848f0146 0x66416a87730a65 0x14042d083450682))))) (q (q (q (q (w 0xa443d0851b0c1e 0x34616584cc8147 0x6643cf40a38146 0x14cc3f180ca81cf) (w 0x123c0a681fa81d7 0x30c1ff855704b2 0xa44256805705aa 0xd141a182690b42)) (q (w 0x58c34140ef8b5a 0xd1414884ad01de 0x17e428040ef8b5a 0x1742c185ad01de) (w 0x3be2d681db0462 0x1d9402181450a01 0x103c211837b0d0a 0x92c2c785a10442))) (q (q (w 0x3bc27382510b06 0xd0c1a282d504d2 0x3be2d681db0462 0x1640a6855b0b41) (w 0x146c28084e7025a 0x55c0c18193032e 0x76c11885ad01de 0x146a077c55700b3)) (q (w 0x5940bc856709e2 0x75c1c040f18672 0x43432f410b8442 0x67c27e40138026) (w 0xa9c01241278b52 0x7720b2c1ef043a 0x162a0e1c1f903ea 0x3a404441e788b2)))) (q (q (q (w 0x5e00b80e28113 0x139c071c1610bd5 0x16ac280851b0b42 0x5e08a801683d7) (w 0x12b208ac2590809 0xd542cf41ef8f72 0x7e61ac859c83eb 0xeda0a9c12d02a5)) (q (w 0x38a0fdc1c905d6 0x1ec428040e3825a 0x5c0c38526840b 0x61e03282cb0b16) (w 0xbac16e87b303c9 0x10740eb83670d76 0x110421683e90852 0x1e5402b8602840f))) (q (q (w 0xf0c2e282b88413 0x87617487448423 0x87e0b080c90bed 0x136211ac25308e1) (w 0x1db404582398402 0x22e26a84e309b6 0x22c131c3590415 0x13416584e3059a)) (q (w 0x99e2fd83b68117 0x88410c84e50702 0x136c08d835f03ae 0x1f0c165806509c6) (w 0x96426a825309b2 0x11c2136c03309be 0x1e8c26f42798236 0x136c0eb86a10f26)))))))) (q (q (q (q (q (q (q (w 0xab41cb427b89aa 0xd4417c82e10586 0x9f63d187ab052e 0x9ec27384df0f86) (w 0x96426a86a103ae 0xcc03284db0442 0x11c413684af04f2 0xbd211ac23509b2)) (q (w 0x47608e81550406 0x8d4034802b0471 0x135434382388407 0x8e627182350592) (w 0x124c26c804f04b5 0xb2426a81e90402 0x8d411c84cf0066 0x8e626f84e30406))) (q (q (w 0x138c11c82cb095d 0x1ba40a242398dee 0x2e4021804f099e 0x8d4019830f028b) (w 0x8840f884d50406 0x82c26d820109b2 0x8e611c84df05be 0x8d426f81450ca9)) (q (w 0x8840f884d50406 0x82c26d820109b2 0x22c26f414585aa 0x198c0a684e9095e) (w 0x133c2498051025a 0x55c0c9819904d2 0x55426883430682 0x136c26c8221028a)))) (q (q (q (w 0x8d4034820b0402 0xcc11c84e50406 0x80e0d684e6828b 0xcc34084930116) (w 0x80a045c4df046a 0x77a101c14506b2 0x138c16484d5052a 0x514249809f0406)) (q (w 0x8d404584af0d12 0x1a1c30684d88407 0x22c25784df046a 0x88435b42038406) (w 0x69426c84d100a2 0x1354125825109b6 0x5340d684e70406 0x4e404584af0d12))) (q (q (w 0x17c4267408b846a 0x3fc26c408b8116 0x8d404580690056 0x22e1b184d28057) (w 0x13940d6835509cd 0x139404581450056 0xd02015c1450056 0x2c40df408b851a)) (q (w 0x80e3408524828b 0x15fc0d683590b05 0x120211ac525001a 0x3c279814d0236) (w 0x8e405b84be8473 0x8d62928199046a 0xe211cc1990285 0x18dc1e1862b0046))))) (q (q (q (q (w 0x15ec11c84f30332 0x1494015800d0afe 0x3fc10184bf046a 0x12e430f854e8047) (w 0x89411181e48407 0x26c05480aa83cb 0x81610285a08157 0xce402c805d049d)) (q (w 0x5c0d6848f016e 0xd0c0e5847e8447 0x91c12585830a1e 0x2dc06985a10462) (w 0x26434084ad0446 0x4941a24223835a 0xd4c0d684ac824b 0x8d6166849a8463))) (q (q (w 0x8e61a5830b03dd 0xac24f81970249 0x10741c385070442 0x9b609c82ff0852) (w 0x8e4136820b0941 0x8d4019812d0666 0x8e624a82310956 0x11b42508051061d)) (q (w 0x80408d820b093e 0x72c133810a84db 0x65c015410b83ae 0x42c3ce874284cf) (w 0xcc13682190942 0x8e42568697094a 0x125411884ab046a 0xd7c2554231894a)))) (q (q (q (w 0x127a11ac2310be2 0x1d440eb82010622 0x82c019849b0942 0x12ac16f8235059a) (w 0x8c625282310be2 0xb54171866b0055 0x8e60ea8494846b 0x12520bfc17f0055)) (q (w 0xaa136c04f0c16 0xc3c01942798bfa 0x11cc27f826d04f7 0x13cc10584f50236) (w 0x8cc222426d8402 0x9b627f826d0492 0x1413fc20109e5 0x9b4275811b08e6))) (q (q (w 0xd04176870684db 0x4141d84285851a 0x111438282ef0056 0x13fc05382fb050a) (w 0xa343334285802a 0xa260d684ea850f 0x6641d34285850a 0x108c1bd874f092a)) (q (w 0xac060828b8872 0x13cc00284eb0c02 0x13fc16584b1050a 0x75c196827c850b) (w 0xcc13ec2210396 0x93427684f309ea 0x13e408d825904a6 0xa4e16584b08523)))))) (q (q (q (q (q (w 0xa1214bc1210055 0x14279820106c6 0xa4c27c829108e6 0xa1614482c909da) (w 0x1427987070401 0xa260d6828509d6 0x86427f810b0065 0x93427684f506be)) (q (w 0x13f427c811b04b2 0x11cc12984f3050a 0x10cc3d542858512 0xcb40eb82650b96) (w 0x7c416487ac8513 0xa46142850109da 0xa4e14283590a01 0xaa14ec1d50045))) (q (q (w 0x189c01542a183aa 0x13d40db84f28547 0x13e4136820b0402 0xa4c14882850a02) (w 0x1c2c27941b78066 0x46c032825309ea 0x140419484f90522 0x13f416584b1050a)) (q (w 0x4ac038426d836e 0xdfc18d82d50566 0x84c205841d0822 0xbe400a838f03c2) (w 0x110419481d70586 0x12c427c840d0746 0x11cc0db84fd0596 0xa14280829104da)))) (q (q (q (w 0x140404184eb0b76 0x3b40db84fd050a 0xa44142850103ae 0x1ba409080f480e3) (w 0x192c06082d50056 0x170420e86af0e9e 0xbbc1aa84fe81db 0x78c10981210636)) (q (w 0x20c27580ed07ce 0x11cc00a82850a02 0x72c16584b104da 0x6dc27e824709e6) (w 0xa4427c807109ea 0x30414584fe8243 0x140404184eb06aa 0x12c427c8291050a))) (q (q (w 0x11cc0db84fd0596 0x1a94201412b84da 0x12542ef874f01aa 0x48417c82c503aa) (w 0x10a41c9812b0056 0x13ac12384f301da 0xa1428083290106 0xb2c25884f90522)) (q (w 0x9b423981b709fa 0xaa038c07109ea 0x140404184eb0472 0x96c27a40d5850a) (w 0x13e406a804f0382 0x9b4239829100e2 0x75c10584f481ab 0xb2c25880150d2a))))) (q (q (q (q (w 0x11cc03881b709fa 0xa4427c81cb04da 0x3b406080d481db 0x13f416584b109f2) (w 0xcc038827f036e 0x35607d847680e3 0x1d02076c00b08dd 0x19a090c12d02c6)) (q (w 0x6de11d812b802e 0x14aa0e0c005090d 0x6a0f0c5a10106 0x15fa0f1c5ab0106) (w 0x17e40154213801a 0x9e013802a8473 0x120210fc12d043d 0xb2423d863b0d3e))) (q (q (w 0x11b412a83c506f6 0xd0416581a108de 0x11d438e83c100e2 0xbbc0d684770362) (w 0xb2423d423b890e 0x9541e185c50872 0x11dc239846f0d1e 0x6c423a82cb090e)) (q (w 0x64240869d035a 0x82a00cc2ef0476 0x11dc246806706c6 0x154046423b835a) (w 0x59c11b80e500f2 0xc94190822502a2 0x108c15783c906f6 0x12040e584390836)))) (q (q (q (w 0x9a4018869f08da 0xac1a0815b0182 0x121c237823b0032 0x11d422884790596) (w 0x11dc2ec80370362 0x8fc1a84019835a 0xd04176831503e6 0xa2420d403184c2)) (q (w 0x10e423d40378c96 0x121a02ac2c9090e 0x120c2408519016a 0x11b4019820b0402) (w 0x11d409683330332 0x11ec31484730306 0x11dc130825f03e2 0xc6018848f0106))) (q (q (w 0x3242368519007d 0x18a41a284730332 0x11ec018848b0902 0x804105848303e2) (w 0x121c130827904c2 0x120c01b803280f3 0x123c24382e30416 0x122c03c84770106)) (q (w 0x7c423d40318062 0x80424040318062 0x62c12f40318062 0x142a046c0310056) (w 0x2d6134821b0cf6 0x11b428c82110cb1 0xd041a282d50342 0x123c06f8159016a))))))) (q (q (q (q (q (q (w 0xac03c84770106 0x72c04684750062 0x120c11081f108f6 0x121c10084810416) (w 0xac0ce825e80f3 0x11ca018c031011b 0xaa018c03100f2 0x17c423940798e3a)) (q (w 0xd6401840b58d1e 0x123a0a8c2cb0916 0xb2c24580310e6a 0x674015415182a2) (w 0x59e1b2803082b7 0xac236851901c5 0x65c0cc847508e6 0x59c23b81a50326))) (q (q (w 0x6b41ac848e82cf 0x1dcc39d419d8062 0x6c41a1847505aa 0x59c0ce84770196) (w 0x54423782cf04a2 0x93a0b3c4870916 0xc5400c415f82be 0x11ec0af824506a2)) (q (w 0xc4041848f0592 0xe3411e401982ce 0xbe029802e833b 0x712029c21503f5) (w 0xc04031402f805e 0x674029802f05ba 0x17c41998473025a 0xa6c306847508da)))) (q (q (q (w 0x120c12781a503ae 0xb2423d846f08a2 0x6b43a5848f090e 0x1804015803102a2) (w 0xbe00c847702ce 0x11b42f8863b08e5 0x154211837b036a 0xc401782470902)) (q (w 0x11ec0a880b5090e 0x59c00c84770592 0x3c27940198066 0x14e0c384b4805f) (w 0x79a02ac0190919 0x84c10082470222 0xcc16685530872 0x15fa031c4250822))) (q (q (w 0x92c128858b0412 0x109421c40b583e2 0x122c04f81de8223 0x44410982530402) (w 0x18c26480b50aa6 0x4b40b080c90272 0xba42d481550072 0x18e16a834b03c6)) (q (w 0x13410982530915 0x18c1e3815300ae 0x55401c806f0952 0x32416a82e90b52) (w 0x162a031c34b03c6 0x1e542a9806f8496 0x53409f40b58e9e 0x44609984c90d1a))))) (q (q (q (q (w 0xac08c819701e9 0x54c32580c905aa 0x69416680390aa6 0x101c1e3804d0222) (w 0x14bc2ce84030b8a 0x142978295000a 0xb6c17381e481eb 0xcc409683b50246)) (q (w 0x11241fe80cd0272 0x9642a940cd8802 0x19d40c041118c76 0xac08e85a902a3) (w 0xf1c0a980390096 0x46c02b8111080e 0x14bc00b84c90186 0x5c245404b8b3a))) (q (q (w 0x10420882408223 0x4c403d80450452 0x84c123812a8083 0x1ee0e5821e808b) (w 0x1140ea859d0056 0xb3404080390aa6 0x20602280510952 0x114028807b0b39)) (q (w 0x54a03dc2cd0aa6 0x8dc20383c7019a 0x65c05b40cd84ee 0x16740e580cd0b52) (w 0x14fc233807b0056 0x204166855300a2 0x16aa03dc1ed008a 0x1ec03483550e86)))) (q (q (q (w 0x16a407a80b4823b 0x2042ce807b023a 0x17c427e407b808a 0x464089408180f6) (w 0x192c16a86750056 0x154c3a784030b8a 0x6ec25481b9059a 0x16a403d84fd008a)) (q (w 0x75c33b40b58102 0x1bcc2a982210d0a 0x2d410582cd0b16 0x13c04085a904ee) (w 0x1140dd84a90066 0x4442ce807b09fa 0xd041fe8760808b 0xdc0e582d50512))) (q (q (w 0x154c2c5859d0442 0xcc12c80650afe 0x95c24585a904a6 0xff203dc04503c6) (w 0x9bc040c22f0512 0x167408d82210396 0x96403285530b16 0x78c12b848b0066)) (q (w 0x122c06d807b008a 0x11602281e304ae 0x14ba05ac6b30055 0x19d43a240db835a) (w 0x6440c784a90056 0x46c245814302ae 0x78c197820b0b16 0x36a088c57f0b56)))))) (q (q (q (q (q (w 0x46c06dc48b000a 0xaa088c1110afe 0x65401541138336 0x4760c2802a8233) (w 0xaa095c18b0055 0xbcc015413185de 0x6060d0802a82cf 0xaa0c2c4350055)) (q (w 0x194c01541878ca2 0x63e1e0802a8317 0xaa0cac4310055 0x180401540bb8176) (w 0x47e08f802a832f 0x8120cdc0e903d5 0x3a401141a181d2 0x3a607480f68047))) (q (q (w 0x78a015c08f0055 0x23e2d4834b0be2 0x9c42ce80c1055d 0x88412c85530952) (w 0x11426480650b16 0x4cc093841e81ef 0x49c07b8238824f 0x23c2d580db0b52)) (q (w 0x80408d80ca811f 0x2341a9853081b7 0x2d406d85330036 0x2340d38186811b) (w 0x149c3a2849881ef 0x7042954127800a 0x8840e58080830f 0x11ec01984870103)))) (q (q (q (w 0x9dc10581f10906 0x3c002848d08da 0x46c0a1811302b6 0x1a2c093408d811a) (w 0xcc400d81570416 0x47401c815b0a62 0x35400781430226 0x23610080f7011a)) (q (w 0x23207bc1870af5 0x9c4040411386ca 0x16b42c685550b3e 0x3fc007808d0956) (w 0x8e401983630106 0x476046806504b2 0xb408e86610119 0x3fc0078005028e))) (q (q (w 0x44c08e848b00f2 0x3c0a3802d000a 0x3ec030407981fe 0x3c03c8147005a) (w 0x1322016c0b501fe 0x4e40914061808a 0x6b400d4079825a 0xd542d5808d86c6)) (q (w 0x8b431940b586be 0xf141bd859d0aa6 0x187a07dc3c30b8a 0x2b4174851b025a) (w 0x5406c84ad0542 0x44e06180f1029a 0x163c1378221055d 0x123c1298065001a))))) (q (q (q (q (w 0xb242ab80c30226 0xb2c0d684cd0b42 0xab415741138036 0x8843d5811b03ba) (w 0x106c13281cb03ae 0x47621c8423074a 0x49e0028201001d 0xc2c0d6801b08f6)) (q (w 0x49c01841478236 0x46c18581ad0036 0x6c093848c82b7 0x56c08d830b035a) (w 0x1401b8482824f 0x3dc105800f05d2 0x51c09380330402 0x6b400d802d0236))) (q (q (w 0x97420d40378616 0x49e11080c30872 0x49c0a3c2cb08dd 0x82c23d84830902) (w 0x46c07b8037050a 0x49e0198201035a 0x9942e587e90251 0x1dcc0ae83bd021a)) (q (w 0x734067803904aa 0x1a5406e81b10392 0x14dc061801503ae 0x2c2bb854908be) (w 0x3dc0198127000a 0x6c08d820b01be 0xa1409c830b035a 0x47201bc0370402)))) (q (q (q (w 0x142a440dd8186 0x7c401b410d88f6 0x12340028580806f 0x57a0adc363024f) (w 0x5761648037048e 0x30c00482990f1d 0x54002802f01ee 0x5740868033097e)) (q (w 0xd2c1658019000a 0xb2418581ad0036 0xc2c046410d80e6 0x5740ad408d806e) (w 0xc2c0d6801b021a 0x33c094410d806e 0x190435d81c305a2 0x15dc3b9844103ae))) (q (q (w 0x171400980650066 0x9942e583a506f2 0x9541de83c50786 0x5240d880390af6) (w 0xc2c0d6801b097e 0x117c1648549021a 0xb2c01781390a6e 0x1ea2009c10d04a6)) (q (w 0x7cc29181810cfa 0xe402b84a50f8e 0x43412685870442 0x524046859f0026) (w 0x6b400d82cb098a 0xf8c32c40cf8616 0x8840968139019e 0x6c16584c50292))))))))) (q (q (q (q (q (q (q (q (w 0x161c009830b035a 0x33e01c810d049a 0xac40558049022d 0x3940de809b0152) (w 0xdec1dc83d10eea 0xb541e283c306ee 0x6041a085db020a 0x33c2918283066a)) (q (w 0x48425287c703e6 0x167c16584c50292 0x5641268587011a 0x6b400d8039025a) (w 0x153c232810d0616 0x6c400980370592 0x236126858c8093 0x23204dc0650219))) (q (q (w 0x6c086803706c6 0x132a054c30b035a 0xcc06e80ab8596 0x1241b18555021a) (w 0x6c01b80130152 0x2a6164830b035a 0xb543e386790681 0x1cc09087730936)) (q (w 0xdc185801b022a 0x12e408680490026 0x2a416582c90bae 0x5b40c74073835a) (w 0x19425040cf82ae 0xe419282c1031a 0xf1c12a81370dce 0x72c13e8439084a)))) (q (q (q (w 0xdc0a480c300e6 0x1240198013021a 0x6b400d80a9019e 0x6540ec40738616) (w 0x47413482710192 0x43404d84c10102 0x1cc25c80490066 0xdc05482cb0592)) (q (w 0x1d408640138026 0x1682009c013050a 0x1e0c2ab403783ea 0x664104849a8093) (w 0x152c0d5804902ae 0x20c06180650036 0x4c18585570a9e 0x6aa024c12d0592))) (q (q (w 0x1cc43d184a50332 0x20c14d87930036 0x1ce0eb81390616 0xda040c0dd0b41) (w 0x2043c980730f46 0xde09c801303ae 0xc2c1b183550225 0x4c032858e80e7)) (q (w 0x66402b84a08137 0x161c0e581ab043e 0x20c00d819700ca 0xdc039808d0136) (w 0x160a01bc30b0092 0x11c00d808304a6 0xdc024c0130616 0x155a01bc07500e2))))) (q (q (q (q (w 0xb2404d80490102 0x1d403840498026 0xdc0f640498092 0xc2c02480830036) (w 0x12604180d0806f 0xdc009830b0036 0x99c33e807080e7 0xd54265811d0326)) (q (w 0x133426284b90982 0x5c0d58065008e 0xdc03982c90026 0x36201bc11b0066) (w 0x123c0a780c3019e 0x20c05184ad006e 0x5cc0de40478026 0x11c038802d020a))) (q (q (w 0x80405180a7095a 0x123c00a814f0b5a 0xb242ab81b903c2 0x4c04180370196) (w 0x20600980da80e7 0xb2024c0130091 0x11c1d680710ede 0xd8c2d6807307a2)) (q (w 0x204024814f002a 0x123c164855703c2 0xdc00981b90106 0x5340ba80d8808f) (w 0x5406085f100e2 0x13340cb84ad0aae 0xb2c05185a100b2 0xdc009848f0b5a)))) (q (q (q (w 0x12618580470036 0x16604f817503bd 0x6c34387e70019 0x19a039c30b008e) (w 0x17c43a44081806e 0x21c0408247003a 0x11c00d807300e2 0x25403540878616)) (q (w 0x11c00d81930c7a 0x6ec255406b8616 0x10e4212837f00d6 0x6c00a8247003a) (w 0xb4060830b008e 0x17c127401d80e2 0x21c00e85f10956 0xdc0ed807300e2))) (q (q (w 0x7618580470036 0x1552035c5f107bd 0x6c16480738be2 0x21e00e830b008e) (w 0x4d41e28399035d 0x93a046c04d029a 0x126c01180958456 0xdc2aa8197011a)) (q (w 0x6c0438071003a 0x21e164830b008e 0x5343b18393035d 0x23602782710186) (w 0x23404dc5f100e1 0xc2c023801b0426 0x11c04d801a811b 0x178c101409f8616)))))) (q (q (q (q (q (w 0x5340cb812d02c2 0x2b40cc8039013e 0x92c2aa808d0936 0x6c00e8087048e) (w 0x154069830b008e 0xdc0a3401d806e 0x1d3c2484087803a 0x108c01c837b015a)) (q (w 0x12e40e58439043e 0x6c06482c90596 0x65c028830b008e 0x23618580470036) (w 0x1c40c9806b0f01 0x6c00e8087011a 0x2ac165830b008e 0x74055408d803a))) (q (q (w 0x89c00382068147 0x4b40ce80030452 0xca40c2862900e2 0x1f41998455096e) (w 0xa1c05781d70536 0x69414e80390922 0xb2c26080330972 0x11c00d800d048e)) (q (w 0x23405182c90616 0xe024801d010e 0x1c4003c0bd00b1 0x65c1a18193003b) (w 0x153c314801c8093 0x1a7c0c284a5090e 0x6c306803704a2 0xb2c262830b008e)))) (q (q (q (w 0x76001859f0006 0x1eea02cc0030b3d 0x129203ec1990a46 0x121c185807d0092) (w 0x1ac0384049806e 0x1240988007010f 0x121c10982c90a9e 0x6c03e84a5006e)) (q (w 0x7402c830b008e 0xb2c26240078006 0xe0018007003b 0xccc36680790779) (w 0x1c401c814d02c6 0x161c110806b034a 0x1684100820b0426 0x7401b84870026))) (q (q (w 0x6c2cf807d094a 0x1e001830b008e 0x7a4038805104b5 0xc416584c10922) (w 0x84c1058007006e 0x11c00d80030402 0x6dc265401d8616 0x6c00e80498b1a)) (q (w 0xc105830b008e 0x7a4038401d8066 0xdc24684ab0d0e 0xc4343809a80b3) (w 0x1c00e803700b2 0x6c00182010426 0x21a00ec30b008e 0x1c01b80550d0e))))) (q (q (q (q (w 0x6c00182010426 0x15600e830b008e 0xb2c027825b0981 0x1c01b80310066) (w 0xc10082130416 0x7418580470036 0x11c00d804900aa 0x154001820b0616)) (q (w 0x11ec028809e803b 0x740f88555006e 0x6c00182010426 0x7ca024c30b008e) (w 0x66410d852302ca 0xef40a940558162 0x1ac03880c30166 0xe402480550936))) (q (q (w 0x84c2a581a50442 0xb2c100820b0972 0x11ec18580470036 0x15540098557006e) (w 0x1c00181f1003a 0x47c33880708007 0xc2c023801b005a 0x1c0bd821c800f)) (q (w 0x1b41fe82210246 0x804109854f0006 0x11ec18580470036 0xc2ab832f006e) (w 0x126c2a580130efa 0xa5c08c8144800f 0x7618580470036 0x14409683e30e79)))) (q (q (q (w 0x6c0f480068093 0x1c202ac30b008e 0xdc23d80550092 0x1df40018557065e) (w 0x6c05680390026 0x1c00e830b008e 0x76100800c800f 0xc2c023801b000e)) (q (w 0x1c110801c800f 0xc2c023801b0a96 0xc1aa820b0a9e 0x1e16480130aae) (w 0x1c01b81db0129 0x9cc19880fc803b 0x694256803902d6 0x44c038802d00be))) (q (q (w 0x7400682cb099a 0x11c00d85a10006 0x1bb2006c0130616 0x3041ff8043009e) (w 0x1a1c038802d05d2 0x123c00382cb099a 0x9bc00985a1006e 0x6c00682470426)) (q (w 0x36001830b008e 0x82c060807f0b1d 0x543438071005a 0x72c1658033099a) (w 0x168400682010426 0x6c01b8013091e 0x1e003830b008e 0xba42fb83250171))))))) (q (q (q (q (q (q (w 0x3602881cb0192 0x82c0018355000d 0x2f400840038102 0x2d2003c13f0baa) (w 0x69424b40118006 0x4e00184a90462 0x12b412b811b08d9 0x5600984990106)) (q (w 0x12ac032810b0941 0xc254821906be 0x7412c849a803b 0x12b412b846d093e) (w 0x4c24c80150106 0x94c2364015894a 0x20c00a84ad04ae 0x4e01980130932))) (q (q (w 0x126200ac0030d52 0x11b424f8005035a 0x5424d825904a2 0x760f882ce802b) (w 0x7201bc12d00b5 0x540f780130006 0xd415140138006 0xc1af85aa802b)) (q (w 0x742f885ac803b 0x14cc001856c806b 0xd942994035806a 0x1a410080ca808f) (w 0x195c0094049806a 0x155c01f8043009e 0x8042c781f10b06 0x30402485330416)))) (q (q (q (w 0x26426680030b56 0xd62d08035005a 0xd601a8075091d 0x155a024c0b10025) (w 0x96400a858f007e 0x15600185ab00ca 0x154247868701dd 0xd428080c30672)) (q (w 0x1562c1803501d6 0xc0f1836501b5 0x17140d040598372 0x1340d9805b8786) (w 0xd4280814d0006 0x15c01f85a080bf 0x1942c185570b1e 0x140405e825304b2))) (q (q (w 0xfe02f848f006a 0xfe01f80030b55 0x16b42b1805b000d 0xc01a8501029a) (w 0x2440428024800f 0x694303803b007a 0x1c0cc8189037e 0x160c02885330162)) (q (w 0x16401f80130402 0xd4280811b091e 0x2d407385ac800f 0x1c01f80130006) (w 0x1682003c0590a66 0x4c02e851900aa 0x14cc1508267002a 0x2d42d585ad06ca))))) (q (q (q (q (w 0x1c01a85010006 0xa8c1218344802b 0x36c299402584ce 0x5400380250077) (w 0x534110850a807b 0x46c105848f0b1e 0x9dc34180350a02 0x4c100858300ae)) (q (w 0x16b407880f90542 0xd42808003007a 0xea003c015000e 0x4b40cd4015834a) (w 0x2dc13380150a36 0x14043408013009a 0x5c2478003006a 0x1c26680db0a66))) (q (q (w 0xa8406680128077 0x72c247800d00a2 0x16842c18557002e 0xc10082cd01f2) (w 0x146c01d85ad01e2 0x14042a1846b002a 0x3600384cd006a 0x11a00ac6830a65)) (q (w 0xc030800d0d02 0x14ca01dc007099a 0x3402e8267063a 0x5201ec007099a) (w 0x34280836501c6 0x1c01a800300c2 0x99c11140158b42 0x5401e80cb0a66)))) (q (q (q (w 0x1a401d8013009a 0x1c01a84cd0a02 0x123c00b87e2802b 0x1c2668035002a) (w 0x16b400e800c800f 0x4640094007800e 0x154c0e582c0801b 0x1942c5822104b2)) (q (w 0x5600180610332 0x542d483550235 0xc297804b0026 0x6b400340158106) (w 0xd60018060803b 0xd0201dc2330681 0x134279403d8492 0x49c298403f809e))) (q (q (w 0x1561418012808f 0x7f41e183b901c1 0x142c31580f30126 0x166084812d02c2) (w 0x16e3ca863b0229 0x4a02ec04d0365 0x8e02680510046 0x1932026c12b0689)) (q (w 0xfe099816f007e 0xfa02fc1b1000d 0x1e34009809d0eb6 0x43c06183610b02) (w 0x37c2bf80ed02e2 0xc12b802d00e2 0x20c00381b900d2 0xd942bf403f8af6)))))) (q (q (q (q (q (w 0xfc240811b0006 0x37c38a800a807f 0x20c00381b90902 0x32408d80030afe) (w 0x15ec28384250766 0xfe01f80030afe 0xd9401f81f10a91 0xbe01780030afe)) (q (w 0x5bc009816d004d 0x14fa013c1590072 0xc245403f8006 0x7cc0b3808a80cb) (w 0x1b61b2820080d7 0x9c096861f0d9e 0x52c04180070016 0xe203ac2d50032))) (q (q (w 0x1ac1408075009a 0xbc034806b0e0a 0x1b42d4404d800a 0x1a6002802f0006) (w 0xba035c00308cd 0x154a036c0050402 0xd8c03640758006 0x1d6c02e406980d2)) (q (w 0x13408280270026 0x20c003800b00d2 0xca013c0a70296 0x1a402683ef0012) (w 0x52c04180070016 0x2400180888013 0xd041b28069009a 0x1a42598039051e)))) (q (q (q (w 0x8040138005005e 0x1492004c005005e 0xc022400b805e 0xbe001807a804f) (w 0x172022c2130015 0x834030404d829a 0x18616c80c480bb 0x40a031c2e300c5)) (q (w 0x6a400340698012 0x1e1a8800680db 0x4a03cc1910025 0x67c009407b8332) (w 0x1fe0c6801280fb 0x1c92009c1810025 0x1b1c0a0408185c6 0x6c105835f0a62))) (q (q (w 0x10e06a804f0086 0x9a4298870d0689 0x8dc31c835f064a 0xdec021820b0eb2) (w 0x10942118527078e 0xb8c0e5864b0102 0x147c016801b0a56 0x1e08080068087)) (q (w 0x10ea027c1f10085 0x14ac171840f0bea 0x14c403e82cd096a 0x6c293822106be) (w 0x13c02180d5005a 0x13c1258042809f 0x1a021c0330286 0x6c13182450006))))) (q (q (q (q (w 0x1c13d8526800f 0x10c275801b00a2 0x1e29582cd0a3e 0x46c01982190215) (w 0x11dc02980970a62 0x14ac069801b000e 0x17a003c2cd0a3e 0xf1c09f816906a6)) (q (w 0xce40a68051084a 0x12d400d84eb0186 0x30c15d8043000e 0x10c00384eb096a) (w 0xd141348646809f 0x108c1e3837b00d2 0x14e0a68051084a 0x30c02785310576))) (q (q (w 0x10c2758007096a 0x1a140098738809f 0x4ba02fc0510242 0xa4019805f061a) (w 0x147422d826b0f8a 0xdec02982e30d0e 0x140c096813b078a 0x6c16f8531046a)) (q (w 0x30c028814d009e 0x1c25a804309d6 0x13ac343851f03e2 0xa600384b50086) (w 0x1c021c00303a5 0x1e295802908ee 0x1e00380ff0015 0xa601c816100e1)))) (q (q (q (w 0xd143b3805503e5 0x46c10080f6809f 0xc2ce836500a7 0x1d9c36f405f8372) (w 0x17c2f8852a80d3 0x216008859e80fb 0xcc43a2408780fa 0x55c0be80790a26)) (q (w 0x8042bd820b0b0e 0xb433a811b090e 0x21c03e859f0006 0x17e0a1805f0a56) (w 0x7e203bc0770315 0x7401e80798006 0x7403c803a807b 0x13a01dc03d03e6))) (q (q (w 0x55c02f84f9052a 0x13e03c801c807b 0xdc2894025804a 0x7c40d2857b0a9e) (w 0x13e433e803d0402 0x424021848700be 0x131401280030b3a 0x144c1108058806f)) (q (w 0x153c12581a50b0e 0x2941358107017e 0xf0c1cc837b06f2 0x11940288409078a) (w 0x17c27c814d0a7a 0x146001859d0212 0x153c08380230345 0xdc028857b04a2)))))))) (q (q (q (q (q (w 0x6e4001859d0212 0x19f401e803b05aa 0x10c243814d004a 0xde262805f09f2) (w 0x2cc1de4017802e 0x8840ce40438442 0x85c20081fe80a3 0x9d401081c703ee)) (q (w 0x35c03083268043 0x4028829f0042 0xccc021813d018e 0x1ec0968041003a) (w 0x8840d280b70a26 0x8c0eb82010af6 0xb34105854f0b0e 0x13e409c853d08ca))) (q (q (w 0xec16a81b900be 0x121c01b8033004e 0x13c01e8025002e 0x5e08d84868003) (w 0x14aa010c00100a5 0xc2ce800106ca 0x1240c540018042 0x167c0088053001a)) (q (w 0x4042400d8002 0x8e1a9859c8043 0x121c08381f10a9d 0x18ac1e183790236) (w 0x167403681090a26 0x13e433e84c50006 0x36029800d00be 0x167c012c361004d)))) (q (q (q (w 0x74295800d0002 0xc011400d8042 0x34011c0010b3e 0x5e0a68016801b) (w 0x1314006805f09f2 0x167c001859d06be 0x94295400d8002 0x96000859f003a)) (q (w 0x144a006c023001a 0x5e403b817f0a16 0x15c000859f04ee 0x884006805f09f2) (w 0x8042bd820b0b0e 0x19f40a8402780a6 0x42cf8003004e 0x17c27c82010af6))) (q (q (w 0x17c27c8017001a 0x840118025098a 0x11c1b080648003 0x36003822b000a) (w 0x1c200bc0c30dcd 0xc400640218292 0x1c005811b000a 0x46c032400d8402)) (q (w 0xf0c2e287028047 0x406481770812 0x740064025829a 0x9e0348154801b) (w 0x1c00680030b65 0xd1402a842e8063 0x32009c0130686 0xc4009803786ca))))) (q (q (q (q (w 0x16c032403b800e 0x5c1e2837b06ca 0x401080710076 0xee0168007001a) (w 0xe400082d50ee5 0x1c14368403d8176 0x1c401e8341051a 0x2c00683650006)) (q (w 0xf601d80070062 0x2c01e802b0031 0x3a200cc0310076 0x3ea015c5af067e) (w 0xe412a800304b2 0x154015834300fe 0xd9403280c104d2 0x400680070032))) (q (q (w 0xe2015c00b0062 0xd1416a807f0ee6 0x4003802b0682 0x19412980710062) (w 0xae003800d06ca 0x284082875b002d 0x94c032401782e6 0x1c400b800b06ca)) (q (w 0xac00680210002 0x1a00bc0070032 0xc0474019806e 0x3400b83390016) (w 0x5c2e880310032 0x1d200bc01900ca 0x3405382510e2e 0xb40608105029e)))) (q (q (q (w 0x64000800900e2 0x5c00380050016 0x341b28034800b 0xba002c005096a) (w 0x1401880190672 0x442d44005803a 0xc07440098006 0x12c022400b80f6)) (q (w 0xc2d4400d8006 0x36129800c8023 0xef416e81e50165 0xa4315812d0c3e) (w 0x403880050072 0x1400a8000802f 0x7440d28016802b 0x1940a68723039e))) (q (q (w 0x1c4035803f002a 0x20c00d80350002 0x4940224015800a 0x6c008807b002a) (w 0x3f200bc0050106 0x14197800104de 0x94011401982ee 0x1c400b80350032)) (w 0x80419c80088033 0x2600b8019008a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,100),(1,241),(2,126),(3,1572928),(4,98963563061276),(5,139101173293084),(6,689112319934242845),(7,14228562004),(8,16912449648),(9,139095737466908),(10,98963563388973),(13,12885819456),(15,107598567364772951415496749),(19,9335133471323092115501),(22,1482796),(25,102),(26,917544),(28,1523770),(34,14227996756),(38,11363433064927097757721),(46,8855392028460266725401),(49,8855009172463422971949),(50,10201464856),(55,131954885132374),(56,1474612),(57,900826040493899848),(64,34155954888303855178162221),(65,1040449),(113,4169419056659873243156),(122,844351580205661578048154345497),(127,213),(136,8855392018015779160160),(141,1253472),(248,1646688),(256,1744992),(261,1761376),(263,138546787385430),(383,13208440776058034905161),(519,1603340847750160425),(652,954846687443263509),(738,3481957),(741,3383655),(760,16980123829),(970,12544222867120810532893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 5 s2296182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x1341e185c5081d 0x114031825300ca 0x1400a8003006a 0x26004800100e2) (w 0x6c00485f10021 0xd54008c0050106 0x8040884015800a 0xc0048011002a)) (q (w 0x4600283590013 0x14041800b000d 0x561ac80048017 0x83a00bc01103e1) (w 0x66002800905fe 0x38c01c8183004d 0x20c00380090616 0x46c28c8001000a))) (q (q (w 0x172c00c400b8016 0x155400f80330836 0x4008800b0b02 0x2e004801700e2) (w 0xd4c00580110401 0x1ca005c0050012 0x140418007002e 0x17c42c640178016)) (q (w 0x82c00780170102 0x20c00380110066 0x4004800b000a 0x241a980110402) (w 0x46c0334001800a 0x141aa80078416 0x2e00a80068013 0x17407a879500dd)))) (q (q (w 0x16a4009800d00ca 0xc01680710016 0x8ac04180070002 0x112000c009000a) (w 0x400380ff06b2 0xa 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 5 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h58 h60 h64 h81 h91 h92 h105 h122 h123 h124 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u95 := (R (R (R u91 (R (R Z1389 u83 83) u89 89) 91) u92 92) u123 123)
  have u75 := (R (R (R u91 (R (R Z1391 u83 83) u89 89) 91) u92 92) u123 123)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2223 108)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u52 := (R u116 Z2647 116)
  have u11 := (R u75 Z493 75)
  have u79 := (R u95 (R u75 (R u71 Z748 71) 75) 95)
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u101 Z1933 101),Z3710,(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z635,Z2361,Z3951,Z635⟩,⟨(R u95 (R u71 Z1175 71) 95),Z2817,Z4033,(R u95 (R u71 Z1175 71) 95)⟩,⟨Z1529,Z3372,Z4138,Z1529⟩⟩,⟨⟨Z267,(R u57 Z2067 57),Z3780,Z267⟩,⟨Z774,Z2395,Z3972,Z774⟩,⟨Z1223,(R u57 Z2924 57),Z4068,Z1223⟩,⟨Z1546,Z3454,(R Z4157 u114 114),Z1546⟩⟩,⟨⟨(R Z410 u11 11),(R (R Z2194 u11 11) u44 44),Z3861,(R Z410 u11 11)⟩,⟨Z877,(R (R Z2567 u52 52) u58 58),Z3991,Z877⟩,⟨(R (R (R Z1335 u82 82) u89 89) u92 92),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4099,(R (R (R Z1335 u82 82) u89 89) u92 92)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3566,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u37 Z2285 37),Z3923,(R (R Z488 u66 66) u73 73)⟩,⟨(R Z996 u52 52),Z2765,(R Z4012 u115 115),(R Z996 u52 52)⟩,⟨Z1505,(R u64 Z3279 64),Z4118,Z1505⟩,⟨(R (R Z1843 u44 44) u52 52),Z3645,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u37 (R u7 Z1973 7) 37),Z3716,(R u7 (R u1 Z101 1) 7)⟩,⟨Z678,Z2370,(R Z3955 u115 115),Z678⟩,⟨Z1195,(R (R Z2855 u115 115) u117 117),Z4054,Z1195⟩,⟨Z1534,Z3386,(R Z4142 u115 115),Z1534⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z2080 57),Z3786,(R u7 Z306 7)⟩,⟨Z778,(R Z2434 u79 79),Z3976,Z778⟩,⟨Z1228,(R u57 Z3010 57),Z4072,Z1228⟩,⟨(R u95 Z1583 95),Z3508,Z4163,(R u95 Z1583 95)⟩⟩,⟨⟨Z450,(R u124 (R u108 Z2255 108) 124),Z3876,Z450⟩,⟨Z882,(R u124 (R u116 Z2690 116) 124),Z3995,Z882⟩,⟨Z1405,(R (R Z3209 u122 122) u125 125),Z4105,Z1405⟩,⟨Z1724,Z3589,Z1724,Z1724⟩⟩,⟨⟨Z546,Z2329,Z3935,Z546⟩,⟨Z1076,Z2771,Z4018,Z1076⟩,⟨Z1509,Z3318,(R Z4123 u115 115),Z1509⟩,⟨(R u37 Z1880 37),Z3656,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩⟩,⟨⟨⟨Z159,(R u101 (R u71 Z2000 71) 101),Z3724,Z159⟩,⟨Z702,Z2375,Z3960,Z702⟩,⟨Z1210,(R u64 Z2867 64),Z4058,Z1210⟩,⟨Z1538,Z3432,(R Z4147 u114 114),Z1538⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2140 u44 44) u58 58),Z3818,(R u71 Z322 71)⟩,⟨Z800,(R u64 Z2451 64),Z3981,Z800⟩,⟨(R u57 Z1254 57),(R u57 Z3112 57),Z4077,(R u57 Z1254 57)⟩,⟨(R u95 (R u91 Z1592 91) 95),Z3514,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩⟩,⟨⟨Z456,(R u124 (R u108 Z2263 108) 124),Z3895,Z456⟩,⟨(R (R Z938 u17 17) u27 27),(R u37 Z2703 37),Z4001,(R (R Z938 u17 17) u27 27)⟩,⟨(R Z1469 u31 31),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4109 u115 115),(R Z1469 u31 31)⟩,⟨Z1732,Z3616,Z1732,Z1732⟩⟩,⟨⟨(R (R Z571 u11 11) u44 44),Z2342,Z3941,(R (R Z571 u11 11) u44 44)⟩,⟨Z1102,Z2795,Z4024,Z1102⟩,⟨Z1513,Z3324,Z4129,Z1513⟩,⟨(R u101 Z1895 101),Z3663,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z2028,Z3763,(R (R Z191 u66 66) u67 67)⟩,⟨Z764,Z2383,Z3965,Z764⟩,⟨Z1219,(R u116 Z2891 116),Z4063,Z1219⟩,⟨Z1542,Z3437,Z4152,Z1542⟩⟩,⟨⟨(R u7 Z341 7),(R u108 Z2156 108),Z3835,(R u7 Z341 7)⟩,⟨(R Z805 u79 79),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3987,(R Z805 u79 79)⟩,⟨(R Z1311 u58 58),Z3158,Z4087,(R Z1311 u58 58)⟩,⟨Z1606,Z3531,Z1606,Z1606⟩⟩,⟨⟨Z460,(R u124 (R u108 Z2269 108) 124),Z3907,Z460⟩,⟨Z978,Z2757,Z4008,Z978⟩,⟨Z1501,(R u64 Z3272 64),Z4114,Z1501⟩,⟨Z1787,Z3633,Z1787,Z1787⟩⟩,⟨⟨Z602,Z2349,Z3946,Z602⟩,⟨(R (R Z1127 u82 82) u85 85),Z2806,(R Z4028 u114 114),(R (R Z1127 u82 82) u85 85)⟩,⟨Z1519,Z3335,Z4133,Z1519⟩,⟨(R u37 Z1911 37),Z3674,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨Z61,(R u101 Z1939 101),Z3712,Z61⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z2365,Z3952,(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z1182,Z2824,Z4050,Z1182⟩,⟨Z1530,Z3382,Z4139,Z1530⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z2070 57),Z3782,(R Z269 u5 5)⟩,⟨Z775,Z2406,Z3973,Z775⟩,⟨Z1224,(R u57 Z2925 57),Z4069,Z1224⟩,⟨Z1547,Z3463,(R Z4158 u115 115),Z1547⟩⟩,⟨⟨Z440,(R (R Z2195 u11 11) u44 44),Z3866,Z440⟩,⟨Z879,(R (R Z2615 u49 49) u52 52),Z3992,Z879⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4101,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3568,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u101 Z2304 101),Z3925,(R (R Z490 u66 66) u73 73)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u92 92),Z2766,Z4013,(R (R (R Z1017 u82 82) u83 83) u92 92)⟩,⟨Z1506,(R u64 Z3280 64),Z4119,Z1506⟩,⟨(R (R Z1844 u44 44) u52 52),Z3651,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z155,(R u37 (R u7 Z1974 7) 37),Z3718,Z155⟩,⟨Z685,Z2371,Z3956,Z685⟩,⟨Z1197,Z2859,Z4055,Z1197⟩,⟨Z1535,Z3390,Z4143,Z1535⟩⟩,⟨⟨(R u7 Z315 7),Z2117,Z3789,(R u7 Z315 7)⟩,⟨Z796,Z2435,Z3978,Z796⟩,⟨Z1229,(R u57 Z3011 57),(R Z4073 u114 114),Z1229⟩,⟨(R u95 (R u91 Z1584 91) 95),Z3509,Z4164,(R u95 (R u91 Z1584 91) 95)⟩⟩,⟨⟨Z451,(R u124 (R u108 Z2257 108) 124),Z3877,Z451⟩,⟨Z883,(R u124 (R u116 Z2691 116) 124),Z3997,Z883⟩,⟨Z1406,Z3211,Z4106,Z1406⟩,⟨Z1726,Z3613,Z1726,Z1726⟩⟩,⟨⟨(R (R Z568 u11 11) u44 44),Z2330,Z3937,(R (R Z568 u11 11) u44 44)⟩,⟨Z1080,Z2772,Z4019,Z1080⟩,⟨Z1510,Z3319,Z4124,Z1510⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3658,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨Z160,Z2011,Z3746,Z160⟩,⟨(R (R Z728 u11 11) u31 31),Z2377,Z3961,(R (R Z728 u11 11) u31 31)⟩,⟨Z1212,(R u64 Z2868 64),(R Z4059 u114 114),Z1212⟩,⟨Z1539,Z3433,(R Z4148 u115 115),Z1539⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z2141 u44 44) u58 58),Z3823,(R u71 Z332 71)⟩,⟨Z801,(R u64 Z2455 64),Z3983,Z801⟩,⟨Z1288,(R u57 Z3118 57),Z4078,Z1288⟩,⟨(R u95 Z1594 95),Z3515,(R u95 Z1594 95),(R u95 Z1594 95)⟩⟩,⟨⟨Z457,(R u124 (R u108 Z2265 108) 124),Z3897,Z457⟩,⟨Z970,(R Z2722 u49 49),Z4002,Z970⟩,⟨(R Z1470 u31 31),(R u64 Z3266 64),Z4110,(R Z1470 u31 31)⟩,⟨Z1734,Z3619,Z1734,Z1734⟩⟩,⟨⟨(R Z572 u44 44),Z2345,Z3942,(R Z572 u44 44)⟩,⟨(R (R Z1123 u82 82) u85 85),Z2799,Z4025,(R (R Z1123 u82 82) u85 85)⟩,⟨Z1514,Z3327,Z4130,Z1514⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3665,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨Z247,Z2035,Z3775,Z247⟩,⟨Z768,Z2388,Z3968,Z768⟩,⟨Z1220,(R Z2909 u128 128),Z4064,Z1220⟩,⟨Z1543,Z3439,(R (R Z4153 u114 114) u115 115),Z1543⟩⟩,⟨⟨(R u71 Z363 71),Z2170,Z3839,(R u71 Z363 71)⟩,⟨(R Z807 u79 79),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3988,(R Z807 u79 79)⟩,⟨(R Z1312 u58 58),(R u64 Z3172 64),Z4089,(R Z1312 u58 58)⟩,⟨(R u64 Z1626 64),Z3534,(R u64 Z1626 64),(R u64 Z1626 64)⟩⟩,⟨⟨Z478,(R u108 Z2271 108),Z3909,Z478⟩,⟨(R Z992 u52 52),Z2758,Z4009,(R Z992 u52 52)⟩,⟨Z1502,(R u64 Z3273 64),Z4115,Z1502⟩,⟨Z1818,Z3635,Z1818,Z1818⟩⟩,⟨⟨Z605,Z2353,Z3948,Z605⟩,⟨(R u7 Z1135 7),Z2807,(R Z4029 u115 115),(R u7 Z1135 7)⟩,⟨Z1520,Z3337,(R Z4134 u114 114),Z1520⟩,⟨(R u37 Z1912 37),Z3689,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u7 Z1962 7) 37),Z3713,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z2367,Z3953,(R (R (R Z651 u69 69) u73 73) u79 79)⟩,⟨Z1193,Z2830,Z4051,Z1193⟩,⟨Z1531,Z3384,Z4140,Z1531⟩⟩,⟨⟨Z287,(R u57 Z2074 57),Z3783,Z287⟩,⟨Z776,Z2411,(R Z3974 u114 114),Z776⟩,⟨Z1225,(R u57 Z2928 57),Z4070,Z1225⟩,⟨(R u95 (R u91 Z1580 91) 95),Z3464,(R Z4160 u115 115),(R u95 (R u91 Z1580 91) 95)⟩⟩,⟨⟨Z441,(R u108 (R u75 Z2203 75) 108),Z3868,Z441⟩,⟨Z880,(R (R Z2616 u49 49) u52 52),(R Z3993 u114 114),Z880⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4103,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3569,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u91 (R u75 Z529 75) 91),(R u101 Z2311 101),(R Z3927 u114 114),(R u91 (R u75 Z529 75) 91)⟩,⟨Z1025,Z2768,Z4015,Z1025⟩,⟨Z1507,(R u64 Z3284 64),(R Z4120 u114 114),Z1507⟩,⟨(R u37 Z1873 37),Z3652,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨Z156,(R u101 (R u71 Z1988 71) 101),Z3721,Z156⟩,⟨Z690,Z2372,Z3958,Z690⟩,⟨Z1199,(R u64 Z2861 64),Z4056,Z1199⟩,⟨Z1536,Z3408,Z4145,Z1536⟩⟩,⟨⟨(R u7 Z316 7),Z2126,Z3791,(R u7 Z316 7)⟩,⟨Z798,Z2437,Z3979,Z798⟩,⟨(R u57 Z1242 57),(R u57 Z3013 57),(R Z4074 u115 115),(R u57 Z1242 57)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z3510,Z4167,(R u95 (R u91 Z1586 91) 95)⟩⟩,⟨⟨Z452,(R u124 (R u108 Z2259 108) 124),Z3881,Z452⟩,⟨Z884,(R u124 (R u116 Z2693 116) 124),Z3998,Z884⟩,⟨Z1408,(R u64 Z3219 64),Z4107,Z1408⟩,⟨Z1728,Z3614,Z1728,Z1728⟩⟩,⟨⟨(R (R Z569 u11 11) u44 44),Z2339,Z3939,(R (R Z569 u11 11) u44 44)⟩,⟨Z1095,Z2793,Z4022,Z1095⟩,⟨Z1511,Z3321,Z4125,Z1511⟩,⟨(R u101 Z1889 101),Z3660,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨Z161,Z2022,Z3753,Z161⟩,⟨Z758,Z2380,Z3962,Z758⟩,⟨Z1213,(R u116 Z2886 116),(R Z4060 u115 115),Z1213⟩,⟨Z1540,Z3434,Z4149,Z1540⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z2142 u58 58),Z3830,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z803,(R u108 Z2474 108),Z3984,Z803⟩,⟨Z1309,(R u57 Z3123 57),Z4079,Z1309⟩,⟨(R u95 (R u91 Z1597 91) 95),Z3528,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩⟩,⟨⟨Z458,(R u124 (R u108 Z2266 108) 124),Z3899,Z458⟩,⟨Z972,Z2753,Z4005,Z972⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R u64 Z3267 64),Z4112,(R (R (R Z1498 u85 85) u89 89) u125 125)⟩,⟨Z1735,Z3620,Z1735,Z1735⟩⟩,⟨⟨(R u108 (R u75 Z576 75) 108),Z2347,Z3944,(R u108 (R u75 Z576 75) 108)⟩,⟨(R (R Z1124 u82 82) u85 85),(R (R Z2802 u114 114) u117 117),Z4026,(R (R Z1124 u82 82) u85 85)⟩,⟨Z1517,Z3328,Z4131,Z1517⟩,⟨(R u37 Z1908 37),Z3666,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨Z261,Z2051,Z3776,Z261⟩,⟨Z770,Z2389,Z3970,Z770⟩,⟨Z1221,(R u57 Z2921 57),Z4065,Z1221⟩,⟨Z1544,Z3446,(R Z4154 u114 114),Z1544⟩⟩,⟨⟨(R u71 Z370 71),(R Z2191 u44 44),Z3840,(R u71 Z370 71)⟩,⟨Z875,(R (R Z2564 u49 49) u52 52),Z3989,Z875⟩,⟨(R Z1313 u58 58),(R Z3183 u58 58),(R Z4091 u114 114),(R Z1313 u58 58)⟩,⟨(R Z1627 u31 31),Z3563,(R Z1627 u31 31),(R Z1627 u31 31)⟩⟩,⟨⟨Z482,Z2276,Z3915,Z482⟩,⟨(R Z994 u52 52),Z2760,Z4010,(R Z994 u52 52)⟩,⟨Z1503,(R u64 Z3274 64),Z4116,Z1503⟩,⟨(R (R Z1839 u44 44) u52 52),Z3642,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨Z611,Z2358,Z3949,Z611⟩,⟨(R u7 Z1139 7),Z2808,Z4030,(R u7 Z1139 7)⟩,⟨Z1527,Z3338,(R Z4135 u115 115),Z1527⟩,⟨(R u37 Z1914 37),Z3707,(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 (R u7 Z1971 7) 37),Z3715,(R u7 (R u1 Z100 1) 7)⟩,⟨Z652,Z2369,(R Z3954 u114 114),Z652⟩,⟨Z1194,Z2841,Z4053,Z1194⟩,⟨Z1533,Z3385,(R Z4141 u114 114),Z1533⟩⟩,⟨⟨Z293,(R u57 Z2076 57),Z3784,Z293⟩,⟨Z777,(R Z2430 u79 79),(R Z3975 u115 115),Z777⟩,⟨Z1226,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4071,Z1226⟩,⟨(R u95 Z1581 95),Z3500,(R Z4161 u115 115),(R u95 Z1581 95)⟩⟩,⟨⟨Z446,(R u124 (R u108 Z2252 108) 124),Z3875,Z446⟩,⟨Z881,(R (R Z2618 u49 49) u52 52),(R Z3994 u115 115),Z881⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R Z3208 u125 125) u128 128),Z4104,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1723,Z3570,Z1723,Z1723⟩⟩,⟨⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79),(R u101 Z2317 101),Z3931,(R (R u75 (R (R Z541 u67 67) u73 73) 75) u79 79)⟩,⟨Z1032,Z2770,Z4016,Z1032⟩,⟨Z1508,Z3317,(R Z4121 u114 114),Z1508⟩,⟨(R u37 Z1879 37),Z3653,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨Z158,(R u101 (R u71 Z1999 71) 101),Z3722,Z158⟩,⟨Z697,Z2374,Z3959,Z697⟩,⟨Z1200,Z2862,Z4057,Z1200⟩,⟨Z1537,Z3410,Z4146,Z1537⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z2138 u44 44) u58 58),Z3806,(R u7 (R Z317 u5 5) 7)⟩,⟨Z799,(R u64 Z2443 64),Z3980,Z799⟩,⟨(R u57 Z1245 57),(R u57 Z3106 57),Z4075,(R u57 Z1245 57)⟩,⟨(R u95 Z1588 95),Z3512,(R u95 Z1588 95),(R u95 Z1588 95)⟩⟩,⟨⟨Z453,(R u124 (R u108 Z2261 108) 124),Z3884,Z453⟩,⟨Z924,(R u116 (R (R Z2696 u114 114) u115 115) 116),Z3999,Z924⟩,⟨Z1411,(R Z3237 u31 31),(R Z4108 u114 114),Z1411⟩,⟨Z1729,Z3615,Z1729,Z1729⟩⟩,⟨⟨(R (R Z570 u11 11) u44 44),Z2341,Z3940,(R (R Z570 u11 11) u44 44)⟩,⟨Z1098,Z2794,Z4023,Z1098⟩,⟨Z1512,Z3322,Z4128,Z1512⟩,⟨(R u101 Z1891 101),Z3661,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨Z184,Z2023,Z3757,Z184⟩,⟨Z759,Z2382,Z3964,Z759⟩,⟨Z1217,Z2888,Z4061,Z1217⟩,⟨Z1541,Z3436,Z4151,Z1541⟩⟩,⟨⟨Z334,(R (R Z2143 u44 44) u58 58),Z3833,Z334⟩,⟨Z804,(R Z2485 u128 128),Z3985,Z804⟩,⟨(R Z1310 u58 58),(R u57 Z3124 57),Z4085,(R Z1310 u58 58)⟩,⟨(R u95 (R Z1603 u79 79) 95),Z3530,(R u95 (R Z1603 u79 79) 95),(R u95 (R Z1603 u79 79) 95)⟩⟩,⟨⟨Z459,(R u124 (R u108 Z2268 108) 124),Z3903,Z459⟩,⟨Z973,Z2754,Z4007,Z973⟩,⟨Z1500,(R u64 Z3268 64),Z4113,Z1500⟩,⟨Z1773,Z3632,Z1773,Z1773⟩⟩,⟨⟨(R u108 Z585 108),Z2348,Z3945,(R u108 Z585 108)⟩,⟨(R Z1126 u85 85),(R (R Z2804 u114 114) u117 117),Z4027,(R Z1126 u85 85)⟩,⟨Z1518,Z3333,Z4132,Z1518⟩,⟨(R u37 Z1910 37),Z3670,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨Z264,Z2057,Z3778,Z264⟩,⟨Z771,Z2394,Z3971,Z771⟩,⟨Z1222,(R u57 Z2922 57),Z4067,Z1222⟩,⟨Z1545,Z3452,(R Z4156 u114 114),Z1545⟩⟩,⟨⟨Z386,(R (R Z2193 u11 11) u44 44),Z3854,Z386⟩,⟨Z876,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3990,Z876⟩,⟨(R Z1314 u58 58),Z3204,Z4095,(R Z1314 u58 58)⟩,⟨(R (R Z1658 u92 92) u128 128),Z3564,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩,⟨⟨Z485,(R u37 Z2278 37),Z3921,Z485⟩,⟨(R Z995 u52 52),Z2764,(R Z4011 u114 114),(R Z995 u52 52)⟩,⟨Z1504,(R u64 Z3278 64),Z4117,Z1504⟩,⟨(R (R Z1842 u44 44) u52 52),Z3644,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨(R Z621 u5 5),Z2359,Z3950,(R Z621 u5 5)⟩,⟨(R u7 Z1148 7),Z2811,Z4032,(R u7 Z1148 7)⟩,⟨Z1528,Z3339,Z4136,Z1528⟩,⟨Z1931,Z3708,Z1931,Z1931⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=5) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 5 217 checked1 prog2 ready2)
