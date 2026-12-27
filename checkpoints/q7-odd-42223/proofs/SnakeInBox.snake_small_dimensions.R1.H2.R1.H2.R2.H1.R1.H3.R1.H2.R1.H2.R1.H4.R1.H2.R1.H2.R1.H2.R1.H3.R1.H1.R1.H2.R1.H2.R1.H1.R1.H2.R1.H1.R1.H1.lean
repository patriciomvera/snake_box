import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 2080894) (lf 141839281831940) (lf 141839281831940)) (lf 59926672416811) (lf 15906480269) (lf 111830139851395718072385586)) (node (lf 46731190542357) (lf 3691405347) (lf 16846135515) (lf 9445881521099734106334)) (node (lf 18143888187405) (lf 9224218816401005428890) (lf 7181492323) (lf 3309867)) (node (lf 97867944738979) (lf 9371810785588483047582) (lf 139104127639781) (lf 3457393))) (node (node (lf 11275468937) (lf 4228243495) (lf 5704933395) (lf 7986798647)) (node (lf 30238650327059) (lf 103366442500244) (lf 68725718556749) (lf 1157564758318907584)) (node (lf 1302559) (lf 12685107357) (lf 108203214782563847118798886) (lf 3522875)) (node (lf 10847144907794660253730) (lf 106115691421857) (lf 9298226494919463764140) (lf 3506557))) (node (node (lf 1433745) (lf 35737416605737) (lf 117112082825364) (lf 8255266875)) (node (lf 2214797321) (lf 9076653869361651925142) (lf 139103053717709) (lf 3195149)) (node (lf 14966841503) (lf 35738356244511) (lf 7584161833) (lf 3473749)) (node (lf 57727649128487) (lf 5704818693) (lf 140203773485287) (lf 1277980))) (node (node (lf 7674638256168252833928) (lf 132504104607919) (lf 5839167513) (lf 114852565098911132447113276)) (node (lf 50029725442067) (lf 12953526425) (lf 1144036915530088606) (lf 3326235)) (node (lf 123705863954585) (lf 106115691405471) (lf 68726792478821) (lf 3424613)) (node (lf 58827831894059) (lf 181426532859980) (lf 9445818464107209818288) (lf 138550948364346)))) (node (node (node (lf 2483134469) (lf 90673421238059478307651596) (lf 62128917192781) (lf 2056403)) (node (lf 117108257235091) (lf 1499315) (lf 14967070875) (lf 9445881518900173848766)) (node (lf 51129237020685) (lf 35738222026781) (lf 107598678076773038304280644) (lf 3457325)) (node (lf 24741763391493) (lf 35738356228145) (lf 132507057823949) (lf 3391859))) (node (node (lf 24740957921293) (lf 12819243183) (lf 14698586323) (lf 17114783927)) (node (lf 100615582834835) (lf 1499191) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 2080595991) (lf 139100906021021) (lf 130857387475110) (lf 3440961)) (node (lf 100617059377319) (lf 106115557171361) (lf 69826572574823) (lf 3408255))) (node (node (lf 5435957261) (lf 62126769446957) (lf 5839151127) (lf 16980598971)) (node (lf 101715094462613) (lf 1515577) (lf 1826911) (lf 3260687)) (node (lf 35736342749213) (lf 69823350956087) (lf 7449960491) (lf 3359067)) (node (lf 89464347826477860678582280) (lf 55530505150469) (lf 1144045712696983726) (lf 126455112319016))) (node (node (lf 3422773267) (lf 106114751766673) (lf 794709) (lf 1153060609606779068)) (node (lf 102815008792731) (lf 1531963) (lf 123710025212065) (lf 3178785)) (node (lf 123708011454621) (lf 140200686117047) (lf 62129722662989) (lf 3359079)) (node (lf 102816082665643) (lf 15705260236) (lf 1007733) (lf 138552693194836)))) (node (node (node (lf 1122313) (lf 1062946280693907596) (lf 62128917192721) (lf 8389566565)) (node (lf 117108525703317) (lf 12550856883) (lf 1810525) (lf 141304358904033)) (node (lf 85837127663780156267462668) (lf 68723570860061) (lf 107598678076773038304034852) (lf 3408183)) (node (lf 10773096719422698307588) (lf 96716463925156082222497824) (lf 132507057627309) (lf 3449251))) (node (node (lf 9887797121270329483268) (lf 16040452267) (lf 14698569875) (lf 2056315)) (node (lf 118209782161559) (lf 93696104703966975552176150) (lf 139103053766869) (lf 3350935)) (node (lf 10805829783) (lf 139101174472877) (lf 7047274597) (lf 3547567)) (node (lf 127005338427555) (lf 9445602264933595545776) (lf 69826438291503) (lf 3539327))) (node (node (lf 11879456909) (lf 62125695639569) (lf 1108007568553951430) (lf 16846250171)) (node (lf 720660063086346376) (lf 35737953443865) (lf 12913153249393756520478) (lf 3490065)) (node (lf 35736342732817) (lf 34638576148511) (lf 15906726059) (lf 3277151)) (node (lf 101166882300070) (lf 15302492357) (lf 13577312605488242360368) (lf 100067101294636))) (node (node (lf 10403111059) (lf 132504104607913) (lf 1794139) (lf 69827243663455)) (node (lf 120409073868947) (lf 94905178124558541550600218) (lf 1013431976714698912) (lf 3309863)) (node (lf 123708011454609) (lf 105015911309471) (lf 62129722466349) (lf 3211631)) (node (lf 129205167038635) (lf 14027432133) (lf 974947) (lf 1835104)))) (node (node (node (lf 1677860873) (lf 3288719399) (lf 131955422757008) (lf 8523800679)) (node (lf 1237015) (lf 12550824083) (lf 68725718605853) (lf 141304224686273)) (node (lf 8117288054694580748428) (lf 68723570745373) (lf 1876164) (lf 3359035)) (node (lf 56628540153895) (lf 11806208975238511067168) (lf 139104127393965) (lf 3391869))) (node (node (lf 112161730035853) (lf 1450033) (lf 117112149942421) (lf 8389615675)) (node (lf 963857191877664914) (lf 105015777091735) (lf 123709890928797) (lf 3514795)) (node (lf 12819095707) (lf 9298023808194401632412) (lf 7047274537) (lf 3260747)) (node (lf 1035923583082487970) (lf 9445602263833815416992) (lf 132507192090799) (lf 1245208))) (node (node (lf 14026940553) (lf 106114751783085) (lf 1108007568553853078) (lf 14020088513050675347548)) (node (lf 828750302635262088) (lf 106115288719529) (lf 123710025162911) (lf 3227927)) (node (lf 53330676293649) (lf 69823216672815) (lf 1941613) (lf 3514795)) (node (lf 1400875) (lf 1884359) (lf 132507192107185) (lf 102266795671606))) (node (node (lf 1220629) (lf 8855301943827497320592) (lf 6107586587) (lf 14093884496544902398014)) (node (lf 18143888236557) (lf 7010609527555859234970) (lf 1153045214430625952) (lf 3424553)) (node (lf 2886000675) (lf 140200551833775) (lf 68726792233005) (lf 3342703)) (node (lf 1053937981860438178) (lf 14832738501) (lf 1007667) (lf 131956831289446))))) (node (node (node (node (lf 1335443) (lf 59926403964965) (lf 1712209) (lf 2056439)) (node (lf 46731190509573) (lf 3691405331) (lf 14832853147) (lf 9445881521099734106302)) (node (lf 33537319477269) (lf 9224227823600260169882) (lf 13060772241828668530722) (lf 3326251)) (node (lf 24741763391523) (lf 9371806279240076607646) (lf 130307900350637) (lf 3482023))) (node (node (lf 11275534473) (lf 7449468967) (lf 6107619411) (lf 7986667575)) (node (lf 47832446984211) (lf 12349489300) (lf 51132995575837) (lf 1157563658807279808)) (node (lf 2214846491) (lf 16980091067) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 96218610196643) (lf 106115691389089) (lf 1957999) (lf 3539325))) (node (node (lf 1433759) (lf 26941055115281) (lf 990909030104334484) (lf 17114833147)) (node (lf 84626873552489231146975240) (lf 9076626847213796245654) (lf 139103053717661) (lf 3162383)) (node (lf 8191210140627843104918) (lf 69823350956091) (lf 1925227) (lf 3490133)) (node (lf 89464347826477860678582308) (lf 6778560517) (lf 140203773452463) (lf 100066832859176))) (node (node (lf 1204243) (lf 106114751766697) (lf 794711) (lf 14020088509751603462204)) (node (lf 50031738724379) (lf 12416524441) (lf 1843297) (lf 3391773)) (node (lf 123708011454623) (lf 140200686117051) (lf 59930565189677) (lf 3457381)) (node (lf 10994736874783114616866) (lf 1794253) (lf 1153054011731607728) (lf 117660629778496)))) (node (node (node (lf 4630618117) (lf 90673421238059478307602444) (lf 53331750395921) (lf 2056371)) (node (lf 10537312403) (lf 1532083) (lf 14698569883) (lf 9408965512754617893054)) (node (lf 85835946946058649289785356) (lf 68723839311931) (lf 107598678076773038304280612) (lf 3522861)) (node (lf 55528357437477) (lf 35738356228129) (lf 132507057823917) (lf 3424627))) (node (node (lf 24740957888517) (lf 16040468655) (lf 14295916691) (lf 16577781975)) (node (lf 118207768879251) (lf 93694038668630720082395158) (lf 123709890978005) (lf 3252619)) (node (lf 6375596059) (lf 12953559213) (lf 135255433986214) (lf 3473729)) (node (lf 127005338443943) (lf 141300197728417) (lf 62129856897071) (lf 3441023))) (node (node (lf 2214731785) (lf 62125695672337) (lf 6376054807) (lf 17114816747)) (node (lf 88520954929289) (lf 35737953558569) (lf 69825498701911) (lf 3293455)) (node (lf 35736342749209) (lf 69823350956079) (lf 109412288176133265261609002) (lf 3490139)) (node (lf 89464347826477860678565896) (lf 55531042021381) (lf 1974385) (lf 131952670539816))) (node (node (lf 82814444134824463330082835) (lf 132504104607917) (lf 6510256153) (lf 1139548160517701820)) (node (lf 102814874558611) (lf 94902964506261946789871642) (lf 123710025113761) (lf 3309861)) (node (lf 106113677861009) (lf 140200686117039) (lf 62129722662957) (lf 3424615)) (node (lf 129204361732267) (lf 1679437) (lf 958563) (lf 131955757547606)))) (node (node (node (lf 22541666164741) (lf 8707709976289488486540) (lf 132506252353741) (lf 8389566549)) (node (lf 14295441557) (lf 12282388643) (lf 68725987057755) (lf 141304358904001)) (node (lf 85837127663781805736230924) (lf 35738221912093) (lf 15839568068) (lf 3424567)) (node (lf 1368103) (lf 11806208975238779568176) (lf 139104127590605) (lf 3187075))) (node (node (lf 95118293082253) (lf 12819226791) (lf 1744981) (lf 8523849851)) (node (lf 118209782145171) (lf 93696104730989123407757334) (lf 121510733455517) (lf 3391749)) (node (lf 12819112095) (lf 12684992669) (lf 57731273498665) (lf 3162443)) (node (lf 127005875298467) (lf 9445602264933595545760) (lf 13503521126143666995246) (lf 105563317338136))) (node (node (lf 14026940557) (lf 62126769446929) (lf 999917328870719638) (lf 16846119099)) (node (lf 828750302635278484) (lf 12953526455) (lf 123710025195735) (lf 3358995)) (node (lf 53330676293661) (lf 69823216705591) (lf 16040943787) (lf 3318163)) (node (lf 96768366002312) (lf 1630279) (lf 13577312604388730732592) (lf 102266124582956))) (node (node (lf 12013723795) (lf 132503030800529) (lf 6241869907) (lf 69826438225983)) (node (lf 981871590655615122) (lf 105016045559979) (lf 1153045214564941984) (lf 3326247)) (node (lf 7084274890716363292816) (lf 140200551866551) (lf 68726792429645) (lf 3244399)) (node (lf 129204361715875) (lf 14832771277) (lf 974899) (lf 126459138850916)))) (node (node (node (lf 2751668233) (lf 7449485359) (lf 1728595) (lf 8523800663)) (node (lf 30238247673875) (lf 12685090995) (lf 68725987057749) (lf 141304224555201)) (node (lf 8117414157133615939732) (lf 12953559227) (lf 15839568068) (lf 3391803)) (node (lf 56628540137507) (lf 11806208974138999439392) (lf 9298240007368016167116) (lf 3416479))) (node (node (lf 253969) (lf 35737416622125) (lf 121510330671253) (lf 8523833451)) (node (lf 963870386419859607) (lf 105015642742935) (lf 139103322218701) (lf 3522821)) (node (lf 14966579355) (lf 1564735) (lf 7584161893) (lf 3342667)) (node (lf 1035927981531660455) (lf 1613893) (lf 140203907735783) (lf 138548666662936))) (node (node (lf 11879587985) (lf 132503030849709) (lf 9076798001593970114710) (lf 14020088513050675347516)) (node (lf 1269787) (lf 106115288719513) (lf 140202833862815) (lf 3277079)) (node (lf 87046200935750735069642768) (lf 69823216672799) (lf 62129722712165) (lf 3228003)) (node (lf 32438747504683) (lf 5436383241) (lf 132507057660081) (lf 1490998))) (node (node (lf 46730922074131) (lf 8855301943827497287824) (lf 104576584825608357357961242) (lf 14093884496544365527102)) (node (lf 33537319477275) (lf 9224227824150620029098) (lf 6913040483) (lf 3457321)) (node (lf 6644097059) (lf 140200551833759) (lf 132507057873125) (lf 3375473)) (node (lf 1053944579064430763) (lf 15906480325) (lf 811091) (lf 1884262))))) (node (node (node (node (lf 1327250) (lf 59926672416805) (lf 7583965261) (lf 2023635)) (node (lf 86321931657363) (lf 3959840803) (lf 14967070931) (lf 9445881521099733975230)) (node (lf 51129505521677) (lf 1548349) (lf 1876069) (lf 3391789)) (node (lf 55528088969251) (lf 1581121) (lf 139104127639725) (lf 3539313))) (node (node (lf 1155085) (lf 11879702699) (lf 5839151123) (lf 17114783975)) (node (lf 47832447049751) (lf 12617924756) (lf 68725718556701) (lf 3187075)) (node (lf 4228128799) (lf 103916399599773) (lf 135255904018630) (lf 3375425)) (node (lf 100616656707747) (lf 141300197744825) (lf 69826572574827) (lf 3359103))) (node (node (lf 11678236816) (lf 62125695672361) (lf 120960574849172) (lf 16980599019)) (node (lf 88520954929301) (lf 9076653869361651826838) (lf 9298167940976811278492) (lf 3211535)) (node (lf 1318945) (lf 35738356211759) (lf 7315742763) (lf 3473751)) (node (lf 89464347790445215167578120) (lf 55531042086981) (lf 1080995317913796782) (lf 105564391079976))) (node (node (lf 1812111379) (lf 97318390276241) (lf 6510272537) (lf 1153060609606910172)) (node (lf 10404368998033204142098) (lf 106115288604825) (lf 12986944728738600452128) (lf 3522845)) (node (lf 88521223381137) (lf 106115691372719) (lf 68726792478765) (lf 3506533)) (node (lf 10994736881380318601250) (lf 1925325) (lf 1153054011597390000) (lf 1572928)))) (node (node (node (lf 4630814725) (lf 846773498580123788) (lf 7584096337) (lf 1728691)) (node (lf 14295408787) (lf 1466531) (lf 16846119067) (lf 141304359002353)) (node (lf 85837127537679366701088780) (lf 33539064438813) (lf 107598382910851810972958756) (lf 3178801)) (node (lf 55528088969221) (lf 35738356162593) (lf 139104396091597) (lf 3539315))) (node (node (lf 42334217805837) (lf 11745452199) (lf 14698602707) (lf 16577781943)) (node (lf 100615985504407) (lf 93696104730989123407855654) (lf 139103322218715) (lf 3285391)) (node (lf 6375596055) (lf 12953559197) (lf 1108016365720617126) (lf 3506497)) (node (lf 127005875314855) (lf 106115288670369) (lf 69826572574767) (lf 3473791))) (node (node (lf 82209907429036952849055752) (lf 35737416572945) (lf 52232641372183) (lf 17114816731)) (node (lf 88520954912905) (lf 35737953558553) (lf 69825364451415) (lf 3326223)) (node (lf 53330676293663) (lf 69823350956063) (lf 16040960235) (lf 3277149)) (node (lf 97318121824393) (lf 125908377247941) (lf 13577312605488510992432) (lf 1376296))) (node (node (lf 10134659219) (lf 132503030833297) (lf 696345) (lf 1153060608667254972)) (node (lf 120409073885339) (lf 94905178124558541550665770) (lf 123709890896033) (lf 3211559)) (node (lf 123705863905425) (lf 140200686117023) (lf 68727060930637) (lf 3457383)) (node (lf 102815948431523) (lf 5167947789) (lf 958515) (lf 1753174)))) (node (node (node (lf 1677795333) (lf 1062952877763674252) (lf 132506252353681) (lf 7852564565)) (node (lf 14295474325) (lf 12282388627) (lf 68725718605909) (lf 141304358772929)) (node (lf 121506572230805) (lf 68723839311917) (lf 1933541) (lf 3473719)) (node (lf 30239321546787) (lf 11806208975238779568160) (lf 139104127590573) (lf 3219847))) (node (node (lf 112711552966797) (lf 16040452263) (lf 102762974726246480931749908) (lf 8389615723)) (node (lf 118209782210711) (lf 93696104730988573316399126) (lf 123709890928845) (lf 3482023)) (node (lf 14966595743) (lf 16980091053) (lf 7584161895) (lf 3195211)) (node (lf 127005875364007) (lf 9445602264933595480224) (lf 132507192090855) (lf 123155503644696))) (node (node (lf 10805715081) (lf 91882494582086001678942224) (lf 1108007568553951382) (lf 9372081034554964132026)) (node (lf 828746454143238280) (lf 12416639145) (lf 140202833862875) (lf 3424531)) (node (lf 35736342700049) (lf 69823216705583) (lf 16846250155) (lf 3342687)) (node (lf 101166412513416) (lf 6912925767) (lf 141303419363565) (lf 1409068))) (node (node (lf 14161207443) (lf 132504104607889) (lf 6241869851) (lf 14093884496544902529118)) (node (lf 981886983952621714) (lf 105016045559963) (lf 9445746397716005126304) (lf 3375401)) (node (lf 1335331) (lf 140200551866543) (lf 68726792429613) (lf 3285391)) (node (lf 129205167022243) (lf 15906513101) (lf 1007715) (lf 131956697071716)))) (node (node (node (lf 92919001391241) (lf 3154468903) (lf 5839167571) (lf 8523800631)) (node (lf 30238650343447) (lf 12685041813) (lf 68725987057741) (lf 141303419248833)) (node (lf 8117414157133615939724) (lf 106115557187757) (lf 1892455) (lf 3440955)) (node (lf 56628540203047) (lf 106115691421881) (lf 8855504637150434525356) (lf 3441021))) (node (node (lf 148437157003280) (lf 35737416622121) (lf 120960574963908) (lf 8523833435)) (node (lf 963870386419851410) (lf 7010591510958326464662) (lf 123709890863261) (lf 3547567)) (node (lf 12819095703) (lf 35738356244535) (lf 62129454227497) (lf 3391829)) (node (lf 1384489) (lf 6778626117) (lf 132507192058031) (lf 94568469331996))) (node (node (lf 14027071633) (lf 106114751783081) (lf 6510272597) (lf 14020088513050675216444)) (node (lf 32437673631771) (lf 101717107875993) (lf 140202699612375) (lf 3424537)) (node (lf 88521357631641) (lf 106115691405495) (lf 68727060930667) (lf 3375461)) (node (lf 32438613270563) (lf 876621) (lf 1153054011731837136) (lf 138550679928886))) (node (node (lf 46731190509587) (lf 1466419) (lf 14967087323) (lf 14093884494345342271550)) (node (lf 15944730714125) (lf 9224227824150620029082) (lf 7181475939) (lf 3522857)) (node (lf 11476983971) (lf 7084410014100092207262) (lf 139104396091627) (lf 3408241)) (node (lf 1417261) (lf 13758931085) (lf 811059) (lf 1966192))))) (node (node (node (node (lf 2483101701) (lf 90673421238059478307651620) (lf 5436448785) (lf 2023603)) (node (lf 10268876947) (lf 3959840787) (lf 16846151899) (lf 9445881521099197104318)) (node (lf 51131384602653) (lf 35738222026797) (lf 59930162274341) (lf 3440941)) (node (lf 55528357404707) (lf 35738356260921) (lf 139104396091621) (lf 3359091))) (node (node (lf 24740152582149) (lf 11879702695) (lf 14430150867) (lf 17114783959)) (node (lf 10256777031044749778962) (lf 12617973908) (lf 68725718491165) (lf 3195139)) (node (lf 6375612447) (lf 139100906021037) (lf 135255904018598) (lf 3408193)) (node (lf 127004935774371) (lf 141300197744817) (lf 62129856929839) (lf 3383707))) (node (node (lf 1187857) (lf 35737416605713) (lf 1761367) (lf 16980599003)) (node (lf 84122774184073) (lf 9076653868811560468630) (lf 9298154428528259072156) (lf 3244303)) (node (lf 18144022470681) (lf 35738356211743) (lf 7449960547) (lf 3539287)) (node (lf 89464347826474012186542088) (lf 46734412128261) (lf 1144046262788374702) (lf 125355600674856))) (node (node (lf 1812127763) (lf 132503030833321) (lf 712729) (lf 1153060609606910140)) (node (lf 10404369013426501148690) (lf 864792845495894168) (lf 123710025212113) (lf 3359007)) (node (lf 123705863938201) (lf 106115691372703) (lf 68727060930661) (lf 3539301)) (node (lf 96218878664867) (lf 1925339) (lf 974965) (lf 1736788)))) (node (node (node (lf 78582687194285503361908741) (lf 1062952877965025450) (lf 7583965201) (lf 137455463973042)) (node (lf 10537345173) (lf 1466515) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 55528357404677) (lf 35738222010417) (lf 139104396091565) (lf 3252619))) (node (node (lf 9887797112474236461060) (lf 12819226795) (lf 14430134419) (lf 16577650871)) (node (lf 118208171548823) (lf 93696104730989123407855638) (lf 123709890977949) (lf 3293443)) (node (lf 86441664369572614550798358) (lf 16980123837) (lf 62129454243941) (lf 3522881)) (node (lf 100617059360931) (lf 7121298999747529801888) (lf 69826438324327) (lf 3506559))) (node (node (lf 10805715085) (lf 62126769446953) (lf 103367511432038389123694614) (lf 17114816699)) (node (lf 101715094446217) (lf 31339772715033) (lf 69825364418591) (lf 3457297)) (node (lf 35736342732825) (lf 34638576148527) (lf 16846266603) (lf 3211615)) (node (lf 828759099802173576) (lf 14228750533) (lf 111225344864161882050265136) (lf 139649252048936))) (node (node (lf 10403094675) (lf 106114751733905) (lf 794649) (lf 2089087)) (node (lf 120409073901723) (lf 94905178124558541550665754) (lf 1153045214564942032) (lf 3227943)) (node (lf 123708011454617) (lf 105015911309487) (lf 68727060930605) (lf 3539307)) (node (lf 129204227498147) (lf 7315628109) (lf 1007735) (lf 139652339056726)))) (node (node (node (lf 2751537157) (lf 1062952877965025420) (lf 123159329734800) (lf 2023543)) (node (lf 954848893111279762) (lf 12550824099) (lf 51133398294557) (lf 141304224686305)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 15839568068) (lf 3522871)) (node (lf 30239724216359) (lf 11806208975238779502624) (lf 130307497500845) (lf 3375485))) (node (node (lf 112160656195725) (lf 16040583343) (lf 121510330785989) (lf 8389615707)) (node (lf 819742003801809042) (lf 105015777091751) (lf 139103322218709) (lf 3490053)) (node (lf 10671579287) (lf 16980091037) (lf 62129454243881) (lf 3244363)) (node (lf 819750800968704162) (lf 9445602264933327044768) (lf 140203907735787) (lf 131951596797976))) (node (node (lf 11879456905) (lf 97318524526761) (lf 1108003719927611542) (lf 2072701)) (node (lf 828750302635278472) (lf 12416639129) (lf 140202833862871) (lf 3211543)) (node (lf 53330676293657) (lf 69823216705567) (lf 1126030764565946538) (lf 3490145)) (node (lf 101166882300040) (lf 1753287) (lf 132507192107217) (lf 138550008840236))) (node (node (lf 7748434236364146507923) (lf 8855234388183685070992) (lf 6376087579) (lf 14093884496544902529086)) (node (lf 1286173) (lf 103916399583387) (lf 1153045214564843680) (lf 3408169)) (node (lf 2885984291) (lf 140200551866527) (lf 59930162339885) (lf 3309935)) (node (lf 837765199746654370) (lf 14027432077) (lf 1007699) (lf 1867876)))) (node (node (node (lf 10201727113) (lf 7449468971) (lf 6107603027) (lf 7986798679)) (node (lf 47832447000599) (lf 12617973938) (lf 68725987057693) (lf 1157564759124345024)) (node (lf 8117414157133615890572) (lf 12685107373) (lf 108203214782563847118798918) (lf 3473723)) (node (lf 10846928735012546469922) (lf 106115691421873) (lf 9298240007368015970476) (lf 3473789))) (node (node (lf 1302673) (lf 62126769446959) (lf 120960574963860) (lf 8523833403)) (node (lf 1253401) (lf 9076653869361651925158) (lf 139103322218653) (lf 3178765)) (node (lf 14966579351) (lf 35738356244527) (lf 7047258153) (lf 3424597)) (node (lf 26940786663461) (lf 6778691653) (lf 140203907735727) (lf 102265050841116))) (node (node (lf 14027202705) (lf 132503030849705) (lf 712789) (lf 14020088513050138345532)) (node (lf 32437539397651) (lf 12953526441) (lf 1144037465621479582) (lf 3277083)) (node (lf 106113677910169) (lf 106115691405487) (lf 62129722712109) (lf 3391845)) (node (lf 58827831877675) (lf 876635) (lf 1153054011731837104) (lf 1523770))) (node (node (lf 15944596496389) (lf 3959873587) (lf 14832853203) (lf 140203773386943)) (node (lf 51129237069845) (lf 9224227824150619963546) (lf 6778806307) (lf 3195179)) (node (lf 12013854883) (lf 9371810785588751483038) (lf 132507057873069) (lf 3441009)) (node (lf 26941055131685) (lf 15906611405) (lf 679987) (lf 2064508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c19e82490725 0x200e3ef87d50ffa 0x16ae0ce85ab0a41 0xb2c29085fd0559) (w 0xcac14f48058332 0x1b0c3c9870c900f 0x196a12ac03d04aa 0x156428a470d8c72)) (q (w 0x202e19786669013 0x1cda406c4b70cc9 0x41f086a90f1e 0x204603c82a4901f) (w 0x204e01f804106f9 0x1cf240ac5870a29 0x13041f4473d8f36 0x1af439748178962))) (q (q (w 0x20663c187628e5f 0x1aa600086ab0d51 0xf435387950d89 0x37c06e86ab8002) (w 0x206e089810f0056 0xa8a40ec7910e51 0x1e9c387481f85ae 0xab4410c7250e1f)) (q (w 0xb2c12081990722 0x1e9c3b448238c42 0x209e144860e904b 0xb5c414c0930545) (w 0x23c151482b8512 0x1e663cd8798905b 0x1e6c393482f8e4e 0x20ce41783949063)))) (q (q (q (w 0x145235cc6b90e85 0x8041c947438b16 0x1b3241ac2ed0cb6 0xa92366c03d0d62) (w 0x1e1c3004837812a 0x20ee252865c9073 0x226044842b087d 0x1e1c41ec7a70f2d)) (q (w 0x11423c3c6010cba 0x1e9c392483f884e 0x210e40485cc9083 0x1eac389c7910e25) (w 0x211e0a7839a908b 0x1c609b8071016d 0xa7a424c6490c1d 0x1e443d5484b8512))) (q (q (w 0x1e9c3d2476b8ed6 0x1c5e35e8716909b 0xa7a3d2c8410f49 0x19da420c2890646) (w 0x21343bd484f8f4a 0x19d62e6867510a3 0x1d5a429c7990ef9 0x20bc1cd47578eb2)) (q (w 0x215e25b843e90ab 0x2166046828f0545 0x10fa42dc6430ccd 0x160c28a485d8972) (w 0xe5441082ae90bf 0xb0c09e80b890c3 0x1e5439a4863857e 0x219601e83e10d8a))))) (q (q (q (q (w 0x1dea433c3530cf1 0xa3414f48698f4e 0x21b6322860e90d7 0xa92437c70f0de9) (w 0xcf44114871851a 0x21ce3d283969047 0x1f32427c84f0725 0xb8c3e2487585c6)) (q (w 0x1e443b0487785c2 0x1da383c7070ec3 0xa2c14f48798856 0x1bfe3ca86fe90f7) (w 0x21e2418c8310ebd 0x1e6c3824879811a 0x135c31384548e0b 0x21fe322881690fb))) (q (q (w 0x199a440c429087d 0x1c1c288458f8b1e 0x1d7a383c5750416 0x220e3be875f8f36) (w 0x112442c5d30a22 0x1e0c384488784ba 0x1b92444c79f0e13 0xd9415e46bd8d7a)) (q (w 0x222e09980448dcb 0xa4c15e488d8452 0x181c162488f834a 0x6a43728365058b) (w 0x1d8c3c187408dcb 0x224e1b080449123 0x8341078401006d 0x69414982c2912b)))) (q (q (q (w 0x22663c1879e912f 0x222610588890cb5 0x196a44dc6390cb9 0x20a244ec6330aea) (w 0x190c332489f85c6 0x228e19a829e9143 0x22961fd83f90cc9 0x229e314837b0581)) (q (w 0x13bc27c813502e5 0x1b8e3cd86e29153 0x83a455c3350549 0x6a402248ad83da) (w 0x22c61ae82c0915f 0x1e5a3b4c8690ed1 0x22ce33c8869909a 0x191445ac64707d1))) (q (q (w 0x22e604a82a2916f 0x19e212bc2570089 0xd7c44948bb8996 0x1ac6358873a86bf) (w 0x130c449c427087d 0x7b418048bd8122 0x135c3138684917f 0xddc02248c18d1e)) (q (w 0x18a4160437586ea 0x1f8618387e09187 0xbf2462c36f05f5 0xcf417748c7863e) (w 0x1cd41f048c984fe 0x23160f488c49197 0x114074837105f9 0x17e432e48c5918a)))))) (q (q (q (q (q (w 0x18741a982ae919b 0x1cfe3c8873e919f 0x23462f985f90cf1 0x19ea469c63f05d9) (w 0x201233dc67d0bde 0x18741a485a90a6e 0x15f42c688b48cfb 0x196a402c66d0cd2)) (q (w 0x66c35548b58c66 0xabc15680a3033a 0x1a9439983e091ab 0x16c11580448d4b) (w 0x9d413080448e67 0x236612f804491af 0x1c6246dc70f0f2d 0xd241c9483d907a))) (q (q (w 0x237e056804491bb 0x1772470c5b50a49 0x110a471c5b70afa 0xf3421e48e58852) (w 0x23a618d887a91cf 0xb941db48eb85c2 0x3ca476c16b04de 0x2392037c06f0906)) (q (w 0x4dc07948e58962 0x23be17d82f90ca6 0x213e2fc85f3109d 0x23c629981990385) (w 0x196a44ec6111139 0xe4a479c50b0bea 0xcf432d88f5905e 0x22cc32d48f78c72)))) (q (q (q (w 0x23e631c83530c3a 0x23ee124856f11ed 0x23f631081990559 0x85247fc0b10585) (w 0x142a480c32703e2 0x1b72481c6610bea 0xd3c1564905903a 0x1ab439c4907832e)) (q (w 0xe4a356c74d07c2 0x6240e54739860e 0x24260d282be8e9b 0x73a485c5930a29) (w 0x9c42f240cb8196 0x243e05882c0921b 0x24461df853b0a21 0x1bda489c4fb0a11))) (q (q (w 0x53c1ca49158ebe 0x1cde39b83e0922f 0x1be248bc309122d 0x190c400481d903a) (w 0x246e1fe851a9233 0xa7a48ec08f0549 0x1e4437c491f85be 0x207640e81ca8df3)) (q (w 0x1bea490c22503f5 0x1c4c47e46b58d6a 0x4ec07a46fb8e52 0x248e04982a08277) (w 0xf2492c093087d 0x1e4436e46c58d8a 0x18442b3865a8dbb 0x1d8e44c8762924f))))) (q (q (q (q (w 0x226613482590089 0xaba494c3d50a45 0x218a495c09f0c46 0x214c2e9492d834a) (w 0xefc489492f8cb6 0x23de18588f69227 0x24c604e809b0d55 0x9fc1c888211255)) (q (w 0x142a499c2cd067a 0x17e42fe86610ec6 0x180c15f49358c22 0x24e619682a6926f) (w 0xb0c16082331115 0x24ee258848e9117 0x142a49ec4c3087d 0x13ec29988f1122a))) (q (q (w 0xa2c18f82a4927f 0x23362f688cc9283 0xa9a39dc73b07c1 0x127c32e494385be) (w 0x7a4a3c639128b 0x137a066c055019a 0x137e22b8459085a 0x183a372c2d90dc9)) (q (w 0x16ec29249498c4a 0x18cc33c494b8c4a 0x253e0f68180929b 0x183a4a8c1ed0419) (w 0x26422a49538c5e 0x255e2dd852692ab 0x10342e949598c4a 0x1a24301868692b7)))) (q (q (q (w 0xde41bd80448d0f 0x1a26137888686f7 0x221e1b383650089 0xb0415f80ad115d) (w 0x25760558454915f 0x131a4afc2e50771 0x182c17c44c781ee 0x1dd436442f985fe)) (q (w 0x1b260c982ac85ff 0x11623bac6330cb9 0x1364229c4530c0a 0x18ac2934459815e) (w 0x1b0c3c986e892c3 0x133443246e9807a 0x5fc3074963899e 0x19440f882fa92cb))) (q (q (w 0x2c422949678522 0x18bc05a82c092d3 0xf84358870292d7 0x1e543b846b183c6) (w 0xf861f085b30e6a 0xbea0f7c1ef0301 0x7b417d47358ca2 0x9b412d80448ee3)) (q (w 0x9b63d3883884b7 0x223241cc0b30581 0x1e9c38c488d80b6 0x1c8639887208e33) (w 0x20e3c199038d 0xbfc01e46a78d4e 0x1be08a806e85ff 0x233a08ac28d1145))))))) (q (q (q (q (q (q (w 0xa3445548cf84fe 0x238e34688e292db 0x24ea480c5851201 0x18842d5493b8852) (w 0x244630a89108b57 0x23ea411c3071045 0x184438348fb862a 0x231614888c48e0f)) (q (w 0x206a457c2dd115d 0x187c46a481b861a 0x6357800091ab 0x3a357c6b3001d) (w 0x1aec00746b38d6e 0x1ade363803c801f 0xf235dc6c30079 0x1b44026403d8d96))) (q (q (w 0x136367804c8d87 0x1aa363c6d500d5 0x1b9c097406b8da6 0x1b2e3a5847a825f) (w 0x140a23dc74908f5 0x1dbc2a545038eb6 0x1b3e3c486008a97 0x1802368c78b0c01)) (q (w 0x1e9c03546018f1a 0x4be3d3812e80d7 0x1db223dc7a708f5 0x1e0c3c046d38f06) (w 0x1363c1804c8dab 0x1b0a359c7590d65 0x1d6436546c38eb2 0x1b9e3cd871a8d97)))) (q (q (q (w 0x1b3a357c79b0d5d 0x1e4436346cf8f36 0x1b463c886d08d8f 0x1bf2385c7310e15) (w 0x1cc400746fd8e62 0x1aee3c986ba801f 0x1a9a360c7950d81 0x1e5446546a78f2a)) (q (w 0x1b663c786d88e37 0x140a377c78f0ddd 0x1d4c00045038f1e 0xf63a9803c8003) (w 0x1bca370c7230dc1 0x1c8c38146f38e46 0x1c8e323893a8e07 0x2312398c27f1045))) (q (q (w 0x15fc1f44749864a 0x3c607880048e97 0x1407882990601 0x183422147538ca6) (w 0x1d6e30484408eb3 0x1d4c3b6c2970601 0xbe23a9c4830ca6 0x9a41af804501d2)) (q (w 0xbea12cc31d04b2 0x1dbe14883730c9e 0xdc6074837105f1 0x1e061ff83fb0885) (w 0x1e0e14c82970009 0x114c22a862b07b1 0x7b439a83e88f13 0x8fc2ae88648f17))))) (q (q (q (q (w 0x74c06781d08f1b 0x74e304843e819f 0x76c15685ef05d9 0xab23c7c27f032e) (w 0x62c0e547918c3a 0x1e5601f82768f27 0x1e6e18483130fa5 0x146428a83fb079d)) (q (w 0x1ef418387be8f4f 0x11a43da479b8f36 0x1ef612485d28f6b 0x174c3dfc6f90efd) (w 0x231612285d29047 0x1aaa465c1951261 0xd3c3c7493b83b6 0x1e3e0cb88ca869f))) (q (q (w 0xf0400b81890d5d 0x1ee200bc0830056 0x38c358418988da 0xab2465c1950d5f) (w 0x9fc16788cf0f1e 0xfa24b7c3530c3a 0x19b432286470b32 0x213433b49718cd2)) (q (w 0x1ce6120873892e7 0x183a4bac70f11f9 0x1c040f14977851a 0x102443249798002) (w 0x25ee04c88ce8813 0x16ca3ddc46d0f75 0x25f62a4803d0eee 0x124bfc56b1221)))) (q (q (q (w 0x211433b49818116 0x18740cb85ad055a 0x26162d2880e9307 0x82a4c3c60b0549) (w 0x1aa121c2430052 0x183a035c4210136 0x15040e54989885a 0xcbc334498b8036)) (q (w 0x14cc27d8522931b 0x19da4c7c6210332 0x22ea4c8c6190b52 0x1e944c848bb8c36) (w 0x18fc1a189938726 0x15ac2068884932b 0x18fc4c84885848a 0x266611981b8932f))) (q (q (w 0x173203ac0750c1d 0x1b405c48839106 0x26762a685c49337 0x22ea4cfc18b0a15) (w 0x143a4d0c63f0686 0xd3435b49a38ece 0xcdc33449a58696 0x26a61a18916934f)) (q (w 0x19aa4d5c1d90411 0x17324d6c6450b02 0xfc13d485190a2 0x186c3f649af8086) (w 0x26ce23687e69363 0x19d629b85a90ce9 0xcbc4dac2d3053d 0x26e61ab8678936f)))))) (q (q (q (q (q (w 0x26ee2d2855b0b99 0x156e2ad84fd0a15 0x235a4dec54112b5 0xd0c4cb49bf86ce) (w 0x14441e2871a9383 0x16b433b49c38ab6 0x19e24e2c63f06aa 0x26e24e3c125024e)) (q (w 0x19aa4dcc63f025a 0xcfc1c949c98b2a 0xa244da49cb847a 0x26de14489b6936b) (w 0x27360e185070b99 0xa94153828905cd 0x27461a18738939f 0x1aa436285a70e6d))) (q (q (w 0x1c0e445a78d4e 0x54c1ca40078386 0x165428d49d38612 0x6160c2850a93ab) (w 0xd6e1ad83590d89 0xe524ebc5870cc9 0x132433c49d982ae 0x270c2b4871a93b7)) (q (w 0xd44157455b8ab6 0x60c0ca81c286a3 0x4e009874c8307 0x1d361dc89bf0765) (w 0x13fc0c249bf85a6 0x270e13e82a4830b 0x2776250856d0cb1 0x230a4efc12905dd)))) (q (q (q (w 0x1ab425448c386d2 0x1ab62d286768953 0x23f24f0c3530ced 0x6cc29349e384fe) (w 0xd2c1c949e58c5a 0x55c1cd423d847a 0x16dc325868093cf 0x9fc04e835093d3)) (q (w 0xd4613f8906813b 0x20ea091c12305dd 0xe52483c6390622 0x1782091c3410246) (w 0x13244a645b98b72 0x27b627e899e93d7 0x10c6218828f0c1d 0xd4c47e8845132d))) (q (q (w 0x51c08749ef84fe 0xa34002414781ba 0x211a4f9c28f13e3 0xa241514847849e) (w 0xccc04582a493eb 0x15bc122892e8117 0x394370873a93ef 0x19c17682ef0a8a)) (q (w 0x15d44cf40e585de 0x9ac19583b88dc3 0x20643cf865a93f3 0x27f6370857513f7) (w 0x22d44ffc8530b99 0x215642a86629403 0x2502501c4d7107d 0x17b44ba4a058126))))) (q (q (q (q (w 0x62c478893f0dea 0xa0414186a692eb 0x9142b5893e940f 0xa540024a098316) (w 0x7d40c04a0b8526 0x108c212880e941b 0xa2416b82c2941f 0x27b62b189ec9423)) (q (w 0xafc16081b511bd 0x19da46fc2db110e 0xfe40e94a138bf2 0x1cc05e475b8eb6) (w 0x12d420984f880e7 0x285e1e8843c942b 0x2da50cc6d30e29 0x132427b4a1b8262))) (q (q (w 0x22c614888b0943b 0xa2c50fc31f053d 0x288e44185089443 0x7e2139c27311b1) (w 0xa5c3b841f982fa 0x7e611681f88ee3 0x236611982350d05 0x15bc1cb882f0cb5)) (q (w 0x1b543954a258492 0x28a6182829e944f 0x1e72515c14d0729 0x20741cd4a2d8da2) (w 0x2642648788903b 0x28c64f982a2945f 0xf42519c8a507a1 0xe4251ac43f07f2)))) (q (q (q (w 0x20841cc4a378e52 0xb544964a3991fa 0x109c307492d851a 0x247e197891e9477) (w 0x262a51ec24f11b9 0x25d251fc7670dfa 0x10cc3d349758482 0x290e32286669483)) (q (w 0x147a137c26f0771 0x15ac2e647698ed2 0x10342a085d0948b 0x236646c837c8ba3) (w 0x17942ee822b0b91 0x10262088408948f 0x1422208c4b1087d 0x18f44324a49877a))) (q (q (w 0x2936213843c9497 0x2492525c63b1495 0x1afc0174a4f884e 0x5044b546bb8d76) (w 0x114c22b84df0c1a 0x26442fa851e89bf 0x4fc03680b68a3f 0xb1a528c45708a2)) (q (w 0x294e149862d0366 0x20ca52ac3150725 0x28c252bc8b50692 0x8cc1bf4a598126) (w 0x29763cc88b494b7 0x24be2b3853b125d 0x297e2d685a510c9 0x2194530c6350cb5)))))))) (q (q (q (q (q (q (q (w 0x29823c6c23f0f1a 0x17d432c455d8aba 0x9340ac839a94c3 0x299631b865c94c7) (w 0x2142533c7990ded 0x30a534c9910b52 0x159c5114a6b80f2 0x214642886769447)) (q (w 0xaca536c09510b9 0x6da537c677108a 0x17f42914a718466 0x1d1438b86d30562) (w 0x148a3a2c6210e8e 0x17fc2fd82b11432 0x2de09f80b68a47 0x1aae0cb81950d55))) (q (q (w 0x27aa3a3c041003d 0x14bc53449eb909a 0x18d42b2865a94e7 0x21a6434867694eb) (w 0x198253bc4910cc1 0x17f42904a798bee 0x1a0a53dc8fd0332 0x16ec31286810282)) (q (w 0x135c348868094fb 0x2a061fe83ce94ff 0x742541c5b50a4d 0x1142542c27105be) (w 0x237a543c4d70c4e 0x126453248df8c5a 0x2a262fd850894cb 0x18d631a85610cb5)))) (q (q (q (w 0xbba545c333106d 0x100448d4a8d861a 0x193431389888803 0x8bc11981809237) (w 0x16342be83e89313 0x16042c983e8951f 0x109c25b8a169523 0xaf616282bc9527)) (q (w 0x103c42689630cf1 0x196c4978797080a 0x21442d285ad0c22 0x18cc30d85670a76) (w 0x186e14588c6858b 0x231e0e8805703a9 0x28043cb838912e5 0x18cc30c85a9116a))) (q (q (w 0x25ce01080d68713 0x2a5614981b30585 0xc2c47e88db0cb9 0x78435b4a9784fe) (w 0xd0c3f241e18e6e 0x2a66191832f0fbe 0x2a6e27d852f0a41 0x2a7613f83530569)) (q (w 0x241a54fc333054d 0x14bc28549078c26 0x18442b38aa189f6 0x2a9604680049547) (w 0xd4c4cb4aa7887e 0x2aae18a889c9553 0x2ab630885671401 0x29ce319856714e5))))) (q (q (q (q (w 0x19da557c3fb0bc9 0x2ac630c834b0b62 0xb0a559c56f1169 0x17a432f4ab5835a) (w 0x1b422145e98cc6 0xa4c484465f8856 0x159c4fd8aa28cc7 0x6a41bc82be9213)) (q (w 0x744463827886f3 0x28d651a844084f3 0x126c48987630bd1 0x18544894aa38c22) (w 0xb0c09e82be9227 0x2ade00f81d48587 0x2ae61de83c3101d 0x24a255dc8091169))) (q (q (w 0x2ada494c53109f6 0x2af60d28ab7918e 0x196a55fc1a70a4d 0x18342284ac18c22) (w 0x6a41b782be9587 0x25ac022436f8522 0xa4415f4ac5910e 0x14c42854ac786ba)) (q (w 0x109c3f64ac989f6 0xb444234acb8fce 0x35402a8020908f 0x2f406b4acd81a6) (w 0x28d2567c03f003a 0x1d8c3304ad18126 0x18e419e8a9695a7 0x2b562c28666952f)))) (q (q (q (w 0xc0256bc57b0a29 0x1c5c3004ad983e2 0x2b6e1fe80368c03 0x22a56ec5870a25) (w 0xa5c506408b851e 0x29fe3138a7e941b 0x2a721bcc62906f1 0x14c44894a9d8c3a)) (q (w 0x18d630886349227 0x2772035c28300d5 0x184437049dd8c26 0x251e18889468dc3) (w 0x1d2a3c5c2970f15 0xc496474b8b22 0x24263088908925b 0x28e24fec61113f9))) (q (q (w 0x186433a4a398596 0x29ee3108a7a8ceb 0x2a8a497c611125d 0xb2c54b4aa38a62) (w 0x22162a08884952f 0x1e322adc6150ab5 0x109c42b478d84a6 0x1ae03d806a90af)) (q (w 0x221203dc3151449 0x154418148858316 0x16d42ab4a258ca2 0x1e4a56fc1f10afe) (w 0xa5c4a747938a7e 0x2b8e46888fc95c3 0xcf4342864f0fbd 0x1be451b4ae58676)))))) (q (q (q (q (q (w 0x56e374815a946f 0xafc0c0822f06fd 0x124c43246e98586 0x18d445a865d0ae6) (w 0x14cc4fe4ae78c66 0x2bae145883695d3 0x10bc4ae4aed8642 0x2bbe2be866692bb)) (q (w 0x1db239ac5510e69 0xa2c152476d8ca2 0x15d40c5888895e3 0xfd42ef48898c22) (w 0xefc4424af38bc6 0x16a444148858c2a 0x194c3c188be9107 0xa82076c32501da))) (q (q (w 0xd4c3c847838516 0x1fc434887fc8f23 0x17bc32d48bf9002 0xffc3344af58bce) (w 0x159c2884af78cce 0x1f2c29787c895f3 0x14f43fc4afb8f8e 0x14dc3fa47f98a66)) (q (w 0x1fce57d87f90fe6 0xfa23fac59707d1 0xe022ccc5990b0a 0x194409c87491312) (w 0xfa41af83750eda 0xc9414b80350066 0x1fd2019c1ed01da 0x18cc45d43818b06)))) (q (q (q (w 0x1d261c082148b07 0x1f2c3e78a730f91 0x159c3ff47c78f8e 0x95a3e4c7f70ffa) (w 0x1f2e4a8825784ca 0x1e2a3fac1a715c1 0x3b419280350066 0xd614b8a8a8067)) (q (w 0xcc12cc2590419 0x8523fcc32503da 0x29ce19281ed0066 0xab2115c22b0b8d) (w 0x1eea2e3c5fd0be2 0x1eee3f48941011e 0x1eea08ec3ff0239 0x3b401a8a730b32))) (q (q (w 0x294c06482be806b 0x602064c62d0366 0x1eee14b81ed0366 0x250414f808f05cd) (w 0x1fe43fa8325052e 0x17cc15547bb8f76 0xadc14f42ab8566 0xa5c0c089890376)) (q (w 0x1f2c3c581ed064a 0xcc0f6876d01d2 0x1eec07683e9064a 0x6ec3b787c68567) (w 0x8340c089890472 0xade19d81ed052e 0x6ea3b6c08f054d 0x2414061478b844e))))) (q (q (q (q (w 0x8343c581808fd3 0xc940f68033052e 0xcc10647f9837a 0x1f1a529c32503da) (w 0xd24106823904b6 0x1f2c3e287c30f9e 0x1dc417c864f01d2 0x3b40f680330e92)) (q (w 0x1f0e3fc8035064a 0x85215bc325056d 0xacc3fc82b70b22 0x3b40f68749006a) (w 0xd63e183250066 0x1f2c10a80e90239 0x1f0c4a8888d006a 0xacc19281ed0066))) (q (q (w 0xc940f6803304b2 0x96c2c88212806b 0x84e4418aa0823b 0x9663fd85a91001) (w 0x186454d42b78b9a 0x20943fd88010fee 0x1ff415b82590ef6 0x8540c085590326)) (q (w 0x4743f98a530472 0xd43b783710f96 0xcc3a482b3052e 0x1eec19280ed03da) (w 0x2954417889c8067 0xb7c4354035862a 0x476373871081db 0x20bc45a425985da)))) (q (q (q (w 0x24ca15bc8dd0567 0xb544254371829e 0x1d2616f88e88b23 0xe5a3b7c62f107d) (w 0x9fc3c847bb849a 0x1f0e0cc82aa8f23 0x274a3e2c28b1239 0x18bc48747c7867a)) (q (w 0xa2416b82a08f97 0x1fce16b829e8f9f 0x27f23fcc289103d 0xa24514481f862a) (w 0x22760be81b69107 0x248a487c08f0f9d 0xc5c423491d85c2 0x294e19d87709453))) (q (q (w 0x24e604782e11271 0x17a2108c5590421 0xe4a539c56d094e 0xf142844a9b849e) (w 0x2b86199890e9543 0x2bee124856f1401 0x600086eb0321 0x6460ac82530735)) (q (w 0x21ea375c337121d 0x130c3ff487b8646 0x267a487c7e70f82 0xf3a4cfc56b0a7a) (w 0x179c4cf44018802 0x194456f45f18be2 0x121e243860e933f 0x12a2519ca330879))))))) (q (q (q (q (q (q (w 0x60400244a98ae6 0x2bf61dd844495bf 0x45c08f848301e9 0x17bc2f3894481eb) (w 0x15562aa8180822f 0x146a05bc0b708a1 0x38c4324437886e 0x279e12489e6928b)) (q (w 0x183a57fc68d13ad 0x218a580c64f0522 0x16ec53f48638366 0x2bdc25883e894ff) (w 0x165c28b4b038cd2 0xf341f44b05879a 0x2c262138826960f 0x1462585c42f0c1d))) (q (q (w 0x2c3e3268b0d960e 0x2c46321868f0d01 0x20e650588390009 0x1f02589cb070a25) (w 0x127c21f8b158122 0x27fc32d4b178922 0x7560d281d493ff 0x14aa457c37b115d)) (q (w 0xf5c4a54b198366 0x2c7625a83e89637 0x10d258fc05f0bbd 0x782448c5091122) (w 0x37c07180dd0d52 0x17bc2f982ef05da 0x5960b2804483c3 0x8fe1a2823f0725)))) (q (q (q (w 0x364057801d0089 0x17c20b45ef81a6 0x193426e868080bf 0x16242bd83e88be7) (w 0x1d2e3a587d49643 0x2c8e0b5815f0089 0x2c9632684dd0d15 0xfa2453c0ad114d)) (q (w 0x1da593c64b0c9a 0x26c4400407781d6 0x218e00188629363 0xb540d682890dd1) (w 0x3964ef80e49653 0x1e964e987a51341 0x26824efc0870009 0x1f543ef824110e6))) (q (q (w 0xc1454c83350646 0x26861e78adc90e7 0xf4254ac62d1529 0xfe44d043fd87fa) (w 0x2cae1a68a2a9343 0x2cb60a481510d6d 0xa9a597c24d1349 0x12c0ad4b318642)) (q (w 0xe54126815a8097 0xb5c4204b338726 0x2cd630a87f69083 0x14824ccc9991421) (w 0x592290c5f50ce2 0x277c151415d82ba 0x19c654c87fe82cb 0x1c7259bc257039d))))) (q (q (q (q (w 0x1544454b398da2 0x2c402ac0d501a6 0x11743f6488b8c5e 0x137a59ec7e71677) (w 0x147431780b107b2 0x137e16b87e71676 0x2cee27d85330dc1 0xb5c26f809313e9)) (q (w 0xe54597839a89bf 0x1fc2597c23d165a 0x168c33d44df89be 0x222c54a89de967f) (w 0x2d0616b82890162 0xa2416b8829167a 0x60226fc4df0ff6 0x137c3f84b4383b2))) (q (q (w 0x2656127899489bf 0x24f25a2c63f13b5 0x64c59b40918122 0x21c05480d4927b) (w 0x1ba4179818081ab 0x28e25a3c1a50cc6 0x27cc1524b499386 0x1de21780769697)) (q (w 0x2d3617f824d000d 0x1f6259acb350fcd 0x2b8a3ecc3490686 0x1c94571c70f109a) (w 0x2d461e5850e969f 0x125a9ca070559 0x28c3554b558066 0x1a9a051c2ad055e)))) (q (q (q (w 0x29c36b86db169a 0xa04141812d0b62 0x23f457187c314f6 0x209438783490332) (w 0x1b5e14588488b63 0xa9a36dc24114a9 0x2ac03b4849866e 0x2cc60478b3080ef)) (q (w 0x1f6a03bc29900ed 0x2d5e3f28b4d8596 0x23c4244b598f9a 0x1e8c39786da9093) (w 0x1ff41858a3c96b7 0x28f64a087430fbe 0xd4446e824d15cd 0x2d4a573c6110616))) (q (q (w 0x1aae041807d0d56 0x1dd25a9c7430fa9 0x184c419c3171066 0xfe61fc83ce96bb) (w 0x2d7e12083130725 0x2d8612681510731 0x1da5b1c8210f21 0x181c5614077810a)) (q (w 0xca619487c4810b 0x9f43068955055d 0x25b4045800484fb 0x2d42561c7d512ab) (w 0x11a43f34b51831a 0x1f7c03b8b5496cb 0x1b6c32e87d50616 0x1ec43d4872f0f32)))))) (q (q (q (q (q (w 0x2a3c35040778ffe 0xab25aac66b0d43 0x6643c84a139426 0x10bc055878896cf) (w 0x3ac56c83e896d3 0x1b4c33e42998532 0x19ec3d887ad0e2e 0x264233ec3490b52)) (q (w 0x1b4c0cc85370a42 0x148638987ab0e2a 0x18fc3c888450cf1 0x211605784528da7) (w 0x2644290876b14f5 0x29a3b5c5a90a6e 0x17e447e4a7b8506 0x3ca290c5210ed6))) (q (q (w 0x2d8c4e941398272 0x107421080a68ed7 0x19e431e8a5e95b3 0x292c33b4b638cf6) (w 0x12c45834b6b94be 0x2dbe19187de96db 0x2d2612087311692 0x1f54502876b0fbd)) (q (w 0xd245ab81991692 0x1f040a980930fb6 0x21344ed827c8ed7 0x18fc4e987250e1e) (w 0x18ac43686d70fbe 0x10fc40b876b0ff6 0x1f6c3e083490126 0x137c5ab88bd084e)))) (q (q (q (w 0x1f4a13ec7cd16ca 0x177a3b5c7d70616 0xc8441b405f80be 0x24c2138a348bbf) (w 0x54c24f88328fa7 0x1dd45ad87d48faf 0xd2457583050666 0x1c3c4bd84549067)) (q (w 0x1dd43fd87970c56 0x20cc3ef830b152e 0x2c5c03b894d0992 0xd2431987d70f82) (w 0x1de21387db0ffe 0x21341578a2f1299 0x274c3e047d78e1e 0x1f544a08a8b0fbe))) (q (q (w 0x27cc3eb87250db6 0x1f6c1a487ff0126 0x137c5ab80770bda 0x1f3413e8b65084e) (w 0x9f61918af080ef 0x269a419c4df0fb5 0x130c304842916aa 0x1f52048c3370122)) (q (w 0x1f045ab8b5f140a 0x1de420586cc8987 0x102e20485b307c2 0x19a433584290d41) (w 0x65c20546a1887e 0x18f415782ad014a 0x19ec46884e50a86 0x213424888171176))))) (q (q (q (q (w 0x1cb438787570d42 0xd2432484c30e4a 0x24c26584df16ae 0x2443e0815310e6) (w 0x1e943ef84c3169e 0x1fb426580910f82 0x1dc5b284df16ae 0x2463e688330692)) (q (w 0x1f7c1858b2b15cd 0x24c51e87f7140a 0x102e1a486db0faa 0x130e0a983170729) (w 0x1cbc38b87990815 0xd242c187b10f52 0x2d5c3ed87ff0fda 0x137c03b80910f9a))) (q (q (w 0xfec2ce407796ca 0xbec09c83008123 0x19742d988688273 0x102e3198349152e) (w 0x19e203bc0770fc9 0x132e31f88cf145e 0x137e28685eb0a21 0x1fc2272c8cd11f9)) (q (w 0x148433e407780ee 0xada286c2cb0692 0x1844165824f0ace 0x14864ef82a6856f) (w 0x18f6171858390d6 0x14ec2b5840d0f79 0x19f63b687c08cf7 0xf4452646a185c6)))) (q (q (q (w 0x1db61718a308eaf 0x2d9403b87a58126 0x83c132803680ef 0x161419381f11202) (w 0x9962148410806f 0xc9e14780870545 0x16a4412884d0a3d 0x147e50388d48823)) (q (w 0xf1e1e380830869 0x1f5a03bc0770fe1 0x15d452b4585884e 0x1de03b88008f7b) (w 0x81a419c08f153d 0x268456e486983ca 0x1084136486d93ae 0x22ee2528b5c90e7))) (q (q (w 0x1e4a3dac0770f69 0xb5445148bd8482 0x6b41ec48d58512 0x1ed623687b49203) (w 0x20e24bdc0331301 0x86c53748398cc6 0x25ec3e049a18432 0x26043e0497b8faa)) (q (w 0x274e16887b89303 0x1ed633783850f69 0x1e6446982010cb5 0x212a4edc6330dce) (w 0x28843e84a2f8592 0xd241648a2f0fb2 0x28be18f87d48fa3 0x1f463e883430fbe))))))))) (q (q (q (q (q (q (q (q (w 0x1f663ec887b0fb9 0x1f764f6818503c9 0x1a439d85010f0d 0x1b34354842101c2) (w 0xb401487fb134a 0x43c0ba80c90056 0xcec03c89df0226 0x1af4144834d0696)) (q (w 0x18cc252865d0f46 0xe2c3e082a30c26 0xc841648289070e 0xce2034c7b90fa2) (w 0x7f41c28069105a 0xa243dc86570fa2 0x1a6164884b0592 0x1a603483490fb5))) (q (q (w 0x3860c5856b0425 0x1a41648671053d 0xb2403487d90512 0x16a450040698692) (w 0x14bc55642138ade 0xe3c534434b8b52 0x1f021a6c6330712 0x20ea1c3c7d515c2)) (q (w 0x2aca1c4c613062e 0x20cc3ea438b862a 0x1eea338c7c10a03 0x20b43e047bb82a2) (w 0x1f6622f87ec8fa3 0x21344a684c912d2 0xf6403487b90f2e 0xa243e8482d8a3a)))) (q (q (q (w 0x18cc164882d0712 0x14e43e647d18f72 0x20ee26687ec905b 0x1f544d2c3330d41) (w 0x277c1504a3d8f82 0x1f7a534c335022a 0x1fb443d8969168a 0x143c3ae884d08be)) (q (w 0x1fdc27d83bf0316 0x14741ec8433166a 0x29a43ea87cd105a 0x210a537c2c90512) (w 0x9041ea84110ef6 0x136452d44118b52 0x21ec4b48a110582 0x10443f6862f0162))) (q (q (w 0xf643da866f070a 0x1f543e6882d0a3a 0x1ff2208c28914d2 0x29bc208882d902a) (w 0x1ee403482c90ffe 0x225c4ef44118fa2 0xa2431780b11116 0x1ee416487d18fb2)) (q (w 0x91c1cb44118822 0x199c2568a8e9087 0x18fc3ef8323100a 0x210a52dc6970c62) (w 0x2be2421c31302a2 0x184c1df856713f6 0x117c5a087ec93f7 0x1ba254bc7fb14df))))) (q (q (q (q (w 0x104454b46e990f6 0xa2437444118f72 0x4e424583008dd3 0x291a36bc6490dae) (w 0x2b741e783e50826 0x1fdc3fe86970b0e 0xf3e3fd85310a6a 0x1044523c38516b1)) (q (w 0x1e743b08912953f 0x19c2556caab0aea 0x15bc3d487990712 0x184c319834d1322) (w 0x25121a6c5350592 0x157c2b8814903b6 0xe5c42188d305de 0x1cbc39086d50b9a))) (q (q (w 0x1f543d887ad0492 0xcd431f899704fe 0x160c3ef87c1060a 0x1ffc43d87db1092) (w 0x16a41648535069a 0x31c49e8a9c869b 0x2bc51082a30fbe 0x1fb422980850132)) (q (w 0x213433c84c908be 0x1f041c487970e1e 0x1fdc55687d51066 0x19c616486330fb6) (w 0x80e48982030a1d 0x1ea4390875f11a6 0x24f61df84fb0f62 0x73c20a81a30089)))) (q (q (q (w 0xa8c06280c709ee 0x2da4057800504e6 0x19e42648453010a 0x9fc22f87ed127a) (w 0xc8c19a87df0faa 0x160c52d8697060a 0x1fdc59a87fd079e 0xf6433887ff0fb6)) (q (w 0xb243da866f0866 0x1ee43fd8a41069a 0x2162088069153e 0x21443d4838f14b9) (w 0x10d2063c6330cee 0x2cb403d41a39512 0x20c03e80010d52 0x14242fd84ff086a))) (q (q (w 0x1e744fd873f0ec2 0xefc1c484a5062e 0x287203dc53b0ace 0x1f7c49788f90806) (w 0x1f5418283210492 0x59c0478833054e 0x31c2d6807b0f82 0x172c2b3853b0d3e)) (q (w 0x2d5c16487b50cde 0x10cc59a87f7070a 0x1203dc6330cae 0x13242d1895d157e) (w 0x18ac426894d0cee 0x117c1c487ed0f2e 0x74203eca470c66 0x17bc0d580c784be)))))) (q (q (q (q (q (w 0x1f040b3808f0fb2 0x1ed403d87fd00fa 0x1ee3ed8a470592 0xe5c2fd81050869) (w 0x1c2439285090412 0x1c7c38c873f0ec2 0x6040ec88d30e3a 0x1e44ef829d034e)) (q (w 0x101452f407d860a 0x174c071812b081e 0x213436a8a8d0cf2 0x2144392872b0e32) (w 0x1f451841058c7e 0xefc52382c90b06 0x1fdc29d82490ad6 0x21243e08433166a))) (q (q (w 0x1f7c13f83350faa 0x1ffc16485830646 0x248203ec7db00f6 0x69c0c080cf1506) (w 0xcd419189df053a 0x1f643158a310b06 0x1f43fe8a470592 0x10cc3d3807b0ffe)) (q (w 0x1a420880850f72 0xfa45478a4280d3 0x1ee40284bb095a 0xbb203ec4bb0cc9) (w 0x13ec373875f0406 0x11b40344085877e 0x33e29d89fa80d3 0x268a0d5c62f1071)))) (q (q (q (w 0xac0c78015001e 0x80e1278992801f 0xc5c423882f0711 0xd3618a8afa84bf) (w 0x22ea1c7c4fb103d 0x49c5994397829e 0xfa21e7c23d072a 0x12bc25e82990ca2)) (q (w 0x104600d81c88533 0x3ae07582990235 0x16b4093825302b5 0x19dc4a68393072a) (w 0x1e5c3d1884d0e5e 0x5e40d041278c66 0x6fc288429985da 0x1e7438787610f22))) (q (q (w 0x18cc32d88f70f2e 0x253423b83e0837f 0x21341a882ef0cee 0x9fc319870f0e32) (w 0x1cbc1e7894c897b 0x13fe3cb87a3109a 0x63420784050b4d 0x1ac2288c9110ba6)) (q (w 0x19c28885690ad6 0x19e40ca89b908ee 0x233c17682ef0cee 0x1b544dd879106a2) (w 0x1c3c38c884d0ebe 0xe4c39287270e56 0x9fc31f824f00d2 0xaac14081a086a3))))) (q (q (q (q (w 0x1adc38786ef1256 0x2aac4d082470f2e 0x27c1a48633006a 0x144639283ce8503) (w 0x41400b8571101d 0x19dc2d287270a82 0x5e392884d0c7e 0x295a082c6ef033d)) (q (w 0x67e2ba82810296 0x23fa140c2d71105 0x26543ef46718c5e 0xa2416b8a1f1106) (w 0x14dc1a687b90faa 0x1f342d4861300d2 0x1f3428687da8d63 0x1ac63ff87fd0d62))) (q (q (w 0x2502384c30b1329 0x1f543ef871f92f6 0x97c1a68709103f 0x18cc30980690a6e) (w 0x1ffc3fe87cd0b52 0xb5c425425f8d62 0xafc0d98164869b 0x1f6c145862d05ae)) (q (w 0xcec1a183490fbe 0x1f6c07282ae82cb 0x125404783331386 0x1f043ea881f070e) (w 0xe2c4ee88b50eea 0x1c3c38c87990712 0x1a41c987250e4e 0x207a072c6330c26)))) (q (q (q (w 0xe1e18a830b062e 0x1ee43fd816501ca 0x3963e6825f049e 0x1b6c1c9830b103d) (w 0x39623680e482cb 0x1ff212fc3cf0cf1 0x1f42072c7ff01ca 0xd243dc87db05aa)) (q (w 0x1fd429043cf81ca 0x1e1a290c2e3063e 0x9fc56c81a102f6 0x14843ef88cf0f22) (w 0x1b643778a970fb6 0x1fec3dc87d50d6e 0x19dc1c985ad0492 0x1c3c426872f1322))) (q (q (w 0x1e5c3d181510292 0xc5c252838916ba 0x18cc30981bd00d2 0x1f0419086a082f7) (w 0x1a864d287c08a43 0x49c350838b0fa9 0x1ee429087df0616 0x92447a838a824f)) (q (w 0x5ec093438b862a 0x1a43da84e3079e 0xa9a072c61301ca 0x11b4072412792f6) (w 0x1fca072c7ff0ffa 0xe6a0bdc2911532 0x94e12983cf82a2 0x1ee43ef817b0fb5))))))) (q (q (q (q (q (q (w 0x5ee1a4834301ca 0x1486251802d0221 0x29a2350c0b50089 0x2a82358c7d505ae) (w 0x19e45b185f50ad2 0x1f462fd84348e13 0x1fce07288410f71 0x2272375c6eb0f81)) (q (w 0xa34545422d845a 0x3b619780ec903f 0x17ca419c62d1631 0x189c59245f38c4e) (w 0x32614980c89073 0x45a420c6291601 0xc7c4564117862e 0x35616b80d49093))) (q (q (w 0x2be230fc61f1251 0xc241b8484b8c22 0x220e313895686e3 0x2d42431c29310c5) (w 0x1a5c03d489d8c2a 0x3ae19280ea80f7 0x1b4a192c62d1651 0xf9401b46d386a6)) (q (w 0xd661ac8982806f 0x382456c61111e5 0xa2c36b40e18a66 0x23ce1498b468daf) (w 0x28a007c3c3001d 0x14c404240a38c46 0x218e3168862810b 0x1432457c629115d)))) (q (q (q (w 0x1874369450d8c32 0x23d63178b088da7 0x1b5a070c24501c1 0x1fc00746d78646) (w 0x21630a8084801f 0x5ec1018a970f71 0x1fcc3ef863f0612 0x80e3e680690b96)) (q (w 0x1e6c16b82891145 0x23543ea479b81ee 0x5ec1c982490406 0x1ee43f9879b00d2) (w 0x2a5a101c5cb01ca 0x1c9442687df1382 0x1ee42e587f30406 0x172c37580e48407))) (q (q (w 0x1ee2101c2030f72 0xc8c375c7cd0c7a 0xe4c12785cb01ca 0x1e6e2e5817b00d2) (w 0x14240c685fd0145 0x10d43a088190ab6 0x13441e28569083a 0x1b343aa86c516d6)) (q (w 0x7b44ef40a38c2a 0x257409c8941031b 0x11c426687ed0c56 0xa2c27184c90146) (w 0xf142b488908147 0x19e45b185f50bee 0x4e2051c6150146 0x21c4ef84ad03da))))) (q (q (q (q (w 0xa2c32482a51392 0xf1420e84348ab7 0x1fce5b5874189a2 0x206620f83bf0869) (w 0x1cf43af87090fe6 0x1b3405187550e22 0x1924271817b00d2 0x80c3ed850d0ff6)) (q (w 0x14f42198b350292 0x3dc3dc855b0fee 0x1c263da85cb01ca 0x1ad436a89cd0869) (w 0xab438887150e7a 0x16b433b85f90bee 0x5ec0348709032e 0x2cd412782030fb6))) (q (q (w 0x156c3fb853d0866 0x172c07280f70f72 0x1d0443245f78f6a 0x1c2640c86cd0eaa) (w 0x68e1e285690345 0x292c432841f0d95 0x10d22b4c1490e12 0x70c2e685ff0a0e)) (q (w 0x15a40cb85ad055a 0x1d7c36a89bb0346 0x1eb438b86fd0e7a 0x17dc3d887a90f5e) (w 0x156c59a87f70a7a 0xe6407d8103020e 0x1f54375824f16c2 0x1a421987db0f72)))) (q (q (q (w 0x138c2e5817b01ca 0xc1407b82030f6a 0x21a207dc79b0626 0x40e2b5818b13da) (w 0x41e24b84a316d5 0x10d436783c1140d 0x2dac1ef841f0a06 0x1b14393873d1496)) (q (w 0xe66392884d0d6e 0x15c401681e50411 0x40c1cc43c187ba 0x1c04393875f0e0a) (w 0x277c1524103807a 0xfa436b81f50733 0x19ac31584bb12ba 0x133459a8a910fda))) (q (q (w 0x2dac08184c908e2 0x1c0408383c116c6 0xba407b8433007a 0x213439387050c92) (w 0xc8c14587b90e4a 0x213c15641038ff6 0xf0612785ad032e 0x1ca437c81830205)) (q (w 0x1b1435587db0a82 0x40e3ed87250e1e 0x19ac18085591355 0x44c085849101b6) (w 0xa440883dd8c92 0x107e191828b02a2 0x4ac09488d1055d 0x1b1a094c84d0e1e)))))) (q (q (q (q (q (w 0x28614184210142 0x10860c189850b99 0x29626780a5025d 0x19ac2ac85410841) (w 0x14840158491092e 0x19241ee80a1021e 0x52409488110df2 0x1b8c3da841f0206)) (q (w 0x1b5439487270e0a 0x1434127828b0e56 0x39419186eb0782 0x1c9438782030fb6) (w 0x1a42e5817b01f6 0x3dc08380a28143 0x9ec10b40a38a7a 0xc042e981e90ab2))) (q (q (w 0x44c06d80250092 0x40e02385cb021e 0x41e4a0818d0601 0x174c024810b01b6) (w 0x40c248866b0ab2 0x19241c280a302a2 0x1fec127863d0516 0x14f403483c10a1a)) (q (w 0x3dc191855b0fee 0x20443da85cb01ca 0x172c07283230516 0xc400489108207) (w 0x19ac35285590d7e 0x43c24884970946 0x52409488110216 0x14f44dd81030076)))) (q (q (q (w 0x2843ea855b0fee 0x192407b87b500d2 0x1c9c3af86e30e1e 0x1c94426872b0daa) (w 0xa2c3dc817b01f6 0x39419186eb049e 0xc610187db0b96 0x1c3c2d681971425)) (q (w 0x1924083403b909a 0x1ba050c3230516 0x19ac4a08217135e 0x9402485d30ab2) (w 0x40e19186490b96 0x1564083c40f0ba5 0x40c08684910cd6 0x28c0a880a101b6))) (q (q (w 0x18f43248069070a 0x14f428687fb049e 0x3dc191855b0fee 0x20443da85cb01ca) (w 0x172c07283230516 0x277c0f686d68143 0x1fb431582a5010e 0x2840a48129014a)) (q (w 0xc418987d50076 0xc8c375850d0ff6 0x5ec07280690516 0x213438780f70b96) (w 0x1b5439386e30e4a 0x80c3ed80fb0e56 0xd443ed40318f72 0xc43ef83090406))))) (q (q (q (q (w 0x5a050c5cb02f6 0x2b6a00bc19504fe 0x146c10a820f00a2 0x5c3ea83350b2a) (w 0x28200bc0f70fee 0x1e4407280170a7a 0x76438788cf00ce 0x1c6417780e305da)) (q (w 0x93c1c9872504fe 0x172c0bd830900d2 0x1f6c01887df0c7e 0xcd437540178406) (w 0x172c07280691006 0x5c01882030fb6 0x128c04181128143 0x1c6c59681e30056))) (q (q (w 0x1bb437786ff0d4e 0x19c2a480e30342 0x27144e0867702f2 0x1e4446782ed05de) (w 0x1c3c38c884d0dc6 0x5c05087250e4e 0x1f7c13f863f0612 0x172c0bd80690fb6)) (q (w 0x1e4200bc0310406 0xae13f863f0532 0xc63dc83290f81 0x392050c5f9055d) (w 0xc600b85cb0062 0x2552051c2030fb5 0x2962e58803011e 0x36c17783071585)))) (q (q (q (w 0x1c6419b808f0236 0x59c25f80a50e4a 0x1ee43e0827f0c7e 0x3943da80690fbe) (w 0xc400b85cb02f6 0x2d043fd40178146 0x1fec5a087da8063 0x186433780a39362)) (q (w 0x11b43dc80170c3a 0x39623087ec802f 0x2ad207dc71f0fa9 0xd32081c2d50c5a) (w 0x1fda085c7d5063e 0x1f2c3ec410d8f4e 0x1ee419d828b05ae 0xd0c3ef83490fb6))) (q (q (w 0xe2426488b2821f 0x23c1ec87c112d2 0x18cc16b82891116 0x29bc3dc810f0fb2) (w 0xc8c03d41298f72 0x1ff43da81290ffe 0x15cc2844129802e 0x436556810c825f)) (q (w 0x8cc1bf83d908b1 0x2c43e5862f1422 0xb5c0948a6f0fb2 0x1ed433783850512) (w 0xf1c4b141298f72 0x5ee362841d0a3e 0x63647e8a7b0f85 0x5ec0c6810d04a9)))))))) (q (q (q (q (q (q (q (w 0x23742d78b2d0db2 0x1cfc33b86791562 0x1e74387884d0e5e 0x5240a887970f46) (w 0xc5c45d84a50712 0x184c00b80690866 0x2cc43e0418d8c66 0x1ee43fd818d0343)) (q (w 0x10d4005811083c7 0xa0c50380e70106 0x151c268841d0f0e 0x1b7c3bb85b307be) (w 0xbfc01e86c50ea2 0x19dc33c88dd0436 0x213439786bd0e7e 0x5443cb87a30f3a))) (q (q (w 0x22ec25283890292 0x138c0348017062e 0x39e31986130f6a 0x1ee40f1851d0342) (w 0x5ec05341a185d2 0x2cbc14185af0db2 0x23f43e186771562 0x2134571872f0e7e)) (q (w 0x1e5c3d1879d0e1e 0x12941c4814902a2 0x184c03483171176 0x1f143dc40a78c66) (w 0x120bdc7c10642 0x3ae3ea803301d6 0x68443a80a702f5 0x1fda0bdc7b90fb6)))) (q (q (q (w 0x22d401a85590a2a 0x138c18a824109fe 0x1f04047816701d6 0x68443a817b01ce) (w 0x1ed4034810f05d2 0x184c09487db0f72 0x1b4c387851081cf 0x3ae13f819911fa)) (q (w 0x1f3451e84330219 0x1a4087818d01d6 0x1f6c3dc87b509c6 0x39c3ef830b0252) (w 0x237410c897c821b 0x1cbc3c888d30cee 0x1e8c3878719109a 0xe240a481510f2e))) (q (q (w 0x18cc03480171176 0x1c920bdc30b04fe 0xc2c4e88a75097a 0x19742508501031b) (w 0x138c034801709fe 0x1f0418586330c26 0x6863da87b902f6 0x56c39387190245)) (q (w 0x91c11d89db0f2e 0x15d401a8aab14ae 0x1f3451e87a70fee 0x10cc086817b0342) (w 0x1ed42718069021e 0x9fc31986130f72 0x1f7c18581290fb6 0x29c0bd410d81ce))))) (q (q (q (q (w 0x1c943d4825e814f 0x18d417784bd0dce 0x1d0c08d87f701b6 0x12840c687d50666) (w 0x23c0b3865d0922 0x29c3e080eb09fe 0x9fc185810d10ea 0x184c31980e70fbe)) (q (w 0x1ed42718069021e 0x1f6c3dc80170ffa 0x81428740a78252 0x2b64136875d1226) (w 0x2ac44e38b2d0db2 0x1ea41ca8393119e 0x14c41df87270e22 0x2cd43fb84fb010a))) (q (q (w 0x296c0348433102a 0x1f5419b87c1060a 0xc8c3ef827f066a 0x1ed400b87fd00f6) (w 0x20c0a88112810b 0x128c01686a90d9a 0x16cc1f087730ef2 0x6542a480df01c6)) (q (w 0xbbc33b8679025a 0x233c3c8834f11a6 0x1c3c38c884d0dc6 0x5c4e887250e4e) (w 0x1de2016c27f00d2 0x152401585b30de6 0x1e4446986770446 0x9fc3878719109a)))) (q (q (q (w 0x234c20e8b3881cf 0xf7c2a4854709a2 0x3ae33b86790b66 0x1ec438b87210055) (w 0x1d543bc86f101d6 0x52411d86cd007a 0x1c9442183950726 0xb440a8b3501ce)) (q (w 0x296c27180690866 0x1f5419b87c1060a 0xc8c3ef827f066a 0x1ed400b87fd00f6) (w 0x1f6c05387ff010a 0x1ee2015c10f0252 0xac30c861d0146 0x1e6455d402b8cde))) (q (q (w 0x216299838e805b 0xa8c051c60d1469 0xd2073c093014f 0xf6c2e940eb8482) (w 0x1be436a84df0396 0x1c9c394872b0ebe 0x227a086c56b0316 0x29643f340a38146)) (q (w 0x48e3dc802b021f 0x4a6049876d0f99 0xc2c3ea8a050fbd 0x93c1a482b7006a) (w 0x2d7c41884de825b 0x54629e818b0ad6 0x1d9c194872f0149 0x15ac0a884df0f82)))))) (q (q (q (q (q (w 0xeec45587d50316 0x12dc21f84450c1a 0x24c29e812d0ffe 0x1f6c30e80770692) (w 0x13ba052c66f070a 0x17a42e984910806 0xbb446582ee825b 0x25043ef827f0f22)) (q (w 0x4b42b6856f0faa 0x253433b84c90b4a 0x213401d87990daa 0x1c9c395870f0e32) (w 0xd2418b88dd0e4a 0x1a7c319824f0c3a 0xe142e5866f0cae 0x1c944f584f28077))) (q (q (w 0x1f040b281670972 0xd2432b869f0076 0x19bc1c2861d00ee 0x24c2a0824f0b96) (w 0xabc22586788077 0x9fc31f870f109a 0xc8c46e87df0e4a 0x74c3f6866b060a)) (q (w 0x99425b88571522 0x2943fb803b0ffe 0x1dc1a48093049e 0x19bc1c287db0c3a) (w 0x13ec30088fc8077 0x219424c840a814b 0x184430e85730ac2 0x4b601e8777062e)))) (q (q (q (w 0x70438785c704d9 0x4b432d81bf0f2e 0xeec50287df04fe 0x24c21f84450836) (w 0x1f5430886330c3a 0x8f43dd88dd01d6 0xc5c1a483950292 0x16c4226898e825b)) (q (w 0x19dc2d985330f86 0x209442686fd129a 0x1e5c3d185430e1e 0x12ac25a877507d2) (w 0xf43bb812d0922 0xe543dd823d0292 0x1f6c30e80770692 0x21d41c2803b0cde))) (q (q (w 0xac3f387b905ae 0x184431981230592 0x29425e412d862e 0x106c50287df04fe) (w 0x196c24883ef087e 0x1c9c3cc86350cba 0x24c18b812d0e4a 0x18cc3f3803b0c3a)) (q (w 0xb2407587d50c22 0x21d416b87db0692 0x4b601581230f72 0x207c0adc0890009) (w 0x1f5409687c10972 0x1f9c43a82c901d6 0x1f6c30e80770692 0xac09187b905ae))))) (q (q (q (q (w 0x2032096c66f070a 0x12dc34b8a8f03a6 0x8d40dd416584ca 0x5ee0fa8a0d0aae) (w 0x11142148ad7160d 0x1f9c049843f031b 0xf842c2883a832b 0x15e415688fd032e)) (q (w 0x253433b85e9119a 0x1c9c387884d0f32 0x18741a486db0e4a 0xfa42a18b530c66) (w 0x65424884ab096a 0x1ff40b287ff062e 0x1f6c30e80770076 0x1f9c04983850cde))) (q (q (w 0x12e40c6885c832b 0x4b43fb81950f82 0xec3fe81650ffe 0x21d43ed861d00ee) (w 0x1f9c3dc809305ae 0xe1401581230592 0x41439b402b8cde 0x1de583843c8077)) (q (w 0x41630486510ca6 0x2c72091c429151d 0xc543de412d8956 0xacc42341658c22) (w 0x1faa0c6c6110ace 0x7b410a419588ce 0x20720d0c3fb032f 0xff422241bf8482)))) (q (q (q (w 0x213438784ca8383 0x7d62f682ae83c7 0x2c1a101c42b1469 0x162428942058ca6) (w 0x4160828a3a8433 0x86e0a78a8b0f81 0xc5c07d423d8faa 0x177c3e04247862a)) (q (w 0x1e4a0c6c02b031a 0xe3411e8aab14ce 0x956015801b05a2 0xc5c12fc8370f81) (w 0x9963ea831f0522 0x1fb213dc317024d 0xace015829988ce 0x2a9c05981ed11dd))) (q (q (w 0x1f9c565812d08ae 0x259c07d80f708da 0x2141ec87d5063e 0x111c319802b0a3a) (w 0x2163ff82910c5e 0x6fa059c46d0055 0x6841e841bf8316 0x4b45268aa707fa)) (q (w 0x6fc3ea831f133e 0x2b2c0c682550ffa 0x2143fd80b30fce 0x14fc16887ff048e) (w 0xac3e6801b0fee 0xcec14882b3088e 0x2a9c1fe8196810b 0x1dd42ac8491149a))))))) (q (q (q (q (q (q (w 0xe543938799116a 0x8f4132818d863e 0x184405987e71596 0x1f5414882b3088e) (w 0xac168808501d6 0x2163e687f70ffe 0x1f5418f8397024d 0xac16880eb024f)) (q (w 0x2b2c11e818c832f 0x111c30881970fce 0x2fc1c282e70566 0x1f6c1a480eb0faa) (w 0x1ffc01582d1010a 0x9ec14587cd0fee 0x2fc1c282e7063e 0x1f6c1a480eb0faa))) (q (q (w 0x1ffc01582d1010a 0xaa042c7cd0fee 0x6ac3f6418d88ce 0x63616a833b031a) (w 0x14240c383bd0075 0x2ac430f8ac90b5e 0x14a201dc4fb0a62 0x168c01d87fb035a)) (q (w 0x1d844a68677099a 0x1e5c3ce8825109a 0x28843ea85751556 0x19bc3f689b107ae) (w 0x6f43ff86110c66 0x1a8201dc2d50552 0xb5408181ad118e 0x2ab403481268207)))) (q (q (q (w 0xac08187fb0c32 0xb54317836f0522 0x23455e8004824f 0x49c3f381978546) (w 0x2fc16a818d0076 0x1fdc14887ff0056 0x20dc3f3403b810a 0xf7c2684127955a)) (q (w 0x1d44093819f0b66 0x253433b83210eee 0x21343e0803d05fe 0x53c0a581550476) (w 0x5941c580350f2e 0x184431983151556 0x18741a4802b059a 0xe5c07d40358516))) (q (q (w 0xd2401582cd0ffe 0x99c3e441278fb6 0x295c00285591092 0x3ec1528317011a) (w 0xc7c09387e7047a 0x184414580350faa 0x6f427187ff0fee 0xec01587db059a)) (q (w 0x19543074035810a 0x29341e883e307ca 0x1244159862f084e 0xe5439387990eea) (w 0xa2405987e70436 0x1f5418586110cde 0x1ffc01582d101d6 0xd43ef83430fee))))) (q (q (q (q (w 0x2164f9821a8077 0x29b439289a90f81 0xacc21387d701d7 0x187413f846d0fce) (w 0x1f34168803b0fb6 0x1f7c1a187ff0056 0x31c081403b806a 0x26c414487fb035a)) (q (w 0x19bc16480690c32 0x223a034c0170ffa 0x79c01f837f1336 0x6940e78181003e) (w 0xa24151808d000a 0x99c16287fc818f 0x1fb433780c70472 0xdfc3a38b36818f))) (q (q (w 0x6ac00281a50586 0x27d4536808d0672 0xa2414f862f084e 0xa7c45c83388207) (w 0x40c063c0c70512 0xb2416687db0cde 0xc2c01d80b30fce 0x2fc01a87df0686)) (q (w 0x1ffc3fb83850056 0xe1416a80c6824f 0xc2c1a1802b017e 0xec05987e70ffe) (w 0x31e3fb80350fbe 0xe1406382d50205 0x2cc3f380bf0cde 0xee01580350076)))) (q (q (q (w 0x26a44a684770951 0xbbc31a88b50eea 0x1b9c3cc87250f56 0x18cc388870f0e26) (w 0x31e18583430c22 0x1fb456581e301d5 0x187413f80c71256 0x1f9c093803b0fb6)) (q (w 0xd43ef83430166 0x1fdc3ff802b09c6 0xee23787f0806b 0x22e201ac02b006a) (w 0xd2063c2d50512 0x194430740eb8f4e 0x109c082812d0207 0xd414882b30c5e))) (q (q (w 0x49e075802b0076 0x1cea016c02d0e4d 0x2a2a096c5790aca 0x1ffa0b2c7c10512) (w 0x273a0c6c0351576 0x13243c4809914d6 0xce40c685e7129a 0x2fc1c280f7029e)) (q (w 0x109c18583430036 0x21340fe80eb0566 0x1b7439387990e4a 0x1f3416889d10e52) (w 0xac3ff81270fbe 0x11bc53687f0833f 0x109c015819f0f82 0x1b0a0cfc0eb0566)))))) (q (q (q (q (w 0xbfc07e8407049a 0x1d3c3a880c30e36 0x11bc3c484d10132 0x374071821f0a92) (w 0x19dc17788d30992 0x6342f385ed129a 0x1c6442687990dba 0x1c9439387290e5a)) (q (w 0xb44319814f122e 0xc2c1a1802b0036 0x59421384470ffe 0x3ac159819f0faa) (w 0x3ae3e681270fbe 0x2fc16a8289032d 0x3ac05987e70056 0x3f64f98a8a81d7))) (q (q (w 0x29b43e041278f82 0x27641ca87f1029e 0x1c424741658056 0xb40b2418d88b6) (w 0x111c05987e71596 0xe1c01582cd0566 0x1f6c1a487ff006a 0x17b43eb402d81d6)) (q (w 0xe1c0b28725005a 0xd2401582cd0ffe 0x2cc3f38acb0c3a 0x3ac3ed82b3088e) (w 0x90451b8792805b 0x19143238076806b 0xc1c01a40778c12 0x2ce4d9802a806b)))) (q (q (q (w 0xb3414f82890fb5 0x27cc41b40eb8592 0x69437441658f82 0x1f9c56584b7154e) (w 0x1f6c3e680690c5e 0xe1416482cd05a2 0xacc223802b0cde 0x78c3ed4197805a)) (q (w 0x63c192819f83c2 0x137c3fd87cd081e 0x9244cb81510ba6 0x19bc1c2853b0ad6) (w 0xcd43ea83050566 0x1d7c392884d0e32 0x245c39586d50e4e 0xc8c3ef8a990056))) (q (q (w 0x5d401683370f82 0x132459f85e082a3 0x285445484ef00b6 0xfec0a887fd0d2e) (w 0x10f41f583f10776 0x12dc2138a93154e 0x245c392884d0166 0x2fc1c287f7032e)) (q (w 0x1f7c54c82b30056 0xb419b87c10646 0x1f9c55289f48167 0x1f34034862f11e6) (w 0xb2416682d10fb6 0xacc015866f070a 0xd3 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1623493642814782324740),(3,89464347826477860678582277),(7,287233524912201884528908902405),(9,732891937394506636878170759173),(11,69826572361793),(21,8523358232),(22,16912474177),(24,118209782161510),(25,102815948365981),(26,2048684320914452984308180097171464),(27,9335110950025413599388),(29,1835033),(30,222654191878160),(37,29015916919841163728584713),(38,128451320029296518781566984),(42,74355727132375417971982484),(47,77380144857966263905427660),(52,103912372183097),(53,15237393441090730926099),(55,121506639339669),(56,100065961246871),(57,963870387829194903),(58,1126035158719455379),(59,1139548709803753685),(61,139104395993276),(62,9445872513899808170189),(66,959361832748064793),(68,120960574496915),(69,11611119763),(72,8855504637150434468012),(78,93696104717478324525588505),(80,93696289450634738238152726),(81,1026937824371482772),(82,166077403523370357879341187646794332782633),(83,125358621261972),(89,1026944422783213633),(91,609131486839735705318500524178),(99,117110270664861),(100,8523251546599267180693),(101,55617081717386495095152791),(102,10805747849),(103,37783433377473435774976036),(106,100615582802056),(112,38387674926352966432956457),(114,14361993241),(115,125358621261977),(117,103358455554073),(118,139101174309027),(120,120409073926299),(122,465521675725584822268471689356),(125,12549718044),(126,14295605405),(129,1108014715043799218),(130,74357387505995583036285106),(131,13577312604388730470417),(133,102816619372588),(134,794791661212995911442921529385),(135,12349284436),(138,139100570362019),(139,14020088511400132485149),(142,2580791),(145,1139543212782428371),(147,14295605276),(148,14295441448),(150,1837537374759501869),(151,881451091183166767883663024196),(156,619035913036677177452637946002),(157,1004422576154566802),(163,703177749821822150881258446868),(173,120960574570649),(174,95668317429913),(178,14295728156),(189,619041354937053045945206636707),(193,732891937394538163725098360867),(194,107598678076773038303813667),(196,1245269),(198,41543364890752995782598201984075350168),(200,96718234970215894344990737),(202,131955757547545),(207,2531917615846948886234862892140312612052005991291023392772),(209,59157542118930243018153574775885766676),(223,2109620682314967801158933888106504),(224,1026941675614929037),(227,732891939128536614101445804040),(233,138003474981012),(234,828762948092846216),(241,8377167543998324132830020152786999),(247,1058443780578132131),(250,93696104978690401515266070),(252,128654404575399),(257,125358620967059),(258,9261319493223376789691),(264,792728653582663789),(265,2576175539736601690325920241811501),(268,132506520756420),(277,1144046262788374705),(278,100067035119783),(287,96718234826097957221621807),(289,742796666782169733297973993489),(297,96718234826097957221408785),(299,97318390276254),(300,93998483759847569669636138),(301,132503030833310),(303,117110606282780),(310,124826092412252981700476978),(311,77378373745326615426236561),(313,132503030800542),(316,72542633555360055442088102),(318,16980074644),(320,12282175549),(332,1753113),(341,11437260579666835849238),(345,14362337345),(350,855785096552431766),(353,9076626847213796245663),(380,855787295844155546),(403,12349284499),(421,38388006967746293205008432),(428,314473646385201228491623096361),(429,1765480877145907216),(431,106115691405456),(440,26296534919090384597655577),(442,140200551866512),(444,9408668240540568248489),(445,140200551833744),(448,130307497607341),(451,8389140541),(452,14020088513048594620445),(460,103366039715993),(487,96716463916146683407474705),(508,14832795845),(510,15302434957),(512,125908310073485),(516,34156065550755547924774942),(520,89464347826477860678582297),(536,137455464046739),(539,1062975420973621459),(553,122060220711062),(573,124826092304153396034289690),(579,1108008118578200754),(609,96718677692073663508447261),(611,9298154428528259072029),(623,13134568226422339960868),(626,63144617656276779036442570165806620713),(640,101165607100460),(657,2393581855891970798998655636652054),(677,130568490019389275818967082),(682,1130532711032996003),(686,14020088509751939129404),(705,12617973913),(711,9445872513900143411373),(712,12617965737),(716,139104127500461),(723,2292187135104995111894308496736260),(725,108203030288100962167349295),(732,77380144848958513820860591),(739,11437427216151650689062),(744,13577312605487772336169),(756,1711436585126035516),(759,64986551989824697889136788),(760,13134617770966043172905),(761,1153061708313092311),(781,1126004372998037658),(794,1711436585059000380),(798,12617851033),(815,990909029164441747),(817,9076653869361651851427),(824,7932928714643804045465),(826,314473646385435442063478226985),(829,13577312600539970150445),(830,103366442295324),(835,1153061708313116862),(836,106114751733918),(851,216056316706820),(852,218255339962372),(854,115457101795695841719967806),(855,2150123602706401580692780295102491),(856,1139511322985308204),(857,129659803073003585993244677),(858,3481897),(860,3514709),(861,22971287808256118655918084),(862,3547421),(864,3219725),(866,215507366297616),(868,93697912764113224678694962),(870,224853215133712),(872,127243944051482240049889330),(874,3481969),(877,96718677547956825762406441),(878,3449113),(880,107599010100150317097525289),(881,3416349),(882,869295345141883030),(883,3416379),(885,12616794136),(893,97020097332607142351749161),(894,3547433),(897,3350827),(898,3416365),(899,2535558722512516134796365530431500),(901,3547437),(902,14020088509751603200059),(903,3383607),(905,3449143),(907,3547447),(908,3383611),(909,216061149134924),(912,3547451),(913,1139532766214004890),(919,3547457),(920,31132238197548901095252000),(921,131403519107230),(922,8744815141316982169778),(923,217710416576588),(924,96716463925155532466659369),(925,224307486343244),(927,3449173),(929,16175112365),(930,849258302821425410887442022422),(931,11745296521),(932,12953542825),(933,132507057733676),(934,77380144655277889710121120),(937,995415926790119594),(939,1026941675749679308),(940,990909029164671124),(941,138003005153428),(943,3416421),(944,3449189),(945,3121509),(948,111527760786504077349240902),(949,9297996777242667491372),(951,999917329072046263),(952,9224227824150619988131),(960,1067470223769706644),(961,103366643875988),(964,122060220809366),(965,1035927981732987047),(966,63140865388220205011102408398063673374),(967,16624242828369326241873924),(969,89464237146013418689732616),(970,8855234388183685071007),(972,3416445),(978,14295572633),(979,1876180),(991,3023145),(995,96717644530287048760156189),(996,138554573095021),(999,103366375186580),(1000,102762974757775526815367188),(1001,125358755717273),(1004,1753173),(1006,484611606591286300595988332630410782924841),(1008,9297996750854388424749),(1012,97018363203539180187713544),(1018,1040434329870999715),(1020,12282175636),(1025,96722920844089807614705719),(1026,1153060609002799292),(1027,106115221569709),(1028,1876077),(1029,1153060609606910145),(1031,3911115109376611991556),(1033,864796144299327633),(1035,139103926198485),(1037,47189459978138878384724701075998933008),(1040,2629943),(1041,10957874945921974403120),(1042,3383655),(1043,137455463973047),(1044,117110337847449),(1045,14295687321),(1046,16980418672),(1047,3121473),(1049,127006882062499),(1050,34714232433256133721914203294398209570909429579821),(1052,1148548761561784510),(1054,3121467),(1055,1108007568553976006),(1056,140201826934967),(1058,999917328065093785),(1059,96718234826097956214775833),(1060,1062952328209211555),(1061,107599010140684363212816420),(1062,3383679),(1064,2576168112700828914875934930616368),(1065,3121521),(1066,2535588435189964634488698168541216),(1067,1139534415213011092),(1068,14295695507),(1069,1153061709319864508),(1071,15772459181),(1072,2393485284176568275008928950255638),(1073,8523359633541422145688),(1074,3911115109377417396240),(1075,115457101795695840444506167),(1077,12617973923),(1078,9445872513900143747284),(1079,2548009),(1080,12617801876),(1081,1022575349041176426090508730387),(1082,12416393256),(1083,101715093749800),(1084,959364587500781715),(1085,16980074680),(1086,1148541614467727510),(1087,139105067049173),(1088,120960977641620),(1089,1148550411634532518),(1090,4169419077552741654569),(1091,106115691372688),(1092,309521885785355860172880551948),(1093,7932928714643803938964),(1094,12819243169),(1097,120960709206164),(1098,6936768500368374202512),(1099,9076626847213192241302),(1100,106114751766686),(1101,14020088509750529458235),(1102,107598235323386772274356229),(1103,117109935120537),(1104,1153061709319864540),(1106,1153060609606656197),(1107,9408668240540568117401),(1110,940942028867007175288410308644),(1111,9408663734191557648528),(1112,9076667381809868628118),(1114,14020097521899197530172),(1115,16980598988),(1118,89464237186550213382578184),(1119,141295700803680),(1120,9408979025751650787518),(1121,9408708773487305965718),(1122,111225344855152482161369129),(1123,101166412513425),(1124,94905178138069340432818202),(1127,11437553315291949621270),(1129,94905362591999278646181930),(1130,139100503253161),(1131,132504104607902),(1132,42540468498610614773886383721947652254),(1133,3121463),(1135,8523265057399155925136),(1136,1108018015256764614),(1137,1148557009375551696),(1138,1139531116543770772),(1139,1031445275242807501),(1140,12953542840),(1141,12953542809),(1142,9445602264932320223377),(1144,732891636823294734149783724068),(1146,137453383622839),(1147,309520072654903379307241332784),(1149,309520072839370820044336848941),(1150,93695551328666912121307177),(1152,109413689270439),(1153,63145550647122476612680803369643114532),(1154,2629913),(1155,1711436583582261277),(1156,37783433377474536360345636),(1157,16980418765),(1158,9445818463005819019433),(1159,121504357056540),(1160,13134590746619500208164),(1161,1603340847884836949),(1162,2924841),(1163,96716463925155532466528281),(1164,16980598910),(1165,140202431144114),(1166,959372836119920793),(1167,139101174382761),(1169,959370087072415897),(1170,120960574963865),(1171,14020088513050473963580),(1173,93694961032856553415655449),(1174,9076761955202013356184),(1175,37783433377473435439431728),(1176,16624427273292065200537604),(1177,215421214094099937019488895001),(1178,309517654655852345188011106340),(1179,9261121310098747441318),(1180,12953297049),(1181,146090526637718666236546646020),(1183,2353026940205645760928668862193700),(1184,12550774932),(1185,106115489931412),(1187,14020088509750864994333),(1188,1148555359436816562),(1189,140203907670214),(1190,14093884498194169839678),(1191,842270998464348323),(1192,6936818041613744103564),(1193,1126018118436970674),(1196,140203907670182),(1197,13577312604388730871856),(1198,1108007568553484435),(1199,77378373745322217379725465),(1200,130857387614374),(1202,1126035160867070115),(1204,999917328065290393),(1205,7932955736791659724959),(1206,139099832082580),(1207,767561209928672056132652630020),(1208,1153060607593250989),(1209,6789158511833712345232),(1210,2190755283370248495375868175425577),(1211,137455463973027),(1212,32038231518424479794610180),(1215,13134590742770135441444),(1216,10872856604),(1219,16845865108),(1220,105015307264163),(1221,89464679867871187450495001),(1222,1153060609606779073),(1223,13208332683067693391913),(1224,14093884496544566927422),(1227,14093884491596093177915),(1228,609136019610515423686621864086),(1229,963857191877664917),(1230,1080995318115123374),(1235,1153060609606779037),(1238,1139539913710731452),(1239,1080969475564830879),(1241,1736729),(1242,12953551031),(1243,16980123831),(1245,111225861386506195044180016),(1246,13577312604388260708393),(1247,9445818439364976763040),(1250,14093884494345543311407),(1252,9335178527112722612397),(1253,96716463916148333211934761),(1255,864794493823680660),(1257,83567246254121),(1258,139103590449325),(1259,9445872513900143747292),(1262,14020088513050473832525),(1263,10872889493),(1264,115457101795695841518247991),(1265,93695551328668561455898665),(1266,130857387352227),(1267,792315780876008606474164346905),(1268,9445881518900375281886),(1270,107598678072269438676475945),(1271,38387564200828335626313769),(1272,1466514),(1273,179),(1274,12349530260),(1275,2535603292889062637183731960750121),(1276,9445818439364708245664),(1278,309521885896220999688657412137),(1279,2535603292889062664220725840674864),(1280,2576175539736601717350269737992240),(1281,9408947486809692741830),(1284,287236245069096510587331256361),(1285,1499315),(1286,129205166981283),(1287,3911101602428839280644),(1291,1026941675615437004),(1292,2941239),(1293,819743653069250706),(1296,12550865069),(1297,2535588436701786167456566455337008),(1298,8744815141316914987162),(1299,3023169),(1300,96718677764131256136867865),(1301,96717644530288698296041503),(1302,115154685855335948302827570),(1303,12685107244),(1304,1507476),(1305,77380587633862830148198610),(1306,125358621474964),(1308,255035295425001064963810598944),(1311,107900798616994282364764185),(1314,111225344864159682825420845),(1316,107598678076773038304280653),(1318,120960709206212),(1319,120960709206169),(1320,74356870952116174965637269),(1321,9224218816400669827135),(1322,96718677547956825762431021),(1324,14295695513),(1327,38387564236874176417480720),(1328,14020088509751603519580),(1329,96717644530287598515855377),(1330,14020088509750462349341),(1332,1139511872741286041),(1334,123709354033309),(1336,860287595661549730),(1337,14020088508100255383581),(1339,114856106887287382635020348),(1340,114852565071885135562563644),(1342,9445881521099398504607),(1343,9408965510005369086167),(1344,14228693133),(1346,132504104542374),(1347,1148541614467727558),(1349,117109935153309),(1350,777463219196379063835288641562),(1351,139104396091610),(1352,139104127590618),(1353,9335079445721561866444),(1354,1040432681274597526),(1356,139100905529407),(1357,96718234826099057001693225),(1358,11437553315291882373142),(1361,37782916823603376439337020),(1362,14295515285),(1363,120960574963874),(1364,14093884491596093153335),(1367,9445818447612454936752),(1371,101166412513432),(1372,3911164656671443402770),(1376,14020088513050138419260),(1377,139098758217772),(1378,64986884076261718724296848),(1379,9076667381809868628134),(1380,13134604257418516668452),(1381,14160674900),(1382,828754700681789588),(1383,529893954117221069737363128465),(1384,125358621474969),(1385,107901241636127014692552764),(1386,9445872513899740758189),(1387,16175161573),(1390,139104396026052),(1391,97867944738962),(1394,77380661402821417538936887),(1396,309521885859327511541238308905),(1398,14295720093),(1399,9445872513900143796412),(1401,1153054011731583152),(1402,1711436585864364092),(1403,1153060609606656188),(1406,120960574455877),(1407,9408979025752724644060),(1409,9445872513899673854140),(1410,125908377247917),(1411,1053968221517553861),(1413,1126035161202704531),(1414,128658230165717),(1415,1148555909394112725),(1416,9408979023553500029150),(1417,1062978170289602773),(1418,117108257234972),(1421,140203907670230),(1423,9445818464107209826449),(1424,132507057823962),(1425,106114550341785),(1427,17114816716),(1430,1783461189653897245),(1434,15302557813),(1435,6789181034780524003464),(1437,13134644787066249257001),(1438,14363033697),(1441,97867676278827),(1445,1540244),(1446,100059920670761),(1449,16175112236),(1451,105565330546729),(1452,105565331456057),(1458,1736801),(1459,93696436957031684236566569),(1460,122060220342419),(1461,63473212956937401439810727507025707024),(1462,9335106469518751998149),(1463,16980090938)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc01680171059 0x1f6c30b81e282a3 0x1dc14e88f50c1e 0x1f9c56584b710ae) (w 0x1a448b872502a2 0xacc223802b0166 0x1f0419187df1532 0xd2034c02d066e)) (q (w 0x16440cf40358036 0x174c3e6818f081e 0x9242b5810d09be 0x14ec1dd8aa702ea) (w 0x1c6418483eb0fee 0x1b54393875f0e4a 0xac07589170e56 0x19ac32487df0686))) (q (q (w 0x12dc21e8a9307f6 0x2b2c3f38a6d0f82 0x1a403d87fd002e 0x2ce1598447005a) (w 0x85c0be822b0a4d 0x1fec05987d5042a 0x245c392884d132e 0x180c32487df0686)) (q (w 0xff41f283fb0cd6 0x10f4553866f1526 0x2b2c53687c1096e 0x1f9c07582b3088e) (w 0xb403d87fd002e 0x1e22059c02b00d2 0x134c391807180e2 0x26b403b8b0711ea)))) (q (q (q (w 0x2b2c25b843d0166 0x1ec3fe80170fce 0x111c01580bf00d2 0xac01d802d0566) (w 0xae3198926802f 0xabc0ce819b1261 0xc543f0402d855a 0x77446940698ed6)) (q (w 0xb343ed4077850a 0x3ae2a981f88167 0x8241038009005d 0xbe1c087d48013) (w 0x4361f483eb10c9 0x54629e818b0385 0x1ee3f8807b0ff9 0x263a0bec3ff09e9))) (q (q (w 0xa8a0cbc8fd1432 0xdf20cdc28905aa 0xfd420c419f8266 0x10b426e818c8343) (w 0x13d42eb81a0831b 0x230426b88131622 0x8dc1be41a18c4e 0x135c0d081331622)) (q (w 0x5f20d0c6271182 0x2bcc34385dd111a 0x6320bec4130b76 0x163403e418d87b2) (w 0x123c17a866880fb 0x23041f484ad085a 0x1f431384d713d2 0x116c21683e88357))))) (q (q (q (q (w 0x6ac1be813d07b2 0x8dc4f48a7f00fa 0x230426b86271622 0x6860d088a080fb) (w 0xbb20d5c37904f1 0x24141ca417782ee 0xabc2fc8926835b 0x1c94393870f0f32)) (q (w 0x79e346858e83c3 0x1f9a0fcc3810a35 0x21f210dc46d15da 0x26404f87ed1596) (w 0x24ac565843e8457 0xe54392870f012a 0x1fc419e827f0972 0x8ee23687e70fb6))) (q (q (w 0x1a610d87df00d2 0x193428a878107d1 0x1c9441a423d8c12 0x1c4438786e70f32) (w 0x1fea123c639062a 0x18843f681931106 0x91c157892b0556 0x11b411588fb0ffa)) (q (w 0x123a123c27f067a 0x8f4086842909aa 0x18443fb809515ae 0x80406d85e908ea) (w 0xe4c40181df03b6 0x1e6439282ed05de 0xabc388870f0dce 0x9fc31c82470bce)))) (q (q (q (w 0x52c10d87df067a 0x1f9c25c806902aa 0x8ac3ff87d5062a 0x1a623687db0fe2) (w 0x8f4086c9f30c1d 0x1320a5c09515ae 0x26c3548019004e 0xabc204873710ca)) (q (w 0x2bd424e8493013a 0x1ff42b782490bd2 0x1e6439587e70296 0x77c2368acb0e4e) (w 0x1c6417681db03ba 0x24ac3f686270c72 0x55c1ca87250e1e 0x6619e827f062a))) (q (q (w 0x643fb85751581 0x18e41ca87270f32 0x55c57687df067a 0x1ffc18a846d0fce) (w 0x6603487d50fb6 0x243c321868f134d 0x9e23680f70cae 0x1fdc54889f31235)) (q (w 0x1f7c49987ed0cf6 0x92439586d515da 0x1a3433587fd13ce 0x1f6c32189a7066e) (w 0x1f9c07b8657121e 0x9c3f8815708da 0x1363218afe804f 0x9c1838aed0fbd)))))) (q (q (q (q (q (w 0x6423687e70faa 0x11b406387e68033 0x196a00cc7cd0032 0x1c3c3cc8af50142) (w 0x9e1ca87250e4e 0x14741ec8a030531 0xf5a034c46d0fce 0x1fea04ec94b14fe)) (q (w 0xa62034c09d00d2 0x2c3c3f880690c4e 0x11b43f387fd15ae 0x7d4013406988de) (w 0x1fb43138104813b 0xcf43ef828b08ce 0x127c3f8822b013a 0x1e642f48af50922))) (q (q (w 0xe6c39287270e1e 0x11b43f380690492 0x1f54189814f0fb6 0x643e087ff1012) (w 0x1fb45658a8680d3 0x1fc41ec84670143 0xfa2063c51d08da 0x135c2f989e902fa)) (q (w 0x2c6c082c5bb0c4a 0x1fc445f80c70ff6 0x31e23787fd0cde 0x82c104818703c9) (w 0xd141a386cd0052 0x8ac39d81e10e06 0x1e643f8863515ea 0x127c25384990e0a)))) (q (q (q (w 0x23ec1cd88550e4e 0xc4c0a7846d0492 0x1fdc06386110aea 0x1f6c3e087ff00d2) (w 0x183a014c0190faa 0x31e32780698516 0x21820a5c3ff0b3d 0x53c189833d04fe)) (q (w 0x1f43f68b6f0c46 0xe143f8807b0456 0x1a3423687db0c86 0x2b5c40b407b8ffa) (w 0x48c519404d809a 0x16dc02f407d8cca 0x12c440b8a8f11c6 0x1a34321807d0982))) (q (q (w 0x1f65778b0280bf 0x1ec271804d00bd 0x11b43f387fd0f82 0x6841b887ec809b) (w 0x1f6c32183850fbe 0x11b43f384b70d1e 0x1a3c25b86690646 0x92423687e70c86)) (q (w 0x1f9c213810c80bf 0x1ee321862708da 0x1fb2091c27d0fbd 0x1fc403d815588ca) (w 0x1f543e0804d00be 0xce2014c0290032 0x13621385911082 0x111c050810507b1))))) (q (q (q (q (w 0x1f9c1c2804c80bf 0x18a4413404d88da 0x1f9c0268643084e 0x6401487cd08da) (w 0x13658382188033 0x24b403dcaa50545 0x18a405f828905aa 0x1f3400c846d0fce)) (q (w 0x20bc26140198052 0x1f7a014c33d128e 0x1fdc3088029018e 0x17c3f881270e86) (w 0x1f9c21386270fb6 0x28609387e680bf 0x1e644048af50139 0xe5439287270e1e))) (q (q (w 0x11b411584d715ca 0x2840a7803b0c4e 0x9a01dc46d070e 0x11b411584d715ca) (w 0x294c26140278c4e 0xc7c4a0872f154a 0x17a43ef87a30c9e 0x9c3f8849f0052)) (q (w 0x1f243088127029e 0xe1c02f803b0fee 0x1ffc3ed846d0fce 0x192c1c08b12804f) (w 0x9c00c403b8c9a 0x8ec3ef40278532 0x2a9202fc7c101f6 0x1f7c18f89410ee2)))) (q (q (q (w 0x2c0a04ec33b067a 0x9c321833515aa 0x9e23687e70032 0x2cdc00881ad0185) (w 0x198c16180990676 0x53c00281a5112e 0xa8c3e08079011a 0xa2416a83870666)) (q (w 0x18a423687e70b22 0x9c3e680190ffe 0x1f3400c802711aa 0x1f9c04e8018804f) (w 0x25e2063c7db08da 0x8742f3855d002a 0xbb415780df02f2 0xaac31c827f05de))) (q (q (w 0x3fc2f3865c802b 0x5417782af0186 0x1a43ef863904fe 0x1f6c0fe8627084e) (w 0x8ac45f805f0532 0x1f6c0fe866f09c6 0x1e6439287190e1e 0xe5439486dd0e4e)) (q (w 0x5623687e7070e 0x44c2f480250421 0x76407e87c1093e 0x1f7c31c827f05da) (w 0x8744bc405f80d2 0x17a4156854502f2 0x1f0424f811700fe 0xbbc176806501fa))))))) (q (q (q (q (q (q (w 0x25043ef863904fe 0x11b43f381fd00f2 0x189c213805e80cb 0x1a8c133806502aa) (w 0x1b8c3cc80150fe2 0x1c94393870f0e32 0x1f9c1c28387072a 0x31c3ed87ff08da)) (q (w 0x5601387cd0032 0x17e23680850fcd 0x18444938029117d 0x1e6401d87c10fee) (w 0xcf41ca87271516 0x18c432787df0616 0x1f6c02f80150c16 0x11b43f380190cde))) (q (q (w 0x1fa200ac7ff004e 0xcec59b89170022 0x225c33182c30132 0x2340a78005034a) (w 0xa8c3e087df00f2 0xa2416a8a8b063e 0x18a423687e70b22 0x563e68019002a)) (q (w 0x7b4313818d0271 0x1440b87ed0fea 0xa2c046803708ca 0x190c05f894115da) (w 0x43201bc8d5066a 0x24ac3f68acb0c4e 0x1c3c01b87df04fe 0x1fc40ab83950e4a)))) (q (q (q (w 0x190c04e80270d1e 0x543e688d50fb6 0xde00c846d0fce 0x109c313864300d1) (w 0x1f7c18480a08077 0x11b43f380150076 0x1fc40aa80370032 0x5600a80270d1e)) (q (w 0x2daa00cc977154d 0xafa013c405081e 0x2e201bc28905a6 0xcf44f1403b8262) (w 0x1962ba88ac80bf 0x542034c53f0dc1 0xf9c2d0407f848a 0x1924334408587c6))) (q (q (w 0xbb410f8676813b 0x8bc0fb40a186aa 0xc4c1cd40c785e6 0x4ac33c40fb82a6) (w 0x2d0a07ec35705de 0x1c5c15682ed0326 0x6207fc27f0e42 0x17a200cc62b084e)) (q (w 0x222a082c56f0632 0x28b4330410d8512 0x45e32882048227 0x9b2093c5390821) (w 0x1efc093412b8c72 0x55631f89e082a3 0x1da20abc35303c5 0x16a450085cd0bd6))))) (q (q (q (q (w 0x5600a880082f3 0x15dc10583ed09bd 0x3140368a1a82fb 0x21943c683ce831b) (w 0x6862ae8a6514e6 0x108c5078ab9025d 0x15d4569412f884a 0x25ca034c069035b)) (q (w 0x37c49d41e1827a 0x18fc17788d301ba 0xec40b5835e83cb 0x21fc03e416b8772) (w 0x6b459d407d900a 0x2ac22b41ad8c22 0x122409d41f5885e 0x43616b810c8277))) (q (q (w 0x7de3af87991205 0x18442b3853b0a11 0x1d7c0c580648403 0x20f432d40658f32) (w 0x2664160420585de 0xb5c14480030152 0x10a421c81f88417 0x84616989f483f3)) (q (w 0xee41d983670d11 0x1ae06f806a8433 0x4a10dc63f10cd 0x15bc4624013848a) (w 0x87e1478878843b 0xd7a115c68d1141 0xecc1dc823b84ea 0x91e24d889a847b)))) (q (q (q (w 0x249a126c33115a9 0x6543db42558ec6 0x71e00d81c6832b 0x1772132c3f70831) (w 0x24c222426d8af6 0x9ee28e83d884f3 0x1fea13ec51d0b91 0x14943fd42858b76)) (q (w 0xaae29587fa8523 0x1fea159c5270ff5 0x14742e242b78a5a 0x6e628e81b8858b) (w 0x1fea0ddc51d0375 0x18ac3fd42cd8c5a 0xbd631287fa85e7 0x1fea17fc5b50ff5))) (q (q (w 0x170c3fd43078b82 0xc962de87fa863f 0x1fea0d9c1b30ff5 0x6d43fd41a7834e) (w 0x6c60d887fa836b 0x1fea194c94b0ff5 0x27943fd43439292 0xd2646f87fa868f)) (q (w 0x1fea1a6ca7d0ff5 0x14743c540c98192 0xd4641987fa869f 0x1fea1aac8630ff5) (w 0x14740bd4357952a 0xdbe47087fa82f7 0x26721bcc9610ff5 0x25643fd437f8a3a)))))) (q (q (q (q (q (w 0x6600c87fa8703 0x1f7a105c51d0415 0xcf451c438b8636 0x2dc22b438d84fe) (w 0x276191809c816f 0x183a0f2c30d03c9 0x4e21c7c42705e6 0xce00181ed0066)) (q (w 0x89c098805b0089 0x2b415e405b8766 0xb941d386890273 0xaf616d874c844f) (w 0x2c8a1cac887076d 0xe5e15e83b106ca 0x1a021d3c8c7115d 0x57c46b43c1850a))) (q (q (w 0x24421cbc39702bf 0x62c4bf43c7947e 0xf661678b66879f 0x15bc12285a910a1) (w 0x2a6a1edc6330a6e 0x29e421a43dd8596 0x1d943b086b90f3a 0x184c1df853f09be)) (q (w 0xbd4142868287bf 0xa2c18d82a087c3 0x4ae13f812a87d7 0x2a121f6c1a70701) (w 0x6e415f43ef834e 0xfc616982a28373 0x8021fac2cd158d 0x8061df84350bf6)))) (q (q (q (w 0x2c8c0d480cb0dc9 0xa2419582a08197 0xd4c07f42a185a6 0xfde34d87f081ff) (w 0x1fc20b4c1690fe1 0x1a3c3f844058d2a 0x102634b87f0880f 0x1fc2205c4b70fe1)) (q (w 0x12fc3f844118d3a 0x59e0b387f0883f 0x1fc2210c4b90fe1 0x12ec3f844238d22) (w 0x10be25a87f0884b 0x1fc2209c4130fe1 0x13543f8443989ae 0x113626d87f08897))) (q (q (w 0x1fc222cc4d90fe1 0x13a43f8445b89ce 0x11c627587f088cb 0x1fc220ac4150fe1) (w 0x5bc3f8447789da 0x125e25587f082df 0x1fc224dc4ad0fe1 0x134c3f844a1895e)) (q (w 0x58e0b187f08947 0x1fc20b0c1610fe1 0x5b43f8417182e2 0x12a627c87f082db) (w 0x1fc2255c4ef0fe1 0x13d43f844ad89e6 0x12c627887f0895f 0x105a25ac4f70fe1))))) (q (q (q (q (w 0x138c262441789c6 0x86616c8218896f 0x55210dc61d0435 0xb6c1cb41558c3a) (w 0xe5e30c83da85b7 0x25d2065c2e50195 0xf8c02643db8596 0x7de30881f6809b)) (q (w 0xd20e3c539038d 0x1844034403585a2 0x3f631f80fc80d3 0x812050c63f0141) (w 0x188405242058c72 0x78e30e81e2814b 0x4ba016c6210059 0xc942f1412f8c22))) (q (q (w 0x5c425cc04511ae 0x4d625584a9026a 0x1a0225dc40b0cd1 0x10e44b444bd8872) (w 0x28cc3028680897f 0x102c25585870bae 0x1316212866c8983 0x176256805d0955)) (q (w 0x132e209842f0955 0x1142266c2d31185 0x183a228c6270872 0x121a245c48b091a) (w 0xb6c15e4485890a 0xb6e48588b6857b 0x221a243c0430f29 0xfdc262448d82e2)))) (q (q (q (w 0x12a620984a8898b 0x21c2267c2cf13dd 0xbd41e044d18126 0x9b617f826c8783) (w 0x134e14482cd0c1d 0x12e226acad71619 0x12e6208817102c6 0x135e04982e101a5)) (q (w 0x1a1226cc2730bc5 0x11226dc6270872 0x21bc156422f845e 0x66413f82cf038e) (w 0x137620a85e0855b 0x275a271c4150969 0x5c402244e785b6 0x96c2f044e982c6))) (q (q (w 0x13ae24d866884b7 0x166a066c0cd0771 0x8ba276c3e307ce 0x85c027820f0266) (w 0x8be19a885a809f 0xcf416586fb1535 0x146a277c30b04fe 0xd0451544018802)) (q (w 0x37c071880e8683 0x13ce1f9841889e3 0x13c424c867308f5 0x3f452f86bb03ca) (w 0x17ec02489c50016 0x5f426f8a010bfa 0x22242f889ed030a 0x91429e89f713fa)))))))) (q (q (q (q (q (q (q (w 0xc3c319856b0316 0x1992005c84d0e32 0xfcc25a4049884a 0x11c016417d895a) (w 0x61614488a6805b 0xfce0b184590969 0x21b223dc32f0989 0x112c1e0449985b6)) (q (w 0x13161af82fa8783 0xcf402f88210e71 0x184451144f58596 0x13e6205866489ef) (w 0x1fe227fc2e3064d 0xa341514503810e 0x143620889f88a0f 0x20c1e587d11139))) (q (q (w 0xf2e1478b0a8107 0x62c59d8915038d 0x5bc1db41c7859e 0x974591450f8822) (w 0x3be07782f884bb 0x12ba288c40b0111 0x106425545138972 0x147e21580048a3b)) (q (w 0x14860b681610089 0x73c065801d0729 0x10443fe452585ba 0xb7411381d08a4f) (w 0x6942818004844f 0x9740654227844e 0xaec47680448197 0xe7c09c425d815a)))) (q (q (q (w 0x86416e85250d12 0x97209cc2270196 0x86609c81a9044e 0xb7400e81cd0729) (w 0x4e609c80cb044e 0x35a0f2c07703c9 0xb7406582190272 0x32c00b87e28197)) (q (w 0xb740ea41398fde 0x75609c88af003a 0x22bc00e80d50009 0x35650581d50272) (w 0x159c31c82550a11 0x4e629784fb0c22 0x19c2030c41500c1 0x35416e8a0b1202))) (q (q (w 0x7540fa800483ab 0x35431780b1112e 0x17e417840d585ba 0x37443241d585d6) (w 0xa4c1d341f581c6 0x5c400421985ba 0x95616b8185044f 0x15616b828900a9)) (q (w 0x1212ec3d7056d 0xb7616e8293864e 0x5c40081a50431 0x2a4210cc0cb0fca) (w 0x101c33486670936 0x86416e42eb8c86 0x122c24742198f9a 0xb542e581aa85bb))))) (q (q (q (q (w 0x5c40082890f9a 0x18a416182570fca 0xb5414480171002 0x66a0d5c7e50f9a) (w 0x1ff20cdc1a5154a 0x66c16181ab04e6 0x1f9c314828905aa 0x1f9400b846d1002)) (q (w 0x66e10c87b90f9a 0x1ee4144896b0531 0x1a241b382d90432 0x123a0cdc7cd0336) (w 0x69403d4137826e 0xb54144846d0fce 0x7443e682190f72 0x1ee0cd87cd05aa))) (q (q (w 0xeda0cdc5550c1d 0x234a0d2c41109d2 0x16bc0ef854b0e42 0x1e5c23986608357) (w 0x95e38e87190da2 0xbbc23a84790225 0x2a944a1411384ae 0x95e3e682df10d6)) (q (w 0x2a0f2c27f03c9 0x1e8c3ce870b0ec2 0xc3c308802b0f2e 0xb0e24d898c8017) (w 0x136a16ac42307c1 0x193c16a42f18846 0xe9e1fb84ba872b 0x235a1f0c415095d)))) (q (q (q (w 0x16c1d8447382c6 0xecc23983b080b7 0xb6c33444738822 0xa0e141887288eb) (w 0x182432280910879 0x55a048c4bb0cda 0xd142e34157884e 0x209438785ab033a)) (q (w 0x4be2fd812e833b 0xd1621584270179 0x262a23cc07b0fb5 0x11bc3dc44db9046) (w 0x6cc166825c8a07 0x14a614780048a4b 0x105a07fc63f01fd 0x1dc2784417963e))) (q (q (w 0x14ae186863f151a 0x5660a681590d89 0x12ea178c60905e1 0x1f52296c6490646) (w 0xfdc1d943318662 0x14be19782e102de 0xafa2a2c6a706b5 0x674392437b86f6)) (q (w 0x1e64272419d847e 0x8fe39287270e1e 0x1f52272c31d0fa9 0xd4c469454784d6) (w 0x214c2f4454b84fe 0x84a2a9c56f043a 0x147c5534213848a 0xb8419785828aab)))))) (q (q (q (q (q (w 0x15062a087fc8ab7 0xfa20b4c1690f81 0x19822aec49b084a 0x158630886330aea) (w 0xc3c467811d05dd 0x476319827f06a6 0x1fda2b2c94f0009 0x2db424c453f8a7e)) (q (w 0xed224ccadd09ce 0x3ba135c26b063a 0xc6403240ef86c2 0x181c1c787ec863b) (w 0x8fc26144e78c06 0x1f5211fc317093e 0xcd43ea44c38b16 0x15a64e487d4866b))) (q (q (w 0x41a08ac1150fa9 0x5c3d9456d8496 0x15ce1228a448ae3 0x115e313827b08ad) (w 0x1f522bbc9410fa9 0x5bc170850d8a1a 0x160e1708a588af3 0x362195c32b0fa9)) (q (w 0x1aa2036c0d700da 0x1ab2003cb2d000e 0x8343ea45858c76 0x7a60f487d4841b) (w 0x1f52279c4f30959 0x1c4c467420f841e 0x106620c84b48b17 0x75a162c2370589)))) (q (q (q (w 0x21243ea458d85ca 0x12f631384bc8b1f 0x2b1c458831b00b5 0xccc3ea459186ba) (w 0x9a613487d48667 0x1f52133c2670fa9 0x15fc3ea45958b2a 0xce60fe83388aff)) (q (w 0x1f5210bc2170fa9 0x8543ea45978b2e 0x7ee0fe81fa842b 0x1f5213bc1fd04ed) (w 0x7b43ea426384c6 0x166e0fe859c83db 0x167a2cec1fd0b41 0x7c43ea459f83fa))) (q (q (w 0xe60fe803883e3 0x1f520f5c1eb0fa9 0x25b43ea45a1912a 0x16b64a887d48b57) (w 0x1f522d7c9710fa9 0x22c3ea45b19132 0x16ce40387d48117 0x1f522daca210fa9)) (q (w 0x186c3ea45bb93f2 0x170658287d48b7b 0x1f522e1c7710fa9 0x7f407545c594d2) (w 0x172642f87d481d7 0x1f520f3c1e70fa9 0x7bc3ea45998b32 0x2160fe808483df))))) (q (q (q (q (w 0x52a063c1fd018d 0x27543ea414b83fa 0x93612687d48bbb 0x1f520fcc1f90fa9) (w 0xa843ea40338066 0x121e0fe84868543 0x1f52027c04f0fa9 0x96c3ea422f845e)) (q (w 0x2460fe809084b7 0x1f520fec5650fa9 0xffc21e426b84d6 0xbc28a43fb87f6) (w 0x936322824c8acb 0x182451780330a3d 0x179e48d85648bbf 0x6e600182950371))) (q (q (w 0x17ae151808f0671 0x57e1d9815f02d5 0x1b20f0c03f03c1 0x8ec0b540218042) (w 0x26320afc31b02be 0x5c411e416b8c8e 0x13c1d8423b86be 0x1b34096404f8772)) (q (w 0x8f61a987de825b 0xa922f6c1e9041d 0x7da2f8c28f011a 0x7de0c585750632) (w 0x1ffc3ed86130051 0x17de18a80648be7 0x3822fdc2370a41 0x15d453040e18c22)))) (q (q (q (w 0x17f63cc875f0dc2 0x13e22ffc1b30701 0x10a42ef4601880e 0xe9e19783a68bbf) (w 0x83a303c0930421 0xa5c08b84c504d2 0x45e272851b03da 0x8ee208823b08e5)) (q (w 0x226a262c3110e19 0x24e43e044e58622 0x185e513895a8c1b 0xb9c30dc86b1549) (w 0x15bc4de42e7854a 0x10843e0461f848a 0x740368ace8c4b 0x59e0b387c080db))) (q (q (w 0x12d2315c3c11001 0x6bc1bd462d8846 0x4b21bdc629008a 0x19840ed80e301ba) (w 0x1c743ce82ed05de 0x235c287412d8c72 0x18ee4bb80048c6b 0x1f9204ac0950f81)) (q (w 0x12f43f6463f802e 0x12f622f84090c86 0x16dc2be86010fce 0x175c25e46018c86) (w 0x126c26084ab0fce 0x190c2048a8f0896 0x12f424d822a897b 0x8aa260c60107d2))))))) (q (q (q (q (q (q (w 0x8ae25e84c1084a 0x7d225ec1df0a55 0x7d61768a8d03b6 0x130627e85630a15) (w 0x11ee547847b07d1 0x16e2285c16f12bd 0x202a2b1c4e908ee 0x102423d857d0c8a)) (q (w 0x15f629085ee88f7 0x8ae115863f1001 0x224c05d447b88f6 0x60205dc131031a) (w 0x24c4404131834e 0x191c20482c2831b 0xf02115c22b08f6 0x18fc45f42c38c9a))) (q (q (w 0x1f7a1e0c5cb0822 0x1f9419d833d072a 0xbba1cac63f1002 0xeca204c2ed0d5e) (w 0x78a23dc2e10636 0x10bc47341e386a6 0x128c038848e8b73 0x123e21d851880e3)) (q (w 0x8ea2f7ca9109f1 0xc5c3e0423b8636 0x10a432384d28c03 0xbfc20b826c8c87) (w 0x2b742c38499079a 0x14e43ff86990456 0x9b62a082270fca 0xb2416788290f71)))) (q (q (q (w 0x1ec40aa42ff8fb6 0x1f7c18782ff01fe 0x18740bf860f0ca6 0x10a40de87db036e) (w 0x1404683f082ff 0x20040bf8a0b06a2 0x168c1558b210986 0x13a20bfc291064a)) (q (w 0x2a9c25682b30362 0x140c0dbc5130bae 0x183c2428481149e 0x9b40bf83d713e6) (w 0x10a429c82270fca 0x1820bfc53f1642 0x119c3dc406182e2 0x139c155c58304db))) (q (q (w 0x14e411387e502fe 0x1204527850282ff 0xaac3f642ff871e 0xc9618787de8557) (w 0xf044f982ff0555 0x89c3f28b2102fe 0x155a0bfc53f0a72 0x5fc28a4227845a)) (q (w 0x1cd20bfc5410a7e 0xb8419342ff8636 0xd265058348864f 0x10444df848d08e5) (w 0x236c5b3435185a6 0x27cc56f43f18cc2 0x5fe0bf87a6882f 0x1582242c9b50fb5))))) (q (q (q (q (w 0xb840af448d8922 0x5fe0bf853e82bf 0xa63ed8b4d0051 0x91e309830b048d) (w 0x2d9208fc11f0f81 0xeba185c7f90126 0x13341b485b1018a 0xcac16b8289030a)) (q (w 0x38c06e85a6818b 0x75404181a3050e 0x1c6439f876105da 0x249c4ff87970f3a) (w 0x1f240ec853d049e 0x17fc0c0833b0ffa 0x1e410c81b30192 0x18e4252861302ea))) (q (q (w 0x1fb2041c5050ffe 0x32613d845f097e 0x11c04180930fce 0x1f94400825506f6) (w 0x24c3f382d70c7e 0x23c4ef82810f82 0x1ac408587df0ff2 0x802041c30b0512)) (q (w 0xac3ce873f0ec2 0x3142bc88010ffa 0x184c03c830b0106 0x1f0404987e7094a) (w 0x1ffc3fc808f0502 0x1f62015c2890d62 0x24c3f383570162 0x20e16b87f913be)))) (q (q (q (w 0x179c3f6845d0191 0x18fc40080930fce 0x1fe401587f70b66 0xae041828905ae) (w 0xb541a688d90701 0x31622887ec8107 0xf0417a83850105 0xa2064c0171002)) (q (w 0x1f043ef87ff0c22 0xa61998a2f066a 0x31620e83d30189 0x31206ec5070525) (w 0x31605281970836 0x96c22681610969 0x2c9c3a5810b8826 0xa1417a80830586))) (q (q (w 0x18e42f983c1018a 0x1f6c3ef827f067a 0x5c40087ff0c22 0x16d4041c38516ae) (w 0x1f9c5a987f70056 0x1f0408a80dd0126 0x170a0c2c2930a02 0xcf43ef8a2f0c9e)) (q (w 0x65e00b88010676 0x244c08886bd0ecd 0xc042ac802501b6 0x7b4327858f0b5a) (w 0xdf2012c28d145e 0x114c05782f11312 0x117c3f6843908a2 0xfb413d802508d2)))))) (q (q (q (q (q (w 0x20040c287cd04ce 0xac1c28017062e 0x1e41468b530fee 0x37404987e7094a) (w 0x4543ff85010f82 0x11a42bc40258526 0x24c3f380250fca 0x65c1ee402581ba)) (q (w 0x1f340ec8130815f 0x1c6439780af05da 0x65c1c487970f46 0xcac04987e50fce) (w 0x18e4188829f0546 0x1f042da87df04fe 0xa3408a87ff0a02 0x943fe802b0fb6))) (q (q (w 0x27cc2e240af8526 0x4464f9829e81bb 0x37c38c81770001 0x249c102800d0f2e) (w 0x159c30881391212 0x115c3f640018c72 0x26421a841b0892 0x428c87f6801b)) (q (w 0x1f6c19e827f09de 0x1f9451787df0056 0xc1419987c10656 0x3743ff80af0222) (w 0xad2000c0250ffa 0x105c03c8193001a 0x200431089f30546 0x12941dd84ff0c7e)))) (q (q (q (w 0x1f340008a590fce 0x1f0405787fd09de 0x1e7439f870f0666 0x1e5c38c82ed03b2) (w 0x18e419587e5067a 0x1f7c01587db04fe 0x1ffc0888305145e 0x184c483802501ba)) (q (w 0x1f043ef8a590fce 0x1ffc0888333145e 0x26240dd400181ba 0x21c0f685c3082e) (w 0x28bc2bb864f13be 0x2004171802b0516 0x3600082e10c7e 0xd3c0dd80410b41))) (q (q (w 0x1f1c17540af882e 0x76417686390ffe 0x21c3e08309015e 0x18fc40082e3011e) (w 0x1c44373833d04fe 0x1f7c02f870f0e4a 0xb843f28875001a 0x4164802b0fb6)) (q (w 0x241c3ff40af9696 0x2bc19983350f82 0x1f7c02f87110f32 0xb2401587db001a) (w 0x417087e510ea 0x1c9c3cc84e4801b 0x1f043ff84a51536 0x2be3fe8333066a))))) (q (q (q (q (w 0x18e43ff846905d5 0x2a6c392871905da 0x2004057821503b2 0xcf413f87fd0c7e) (w 0x3d2057c7e50fb6 0x894047815d0116 0x85410b87c1135e 0xba405783050612)) (q (w 0xb8c43a82c90056 0x41708b530fca 0x277a045c4330802 0x28bc2bb821503da) (w 0x2bc04587de815f 0xc02045c4330802 0x15dc24589df03da 0x23dc3ef828b145e))) (q (q (w 0x165401787ff0c9a 0x1ff4127808b0ab2 0x1f6c0068b5305ea 0x1f9443a82c90056) (w 0x4170863f1002 0x15a41fc85dc801b 0x184c3ff83351232 0x4170863f001a)) (q (w 0x1f2447b400d8866 0x11a4203408b8ffe 0x93c045822f015f 0x200443a82c90ffa) (w 0x10cc0068b350c7e 0x1f9401587db0fbe 0x79a06ec00105c2 0x23c3e080831232)))) (q (q (q (w 0x20043f288750056 0x1fdc00082e10c7e 0x11a40644083801a 0x374041898701eb) (w 0x417087e50056 0x18e412380c48107 0x1c443cc833d04fe 0x23c56140c580be)) (q (w 0x8bc20387c70f82 0x1c3c39280c50ffe 0x1f6c3ef808300be 0x1f9443a82c90056) (w 0x4170863f1002 0x10cc0068b350fee 0x854028837480bf 0x193c0f685c30b1e))) (q (q (w 0x20c4ef85768107 0xb8431f880100be 0x93c045405f8002 0x42c1f440838b96) (w 0xb0c14280c90c96 0x20c45f80c50ffa 0xcd401487df0ffe 0xac3ed805f145e)) (q (w 0x20043f288750592 0x1fdc00082e10c7e 0x17e219800d166a 0x1ff43a5864d01e9) (w 0x1f6c1748083018a 0x1f9443a82c90056 0x4170863f1002 0x10cc0068b350fee))))))))) (q (q (q (q (q (q (q (q (w 0xe62045c7ff00be 0x17c2e584ed0066 0xb8431f88010c9e 0x28bc145800d0002) (w 0x18b2006c08b0fbe 0x316225816d082a 0xdd42de85c301e1 0x1ff43a58469018a)) (q (w 0x1f7c517864f001a 0xb8431f88010116 0x272006c05f0002 0x277c0f68753015e) (w 0x200402f85990aee 0x3419a82e10c7e 0x54c3e0408b8002 0x16ac1a1808f071a))) (q (q (w 0x3419a8398813b 0x2742168b3c815f 0x17c2cc8433015e 0x22c3ef8875049e) (w 0x79c3fe802b0fb6 0xcd431f88011232 0x417087e5001a 0x101c275408b93e6)) (q (w 0xcd448c85990116 0x18fc400805f001a 0x10fa006c00105c2 0x1202fc429092e) (w 0x6343f3408b8be2 0x8fc1a1409d801a 0x28bc14d87df067a 0x22a057c2c90fb6)))) (q (q (q (w 0x1f04057808b89a2 0x27440b87ff0966 0x10a4049805f07ce 0x1f9431f88010c9a) (w 0xac000887505c2 0x1f9a04ec00d0fce 0x1592045c00d0116 0x76412c40af813a)) (q (w 0x16dc064855711fa 0x1f7c19e827f0c96 0x106c05240c58fb6 0x1d6c21780c9087e) (w 0x1ff43a580c507d2 0x1fdc01486110106 0x9fc19e8639015e 0x28bc19a87df0ffe))) (q (q (w 0x24c04e808b060a 0x1f94400800d0fce 0xb2443a82e10c7e 0x3601587db0002) (w 0x9042fb872714a9 0x22f403286f68053 0xae3f283150036 0x1f943ed8b5711ed)) (q (w 0x22e30589368107 0x27613884110a15 0x2002052c4391001 0x77c00440af8846) (w 0x272c0ac88650d82 0x261cd814d14c6 0x1f02062c3370f81 0x157c00440c98642))))) (q (q (q (q (w 0x3ec0c8834110ca 0x261248393067e 0x29c2026c3e50099 0x193441c897709a6) (w 0xca41eb842709aa 0x14e41c082f5050a 0x3760bf81bd0a82 0x5aa078c9430f99)) (q (w 0x129c25e40f587ee 0xcb42b0854b0f82 0x1e7438e83050656 0x2aba07dc27f06a6) (w 0x224c155410b8826 0x42c1e884d5092e 0x128c0db41118782 0x145459082ab05e6))) (q (q (w 0x42c1e881110876 0x16c16041118782 0x16e1698289006e 0x200208ac38f07ad) (w 0x116422a4131880e 0x200205ac62f016a 0x181449241398896 0x2f40398074829b)) (q (w 0x108430085e880e7 0x14c13240758922 0x2ce05987e480a7 0x3d20acc28b0bbd) (w 0xa5c01940f58936 0x57616985908067 0x15ca00ac0170029 0x4cc0f0416b8a7a)))) (q (q (q (w 0x5de16d85ee8267 0x84a0bfc6210559 0x18640bc41858a6e 0x636309820082f3) (w 0x3fa048c4750121 0x18740ab40ff8c3a 0x64632081aa82af 0x792089c6370225)) (q (w 0xc5c0d04197861a 0x4b6187812c8343 0x20020d1c30d03e9 0x18a440041ab8c9e) (w 0x7563138800836f 0x20020f0c64b1001 0xbd440041e58c9a 0x7d6349880083cf))) (q (q (w 0x2002100c3731001 0xa1440042138cfe 0x8962db88008433 0x2002117c5bf1001) (w 0xd8c400423f86d2 0x96618f8800848f 0x2002132c36b1001 0xddc400426786da)) (q (w 0xa1618388008503 0x2002143c4051001 0x1a1c4004293889a 0xa6e3418800852f) (w 0x2002155c6851001 0x1a2c40042ad8d02 0xb5633784e08587 0xe0a13ec66f04f9)))))) (q (q (q (q (q (w 0x3a43e042e98cde 0x23e04787c081d3 0x1f02175c32d0f81 0x107c3e042f18942) (w 0xc1e19987c085eb 0x1f0208dc11b0f81 0x3dc07941198232 0xe607b803881e7)) (q (w 0x5ca04bc0f7012d 0x3dc25b417381ee 0x3de07b83388613 0xb1615682c50555) (w 0xf5a09ec13d0f11 0xa1415682b7014a 0x109c1fd87568617 0x124404a8afc861f))) (q (q (w 0x1d7c2fe831d09be 0x18443c9818b0dee 0x12440fb8624863b 0x2c543128444863f) (w 0xca6100829a8643 0x10fa196c0f30605 0x1e22199cb150c4a 0x8aa19bc427014a)) (q (w 0x1baa19cc7e708d2 0x2c4566433f865e 0xcbc03e40b18fda 0x4da03ec3390d32) (w 0xc943ff4137827e 0x7940f083e8864b 0x1fb423087b88673 0xd0e13687ec8683)))) (q (q (q (w 0x2121a6c48f0f4d 0x149428f434f8f4e 0x18e40d684d3071e 0x1f6c11d82890fbe) (w 0xc6416882cf0fca 0x1ffc3fb87cd0f72 0xb24248822b0c4a 0x15fc2a6854f0af6)) (q (w 0xd46175835086af 0xb4416787e50fb6 0xd5c26387b90f9a 0xb461ff822b07d2) (w 0xd5e0db823f0555 0xe7c20a827d0bc5 0xd021b1c88706ca 0xb3c3ed828912a6))) (q (q (w 0x125c3dc87cd0fce 0xb46168848108fe 0x18cc3fb81ad0691 0x12d423e82931642) (w 0x18d42a382750bb6 0x8ac3ff84910a1e 0xf0415e830502de 0x1fdc0d6803084eb)) (q (w 0x11f43a58b2105aa 0xf0415e83050922 0x9d411f863306ce 0x105425a822b0ffe) (w 0xb243ed8275110e 0xde213ac16f0782 0x9941198a9d0332 0x4cc04c8045017a))))) (q (q (q (q (w 0x10541db89730042 0x1c3c25a85d70bb6 0x1f9c30986610f2e 0x1f342ac8491092e) (w 0x3419282a902de 0xf040af87df0c72 0xd12010c22b0ffe 0x176c51a83b70266)) (q (w 0x131c04984b509ae 0xffc11580211642 0x86154816f0782 0x2f2099c2eb0cf9) (w 0xc9c09f83418fa6 0x11f459084c709ae 0x9d415481330042 0xb4416483ff02de))) (q (q (w 0x3da13ac7cd0456 0x1534491829b0402 0xffc1f484c70a9e 0xa24006863f036e) (w 0x25dc1058004868b 0x6dc240847f0c56 0xaec0d6830a8417 0x8043ef80d30c72)) (q (w 0x1fdc0b3808f0536 0x2c841a2854f0a9a 0x3418a820b07d2 0x1f9431f8b59036e) (w 0x1ffc1e087cd04ea 0xb241ff84910456 0x50c31a427585a2 0xd8c15e414382de)))) (q (q (q (w 0x2b40a142bb8822 0x82c26982bb0c6a 0x131c1f384810906 0x10441ff822b0266) (w 0x50e0de807a815b 0x8bc14b420b84ea 0x75c20a801e8577 0x13a4286401f8bc6)) (q (w 0x116c0a084d8857b 0xb460f382ad0536 0x5860b0847709b1 0x105a059c0b30f71) (w 0x34c06b8087039a 0x9cc16484b5027e 0x9d40b085510bc6 0x227c263808e810f))) (q (q (w 0x1f9a09fc28d0546 0x21645b481618fb2 0x21c22d813f000a 0x9d41f382c90456) (w 0x131a043c3c107fe 0x27409fc2eb01ce 0x99c1328044839b 0x73611581cc84cb)) (q (w 0x9c420882c9003d 0x82c04382738166 0xbac1dc408784ea 0x125c1f4434582d2) (w 0x82c13982748693 0x1e9c2ce800c84e7 0xffc04383e9092e 0x12d2043c2730456))))))) (q (q (q (q (q (q (w 0xaf405942738282 0x167215ec2c9001a 0xfa424b82bd0f4e 0x15340e882350416) (w 0x176413a822b07fe 0x1e9a043c0870592 0x6243f341d194b2 0xffc1f484970417)) (q (w 0x9601282758a9a 0x167423681d10f71 0x125c3f3822b004a 0x961ff854d07d2) (w 0x11f411785210969 0x17541ff83e90c7e 0x9d613a85d70a9a 0xfc215ec22b0ffd))) (q (q (w 0x18cc17c87df0622 0xe8c274822f0462 0x156424884b50752 0xaf430985d7010e) (w 0x1f6c178848308fa 0x17543f387cd05a6 0x96012827505be 0x11f401284b90969)) (q (w 0xfa42ea82750bae 0x15341a4854d07fe 0xffc1a4402587fe 0x1213ac36f0463) (w 0xacc1eb842712ca 0x8c42a7802504ea 0x1814568834284eb 0xace17982310af6)))) (q (q (q (w 0xacc307427584ea 0x153c13a828f0856 0xd3c26342318462 0x176c23b83450b76) (w 0x104411883ff0456 0xace11887a684eb 0x131c175827308e5 0x151c46b82b3010a)) (q (w 0x8ac13a85e30972 0x1044118802507fe 0xb84118820a804b 0xc640344025804a) (w 0x2c843fb874b09f6 0x2ae2118c7ff0c66 0x1dc08985090136 0x1c3c38c8761055e))) (q (q (w 0x1e5c3ce835304fe 0xc6418d86610fbe 0x13ec29885430fb6 0x1ec3a582570c22) (w 0x2c843dc87f707d2 0x189411882bd0c66 0x8ac0c487e7092e 0x21c1ff85590922)) (q (w 0x21204dc0250c32 0xd22042c22b03a2 0x21426381cd0af6 0xffc1158271068a) (w 0x2162bc82e10822 0x94248822b0461 0xb8404281330f9a 0x843ed41cd8136))))) (q (q (q (q (w 0x11f423f8497015a 0xb840428133039a 0xaec27440218136 0xb204dc41108ca) (w 0x9fc19d8265001e 0x1f6c38783b70f72 0x1e5c16f8271010a 0x6b433087cd00f6)) (q (w 0x124430884fb0a62 0x9420880870ab2 0xb611587ff0c72 0xffc2ce84970f4d) (w 0x622042c3e70456 0x1f9c04280ad801a 0x8431f4085892e 0x95c1d0809a839b))) (q (q (w 0xd143ef84c7005a 0x1f3416f82710476 0x1d2c1e083ff0456 0x7340428b210fee) (w 0xa2c12382fe805b 0x18e4034802c8137 0x13ec04d87df064a 0x8ac3ff8491004a)) (q (w 0x1fdc1ff83e90e96 0x960e680851642 0x79c0e181930615 0x6b429f818b0482) (w 0xef4407402d862a 0x63c08982af00ce 0xcf44648509030e 0x13ec564862104fe)))) (q (q (q (w 0x1ec16887db0a62 0xf04043802d0f9a 0xfa42a6854f0a86 0x1c6438781cd07fe) (w 0x1d843d186fd0f2e 0xc5431c86610f3a 0x18443a580250fca 0x1ffc0428b210fee)) (q (w 0x1f7c2ac84910456 0x19e0db8328805b 0x1bc0648a35098d 0xa5c18182fb0526) (w 0x9b2037c6050516 0x117c3f3409b913e 0xcec1ed87cd0136 0x79c0ea87ed00de))) (q (q (w 0x2c843fb85510ab2 0x8ac3a580250fca 0xb403387db0516 0xfa42a7854d039a) (w 0x1be1e083ff010a 0x24d418587110d91 0x14fc0c583db03ee 0x26c3e64113862a)) (q (w 0x188c0b086250226 0xa6c052833b0fda 0x19c3ed806f055a 0x943f2802d0516) (w 0x153c2a687f7039a 0x2143a583e91642 0x124411587ff0782 0x9604383ff0ab2)))))) (q (q (q (q (q (w 0xb605281d5107d 0x1be05281d50559 0x68a042c3530345 0x21e1a981970792) (w 0x26e14580c90549 0xff408f4113812a 0x7362e18aa4832f 0x47a0cbc1970641)) (q (w 0xa1c1db41c18382 0x7d414d41d1847e 0x96413b42318432 0x8c6118829b076e) (w 0xa140f08227056d 0x185c4f3422783ce 0x14ec3fb426d8492 0x8942ab42738ffa))) (q (q (w 0x9de05282aa84eb 0xa6a157c2931089 0xafa159c23f036e 0x24c05140eb81d6) (w 0xaee20684da8147 0x16a137c17104dd 0x12ba15ec23f036e 0x4e41ab42138426)) (q (w 0xff409d811885a3 0x189458a81968233 0xd5c05280b88277 0x1b9415f808b052a) (w 0x6dc0b184e90352 0x8fc14382d90196 0x8dc14080448117 0x494111804a8197)))) (q (q (q (w 0xe6c03f81cb0b9a 0xa439386f70efa 0x15d43fe853d00ca 0x12e120818b062a) (w 0x1bc256863114ed 0x86422f87ed014a 0xf043088167127e 0x1f6c08687d880cb)) (q (w 0x137c3b0879d00ca 0x15d4047853f077e 0x12c120818b062a 0x2fc00687e50f9a) (w 0x32408c40658fee 0x4ec13c8203095a 0xf0403287e70c4a 0x343f287cd0096))) (q (q (w 0x59c05f87f7011e 0x1960d580668097 0x19e0f381e10615 0x4c417a80c50cd1) (w 0x12c3ff81199232 0x25418389ce8097 0x49602581890fce 0xaa04dc09b0fbd)) (q (w 0x12c3dc87f70a7e 0x1f3408c87ff024a 0x2d6404787f88057 0x1f9401589d30056) (w 0x12e3fc8b568057 0xaaa015c02b0f99 0x29403784ad0bf6 0x1ba08cc1311232))))) (q (q (q (q (w 0x5ca092c1e1044a 0x125c09b84ad00ba 0x132c09283e903ca 0x1760528337084e) (w 0x19410080eb0605 0xf3a032c1b70356 0x1294082879d0ec2 0x1f6c478839481d7)) (q (w 0x1e4080810d0722 0xc5c1df83df0e0e 0x1ff42ba82410316 0x7dc37b872701d6) (w 0x117c3f684a5001a 0x1f9401587f70a7e 0x100c25a41018fce 0x168c11b85cf0a42))) (q (q (w 0x754052806f0556 0x1d843bf845f0fda 0x14fc086c56b079e 0x90448c822b0ffa) (w 0x1f9c3f2800d0ffe 0x1ffa080c1010fee 0x1ff43fb800d01d6 0xac0808131015e)) (q (w 0x9ec01840af8fce 0x2d5c3ec80a512d2 0x11b43dc87e7015e 0x1f7410340318fce) (w 0xb5c38587610106 0x36438087a30f3a 0x884008803d0342 0x1fc0e581450292)))) (q (q (q (w 0x1c9c37b82530736 0x340c580290bee 0x14f412785670126 0xd22014c3170c22) (w 0x79c15b403d885e 0x1d7c2e386e080ff 0x70c37a86f70e1e 0xf5c03f40838316)) (q (w 0x8641ca80830326 0x15d40c58611127e 0x3cc032407f801a 0x1f3c02a80a901ee) (w 0xa2416b8255036e 0x49401e40558126 0x1543ed807f149e 0x1ff445f805f0482))) (q (q (w 0xa4049800d0a7e 0xc43f2802b0fee 0x24c02540298cae 0x2f2014c0310052) (w 0x51406880d90572 0xa4c19d80110722 0x1bf4156829b0396 0xfa43b3854d0e5e)) (q (w 0x5341dd88a509be 0x144427c8a4f04f2 0x15ac48c81310816 0x1ffc02f818b0626) (w 0x14f41278093001a 0xa43f2802b0fee 0x8ac3fe404b8062 0x12c032c7ff00ab)))))))) (q (q (q (q (q (q (q (w 0x20ac3ed40298052 0xc43f280290596 0xa2c51782e68053 0x1c9c42387b88097) (w 0x23dc3ef804b0bee 0x14f418b86110552 0x732025c567049e 0x1f7c2bb8201145e)) (q (w 0x17dc49384c50c62 0x1f6c51487270f32 0x14f42b3804b0f72 0xd0a025c3170c22) (w 0xc445f87fd00ba 0xa4025802b0052 0xc401587e50fee 0x12e3f2802913a6))) (q (q (w 0x17617383350ffd 0x1fe29e801b037d 0xdc439880190fd9 0x2464205852d0fbe) (w 0x9040a787ff0fb6 0x12c3dc89f300ba 0x1f9401880290056 0x1fe03f88be8107)) (q (w 0x1fdc02e83130106 0x53c4f9803113a6 0x1f94014804b0f72 0xcd425d405d8056) (w 0x20e3ff89190262 0x53c14d833b0069 0x6414c4035836e 0x2e200cc9190816)))) (q (q (q (w 0x29445282c70cbe 0x166c0218235046e 0xd42a6837f058a 0x27cc3fb85cb0032) (w 0x246427c840b036e 0x1ffc02a852d0fbe 0xc4c03f80830f72 0x274c3fb805d0106)) (q (w 0x12c3dc814f0062 0x1f3401587e50052 0x23c43b82a68033 0xae149837c8053) (w 0x6ac03780cb0555 0x1062018c0a503aa 0x109411b819f1026 0x29408c806f0556))) (q (q (w 0x8ac098891903aa 0x12e0b684e2806b 0x82a02ac27b055d 0x17ac31e405d801a) (w 0x13da03fc60b0356 0x12041c9ff0bea 0x2a62be89f31312 0x1e4054408f811e)) (q (w 0x1e7439f8761031a 0x23e04784a5020a 0x23c04185a30585 0x257430a82490a76) (w 0x2941df83150aea 0x1541be408383aa 0xaac018822f0432 0x1ff445f804b00de))))) (q (q (q (q (w 0x35405281d50106 0x1ffc171807f088e 0x1f6400c87e50fee 0x1f9c0c487e700ba) (w 0x1bac19180348063 0x1ee40de807b02c2 0x6401887e708da 0xc405180188063)) (q (w 0x1ee405980148063 0x1f9400c81bd0552 0x640de84790062 0x6600687b8802b) (w 0x622018c2cf078d 0xd600a87e70c1a 0x189417580950381 0x540b4803500ab))) (q (q (w 0x176123847a806b 0x1e743b083bf09bd 0x1f7c31c866100ff 0xc640b7853f00ba) (w 0x643dc818b0aea 0x129400a82870fee 0x2cd43ff87e71366 0x12b2041c0350f9a)) (q (w 0x23e05283370176 0xfa40f0828500dd 0x28e047842f092e 0x2fc15480a98532) (w 0x1fb2057c015050e 0x2ce13d8467005a 0x26404f83370fd9 0x20c05980ae8173)))) (q (q (q (w 0xcac15e40b38032 0x5414380b30fb6 0x137c1dd82788167 0x15d40c5875f063e) (w 0x2f4052804a8177 0xedc3fe826704ca 0x5bc1438239048a 0x78401e81d28097)) (q (w 0x99411840bd8126 0xfc1a040cb83ce 0x32a01fc16f09ae 0x71405e803f0332) (w 0x4405d86f70096 0x24c193853f01b2 0xa1c15482e109ae 0x5bc3fb87cd0316))) (q (q (w 0x1f6a008c7b9002a 0x543dc80110c0e 0x4605987ff0106 0x1c3c15885f913f9) (w 0x2cec0cc85330eba 0x2e405784fb0c42 0xc643fb87cd059e 0x12e5528210807f)) (q (w 0x8fc0db80370366 0x13ec57440af802a 0x5743ef8639015e 0x4401f87db036e) (w 0x1f343ff80b30632 0xa1c3fb80350106 0xa1414d4011802a 0x68a01ac1e703c2)))))) (q (q (q (q (q (w 0xb943dc403f83be 0x22c041c689076e 0x1b2045c287047e 0x9940b887b905ca) (w 0x4405282930116 0x5bc3dc406d802a 0x54143806d0106 0xa62036c2930022)) (q (w 0x95a036c06d014a 0x742c6408b8656 0x4413282670d12 0xa1c1a2401d802a) (w 0x7600e87b8814b 0x1a9c0c780c10d65 0x68c36280f9078a 0x7740ef81db1036))) (q (q (w 0x1af417682ef028e 0x1e8c3d0871900d6 0x20425286610f2e 0x15d413f86390c22) (w 0xb413d80a280d7 0x294195806b0fce 0xa1c16f826f060a 0x1f7c0de807b08f2)) (q (w 0xfa035c0bf008e 0x1b9c09682ed094e 0xfe31c87110e26 0x1662578059039d) (w 0x19c27d85311491 0x1e5c2a187190346 0x4b433083490ec2 0x64c02c8491085e)))) (q (q (q (w 0x11843f3803f056a 0xc141a2832b0aea 0x27c31182df04de 0x9fc00e806b0fda) (w 0x1a2402381710c72 0x91c13382650fbe 0x11e430882870676 0x6f43fb801500da)) (q (w 0x13cc1f9401d8022 0x5bc1db827111da 0x5f41f4403f85ca 0x79c01a82ab03ca) (w 0x19843cb812b09f6 0x188c308841d094a 0x17c09f40358c72 0x1f9c049817d095a))) (q (q (w 0xbac02e87df006a 0x98c2ba803f0fda 0xecc1db8083060a 0xa1c3dc82e502de) (w 0x1fdc00a806d08f2 0xd600e8011037a 0xecc1d881630e65 0x26cc217808e807f)) (q (w 0xaac0f281e107d2 0x1b403d828703aa 0x7400881bd002a 0x2a92008c035017e) (w 0x4414c401d834e 0xfec50b4011806a 0x11e0ea8276806b 0x52008c0110ffd))))) (q (q (q (q (w 0x1bc072405985c2 0x26343f3855d0a9a 0x12ec02c87b91016 0x246400a8287073a) (w 0x15342cd405d8022 0x2634126855c80cf 0x4400a82871232 0x1f340c583c680d7)) (q (w 0x1f9c1da81950472 0x263425d855908ca 0x8ac3fb832f1016 0x11c02c87b90592) (w 0x54143891900ba 0x19a023c06b0022 0xcbc405805995ee 0x1740358047052e))) (q (q (w 0x8ac48c8015050e 0x16433340478022 0x5416f804680b3 0xa5c2328668808f) (w 0x246414383b3007e 0x118406b87b8807f 0x185450481e700e6 0x176143891900de)) (q (w 0x174167810d0f71 0x1ff43ed87ed0a7e 0x99c11f87f70f9a 0x15c11c84bb0fce) (w 0xee4134805900de 0x11c01f826502e2 0xa1c00889190456 0x4400a832f002a)))) (q (q (q (w 0x9bc132803e80af 0x11c02b832f050e 0x11bc008c0150022 0xfe47283e8802b) (w 0x1f9c2318acb1469 0x4423487e70126 0xe1417580288023 0x4400a87b88053)) (q (w 0x5607387e68023 0x11e3ff807d0ff9 0xaea018c0310f71 0x235a02bc7b9059e) (w 0x1661da82fd01d2 0x1f9202ec5490a55 0x19e00880170c1a 0x4400b807d0fc9))) (q (q (w 0x43c55187f680d7 0x1b63fb857505c2 0x277c23480a70fcd 0xb843e6806d07de) (w 0xc6400880170fca 0x1b6033806b0ffe 0x1be00880870fed 0x24c03783eb0fbd)) (q (w 0x24d426084690fce 0x62c29f824309be 0x5c3f282e100da 0x1c2c3cb87190aea) (w 0x19743ce87610f46 0x1fdc308849f0c66 0x1ac3ff83190022 0x118c058406780ce))))))) (q (q (q (q (w 0x6f423487e70126 0xb8403384790fb6 0x1ff400880170fca 0x1ae4c080f080cf) (w 0x140a036c1e30f2d 0x1740aa406780ce 0xc3413f83530a96 0x196033806480bb)) (q (w 0x102c19783f70121 0x1ce31f801080df 0x277c06980ab0009 0x244c1f787d900f7) (w 0x12942b0879d0ec2 0x5bc00887f70aea 0x10440af832505c2 0x27417580650cae))) (q (q (w 0x1f6170801500ce 0x15d4252807f0ac1 0x195c0af83250022 0x1f3429f87f70316) (w 0x104403e813300ca 0xb8400a806705c2 0xf8200ac0730f72 0x11b400a407d85aa)) (q (w 0xd7c1b0807c80ff 0x182421487df00b2 0x27c3ac8443023a 0xb3c3f683fd01b6) (w 0x95c449811f0236 0xbac31280950fb6 0x194008835102d2 0x19c0398411002a)))) (q (q (w 0x123202cc07f0fce 0x1fb438c8a4d0f2e 0xeec1de812f0a56 0x1b445648509030e) (w 0xd4c07d81910ec2 0x95c11d87df04fe 0x19c0de82df08f2 0x1f9c03986330aea)) (w 0x4430c831900fe 0x13ec00a8531001e 0x1643fb80650c22 0x1f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12349284396),(3,3300651857648284734894480960202066679071744018),(4,3568527589382517885847540950238159008042426409),(5,38388006967745190874685481),(6,1253420),(7,8892357557159293935661),(8,1867902),(9,732894659248524229666949767173),(10,1085492862038417432),(11,1040449),(12,360472),(14,959359640570863718),(15,633898146676225420341676277856),(16,8892398118148678606944),(18,132507057758304),(19,7748194941032397636698394226704414),(20,106113140064284),(21,552179293008115110560371032160),(22,968391031161602144),(23,130307497607212),(24,3083206066848656155116194561859620),(25,9224353924940186279980),(26,1067478470778069202),(27,1107991623957405862),(28,112159648751645),(29,963858841145106578),(30,128657693253728),(31,9335106460721517985940),(35,12953026672),(36,9445872513899808006240),(37,117110941868194),(38,132506520821965),(39,77379960187837152614547500),(41,16107839629),(42,8412674670445795737628),(43,3083206066848766889623832347615268),(44,1085492862038417436),(45,9445840957363247874231),(46,7748657933325808264366784394797060),(47,120410818642016),(48,72844901867707118069547104),(50,125352647983149),(51,125351842553901),(52,309521885785527021148983107625),(53,869298093047480348),(54,115158117364070868694007863),(55,9335133482318543192109),(56,619036518643411235719775191136),(57,1867968),(58,114856107283605798574096449),(59,94905362591999278646140963),(61,968375085827358873),(63,1085492862038745133),(66,427415756821848233555080683415348458004496),(68,120960574496915),(69,117110940729384),(74,14295408668),(75,954846693886672925),(77,9932587036),(80,945881095376874730880709836847),(84,633889682129308639001620250649),(86,696364),(90,968389380887797856),(91,74356870952116174965637266),(94,1130520614727041120),(98,16980090908),(99,860291444153532461),(100,12685107228),(102,77378373745326615895908489),(103,37783433377473435774976036),(110,125908376428585),(112,38388006967746293204885545),(118,139101174309027),(119,8080543202379509874847),(121,981871590588432413),(122,139102919336032),(123,9298023808194400591901),(126,945881095376874730880709836831),(127,1072109877234322727232214597687),(129,1108014715043799218),(130,14020088508101261893661),(131,13577312604388730470417),(133,9445818445962650452064),(136,596751481983967597704218722400),(137,14295719964),(138,1126017018187104358),(139,71335072925421716334993452),(142,314474551087317579502536835094),(143,8117414157133011845148),(145,16979755066),(147,89464310932989713259479065),(148,14295441448),(152,141304223744096),(154,77380144776886075368718432),(156,122610244370528),(158,999917328870662303),(161,1499305),(165,9298240007368016109613),(168,111527207140956695697866777),(171,124829523934498700973768759),(172,117112149860396),(173,120960574570649),(177,106113677910112),(178,14295728156),(180,106113677393948),(181,13577312605488040747049),(182,88520954880096),(183,106113677860960),(187,9445872502353728020576),(188,2576175538829722858174211936452656),(189,619041354936859388411511070823),(191,31132127517084458569465881),(193,732891937394538163725098360867),(194,314474553190503135473471692841),(196,1245269),(198,881516071278052979924819157012),(205,9076856545638199115939),(206,279805884750127968634798530607),(210,72844901930778955745706080),(211,92919941062758),(213,16845856894),(214,309521885859327508242703425577),(216,96218475946086),(217,100616522457190),(218,100617059360870),(219,16577388670),(220,609123930094064863661878567015),(221,819750800968704103),(227,37782732347130147831619609),(232,58337460022480482365063264),(234,16577650814),(240,16846250110),(241,124829523920987902091657271),(242,16846119038),(243,16576921702),(244,102816082649132),(245,129204361715756),(246,102815814148140),(247,1058443780108345388),(248,129205167022124),(250,141303418986622),(252,1031441426817392684),(253,1053944579064422445),(254,842270997994422316),(258,309520072654889869058316320794),(261,1736856),(262,846773498378551340),(263,1062952877965000748),(264,12953510036),(265,633897541549340921010334974048),(266,1062952877562101804),(267,1062952877964754988),(268,132507191197798),(269,1720444882952609847),(270,111225787599528249327460393),(271,117108324352147),(274,132507192090750),(275,71335294218790557849731174),(277,16980516960),(278,100067035119783),(279,132507191599230),(286,102263104725047),(287,106115691372670),(289,742796666782169733297973993489),(299,117110941909032),(300,131403384602726),(301,77380144857966262831267884),(302,1108016364579504230),(303,117110606282780),(306,106115691053182),(309,77380144655278989422886956),(310,2292179711696774671143040687906841),(313,16107995241),(314,9224457534123116150910),(316,120960574849177),(317,1630311),(318,1076488965479981159),(321,1022575349041176426090508771347),(322,131407411134566),(323,141300197212256),(328,135255903748198),(329,122606217838688),(331,1153052361390276734),(332,1753113),(333,9445859000902036734078),(336,106115154214956),(342,9445859000902036996222),(345,9445858996500970266750),(353,9224480053219892379774),(358,16577388646),(360,77380476813767555505176672),(365,16980599013),(366,75566940523918666772398258),(372,7047494005754975993983),(373,12953559068),(377,16577650790),(388,9298154428527721324573),(391,1067478470778085589),(398,35393230956400325858313506982889594888),(399,8458312038600022753794833166737449),(400,959374483037880348),(402,138550947848237),(405,12953559084),(406,5071142200200922347499324775219229),(408,139101174472748),(409,959382179619274780),(410,16980090924),(411,968391027940376672),(412,16845996158),(415,139101173252120),(419,130854165962854),(421,38388006967746293205008432),(422,15369740437),(426,7896035226495378194534),(428,314473646385201228491623096361),(429,1765480877145907216),(431,106115691405456),(451,8389140541),(453,12953559098),(455,1126018118638256230),(459,38388006967746290587639849),(467,1139548158973976672),(485,137455464013971),(487,13134590742770135441449),(492,93696436957031684169343001),(503,1085473624411103334),(506,7121285486749557244006),(507,141304224292960),(510,15302434957),(516,3501383071578177811993991674164262495066538013),(517,139103053717600),(520,141303418986592),(521,132505178579040),(522,132505178087520),(535,121510330736736),(536,137455464046739),(539,1062975420973621459),(557,122610379268192),(568,122609573568608),(572,442408),(578,12953550902),(579,1080961228623568941),(587,121510733455456),(596,9445818454209524400224),(597,1153043565163184224),(598,1153043565162791008),(599,9445732885816805687392),(600,999920077515260000),(609,132507057823788),(610,14020088509751603191837),(615,38387564200828335559090201),(617,137453047832678),(618,132506520862933),(622,77380144857966260683677792),(623,13134568226422339960868),(627,135803981054038),(628,106114550341728),(631,37783101291024319775170601),(632,32039338390617948640468996),(634,3800322045599231090729),(641,1245281),(654,77380107892411725012664416),(655,14295916706),(657,2393581855891970798998655636652054),(659,141300197097568),(660,1466530),(661,52174774963043871980353569658660691972),(663,1139516821348753504),(671,15301681193),(674,38385719310234436111564804),(675,132504104607788),(677,11585127268431583174698),(681,309519165813086324480763338793),(682,14765695138),(685,16980123801),(689,5192893616969057504202394837459040),(690,15369715756),(694,13577312604388730445841),(696,105563317854232),(699,12550570028),(705,14295769241),(706,14093884494345543704638),(709,15532730499655470080022),(714,139104127590444),(715,130307497500716),(719,9298240007368015970349),(725,139099160870956),(727,1153060607593250860),(728,106114751643692),(729,106115221569580),(732,1031441426750742624),(736,125908377247788),(737,9224227824150619906092),(740,15772459052),(744,13577312605487772336169),(756,1711436585126035516),(758,8707709982337003806764),(760,14295728275),(771,117110941868185),(774,12953264156),(781,117110606332053),(783,13577366650332568199209),(786,121510329843740),(797,137455463973010),(799,1572991),(801,1139531116543664230),(826,314473646385435442063478226985),(858,3481897),(874,3481969),(877,96718677547956825762406441),(878,3449113),(883,3416379),(894,3547433),(898,3416365),(901,3547437),(903,3383607),(908,3383611),(909,216061149134924),(912,3547451),(919,3547457),(920,31132238197548901095252000),(927,3449173),(930,849258302821425410887442022422),(931,11745296521),(932,12953542825),(939,1026941675749679308),(943,3416421),(944,3449189),(951,999917329072046263),(961,103366643875988),(967,16624242828369326241873924),(972,3416445),(978,14295572633),(979,1876180),(1020,12282175636),(1029,1153060609606910145),(1045,14295687321),(1055,1108007568553976006),(1061,107599010140684363212816420),(1062,3383679),(1064,2576168112700828914875934930616368),(1077,12617973923),(1080,12617801876),(1085,16980074680),(1090,4169419077552741654569),(1091,106115691372688),(1097,120960709206164),(1114,14020097521899197530172),(1119,141295700803680),(1131,132504104607902),(1140,12953542840),(1141,12953542809),(1155,1711436583582261277),(1156,37783433377474536360345636),(1158,9445818463005819019433),(1166,959372836119920793),(1167,139101174382761),(1171,14020088513050473963580),(1173,93694961032856553415655449),(1175,37783433377473435439431728),(1178,309517654655852345188011106340),(1185,106115489931412),(1190,14093884498194169839678),(1207,767561209928672056132652630020),(1216,10872856604),(1224,14093884496544566927422),(1229,963857191877664917),(1241,1736729),(1243,16980123831),(1245,111225861386506195044180016),(1257,83567246254121),(1262,14020088513050473832525),(1272,1466514),(1273,179),(1286,129205166981283),(1298,8744815141316914987162),(1300,96718677764131256136867865),(1304,1507476),(1306,125358621474964),(1318,120960709206212),(1319,120960709206169),(1320,74356870952116174965637269),(1324,14295695513),(1327,38387564236874176417480720),(1337,14020088508100255383581),(1344,14228693133),(1346,132504104542374),(1352,139104127590618),(1357,96718234826099057001693225),(1362,14295515285),(1364,14093884491596093153335),(1371,101166412513432),(1372,3911164656671443402770),(1378,64986884076261718724296848),(1381,14160674900),(1387,16175161573),(1411,1053968221517553861),(1424,132507057823962),(1434,15302557813),(1445,1540244),(1449,16175112236),(1452,105565331456057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1d5c05a88d70215 0xa642088427149a 0x71c0d687db0922 0x18cc3fb800f0f9a) (w 0x19c03980150022 0x16418c807f0fce 0x2a94518400f80ca 0x179203ec2df07de)) (q (w 0x12a4209816311ae 0x206208830f0eae 0x1f6c19d81b3006d 0x40c3ef896f0a56) (w 0xf0c2208aa5051a 0x90c26f83bb077a 0x1e7438c870b0ec2 0x1c4427e87970f46))) (q (q (w 0x1a4330893507d2 0x124424b842f063e 0x184421382f30102 0x5400886330aea) (w 0x62c03280590632 0x1f43e6853f0fee 0x1cc03f87e7001e 0xd54025400f80ce)) (q (w 0x54007829880b3 0x5a402a400f8ffa 0x15619f87fe802b 0x1f3416f886b00d5) (w 0xb7c3f2406585d6 0x95a033c011002e 0x8a41744069865e 0xb8429783b9090e)))) (q (q (q (w 0x1ae1fb832f02de 0x61c0c7824b0a89 0x24241a589910506 0x1e5c426861109f6) (w 0x18cc00787f7124e 0x152039c0110c3a 0x4400b87e508da 0x21ec03540558fce)) (q (w 0x172c154803105c2 0x6f400b87e50ad6 0x1fdc00888850316 0xcbc242800f048a) (w 0x5c3f287ff00aa 0x622018c7e70022 0x4400b87e50052 0x152c1c540298fce))) (q (q (w 0x60403c81d9054e 0x1d8414681a7031a 0x5bc03d87190e7e 0x1ee43f687970f3a) (w 0x11b422f88b500e6 0x19c0148319094a 0x1f942b587cd08f2 0x442348b35002e)) (q (w 0x1fdc00787e70062 0x15626484b08053 0x19e30e835b1299 0x26040228051023d) (w 0xd741a381b5075e 0x19c3ed82d307ea 0x297c38d812100aa 0x1254201840f0b46))))) (q (q (q (q (w 0x8740b589bb0922 0x1dfc0b489dd0cb2 0xc1418c884d0f3a 0x33c3ae87610fbe) (w 0x62c12283cf0016 0x18cc234802901c2 0x15ac3f38b350062 0x4400b87e50fee)) (q (w 0xa600785cb04e6 0x4400b80690fc9 0x1f7a018c0290ffe 0x24c306878300ba) (w 0x1c64014805705c2 0xf0c1de877b109a 0x174c3be875f09be 0x62c2b5840d048a))) (q (q (w 0x3c2e582730062 0x1f943ff832f0fee 0x1f6a018c011002e 0x5c3f28031136e) (w 0x1ffc03787ff0022 0x5c3f2800f0b96 0x212a018c0290022 0x9c55c892f03fe)) (q (w 0x3f405080df01c6 0x81417680770b0a 0x9fc38c884d0ec2 0x1f7c3cb879d06a6) (w 0x194182831b116a 0x15ac23c861d04ae 0x172c13980170fca 0x18cc3fb86110052)))) (q (q (q (w 0x9e00780110062 0x1ee400d82cf0639 0x1f9418d828b123a 0x2c3ef8029002e) (w 0x9cc0188027048a 0x3c3fb856b0b96 0x1f7c18d84850022 0x1fdc01880270016)) (q (w 0x4400b87e5001e 0xba411b825a8017 0x2c008814108b6 0x9e04587e4801f) (w 0x9a014c40b0b5d 0x5e00880170016 0x10f401a83fd0429 0x41a013c1ed0016))) (q (q (w 0x564013403184a2 0xca013c00b0aaa 0xfdc01440338ca2 0xa600587ff0662) (w 0x125c217803307d1 0x56451a8027154a 0x24ac3f640278016 0x13143cb870f02ae)) (q (w 0x9c3ef827f06a6 0x643088017059e 0x443fb85670016 0xa84169861a802f) (w 0x20414c40278656 0x1f6c00b87fd0032 0xa41958015004e 0x7c410740338016)))))) (q (q (q (q (q (w 0x125c217802107d2 0x1ff42a380110066 0x5401387db002e 0xce00580290656) (w 0xed4174800f0279 0xfa4107856303d6 0x20424b842f0042 0xcc23387ed1596)) (q (w 0x5c29387fd0a8e 0xcac00a80270fb6 0xa4219800b0032 0xd7c135400f8022) (w 0x44007863e802b 0x1f9c00580ac801f 0x6bc01b400f801e 0x18bc1448887158a))) (q (q (w 0x64237800e8023 0x7455b400b8016 0x1f3416f89f30546 0x6ac1c7400f817e) (w 0x145400540178516 0x861758164803b 0x12241068053095d 0x170c18085b1074a)) (q (w 0x125c32980ef09d2 0x45c0fe802f0362 0x162a013c00b03da 0x102422a871d0132) (w 0x29cc10d85850992 0x1e8c3d887ed09ce 0xd4c07f846706b2 0x9c3ef827f0622)))) (q (q (q (w 0xb3c5a981f90ffa 0x5d4046861d0c66 0x2c552828d10d6 0x4442ed8134804f) (w 0x145428c84970852 0x2c3fe852709aa 0xf9c2cf85148053 0xbe00585cb07c6)) (q (w 0xbcc2dc810307d1 0xa34017800b084e 0x1e3c08e402f954a 0x29cc00981c909e2) (w 0x1e8c37a85a50062 0x3fc0f188510f0a 0x1fb401787df06a6 0x15bc12284671596))) (q (q (w 0xa3401383190052 0x6c5a58aa502ea 0xb3c06e843308de 0x1f6c30e86330042) (w 0x13543fe40138016 0x1b408240278016 0x224c02f8491004e 0xeac25840278fb6)) (q (w 0x100c24884c90956 0x1ec410e81050436 0xa407f87850f46 0x1fb40138aa5053a) (w 0x1f7c23784671596 0x4c182832b0636 0x1f6c16780dd0866 0x2a2009c00b0042))))) (q (q (q (q (w 0x4c05f846f050e 0xa142cf400f801e 0x146414883cd0432 0x4e00581e70a2a) (w 0x8621484310c75 0x17042e483e903ca 0x18fc013c00b03ce 0xf3419c838e8053)) (q (w 0x2c009851907ae 0xce408a82908027 0x4a017c219009a 0xa431f801393e6) (w 0x2b5c005400f801e 0x125c21482dc8053 0xba018c1e50272 0x1ffa017c00b03ce))) (q (q (w 0x160c3dc400f801e 0x15c40134033801e 0x18fa009c5710026 0x3c00c40278066) (w 0xde4f9802e806b 0x1cbc38580090135 0x1e1424f849d0926 0x26206861f0aa6)) (q (w 0xf5c022c2850521 0x18941908a4f160e 0x2c049805f03ce 0xa4c116832c809b) (w 0xcec2d182c304ba 0x1cbc36a86db0b9a 0x15bc12087a30f3e 0xa2c307842b002e)))) (q (q (q (w 0x114583405183ce 0xf5c028807504f2 0x15bc0f387a5002e 0x134049805f017a) (w 0x1e6403a40178016 0x21c454d815b0e4e 0x5c3ef80f7067a 0xe1c2b78009009a)) (q (w 0x2d643e680dd0ffa 0xd401b87e50fb6 0x4c04987a5004e 0x3e005800f0066) (w 0x2c28d8227160d 0x3e00787fe8027 0x5e14381e505a1 0x2a013c4c30015))) (q (q (w 0xf3400540338a2e 0xde2c9800a806b 0x2a022c5970015 0x1464005404d8b12) (w 0x14e2c0800a80a3 0x2a02aca910015 0x10dc0054057960e 0x19e3d3800a80bb)) (q (w 0x2a034c1f90015 0xb6c005406b89aa 0x1be2b2800a80db 0x2a039c5950015) (w 0x37400540779642 0x1ee0bb800a80f3 0x2a03ec5b90015 0x1040fd400b869a))))))) (q (q (q (q (q (q (w 0x6040cd801111d2 0xb34213804b0366 0x16414482d30b66 0x106007860705a6) (w 0x15c1f480450065 0x110c0f08056808b 0x254312851f09a6 0x12e14482cd0062)) (q (w 0x3dc0d5851f09a5 0x12e0258289054a 0xb34237803100dd 0x2402540318512) (w 0x1ff41c389d30062 0x1f9423c87b900f2 0x18fc01782a9154a 0x10a426940098512))) (q (q (w 0x7bc022403183ca 0x96414281fa808b 0x21c444980c904ba 0xcda025c0950c4a) (w 0x168c061825d0132 0x8242f485cd0212 0x1c143cc86dd0daa 0x28a439387290e56)) (q (w 0x6c136804b029e 0xe1c4e9824f0ade 0x11e43dc80790ffa 0x6040ec80450fca) (w 0xb3415480090366 0x18fc0188289005e 0x3c02087ff1056 0x1421d85aa8013)))) (q (q (q (w 0x1b419a85f10cd6 0x3e039803300e6 0xe9a00dc42900e1 0x2431f850300da) (w 0x14c0108056805f 0x79c036801d00a2 0x12b2017c02f0012 0xc22018c139092e)) (q (w 0xc403d4035806a 0xe3c1e589f08063 0x106004806d05e6 0x82022c053044d) (w 0xdc009402180da 0x8402b8093007e 0xbc3d2804503ce 0x190c02a801c8027))) (q (q (w 0xf5c009401d8012 0xbc2ad863f0082 0x26033801d0012 0x4e03680370091) (w 0x1b407a80551015 0xbac14f401d87ee 0x22010c28905a6 0x8d413e402f9552)) (q (w 0x13a41d685ec806f 0x110423e8034807f 0xd60ea8893107e 0x24342f180250425) (w 0x9c41438265082a 0x11602685e08083 0x1261708a5900cd 0x2a04019404b8a06))))) (q (q (q (q (w 0x152c0ff8126809b 0x1c540bf86e70d6a 0xc941ec83530e22 0x2416781990fbe) (w 0x7c01b800880a3 0xb7c0148a8504e2 0x12c3fe84110f9a 0x77c2b68084803f)) (q (w 0x29cc3f3808b0ade 0x1e6436a854b120e 0x1ec43d487ad0e42 0x9fc188802f0a6a) (w 0x1f343a487df0fb6 0x240328633003e 0x594026401f8092 0x9f426e40298656))) (q (q (w 0xfc0f481f1002a 0x9c2a3820f009e 0x152a00ac0090656 0xf6418887110dce) (w 0x76401480150fbe 0x9c2a3820f042e 0x24293832b0ffa 0x15c21d801a802b)) (q (w 0x2dc301803302f6 0xc6c14582a5011a 0x9e004827b084e 0x9c012807100ed) (w 0x2a9404680b70c06 0x6f4025827b084e 0xc6c14582a5003e 0x1fb43fe89b30012)))) (q (q (q (w 0x5432b805108ce 0x12c00f87db0f72 0x49c3dc40158092 0x1f7c37e88e90592) (w 0xe5c2e683530f0a 0x14dc2d4856f048a 0x6a012c0090332 0x294403786030016)) (q (w 0x19c004827b00d2 0x119c3ef87ed0aee 0x12c0128019099e 0x1f6c004801f002a) (w 0x1f6c11e83968017 0x2c170800111d6 0x6004801f002a 0x43ff400b808e))) (q (q (w 0x3b4294891e802b 0x1ffa00ac7cd002a 0x5442e84019803a 0x11ac3f3800f048a) (w 0x6642d487b9059e 0x5400c87ff0012 0x156c3ed800b0002 0x250a000c0010ffe)) (q (w 0x102005c2df019a 0xb7c0eb800b0742 0x692005c1f504e2 0x9c40eb800b0e8e) (w 0xb4033400b85be 0x9ec3dc84670fda 0x12400485030002 0x61200ac0210003)))))) (q (q (q (q (q (w 0x16cc3f387fd0c26 0x24000828905a6 0x6e3b787ec8033 0x8c46b803900c1) (w 0x2a9405a807d0022 0xa2416985b3084e 0xaa423c81bd0096 0x2008c0010422)) (q (w 0x132400d401f8422 0x9140bc867507aa 0x9ec00c87fd0ade 0x18cc14482d30b66) (w 0x415484790a72 0x443f640198012 0x6423684670fce 0x16cc00a83190f72))) (q (q (w 0x46000828905a6 0x12c000801700d5 0x11c402283e8802b 0x744159829703c2) (w 0x5c1438261045e 0x4169823f0096 0x6e404b8210802f 0xb4c0058015002e)) (q (w 0x6dc11f805b05d6 0x2402582870002 0xec24381d08017 0x16cc00f808d1336) (w 0xa24169823f0582 0xb40058001036e 0x50c004804b04f6 0x12410580110002)))) (q (q (q (w 0x6025801d0ffe 0x31412f400b8c7e 0x1f419c860e8023 0xa6400581d5084e) (w 0x82c3dc850313e6 0x1fb456580348017 0x56000863f0866 0x1f7a00bc1290015)) (q (w 0x1f9400b84f50226 0x40058009001a 0x6e3fc800a8033 0x6413d84630029) (w 0x195c049801b0fb6 0x4200ac00b0012 0x4600a87ff13e6 0x48a00ac0150ffd))) (q (q (w 0x5c00d87db0e62 0x5400787e502a6 0x400480930022 0x5b428e400f8016) (w 0x4c403d80310272 0x2c007840b0456 0x2a008c1310026 0x3cc51240138f4a)) (q (w 0x28340dd82330086 0x15c0a58444802b 0x4200ec00f00be 0x46000863f001e) (w 0x140bd80f70549 0xccc03e83e913e6 0x17c31f80bd001a 0x24c009801b001e))))) (q (q (q (q (w 0x2c00480010022 0xab40f9802a803f 0x89413a817b0536 0x174019815b00ae) (w 0x6c05e801f0c0a 0x1dc31f88bf0026 0x3c049805f0ffa 0x8600580090002)) (q (w 0x2643a28523089d 0xbdc14b821f0992 0x2d6400680f7018e 0x1f6c0cc862100f2) (w 0x22fc00b80130036 0x9ec01687ed07aa 0x9d411283330006 0x842158089007a))) (q (q (w 0x24c02f8077017a 0x18fc3fe800f0022 0xa9400580010012 0x2c0498021051e) (w 0x167c00a80048007 0x17c006807d003e 0xa2c00c85cb001e 0x5c00184ef0fbe)) (q (w 0x6c3ed87ff0fca 0x2400880930026 0x15a002c0010016 0x18fc05e803302f6) (w 0x13bc3ef800f00be 0x1ffc3f280170006 0x24c009801b0fb6 0x24002851f0022)))) (q (q (q (w 0x7200fc0010016 0x1428f801f002a 0x172c007805f001a 0x13bc3ef828b0032) (w 0x1ffc3f280170006 0x24c009801b0fb6 0x400580090022 0xe6c0c18006800b)) (q (w 0x1d43d1872f0dfa 0x6400280630112 0x664001856f033a 0x2d6403c82410fb6) (w 0x4c00680170036 0x443ff83870126 0x24005800f0fca 0x670002))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h60 h64 h66 h82 h90 h100 h113 h116 h122 h124
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u36 := (R (R (R Z4111 u60 60) u100 100) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4166 u60 60) u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1080,(R u101 Z1941 101),(R u57 Z2929 57)⟩,⟨Z453,(R u57 Z1250 57),(R u101 Z2310 101),Z3258⟩,⟨Z663,Z1498,(R u57 Z2499 57),Z3524⟩,⟨(R (R Z859 u82 82) u113 113),Z1604,Z2784,Z3829⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u7 Z1146 7),(R u57 Z2074 57),(R u57 Z3014 57)⟩,⟨Z505,(R (R u90 Z1337 90) u122 122),Z2346,(R Z3315 u124 124)⟩,⟨Z705,(R u90 Z1532 90),Z2616,Z3596⟩,⟨(R Z940 u3 3),Z1635,Z2804,Z3878⟩⟩,⟨⟨(R u71 Z321 71),Z1193,(R (R Z2167 u108 108) u122 122),(R u57 Z3123 57)⟩,⟨(R u44 Z564 44),Z1390,Z2372,Z3373⟩,⟨(R u71 Z751 71),Z1556,(R u36 Z2666 36),Z3712⟩,⟨Z977,(R u36 Z1727 36),Z2843,(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z386,Z1217,(R u44 Z2227 44),Z3183⟩,⟨Z606,(R u90 Z1432 90),(R Z2434 u103 103),Z3449⟩,⟨Z791,Z1582,Z2758,Z3778⟩,⟨Z1038,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2909,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1100,Z2025,(R u121 Z2940 121)⟩,⟨Z470,(R u121 (R u90 Z1265 90) 121),(R u101 Z2317 101),Z3262⟩,⟨Z670,Z1503,Z2562,Z3531⟩,⟨Z876,Z1611,Z2791,Z3835⟩⟩,⟨⟨Z261,(R u71 Z1163 71),(R u121 Z2096 121),(R u121 Z3038 121)⟩,⟨Z522,Z1341,Z2351,Z3321⟩,⟨(R u7 Z716 7),Z1536,(R (R Z2643 u113 113) u116 116),Z3616⟩,⟨Z948,Z1644,Z2811,Z3882⟩⟩,⟨⟨(R u7 Z338 7),Z1197,(R u44 Z2174 44),(R u121 Z3138 121)⟩,⟨Z575,Z1394,Z2382,Z3386⟩,⟨Z761,Z1560,(R u37 Z2716 37),Z3733⟩,⟨Z995,Z1731,(R Z2858 u103 103),Z3994⟩⟩,⟨⟨(R u1 Z404 1),Z1222,(R u44 (R u36 Z2234 36) 44),(R Z3207 u122 122)⟩,⟨Z628,Z1447,Z2465,Z3469⟩,⟨Z800,Z1586,Z2765,Z3784⟩,⟨Z1051,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2915 57),Z4138⟩⟩⟩,⟨⟨⟨Z141,(R Z1125 u82 82),Z2031,(R u57 Z2951 57)⟩,⟨Z479,(R u121 Z1274 121),Z2329,Z3298⟩,⟨Z677,Z1510,Z2567,Z3574⟩,⟨(R Z885 u26 26),Z1627,Z2795,Z3861⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1171 71),(R u121 Z2109 121),Z3105⟩,⟨Z529,Z1365,Z2361,Z3328⟩,⟨(R u71 Z736 71),Z1541,(R u36 Z2650 36),Z3620⟩,⟨Z956,Z1654,Z2824,Z3886⟩⟩,⟨⟨(R u71 Z363 71),Z1201,(R Z2217 u108 108),(R u121 Z3149 121)⟩,⟨(R Z594 u108 108),Z1411,(R Z2404 u39 39),Z3397⟩,⟨Z772,Z1565,(R u101 Z2736 101),Z3754⟩,⟨(R (R Z1018 u82 82) u116 116),(R (R (R Z1761 u66 66) u97 97) u100 100),(R Z2884 u64 64),Z4000⟩⟩,⟨⟨(R u65 Z424 65),Z1226,Z2276,Z3225⟩,⟨Z644,Z1471,(R Z2483 u108 108),Z3505⟩,⟨Z804,Z1591,Z2769,Z3820⟩,⟨Z1058,(R u101 Z1932 101),(R u57 Z2920 57),(R (R Z4150 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R u7 Z1135 7),(R (R Z2060 u100 100) u103 103),(R u57 Z3010 57)⟩,⟨Z493,(R u121 Z1280 121),Z2339,Z3305⟩,⟨Z700,Z1520,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3589⟩,⟨Z926,(R Z1631 u64 64),Z2799,Z3874⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1182,Z2152,(R u57 Z3112 57)⟩,⟨(R Z541 u67 67),Z1373,Z2368,Z3337⟩,⟨(R u71 Z745 71),Z1550,(R u36 Z2657 36),Z3666⟩,⟨(R Z966 u67 67),Z1658,Z2836,(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z367 71),Z1210,(R Z2221 u108 108),(R Z3179 u64 64)⟩,⟨(R Z598 u108 108),Z1425,Z2415,Z3425⟩,⟨Z778,Z1571,Z2753,Z3763⟩,⟨Z1023,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2889,Z4034⟩⟩,⟨⟨Z440,Z1232,(R u37 Z2294 37),(R Z3234 u64 64)⟩,⟨Z654,Z1494,(R Z2487 u108 108),Z3510⟩,⟨(R u1 Z823 1),Z1597,Z2773,Z3825⟩,⟨(R Z1072 u69 69),(R u101 Z1936 101),(R u57 Z2925 57),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1083,Z2011,(R u121 Z2935 121)⟩,⟨Z458,(R u57 Z1251 57),(R u101 Z2311 101),Z3259⟩,⟨Z664,Z1499,(R Z2511 u33 33),Z3525⟩,⟨Z865,Z1605,Z2786,Z3830⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u7 Z1148 7),(R u57 Z2076 57),(R u57 Z3015 57)⟩,⟨Z509,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2347,(R Z3316 u124 124)⟩,⟨(R u7 Z707 7),(R u90 Z1533 90),Z2618,Z3613⟩,⟨Z944,Z1638,Z2806,Z3879⟩⟩,⟨⟨(R u71 Z330 71),Z1194,(R Z2168 u122 122),(R u121 Z3132 121)⟩,⟨Z567,Z1391,Z2374,Z3382⟩,⟨Z754,Z1557,Z2700,Z3713⟩,⟨Z992,(R u36 Z1728 36),Z2850,Z3982⟩⟩,⟨⟨Z387,Z1219,(R u44 (R u36 Z2228 36) 44),(R Z3184 u64 64)⟩,⟨Z609,(R u90 Z1434 90),Z2435,Z3452⟩,⟨Z794,Z1583,Z2760,Z3780⟩,⟨(R Z1046 u5 5),(R u101 Z1891 101),(R Z2910 u116 116),Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1102,Z2026,(R u121 Z2941 121)⟩,⟨(R u90 Z472 90),(R u121 (R u90 Z1268 90) 121),(R u101 Z2320 101),Z3263⟩,⟨Z673,Z1504,Z2563,Z3534⟩,⟨Z877,Z1612,Z2792,Z3837⟩⟩,⟨⟨Z264,(R u71 Z1165 71),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨Z523,Z1362,Z2356,Z3322⟩,⟨(R u7 Z720 7),(R u90 Z1537 90),(R (R Z2644 u113 113) u116 116),Z3617⟩,⟨Z950,Z1648,Z2813,Z3883⟩⟩,⟨⟨(R u7 Z339 7),Z1198,(R u44 Z2177 44),(R u121 Z3142 121)⟩,⟨Z577,Z1399,Z2388,Z3388⟩,⟨Z764,Z1562,Z2722,Z3739⟩,⟨Z996,Z1732,Z2859,Z3995⟩⟩,⟨⟨Z410,Z1223,(R u44 Z2236 44),(R Z3209 u122 122)⟩,⟨Z631,Z1468,Z2470,Z3495⟩,⟨Z801,Z1588,Z2766,Z3787⟩,⟨Z1053,Z1905,(R u57 Z2916 57),Z4143⟩⟩⟩,⟨⟨⟨Z155,Z1126,Z2051,(R u57 Z2952 57)⟩,⟨(R u90 Z482 90),(R u121 Z1276 121),Z2332,Z3299⟩,⟨Z678,Z1514,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3575⟩,⟨Z917,(R Z1628 u64 64),Z2796,Z3866⟩⟩,⟨⟨Z287,(R u71 Z1172 71),Z2117,(R u57 Z3106 57)⟩,⟨Z535,Z1366,Z2362,Z3330⟩,⟨(R u71 Z739 71),(R u90 Z1543 90),Z2651,Z3661⟩,⟨Z958,Z1655,(R Z2829 u39 39),Z3945⟩⟩,⟨⟨(R u71 Z364 71),Z1202,(R Z2218 u108 108),(R u121 Z3150 121)⟩,⟨(R Z595 u108 108),(R u90 Z1421 90),Z2409,Z3401⟩,⟨Z774,Z1566,(R u101 Z2742 101),Z3756⟩,⟨(R (R Z1019 u82 82) u116 116),Z1765,(R Z2885 u64 64),Z4001⟩⟩,⟨⟨(R u65 Z427 65),Z1227,(R u37 Z2281 37),Z3231⟩,⟨(R Z647 u69 69),Z1475,(R Z2484 u108 108),Z3506⟩,⟨Z805,Z1592,Z2770,Z3821⟩,⟨Z1062,(R u101 Z1933 101),(R u57 Z2922 57),Z4153⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u7 Z1139 7),Z2064,(R u57 Z3011 57)⟩,⟨Z496,(R u90 Z1315 90),Z2341,Z3306⟩,⟨Z701,(R u90 Z1527 90),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3591⟩,⟨Z932,(R Z1632 u64 64),Z2800,Z3875⟩⟩,⟨⟨(R u7 Z304 7),Z1184,Z2161,(R u57 Z3116 57)⟩,⟨(R Z544 u67 67),Z1384,Z2369,Z3338⟩,⟨(R u71 Z746 71),Z1553,(R u36 Z2659 36),Z3670⟩,⟨(R Z968 u67 67),Z1712,Z2837,Z3958⟩⟩,⟨⟨(R u71 Z368 71),Z1212,Z2222,(R Z3180 u64 64)⟩,⟨Z599,Z1426,Z2418,Z3427⟩,⟨Z780,Z1572,Z2754,Z3769⟩,⟨Z1025,(R u36 Z1831 36),Z2901,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z444,Z1233,Z2299,(R Z3235 u64 64)⟩,⟨Z655,Z1495,(R u57 Z2490 57),Z3512⟩,⟨(R u1 Z827 1),Z1598,Z2780,Z3826⟩,⟨(R Z1073 u69 69),(R u101 Z1937 101),(R u57 Z2926 57),(R (R Z4159 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1089,(R u36 Z2023 36),(R u121 Z2937 121)⟩,⟨Z467,(R u57 Z1253 57),(R u101 Z2313 101),Z3260⟩,⟨Z667,Z1500,Z2541,Z3528⟩,⟨Z868,Z1606,Z2788,Z3832⟩⟩,⟨⟨Z247,(R u71 Z1158 71),(R u57 Z2080 57),(R u121 Z3036 121)⟩,⟨Z512,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2348,Z3318⟩,⟨(R u7 Z713 7),Z1534,(R (R Z2641 u113 113) u116 116),Z3614⟩,⟨Z945,Z1639,Z2808,Z3880⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1195,(R (R Z2169 u108 108) u122 122),(R u121 Z3136 121)⟩,⟨Z573,Z1392,Z2379,Z3384⟩,⟨Z758,Z1558,(R u37 Z2710 37),Z3721⟩,⟨Z993,Z1729,(R Z2855 u103 103),Z3984⟩⟩,⟨⟨(R u1 Z392 1),Z1220,(R u44 Z2230 44),(R Z3205 u122 122)⟩,⟨(R Z621 u5 5),Z1437,(R Z2459 u64 64),Z3458⟩,⟨Z795,Z1584,Z2762,Z3782⟩,⟨(R Z1049 u5 5),(R u101 Z1892 101),(R Z2911 u116 116),(R (R Z4076 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1123 u82 82),(R u36 Z2028 36),(R u121 Z2944 121)⟩,⟨(R u90 Z476 90),(R u121 (R u90 Z1270 90) 121),(R u101 Z2322 101),Z3292⟩,⟨Z674,Z1508,Z2564,Z3545⟩,⟨Z880,Z1614,Z2793,Z3841⟩⟩,⟨⟨Z267,(R u71 Z1167 71),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨Z525,Z1363,Z2358,Z3324⟩,⟨(R u7 Z723 7),(R u90 Z1538 90),(R Z2646 u113 113),Z3618⟩,⟨Z952,Z1649,Z2815,Z3884⟩⟩,⟨⟨Z360,Z1199,Z2188,(R u121 Z3143 121)⟩,⟨Z583,Z1400,Z2394,Z3390⟩,⟨Z768,Z1563,(R u101 Z2729 101),Z3746⟩,⟨Z1002,Z1755,(R Z2881 u64 64),(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z1224,(R u44 (R u36 Z2238 36) 44),(R Z3210 u122 122)⟩,⟨Z635,Z1469,Z2476,Z3500⟩,⟨Z802,Z1589,Z2767,Z3789⟩,⟨Z1054,(R u37 Z1912 37),(R u57 Z2918 57),(R (R Z4144 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z1127 u82 82),Z2057,(R u57 Z2954 57)⟩,⟨(R u90 Z485 90),(R u121 Z1277 121),Z2335,Z3300⟩,⟨Z685,Z1515,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3577⟩,⟨Z919,(R Z1629 u64 64),Z2797,Z3868⟩⟩,⟨⟨Z293,(R u71 Z1174 71),Z2142,(R u57 Z3110 57)⟩,⟨Z538,Z1367,Z2366,Z3335⟩,⟨(R u71 Z740 71),(R u90 Z1544 90),(R u36 Z2653 36),Z3663⟩,⟨Z961,Z1656,Z2833,Z3953⟩⟩,⟨⟨(R u71 Z365 71),Z1205,(R Z2219 u108 108),Z3155⟩,⟨(R Z596 u108 108),(R u90 Z1422 90),Z2411,Z3405⟩,⟨Z775,Z1568,(R u101 Z2746 101),Z3757⟩,⟨(R (R Z1020 u82 82) u116 116),(R u36 Z1773 36),Z2887,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),Z1228,(R u37 Z2285 37),(R Z3232 u64 64)⟩,⟨(R Z651 u69 69),Z1476,Z2485,Z3508⟩,⟨Z811,Z1594,Z2771,Z3823⟩,⟨Z1067,(R u101 Z1934 101),(R u57 Z2923 57),Z4154⟩⟩⟩,⟨⟨⟨Z184,(R u7 Z1141 7),(R u57 Z2067 57),(R u57 Z3012 57)⟩,⟨Z499,(R u90 Z1320 90),Z2343,Z3310⟩,⟨Z702,Z1528,Z2594,Z3593⟩,⟨Z935,Z1633,Z2802,Z3876⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1187,(R (R Z2164 u108 108) u122 122),(R u57 Z3117 57)⟩,⟨(R Z545 u67 67),Z1388,Z2370,Z3339⟩,⟨(R u71 Z748 71),Z1554,Z2660,Z3708⟩,⟨Z970,(R u36 Z1724 36),Z2839,Z3961⟩⟩,⟨⟨(R u71 Z369 71),Z1213,(R u44 Z2224 44),(R Z3181 u64 64)⟩,⟨Z602,Z1428,Z2420,Z3434⟩,⟨Z785,Z1580,Z2755,Z3775⟩,⟨Z1028,(R u37 Z1876 37),(R Z2906 u116 116),Z4048⟩⟩,⟨⟨Z447,Z1235,(R u101 Z2304 101),(R Z3236 u64 64)⟩,⟨Z657,Z1496,(R u57 Z2493 57),Z3515⟩,⟨(R u65 Z849 65),Z1600,Z2781,Z3827⟩,⟨Z1076,(R u101 Z1938 101),(R u57 Z2927 57),(R (R Z4162 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1098,(R u36 Z2024 36),(R u121 Z2938 121)⟩,⟨(R u90 Z469 90),(R u57 Z1254 57),(R u101 Z2316 101),Z3261⟩,⟨Z668,Z1502,Z2560,Z3530⟩,⟨Z871,Z1607,Z2790,Z3833⟩⟩,⟨⟨Z259,(R u71 Z1161 71),(R u121 Z2093 121),(R u121 Z3037 121)⟩,⟨(R Z515 u3 3),(R (R u90 (R Z1340 u82 82) 90) u122 122),Z2349,Z3319⟩,⟨(R u7 Z714 7),Z1535,(R (R Z2642 u113 113) u116 116),Z3615⟩,⟨Z947,Z1641,Z2810,Z3881⟩⟩,⟨⟨Z334,Z1196,Z2170,(R u121 Z3137 121)⟩,⟨Z574,Z1393,Z2380,Z3385⟩,⟨Z759,Z1559,(R u37 Z2712 37),Z3724⟩,⟨Z994,Z1730,(R Z2856 u103 103),Z3993⟩⟩,⟨⟨(R u1 Z398 1),Z1221,(R u44 (R u36 Z2232 36) 44),(R Z3206 u122 122)⟩,⟨(R Z625 u5 5),(R Z1445 u124 124),Z2463,Z3460⟩,⟨Z797,Z1585,Z2764,Z3783⟩,⟨Z1050,(R u101 Z1901 101),(R u57 Z2914 57),(R (R Z4137 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z61,(R Z1124 u82 82),(R u36 Z2030 36),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨(R u90 Z478 90),(R u121 (R u90 Z1271 90) 121),Z2325,Z3293⟩,⟨Z675,Z1509,Z2565,Z3572⟩,⟨Z883,Z1617,Z2794,Z3854⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1169 71),(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨Z526,Z1364,Z2359,Z3325⟩,⟨Z728,(R u90 Z1539 90),Z2648,Z3619⟩,⟨Z954,Z1653,Z2817,Z3885⟩⟩,⟨⟨(R u71 Z362 71),Z1200,Z2196,(R u121 Z3144 121)⟩,⟨Z586,Z1402,Z2401,Z3395⟩,⟨Z770,Z1564,(R u101 Z2734 101),Z3752⟩,⟨(R Z1017 u82 82),(R (R (R Z1760 u66 66) u97 97) u100 100),Z2882,Z3998⟩⟩,⟨⟨(R u65 Z418 65),Z1225,(R u44 (R u36 Z2241 36) 44),Z3211⟩,⟨Z641,Z1470,(R Z2482 u108 108),Z3501⟩,⟨Z803,Z1590,Z2768,Z3809⟩,⟨Z1056,(R u37 Z1913 37),(R u57 Z2919 57),Z4146⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z1128 u82 82),(R (R Z2059 u100 100) u103 103),Z2999⟩,⟨(R Z488 u66 66),(R u121 Z1279 121),Z2336,Z3304⟩,⟨Z699,Z1516,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3579⟩,⟨Z922,(R Z1630 u64 64),Z2798,Z3873⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u71 Z1175 71),Z2148,(R u57 Z3111 57)⟩,⟨(R Z540 u67 67),Z1372,Z2367,Z3336⟩,⟨(R u71 Z742 71),(R u90 Z1545 90),Z2654,Z3665⟩,⟨(R Z964 u67 67),Z1657,Z2834,Z3956⟩⟩,⟨⟨(R u71 Z366 71),Z1209,(R Z2220 u108 108),Z3158⟩,⟨(R Z597 u108 108),(R u90 Z1423 90),Z2414,Z3424⟩,⟨Z777,Z1569,(R Z2748 u113 113),Z3762⟩,⟨(R (R Z1022 u82 82) u116 116),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2888,Z4015⟩⟩,⟨⟨Z436,Z1231,(R u37 Z2291 37),(R Z3233 u64 64)⟩,⟨Z652,Z1481,(R Z2486 u108 108),Z3509⟩,⟨(R u1 Z817 1),Z1595,Z2772,Z3824⟩,⟨(R Z1070 u69 69),(R u101 Z1935 101),(R u57 Z2924 57),(R (R Z4155 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u7 Z1145 7),(R u57 Z2070 57),(R u57 Z3013 57)⟩,⟨Z503,(R (R u90 (R Z1336 u82 82) 90) u122 122),Z2345,(R Z3312 u124 124)⟩,⟨Z704,(R u90 Z1531 90),Z2615,Z3594⟩,⟨(R Z938 u3 3),Z1634,Z2803,Z3877⟩⟩,⟨⟨(R u71 Z320 71),Z1191,(R (R Z2166 u108 108) u122 122),(R u57 Z3118 57)⟩,⟨Z546,Z1389,Z2371,Z3372⟩,⟨(R u71 Z749 71),Z1555,(R u36 Z2663 36),Z3710⟩,⟨Z971,(R u36 Z1726 36),Z2841,Z3964⟩⟩,⟨⟨(R u71 Z370 71),Z1215,(R u44 (R u36 Z2225 36) 44),(R Z3182 u64 64)⟩,⟨Z605,(R u90 Z1431 90),(R Z2432 u103 103),Z3446⟩,⟨Z790,Z1581,Z2757,Z3776⟩,⟨Z1032,(R u37 Z1885 37),(R Z2907 u116 116),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨Z451,(R u57 Z1248 57),(R u101 Z2307 101),Z3257⟩,⟨Z659,Z1497,(R u57 Z2497 57),Z3519⟩,⟨(R u65 Z851 65),Z1603,Z2783,Z3828⟩,⟨Z1077,(R u101 Z1939 101),(R u57 Z2928 57),(R (R Z4165 u60 60) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
