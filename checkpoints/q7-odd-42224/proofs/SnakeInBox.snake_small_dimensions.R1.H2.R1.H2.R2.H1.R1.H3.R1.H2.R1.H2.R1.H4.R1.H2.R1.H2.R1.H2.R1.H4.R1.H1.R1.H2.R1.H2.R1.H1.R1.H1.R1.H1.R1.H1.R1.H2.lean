import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1570340 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 6936768500368374268044) (lf 990910679573102740) (lf 3195149)) (node (lf 14161240211) (lf 855785096552530086) (lf 53332690051153) (lf 3178833)) (node (lf 121506572230805) (lf 69823216705583) (lf 16040960235) (lf 94569274638376)) (node (lf 95119098552483) (lf 1477224663142154308) (lf 1085498367919587536) (lf 95119098552483))) (node (node (lf 7231862348606289805445) (lf 16040452267) (lf 6376087579) (lf 3391773)) (node (lf 30238247673875) (lf 864792845495894168) (lf 15369789603) (lf 3490145)) (node (lf 12819095703) (lf 140200551833775) (lf 139104396091627) (lf 1523770)) (node (lf 56628540137507) (lf 1679437) (lf 1900760) (lf 56628540137507))) (node (node (lf 24740957921293) (lf 62126769446929) (lf 53332555767885) (lf 3309873)) (node (lf 10330428896601853558792) (lf 35738222026797) (lf 196819964190790) (lf 3408241)) (node (lf 106113677910173) (lf 869299194305118384) (lf 8855504637150434525356) (lf 105565599039546)) (node (lf 10920724719606218129416) (lf 62128917192777) (lf 68726792364093) (lf 10920724719606218129416))) (node (node (lf 5435957257) (lf 8855301943827363070096) (lf 139103053652125) (lf 3506497)) (node (lf 87421711769747) (lf 139100905906333) (lf 132506789404873) (lf 3383707)) (node (lf 2885984291) (lf 125908377215173) (lf 1080995317913796782) (lf 139653278580836)) (node (lf 129205167038635) (lf 1080987069898653840) (lf 140204511707326) (lf 129205167038635)))) (node (node (node (lf 10872832132) (lf 8707709976289488437388) (lf 22951804950) (lf 3260687)) (node (lf 46730922074131) (lf 855784546461073558) (lf 1585320401457250336) (lf 3473749)) (node (lf 8117414155484147122316) (lf 106115691405471) (lf 9224444023324234498218) (lf 116559507521576)) (node (lf 125905692598437) (lf 128106595131529) (lf 1085497268139327664) (lf 125905692598437))) (node (node (lf 22541666230281) (lf 1450033) (lf 16846135515) (lf 3391779)) (node (lf 3691192343) (lf 1414164371814563866) (lf 1053968771944571042) (lf 3359079)) (node (lf 18144022470681) (lf 1581121) (lf 139104127639725) (lf 1835104)) (node (lf 100617059377319) (lf 14027432133) (lf 15571026104) (lf 100617059377319))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 139103322218715) (lf 3506487)) (node (lf 101715631349897) (lf 68723839311917) (lf 128108608643239) (lf 3506545)) (node (lf 88521223381137) (lf 869298094524989600) (lf 69826572574823) (lf 131954281152576)) (node (lf 8560081976655523119240) (lf 12396644407632368042000) (lf 139105000063164) (lf 8560081976655523119240))) (node (node (lf 11879456905) (lf 12550824099) (lf 69825498701915) (lf 3227973)) (node (lf 120407060603027) (lf 1564735) (lf 132506789388489) (lf 3506559)) (node (lf 15235063971) (lf 125908377182341) (lf 62129856946225) (lf 139654889193596)) (node (lf 1053944579064422562) (lf 119860996235410) (lf 3162371) (lf 1053944579064422562)))) (node (node (node (lf 4630585349) (lf 7449600047) (lf 14564368585) (lf 3227925)) (node (lf 10182981046450943836164) (lf 31339772715033) (lf 1013431976714764496) (lf 3490135)) (node (lf 86441664369572614550798358) (lf 140200686117047) (lf 62129722712109) (lf 138549740404776)) (node (lf 1026915284316102818) (lf 8560262138234951729288) (lf 1859795) (lf 1026915284316102818))) (node (node (lf 9740205152083120300036) (lf 35737416605737) (lf 14967070875) (lf 3457321)) (node (lf 86871620378770) (lf 102816351084699) (lf 128108474425541) (lf 3506535)) (node (lf 35736342732825) (lf 11806208975238779568176) (lf 139104396091597) (lf 2064508)) (node (lf 819750800968704162) (lf 15906480325) (lf 16980599003) (lf 819750800968704162))) (node (node (lf 148437157003280) (lf 106114751766673) (lf 123709890928845) (lf 3506491)) (node (lf 7969822190145161560200) (lf 106115557187741) (lf 1044962122311188646) (lf 3187075)) (node (lf 123708011454621) (lf 55531042054213) (lf 69826438324271) (lf 131954818023496)) (node (lf 32438747504683) (lf 123709085556881) (lf 2089087) (lf 32438747504683))) (node (node (lf 14027202705) (lf 34638441930791) (lf 8523604059) (lf 3457353)) (node (lf 15944730714125) (lf 35738356211759) (lf 16175145161) (lf 105563317338136)) (node (lf 8338730055520019054755) (lf 6912811079) (lf 13577312605488510795824) (lf 8338730055520019054755)) (node (lf 90673421238057828838834188) (lf 1531274456545656852) (lf 3252619) (lf 90673421238057828838834188)))) (node (node (node (lf 10000343173) (lf 12819243183) (lf 15101272217) (lf 3473689)) (node (lf 702645114753925252) (lf 12416639129) (lf 1013431976446263456) (lf 3375457)) (node (lf 14966595743) (lf 105015911309471) (lf 62129722662957) (lf 125355869110316)) (node (lf 56627600613411) (lf 1794253) (lf 1024101) (lf 56627600613411))) (node (node (lf 900803498022609028) (lf 62126769446957) (lf 1810525) (lf 3375405)) (node (lf 31337759301641) (lf 9224227824150619963546) (lf 1044961022799544484) (lf 3285391)) (node (lf 35736342700049) (lf 11806208974138999439392) (lf 139104127590573) (lf 109963377180726)) (node (lf 10920724719606218145828) (lf 15906480269) (lf 17114816699) (lf 10920724719606218145828))) (node (node (lf 11678236816) (lf 132503030800529) (lf 139103322218653) (lf 3375425)) (node (lf 50031738724379) (lf 139100906021021) (lf 15638257893) (lf 3416479)) (node (lf 8265006124671624773784) (lf 11953940561512800755716) (lf 140203907735783) (lf 126458870415456)) (node (lf 58827831861283) (lf 132506252353681) (lf 210015244501054) (lf 58827831861283))) (node (node (lf 10134659219) (lf 11437260579666835849238) (lf 140202699612319) (lf 3195211)) (node (lf 85837127663781805736230924) (lf 69823350956063) (lf 8855486620552901755048) (lf 94568469331996)) (node (lf 55528357404707) (lf 1884359) (lf 132507192107241) (lf 55528357404707)) (node (lf 103915728511141) (lf 990910679573217476) (lf 3547567) (lf 103915728511141))))) (node (node (node (node (lf 1204357) (lf 8707709976289488486564) (lf 6375923735) (lf 3162383)) (node (lf 7748434236364146507923) (lf 855785096552530070) (lf 1585320401457348688) (lf 3211601)) (node (lf 6936696433977169445004) (lf 96114251522628260181950494) (lf 15906726059) (lf 1376296)) (node (lf 125905424130211) (lf 1477220814650114056) (lf 1085498367919587504) (lf 125905424130211))) (node (node (lf 1122313) (lf 12819226791) (lf 1558297154291458074) (lf 3522845)) (node (lf 1677910035) (lf 1531963) (lf 15772475619) (lf 3514795)) (node (lf 14966579351) (lf 140200551833759) (lf 132507057873069) (lf 1572928)) (node (lf 96218610196643) (lf 5436448837) (lf 1900728) (lf 96218610196643))) (node (node (lf 9887797112474236461060) (lf 91882494582086001678942224) (lf 53332555767837) (lf 3359031)) (node (lf 10330428900450345598984) (lf 35738222026781) (lf 196819964190758) (lf 3441009)) (node (lf 123705863954589) (lf 869299194305118368) (lf 1957999) (lf 109964048269376)) (node (lf 101716168335525) (lf 53331750363153) (lf 1711436585126035516) (lf 101716168335525))) (node (node (lf 5436219409) (lf 12550856883) (lf 8265136760400524181660) (lf 3522881)) (node (lf 102815008792731) (lf 864795044787617948) (lf 15638257865) (lf 3408255)) (node (lf 1306066984232058915) (lf 125907571875973) (lf 1144046262788374702) (lf 138553901154406)) (node (lf 129205167022243) (lf 14698586323) (lf 140204511576254) (lf 129205167022243)))) (node (node (node (lf 1089541) (lf 1433647) (lf 188022797156374) (lf 3293455)) (node (lf 15944596496389) (lf 1515577) (lf 1585320401323032608) (lf 3359063)) (node (lf 8117414157133615890572) (lf 140200686117051) (lf 1941613) (lf 123156577386536)) (node (lf 125905424130181) (lf 128107132035209) (lf 2056419) (lf 125905424130181))) (node (node (lf 40133852274697) (lf 35737416622125) (lf 14832853147) (lf 3375401)) (node (lf 3691175955) (lf 105016045559987) (lf 1876069) (lf 3408231)) (node (lf 35736342749213) (lf 35738356260913) (lf 139104396091621) (lf 1867876)) (node (lf 127005875314855) (lf 14832771277) (lf 15571026104) (lf 127005875314855))) (node (node (lf 112711552868493) (lf 132504104607919) (lf 139103053766869) (lf 3522871)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 131407143526567) (lf 3539313)) (node (lf 123705863938201) (lf 1613893) (lf 62129856897071) (lf 138551351017536)) (node (lf 8560118009301034123400) (lf 12396716465226405969936) (lf 139104999932092) (lf 8560118009301034123400))) (node (node (lf 14026940553) (lf 12550824083) (lf 8523620447) (lf 3227975)) (node (lf 120409073885339) (lf 35738356244535) (lf 132506789388457) (lf 3539327)) (node (lf 11476983971) (lf 954875284611965060) (lf 62129856716849) (lf 11476983971)) (node (lf 1417261) (lf 1744981) (lf 3187075) (lf 1417261)))) (node (node (node (lf 4630618117) (lf 91277957943850287122169894) (lf 14564368537) (lf 3375385)) (node (lf 117108525670547) (lf 35737953443865) (lf 8302034753247350751392) (lf 3539287)) (node (lf 10805829787) (lf 140200686117039) (lf 59930565189677) (lf 139649252048936)) (node (lf 1026915284316102788) (lf 8560262142083443769480) (lf 1859763) (lf 1026915284316102788))) (node (node (lf 92918464454789) (lf 26941055115281) (lf 14698569883) (lf 3506473)) (node (lf 100066162573463) (lf 7010609527555859234970) (lf 130307766132901) (lf 3539303)) (node (lf 53328528777241) (lf 11806208975238779568160) (lf 139104396091565) (lf 2080894)) (node (lf 1035923583082487970) (lf 13758931085) (lf 16980598971) (lf 1035923583082487970))) (node (node (lf 1302673) (lf 132504104607917) (lf 139103322218709) (lf 3195197)) (node (lf 1269787) (lf 139101174472891) (lf 1071984270166769830) (lf 3219847)) (node (lf 123705863905425) (lf 46734143692805) (lf 13503584177088541573166) (lf 138551887888456)) (node (lf 32438613270563) (lf 132506252353737) (lf 69826438225983) (lf 32438613270563))) (node (node (lf 7674638256168252833928) (lf 1396149973103861798) (lf 8523603999) (lf 3490121)) (node (lf 51131384569877) (lf 35738356211743) (lf 16175145129) (lf 131951596797976)) (node (lf 1351717) (lf 179227241021511) (lf 13577312605488510795824) (lf 1351717)) (node (lf 90673421238059478307602444) (lf 121510599237843) (lf 3326211) (lf 90673421238059478307602444)))) (node (node (node (lf 11074084997) (lf 16040468655) (lf 14564270233) (lf 3490073)) (node (lf 954846693886673028) (lf 12953526441) (lf 1013430876934635680) (lf 3408225)) (node (lf 10671579287) (lf 140200551866551) (lf 68727060930637) (lf 131952938975276)) (node (lf 30239724216359) (lf 1925325) (lf 1024085) (lf 30239724216359))) (node (node (lf 900812294115631236) (lf 35737416572945) (lf 53332555817045) (lf 3391789)) (node (lf 31338296188937) (lf 9224218816401005428890) (lf 1062975421309026468) (lf 3309935)) (node (lf 53328528744465) (lf 106115691421881) (lf 130307497500845) (lf 123157516910646)) (node (lf 10920688686960707141640) (lf 1712209) (lf 16846250171) (lf 10920688686960707141640))) (node (node (lf 1187857) (lf 132504104607889) (lf 139103053717709) (lf 3408193)) (node (lf 50029859659795) (lf 106115557073053) (lf 128108608659657) (lf 3506557)) (node (lf 8265006124671624741008) (lf 11953940565911115702276) (lf 140203907735727) (lf 131956428636256)) (node (lf 10994736874783114616866) (lf 1080987069898653896) (lf 1720444884026638398) (lf 10994736874783114616866))) (node (node (lf 14161191059) (lf 105015777091763) (lf 123160269373598) (lf 3244363)) (node (lf 88521223397525) (lf 34638576148527) (lf 1925227) (lf 1277980)) (node (lf 24741763391493) (lf 1646665) (lf 132507192107217) (lf 24741763391493)) (node (lf 130304007577765) (lf 990910679573217428) (lf 3178761) (lf 130304007577765))))) (node (node (node (node (lf 1335429) (lf 8707709976289488486540) (lf 22952001606) (lf 3211535)) (node (lf 1220629) (lf 828762948696850582) (lf 1585320401457348640) (lf 3342673)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 16040943787) (lf 100066832859176)) (node (lf 125905692565667) (lf 1477224663142154248) (lf 1085498367919390896) (lf 125905692565667))) (node (node (lf 22541666164741) (lf 16040452263) (lf 14967087323) (lf 3522847)) (node (lf 30238650343447) (lf 1414164371881812010) (lf 15504007331) (lf 3539297)) (node (lf 14966841503) (lf 7084410014100092207262) (lf 139104127639781) (lf 1638472)) (node (lf 100616656707747) (lf 6241787981) (lf 1769656) (lf 100616656707747))) (node (node (lf 9887797121270329483268) (lf 97318524526761) (lf 68725987057741) (lf 3424567)) (node (lf 10330428900450345582600) (lf 68723839311931) (lf 196819494158374) (lf 3457393)) (node (lf 123705863954585) (lf 869299194305052832) (lf 62129856929895) (lf 123158187999296)) (node (lf 101716168319113) (lf 62127843385361) (lf 139105067180221) (lf 101716168319113))) (node (node (lf 10805715085) (lf 12282388643) (lf 1826911) (lf 3547567)) (node (lf 120407194837147) (lf 1135012671898730668) (lf 15638257833) (lf 3441023)) (node (lf 11208532131) (lf 125908377247941) (lf 1144045712696983726) (lf 138554572243056)) (node (lf 1053937981860438178) (lf 14295916691) (lf 140203706269886) (lf 1053937981860438178)))) (node (node (node (lf 1409359877) (lf 7449485359) (lf 123709622493385) (lf 3326223)) (node (lf 46731190542357) (lf 35737953558569) (lf 123710025212121) (lf 3424599)) (node (lf 1302559) (lf 106115691372719) (lf 62129722712165) (lf 126455112319016)) (node (lf 125905692565637) (lf 8560262142083443769540) (lf 2056403) (lf 125905692565637))) (node (node (lf 40134926016521) (lf 35737416622121) (lf 14967070931) (lf 3408169)) (node (lf 3691241495) (lf 105015911211163) (lf 6778560549) (lf 3424615)) (node (lf 53330676293663) (lf 35738356260897) (lf 132507057823949) (lf 1884262)) (node (lf 127005875298467) (lf 15906513101) (lf 17114833147) (lf 127005875298467))) (node (node (lf 95118293049477) (lf 97318390276241) (lf 121510733455517) (lf 3359035)) (node (lf 7969822190145161576596) (lf 11658900734477227884572) (lf 1071984270166999238) (lf 3252619)) (node (lf 106113677893777) (lf 46734412161093) (lf 69826572574767) (lf 139650862661696)) (node (lf 8560118009301034107016) (lf 114912724066449) (lf 1139548160517701820) (lf 8560118009301034107016))) (node (node (lf 11879587985) (lf 837769598262853778) (lf 6510338079) (lf 3375433)) (node (lf 981886983952621714) (lf 35738356244527) (lf 15638241481) (lf 92369177608216)) (node (lf 12013854883) (lf 1026932878649892996) (lf 1657386792662171728) (lf 12013854883)) (node (lf 33538393350181) (lf 51132995510293) (lf 3195139) (lf 33538393350181)))) (node (node (node (lf 2483200005) (lf 11879702699) (lf 15101272265) (lf 3408153)) (node (lf 117108525703317) (lf 12953526455) (lf 1013431976714764448) (lf 3359067)) (node (lf 10805829783) (lf 140200686117023) (lf 68727060930661) (lf 1409068)) (node (lf 1368103) (lf 8560262142083443753096) (lf 1728691) (lf 1368103))) (node (node (lf 110512261243017) (lf 62125695672361) (lf 16846119067) (lf 3522857)) (node (lf 100066162565266) (lf 9224227824150620029098) (lf 1062977070778040516) (lf 3391851)) (node (lf 35736342732817) (lf 11806208975238779502624) (lf 132507057627309) (lf 102266795671606)) (node (lf 1035927981531652258) (lf 15906611405) (lf 17114816747) (lf 1035927981531652258))) (node (node (lf 1433745) (lf 132503030833297) (lf 123709890928797) (lf 3277119)) (node (lf 32437673631771) (lf 103916399599773) (lf 1071983720075411622) (lf 3375485)) (node (lf 123708011454617) (lf 55530236715013) (lf 132507192090855) (lf 139651399532616)) (node (lf 58827831877675) (lf 123709085524113) (lf 210015244632158) (lf 58827831877675))) (node (node (lf 1543675923) (lf 1396149973103861782) (lf 140202833862875) (lf 3539273)) (node (lf 85837127537679366701088780) (lf 69823350956087) (lf 132506789159081) (lf 138548666662936)) (node (lf 24741763391523) (lf 1638599) (lf 1657386792661942320) (lf 24741763391523)) (node (lf 130304007577771) (lf 119311307530437) (lf 3350935) (lf 130304007577771)))) (node (node (node (lf 13221666949) (lf 11745452199) (lf 1008925627771322520) (lf 3522841)) (node (lf 1237015) (lf 12953526425) (lf 15504023779) (lf 3440993)) (node (lf 12819095707) (lf 140200551866543) (lf 68727060930605) (lf 138550008840236)) (node (lf 56628003282983) (lf 1925339) (lf 827477) (lf 56628003282983))) (node (node (lf 900812294652502148) (lf 62126769446953) (lf 68725987057755) (lf 3359023)) (node (lf 10330320810210796666888) (lf 9224227823600260169882) (lf 1062977070777794724) (lf 3342703)) (node (lf 53330676293657) (lf 106115691389089) (lf 139104127393965) (lf 126456051843126)) (node (lf 10920724715757726105608) (lf 53331750395977) (lf 16846119099) (lf 10920724715757726105608))) (node (node (lf 3288473613) (lf 8855301943827497320616) (lf 121510330736797) (lf 3440961)) (node (lf 50031738707987) (lf 139101174472877) (lf 128108608659625) (lf 3539325)) (node (lf 8265006124671490523280) (lf 117111747322053) (lf 140203773485287) (lf 138553498501216)) (node (lf 102816082665643) (lf 1008921229187940496) (lf 140204578824415) (lf 102816082665643))) (node (node (lf 10403111059) (lf 105015777091751) (lf 139652943790238) (lf 3293515)) (node (lf 121506840682651) (lf 34638576148511) (lf 7449960491) (lf 116558702215196)) (node (lf 55528357437477) (lf 44535120453641) (lf 132507192074417) (lf 55528357437477)) (node (lf 130304812884133) (lf 972894631594852500) (lf 3326217) (lf 130304812884133))))) (node (node (node (node (lf 1335443) (lf 8707709974640019669132) (lf 22952001558) (lf 3244303)) (node (lf 15944596496403) (lf 855785096552431766) (lf 12986944728738600452128) (lf 3391829)) (node (lf 8117414157133615939724) (lf 106115691405487) (lf 15772442795) (lf 109962437656616)) (node (lf 95119098552453) (lf 1477224663142137864) (lf 1085498367650955440) (lf 95119098552453))) (node (node (lf 40134925950981) (lf 16040583343) (lf 14832853203) (lf 3359011)) (node (lf 2080579607) (lf 1414164371881811994) (lf 15772442787) (lf 3391845)) (node (lf 1318945) (lf 9371810785588483047582) (lf 130307900350637) (lf 1736788)) (node (lf 127004935774371) (lf 5167947789) (lf 15571026104) (lf 127004935774371))) (node (node (lf 86321394720901) (lf 106114751783085) (lf 68725987057693) (lf 3473719)) (node (lf 88520954912905) (lf 35738221912093) (lf 1612349146650951718) (lf 3482023)) (node (lf 123708011454623) (lf 869299194036617376) (lf 69826572574827) (lf 126456722931776)) (node (lf 8560118009301034123428) (lf 62128917192721) (lf 139105000063196) (lf 8560118009301034123428))) (node (node (lf 10805715081) (lf 12282388627) (lf 6510338139) (lf 3178821)) (node (lf 102814874558611) (lf 1135012671898615964) (lf 16175145189) (lf 3473791)) (node (lf 11476967587) (lf 117111747289221) (lf 1974385) (lf 139654083887216)) (node (lf 1053944579064430763) (lf 14698569875) (lf 1148555359906676926) (lf 1053944579064430763)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 15101272277) (lf 3358995)) (node (lf 46730922074117) (lf 35737953558553) (lf 123709622460577) (lf 3473751)) (node (lf 4228112411) (lf 106115691372703) (lf 68727060930667) (lf 131952670539816)) (node (lf 774711505958748292) (lf 7969930299079227113608) (lf 2056371) (lf 774711505958748292))) (node (node (lf 40134926082057) (lf 62126769446959) (lf 16846151899) (lf 3424553)) (node (lf 100615985488019) (lf 138001528610971) (lf 1603340847750348836) (lf 3457383)) (node (lf 18143888220177) (lf 96716463925156082222497824) (lf 132507057823917) (lf 1966192)) (node (lf 127005875364007) (lf 14832738501) (lf 16980599019) (lf 127005875364007))) (node (node (lf 112711552966797) (lf 132503030833321) (lf 139103053766813) (lf 3391803)) (node (lf 7969822190145161576584) (lf 106115557187757) (lf 1071984270166999206) (lf 3449251)) (node (lf 123705863938193) (lf 55530505183301) (lf 69826438324327) (lf 123158724870216)) (node (lf 1400875) (lf 132506252353741) (lf 139104060407996) (lf 1400875))) (node (node (lf 14027071633) (lf 1499191) (lf 69825498701855) (lf 3424585)) (node (lf 1286173) (lf 69823350956091) (lf 15638241449) (lf 1245208)) (node (lf 15235080355) (lf 1630279) (lf 1657386792662171696) (lf 15235080355)) (node (lf 90673421238059478307651620) (lf 6241820693) (lf 3227907) (lf 90673421238059478307651620)))) (node (node (node (lf 4630814725) (lf 11879702695) (lf 123709622395033) (lf 3424537)) (node (lf 117108525670533) (lf 12416639145) (lf 1013431976714698912) (lf 3318163)) (node (lf 12819112095) (lf 105015911309487) (lf 62129722662989) (lf 102266124582956)) (node (lf 30239321546787) (lf 181426532859980) (lf 137454121795762) (lf 30239321546787))) (node (node (lf 756688309946753156) (lf 35737416605713) (lf 9224371956933029675162) (lf 3309867)) (node (lf 1253401) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3441003)) (node (lf 53330676293661) (lf 11806208975238511067168) (lf 139104127590605) (lf 105565330604086)) (node (lf 1384489) (lf 14832738445) (lf 17114816731) (lf 1384489))) (node (node (lf 1433759) (lf 132504104607913) (lf 139103322218701) (lf 3350935)) (node (lf 32437539397651) (lf 139100906021037) (lf 132506789404901) (lf 3391869)) (node (lf 123708011454609) (lf 11953868503918762827780) (lf 140203907735787) (lf 123159530176596)) (node (lf 58827831894059) (lf 132505178546321) (lf 210015244632126) (lf 58827831894059))) (node (node (lf 1234000593027235859) (lf 1396146674501730326) (lf 140202833862815) (lf 3162443)) (node (lf 85837127663781805736280084) (lf 69823350956079) (lf 15638012073) (lf 139648178307096)) (node (lf 55528088969251) (lf 15436677319) (lf 1657386792527724592) (lf 55528088969251)) (node (lf 130303739125901) (lf 121510599237829) (lf 3449251) (lf 130303739125901)))) (node (node (node (lf 13221798021) (lf 12819226795) (lf 1794139) (lf 3195163)) (node (lf 17044108140563) (lf 12416524441) (lf 15772459235) (lf 3473761)) (node (lf 14966579355) (lf 140200551866527) (lf 59930162339885) (lf 1490998)) (node (lf 56628540153895) (lf 15705260236) (lf 15638143161) (lf 56628540153895))) (node (node (lf 1155085) (lf 62125695639569) (lf 53332555816989) (lf 3178801)) (node (lf 10330428900450345598996) (lf 1548349) (lf 1892455) (lf 3375473)) (node (lf 53330676293649) (lf 106115557171377) (lf 9298240007368016167116) (lf 131953610063926)) (node (lf 10920724719606218145800) (lf 62128917192781) (lf 2072701) (lf 10920724719606218145800))) (node (node (lf 2214731785) (lf 8855234388183685070992) (lf 139103053717661) (lf 3473729)) (node (lf 10404368998033204142098) (lf 139101174472861) (lf 16175145191) (lf 3359103)) (node (lf 2617548835) (lf 125907840344261) (lf 140203773452463) (lf 131956697071716)) (node (lf 102815948431523) (lf 1080978823225868432) (lf 140204511707358) (lf 102815948431523))) (node (node (lf 12013723795) (lf 105015777091735) (lf 1843297) (lf 3342667)) (node (lf 103914386186389) (lf 69823216705591) (lf 1630363545496281130) (lf 123155772080156)) (node (lf 55528088969221) (lf 44535120437257) (lf 132507057856689) (lf 55528088969221)) (node (lf 130303739076749) (lf 990909030104334484) (lf 3178765) (lf 130303739076749))))))
set_option maxRecDepth 524288 in
private def p1570340 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17b2329c6d30ca5180636986008c071b4430141118cca044231ac6650c6919be367866e8c171b6430546078db2181a327c6d90c9d18f635186908c531a8c33946278d8e1b12312c6c70d5d183e363867088471b8421142138dc2084a0b1c6e102c501de370807689ff1adc27f460b8d6a13fa211c69508450e5e33e8396842718f410941638c4e058a303c62902c50446312811080ef183c03b40518c160142301c60300a117ce3038050800317cc000481984c6206240ac2631029230e14d878a9133088444c48c186220d1a45fc0a9080d179e2a185e68bdb17b4000464d8dc219323efc06d0fbd22f6126805884ab0eb4039424984aa092402c48bb83be0ad245cc5bb056922de1568200916b163c2f14429885210942f143b7876a0edc10248b384c616ec0f082b4916316ec28085e0915f11cc23887cc915b062425e48ab8aba1782454c5430ae9229e0cf8549098d20a62f5866685731564414888e85670ae42c782b2914b0b3c185834489c313842ac8586914714041cf48a1861e0c3402c489f86420c8c02c489d878215da44dc4e90969226628281e4912f062c25b48958302077c100489388ce1012448c0490292042a2f4c6d10bd20002334c6cd0cd1223e2ac84cc84f7163c13d85e0911b0dc41c084051117064c336468d890a17de2fb868c818f14c42e3403780ce00640638036911321cc32180c2910f1e44315488589e616a233fc67f072d1e3e439878f0665220e061883d067116ae14d85aa9103117c1fd440d88aa1034200487f87860e1243ec69d09150e4620d84f7006a0e4243dc28f05d621e619788778f1e21ca43ac4f1082a16a2050c0a5014217c20d2c1a50f9521ce054827490e30dc4262486f84a2091c02c463f8c7e014230ec1330915185e36786168bf317e430e46058c0a0142436c371098121ae14e879290d30a7c3c9411f823e03b2433c65d0c8a20e2432c4e30b41218e027820690c3014434086d10c05085610a81e6835706ac140485f8f120702317c6cf0c5d217626b84b690970234425485b8f7a122a3c4c7890c5d21661e0848a90af0b0c42b467b8cf60e5a42bc1310665215611e8293005e070406286318c621b1c30c48538b5a1cca428c13d017d213e221884d86a20fc2425c133108d212627685a0908f00bc06248458532210e20c85a490830b742e74563844a158a41fc2c106610bee0cd82fb04e5186e351861a8f03162c24f87810b8d20f63c4861690770f041c24839833e09ca3cec2db06820d2418a879c906b067c0dc46b9900e17241d788088d17139c2d14655889620d2304c453081e10020c9c6e10d1506460c8800503250c0e02883030c121ae432a483780da0162419c58d106520d61f183fe89b712741b084db097120ce1fc85af0b6220c61b2839e905f062c1b484b88aab155425184cc905b0bd4198482b893e12d2414c58b0bc11fa62d687e8904f096c12580588cef0f5c02c45eb8bd619dc1cb48258a92208e23585da904309041e38576903f14042b1822704420ad2403c5cf0b961484298880682bb15243b9415982b2014c0ae481d844a086c0e5481b85fe09d240cc81500b2038c18c82b6902b077440a481781ce1f5a33cc679072d205618b82b490270c7418f80588613077c15d4307860e0c22408c46b0bb1203e16c85ca901b0c6c141480b89e21682404c5af100f16c41cf480588be0b7c2e5441787a6105c24d47cf86260c5402c41cd839605940e646a98f9e1aa2401c305050520060d480588fff106c2d447fd84d609a400447fb8e4e1fe62ce872a8fef127425a47f58a7212da310c6d90c411fce29584b68fe3093c29985888fdf0c8c14147ed87620ebc2e347eb8b5a171a3f4c5590bc11f9e2dc82bc8fcb0d8425c41a3830209140d181c88fc70c442f04309861201623f0c30d050d1f7e10c811700b1188e2fc86228d4f1b6435347b98a6617222fbc5f70d39187e369861e8c771b6431d468789161ee434347dd8a7217223edc4ed0b4d1e6e3cd86208fb30f4c1c947d787ca020a3eac4d90b411f4e3da86988fa31e3431547cf8dc21afa321c6430dc2184a2a5c54b0a8a1f3602883970c0a1b4c33c47cb85020a1409080b087eb16441fa84b88f9311541fd47c789ce16823e2c45f0b951f0e2d685c88f8313642d147bf890a1ef633086a18d461a823ddc4130b4d1b5e36b87b98db21a6a3d1c5d70dbf1e8c36f46ad8d9e1ab2325c5f90c951ede221813709091ed637086de8f670a4c19b47b18d5a1b3c37247af88d612123d6c13106711eae37286458d9e19123d4c6e50f4f1b3c34647a587c6165a3d1c6e10cb1183602880310c061b442fd45f580a217d430647a1809201623cfc44709091e760a6805883d30824102816703d11e6e36c865a8f33196c3cbc6d90dad1e5614c8793882616923c8c6e10d511e3e32c878d8dc2190a3c5c4f30b451e26367865c8be3000402885ed0da618122f7c0010be217ba331c5f90cc51e1e225845b073d1e16188831b05c51e0e36c86868f03112422b839e8eff014c02a83248efb00041cb85ef0d9a19ea3bdc4530b8d1de60e581cd02ca06d212cc3d904b2161a31fc6030da218fa3bbc5b50b6e0e7a3bac14f028601623b9c19f09851dc605484088edf11841cf40ad815a11b4203443f887e119c242476d86c20fe23b5c28f0ddd) (q (ReplayFast.packedGroup 6 0xa5c3c549db8822202a4ecc455092915f618888270afa1f8c2f287ef8b1e048c3f748b5822a046445a49b9829a050445089b893af0a5c4eac4ef0b45274e14b899e88e311c4475c54906e223aa4e8c2f705f21f322a6c4f70822169a2a3c54d0a8e1f324e7c7b50bb1273604989cb812e00223cfc1330f3d1a263448386939310e41fc49c7805a0f144e188d50ae9271633587b1098d243e24e890e93870dc41c249c18a9221b24dfc5d90f52102a4bec4f112f922d645a8282937b09940d68288937725dc20549b990de0d024dbc5cd0b1612da4dac3c1091115ae2b585d69367192431e840693631ef424449af893a0e6c29289ad91e226864d084b493570cdc49c857293530bdc11783368ca7027406742cd8c0a194c16649a788960fea10dc4e7096a0ea42c48581043615924d2c933134719640c984069343007c1b5499f89ca168a4cec9910ae9266e2ef85e108ca0ba424489998f7a0cda4cbc4650bbd26561e08574932714642b7487d8822219238bc87d0e2d1ece09e87b293231aa4260498f862615824c6c4c10d6218f42024981889e11844c049899312262e2e585cf0b62240a4c4c44f08c2240c1cf85af0b91261e227839e930b02a401780c0930714841cf49818b5e0e7a4bfc40f0b49174e14985d2925b1e343c8892c8ba704f411e802f0782031430c86170c4e197434e8575066e174c24448f7880e23dc05f497d882a16824bdc5ad0b2d25e609980be92af0dc44ab46b98a56172435c858b096925de31e86b092eb172c2e48449120525ce22985ca8c63070431880c292e3183c34f496f852608f4466494f929e177a3c4c789037d25b624e84d090bf217c19c496b90a624c23f9c4eb0fe525a6162872092cf15dc49cc6270cbd1d0649c874092cb088c11285e09007087440148bb84d222ea4b1c26b01ce0ada4a2c873128a22fa401c16b03c90dde2d084df09e20dda300c2950b49043e1318802808b03dc07c810f008a180430249618c4a191a4afc01d06d92576012808b0189078e0f1817092b70994133800892b3029c05185f0906b05f441a884b0c55255e0cf828d098a1acc325883892ab0d8425c859107f924b6148819f0986150c49682729117222c1c249538c4e15da4a8c371070a0eec2c0894f8a8613024a6c46b0ba9243e0c987b5080a243c2ea494b89a213344a4c2250361251e149808d0262211a4a2c63d0c911eb637d82db0e291a263078688825308f43d640d581aa04a407b454b8aee15bc1e383bf0a95250e17f88ca8f571eac43949418e4a138c396493f85fe0bf641c87ab0cd5029605282fc927b155c2da85de927708b417b833092730b14391493785fe175a2a8c5510bad04e611d8139067124d61888282802f005c1ac470184721c02430c8610185244e250800882bf07040af81be90c3244c0df42fd85fa09d21e4c861079124ce09e8332926314ac2e3412f805204bc062475f8e5e14ac395471b8a661d7a38cc71b0a561c62497c53d0a520e7a496c2e90bc1236e2bb88db078e1812495c2c3026e0cca494c1b9001e06fa493c2ef107d249621d848492470e941d183f08ebf14e43af4017804a005c0e04423887611a421148db8aee15bc1df88da922b0b7448a43ed847a0a4c09e83ed067123761e088dc92431054424491f891215ac2ed491d8a8e14342b7489b86be226a48dc6a10c65012e02581e8923316bc29285cc90af0bbc42b45ff88ca101a021c1f303de010c0ea85eb0bfd245e14a891586920d0c187886e9227065404e828892230a542d1490f86de150c266490d8cb21ed42ed490b85ee0be42f949098d161fea483c4ed0ff524163fd89038a6e14941cf4901814e101a47fc2ef102101e603c80b08dff04f409886fe91fb0a4c11e813d07da0cda47dc85111f3101c47bc1930c25237646e857491eb1a8436448f3844606ca478c49d09b212da1f6c6610d421974337861705260fb2477c13d0e5123b61b184b48ac713342b184d091d717543d4840491d310ec220867e91cf142c472c5430add238e17788e186621b7c33548df8776125a46ec6c90d42122a46dc5470cc9236624e860f0c4e15dc2ba850b0a8612d4266834b06de0e0246bc4e30b5119ae2a485d686e717cc335837291ab19bc36148d3833e1312468c4e3099d233e014813b0189233601781c0808308cc02081f2919721cc32286e51021009e1e0802706a60e1a464c23d0e5d231e26f85a287db04f401783c1108e0e1c1f6848a90971e3441c483f846220fa370c13308861b8442548c585d621dc42b487d8b96173c2d785b10a7a0e7a41dc02f1075206623285e28fcf04f443d47d78c9218f420446e18782185c43e46d98c5e1b0a369c2390aed1b4626c849d097212dc1d8836a8d9f137c2d046cd80a6097a363c17d03811b160cd82728d6f157426640b5823601f405a46b585aa012410046af8b1a0fea351c22f0a1e1f3234bc55d0946142234ac1df11720e7a348c49f0b2d19f6131831b0fcd0ede33983b7040a0ecc1ff4673876a0ec41ff431981c60c6415942cf84c60c6c2dc82b484a300cc0394247859e091c12886728cf309ac3eb4673860e016407182b28ce309a415d4523840a148c1cf465785aa2062000c657000117f632b85fc872f1a5c1cb40518d2e0142308c6cd0c2119ae366866a8ccb1b4c33c45ed8da6) (ReplayFast.packedGroup 6 0x165a51ac00506120b5445d86950b6611741fc83651467286c3984a318e661bbc39787250ba61c0a515c35d08ba0fe2511c41b06e9287e2d683b58b920ed42e5402d805a21fa3fec70f04b21c4a17fc2ff04e50c2616a80eb0b7a1ff4184476d88221db2509c45910a6172a2eac587075a160a104c04d041108462ec82110ba91aee02886ba9413162c2f146718b7619c2501c1dd0401273e2de80eb056d22e628188b88cef172433b844f130525be49989cf0cb1224601780c28e97111c09b86f588d627c20d8c4d3099a162c25287e3140606c20a6c765029a22440a7874b0dea1d7411e87b30cba1044317896f0ea5190e321827494030ba417585e30b721c824fec5910969271e429844b0b8d04ee014813a931f08fc4e3421b8a5a086a130c5b7131d078e25381e284bb097402a826082770f1c09d49a588d626924c7c39d131d26e616d89b88d2b09a434a48b5864622d209cc2930271235614888d4935b02dc3b5485d893a21723a0c9690e81078e13481e2913714b444d471b8a56280238cc71b0e311a5e2da86968d6f128c35b499f8b7628224bcc23d037125b60f082ba8b5713bc2d549538a52172248ac0a912f10e061e08380920f20f405f48d5833e27ca427c451073d207612c87248d0f197419b4129852604a22fbc30504c60a022e2c439090515960498008895b13744b6448f8a4a1722186c49d099a158c1cd85011359012e2b285f700960c34381430f933e1cb2186c259143d012e145804b0b45097e35089b48097012c50d85f709b2123a0d7c46b1369012e14987230bee06dc1e085650ace0a2c39882590e5a1f0439584ad0b1e16bc40485b30d0e012c1408195035e0c3429e85c506820d0c036825e861b00bc42786fb02660734393845b108211ac38a848902fa1a9431a81ba80970ba4186830f1142235428585190e2a0b74437804a8d0f08a411a86870e2a0c3445082dd0a7a012a256c28b052615942fb87230e62096439687c10e5600bc1e0881d0a861de425682e911aa08d438a82dd122a172c2e489b9076a14a437d839f039a112c39348d5878215dc35f84c98f6a2042256c7c10e561de41e0837b0d0e235425683510e4d12b634387c10e561de42bb86cb0c6a16941ba846b0992164c26a8195095a06ea3bcc50b0a321de2264c2810506132404e859707e6101c2e3868f0a16254a40ec2930e4617dc40e86bf0f6a2532427c2df08c2173a426c44f12051a1e11482350d0e0d0240ec3c10ada265428582350ef31724343c2dd0e2917de2b285f70e4a1c0c14987230d0e104448389108d0f0a2c2d245f7942a1c922b2c3d9142a1c9414585a307b21394247c2590e590f6638f82910e0509662a48836839b04cc2218687011a213a0d3c4a5034e133a0d2c0070349071e16a80e7021106d62fb840a8037006c4ee876a82430a140908280803713cc05c8a150516095c2d4899f13ba006c0da85830b0e0eb41ee8055039906d60e3858904b2015411281b484b315941cd83dd039b01ac3bc41c78a0215ec2b28a1300aa06d640e89fd038d006e12b81b5038e072c00d803900aa09641ec85650a0216220dac2571426123c1ec8347044606d40028039039902e605c828b0f161cba344c5b90636178205cc0b90b32288a27fc54503aa13fa05cc28b13aa1cac05c873081770d441e08689109902e614585a5133e1bbc50a87250e5a0dc405c84651456101439483c108ca1a3c0c9860f0d32270c05d89b481732854377828b0e4a267c39683710b5a16942ef854309821ac4314863d081202e44e1859d07821c9c517c40f0e5128b61b8863d0ee1265e2a189969457103c514c59d0e4d289e1b880a913761302512c2670161288e14589d50e5528861e086d6943f274c3964991932215b2354c5df024a11ea33cc0e70cf10da641783690d52127c226c45d089a0e7a1fec3fd07f60ebc1b646d78266111c24586d70b8506a60d483210501069613281a48d5320bc04b859107fd046e354856e80fb01f408d4a1d882a1ca20ebc59d06b20a9433481d6943716643954a198626156c2f04a1184ce284250bc59b0e4d28464508a108ed71dac3914a119422016250ac4f70516168a509c5890b0e08942808564942302bc141476b8ed61c7a33dc13d0526211a08dc11b0161075e33d81d70be5283e23a85b70bc500ee01d80ce819b033400c80ce941b098c24e84d909a2158c26681ad0b761404282859711e212d415e80811417007c004498d89ca169a41bc37108d62632089c113106d28262de839e940f087c11181708f8714e43e14a058782120a270c5ad086e1fa4413831309c117a62f4866706ad280e2af83130bc1280626b87f68cef118429885cc828305340a0805889c3138421b8676931f1094214898f0bbd10de2ac85df024a178202fc06100be1222072c0e5086d27fe09e833893fb006c01c49fb8a9e1f324fcc5f9018527de36f89328d47090428d86a28be30dc4205413b827608fc06185770c4e18620cdc19b032e17c24fac40f0b4127ce054837108121a4c3258276911f156415c888f09a6129411181b093e317643e9848493df02a41b8840893db022404785ec91ab15dc46a838693d7025420049e98f6a19aa4f3c1930811279627785a693c713642d349e189ce16a24e2c5491389277e23684670f99253e232894e93bb))) (q (q (ReplayFast.packedGroup 6 0x98c144471d820a042408a806502b51c6616c82b68e27113c2e5453788ae14da387c45b0a6f14dc3f5436788ba0d9a386c26310191c1e04e80c28dfb16e413185968def26e448b46f38af21f8a378c8530f891bb63ab84590df919fe21c867e8db312740c484b88d6b02740ca82e9050d1a5603e82b68cff142c3f546718b5a177a32bc23913fd17de13e84d08a6b114c24945278db206fa291c3f7096a127c1cf4509827a26c419944b38572156413e84d2894f0d844fe876c8857040c085842b01d90d9e04b836708010fee459839e803b0fe400e83fa89270fe41fd87ed12bd11f624e89190ac5072e0358071039510be217859687fb13c42d443b78e321c742978764875f16cc2e643a5890a0e94244439584c60a121c7c4e5053e1eea19ec2970b4d091e1238336862f04fc12083388613003c306430786e21012157c23d066109fe0cd8276848f24e42ba42098a2e19fa103c1950f11081611889fe83ff061c10441e388b2172a034c2d900d1077e20a837483470f042b64185829a1c0a0c0c78d04f1026e14e809a81fb15bc2a181a2816b077c05a82d50072001418480fd0ff50536391828d0e3d040614a85f681a316cc2e440b5800a0c2416a804f029a1a52034c5b30f8900e616a803908220ebc13481df0b1a0ad40a68005061203f43768a3280a70e541c784e306f100e60ef82d504d200e420781010b22163415a82bb029a04740298181112a0934503805880a70b54002830903be09a401c840f0202163415a814d01fa014c2c8845501a202d403440fd830a07fc10340d188aa103c18e831b0b4a1dd4085809506160a8205ac26903be0ad415d811d08fa02d43ef8219092601c402c40b583be09a4102820102ca0962034c4f913e900e6376826903be001418482d50072025420981010b1a0ad415d814d00d208140ff8a3280d304743ef821900b201a406580d104fe02d2029c26903be0b5415a82bb023a0534002830901f900e60ef800506120b5401c86950566013c071805301fb0924291405385aa001418480390d2a22ec13481df056601f42c680e301fa091c02785b90e46078c15787290e66014c182c2f50e3d014e02982cf89921962157c283137a0a2414b8165040e142c33980850e521cb439782af0ade15dc2a483c10ea90abe36585f9103a0c5a123c28b05061daa0f1c03905aa22ec0ef82b30b1a0014184869501c603f4391804f045222540b4c8c90e0503f643783b701f60d1201cc1df0072091c39182d5029a077c07e820702d205940b980390fbe0c1408e82490432016412682af048e08a41748269000a0c240f1831b0ed60b3c0298728859f197431781fb8dde1c94466870283c70ba400383270e521f2c14580531462196432f80850f6a189c085845d073e14242a181e30aea0f04408875483c720443b340fd807205343ef8305023a092410c8059049a0abc0ef824704520ba4134800506120b540fd81ff01fa0b3c19e84f90b4614d413e830702e2078c0428591076719cc1cf433d84d212940d68258860f1ca419e8053060e1cba19ec6590cba1ed430b8811062f1d54389867b0ded0c1e399804b0ddd03f62858039029a1f7c182811d0492086402c824d03be091c11482e901fa021418383170e510c1e1838744862f1dac029865d0cbe185c3138317113a1c9218bc70f0de619ec3a843078e5e1dac39283c10aee1b2c33185f90e06014c37889850e6d014e0298336860b077c002830905aa041c338845d073d07fe29383fc81fb142c0ef8039048e1f7c114814d05aa042c0818439023a0924394872f0e4a0f042bb86c90d42122c3918053827a1bba01cc14d05d209a40ef800506120b5401c80fd007a081410085230a1612cc0b2816909f207fc1cf845d07620c141d6805500a601cc0a0830704b20c6c3b5837509aa150c09387030e5e1c9439483c10ada1b2c2fc83170de21cdc0548890862f08f44d5430784d216342dc83af07fe0c9c2cf807905090c16183881304b20abc083811702b5096640f81a283ff14040d1c37509a905360ef800506120b54134804f00920e7c1838813094e19c42dd811d0cae0c9c503822703fe142207ec1df000a0c2416a82690302225435a804f073e129c3388a07029900e60ef800506120b5407e8181112a1ad40278039073e068c338814d823a016207ec2e90dda077c002830905aa00f419e82cf06320c1418b805900921ad4102852302ca06140b485a10b460a2c1ba84d1076603f41d68073024e1c1c3ae87530ed21d9412c876281fb077c35a818502e60124002830905aa0e7c1ed867100e6049c07e80fb029a1c1e29a872d0e521cbc11e83370cb21ed441285990ec114d63a287490e861d3412c8746867b001401e81df06120b542d182a1067a0c1c02482050a4614d403946ed800a0c2416a85b308be24bc2e64535875a0f6a291c2050a6a148a250c70b0e0e1c1438686ed08d60dc405489be87fb14ec1cf43b38e161c1c3fe870c875f00141848269020228ac1cf84a70b76165a1b2c72f0cd61cb2080c1df000a0c2416a8269146a04040c284a1140e0ebc1b2839f0a4e19c4103811d0f410ebe250818507f212ec22e8527073d040651a81df000a0c2416a83fd075e0fe422e81010ce20e7a1d7c1df05aa09a4002836d07620ebc1d98863040a05a43ef8107055e) (ReplayFast.packedGroup 6 0x194c37d808d088619dc4a3895d12321a9434d859d0cc6188c3c1812b01f20fc433483a706b119de04682930c2a185c31087830cba03e41f88339066624ec09c8013074e08c4022465385260b64440872105de20fc283c6590f6a04d209dc5fd0e52009c09d86fb0886073c1b382e905ea0bbc38f87210b661fec13182b70e5204f40db8293088619dc276807d08d624640b5890f0d310d9e3298728839f257c3fd413b8bfa0a4c0db872906e605a439785070872110421d86d305d20bd417782f905ee1c7c39085b307f60ebc131850b11720ad40e788030512027409d88db06ce1b02369c72f036e05a4149813d0f6623f432c865d03261ed431782bb0e5a250434281b9032a134c2a182470902176a342c36f0f11141e1b985fd052606dc394813d004e19dc3fd850705d20bd4177871f0e42098c2d989630e320ad407583268a0f1bd4394432789da240c2e6832708c2059c1cf80090a0e23b233bc72f02d21c940fd891b10b1194e0db8169027a1ecc31fc6610d421eba1b9c3730ced17f601386ee80c30fc424580c500c2248c1bf83cb006217f434245f589de14e44db45e78b66203a1c7c5d7071e17622b5c0250189140e2d98916857711ac486415b81d60aec084804902b5080e29481e1040510ae27b833c841317d446d891d04110fee2d981f704c61c6407583fa848718fc12143e188820efc2454391866e24ac237891e871f11bc2a343678f9a151c30541f788c214f42e6411781d60aec084804903ee056c08b82b280a301442eb4363853e2792193c4ed097a12dc1b18912804f1ccc0138728806b0f8c4d34027806a009c14f854d071e0a7c47984f30f7500d639380350e45052628c83c10da500d62b582f5004e0a7c01a8149110a2634397872d104a1f4c48c414981de106c511876f0dbd00d62b582f5004e0a7c1938885131a1cb437d872f06f223cc2358825006a13dc1c886e9072618f41d483e1080e0524329432785ea0a7c20d872510221ba431e878906e20c3a106c46f0ecd014619b848b041a014217ec7bd0f6d09ae38a826b0df50aee16c842a848b0914501426b826e0b1c1994259851a0bd417e4027804e1ca2111c7c70eb5066e374814d8c7a0c1a08ec26b0b2d02562358a04804f1c8c381874d029a066c013874d0e3e0bd439888110dd6192c50d883911b100e601c82d50b2a16341f183e500120ad41b381e1073d009e381874d029a009c0cd874d023a1c8439a8095094a1bea04ac721012a0f8c09a86eb0cc6249c38a892f1129047638f846b05ea047416786f8823b1c7c2d980950bce117c16c89bd0b2216541f186770b9a1cbc481881f076225b42a0872d1172140c15d811d064e088c4688258937f0ec42a049bd812a22541f1892e8df31be437d49bb826e0b2c1994027804e1c8a495c5470bad009e381819b004e15ac235892a93032164392492b8e4e2604397828d05ea04dc11e892b066d2606221828d05ea04dc367872d10961a6424248dd847a2372486c23d0a92243419b40278df61c9c013892491b31f543964027804e1c9a3aec8810e2a1d7439743739302201a096c72d0e4a136446c402788d615ac14682f5033626ec39085d90dd6192c41c802701571cb4367872e804f0a3417a85d90dd6192c41c82fb0dd218f43148663047a0cdc096813f0f1202ac0138372937715ac0cd82d90b6619dc397896d13731cb43ea87fa8da30dd4368496d85ea15242ed86e70c4a0572320c26b01ce25b41cf456b8e9a1c7a031c19f05fd014603180510ad6190412149b180c2122a4ccc19f10e1261611e89991369257e27386b8929325dc262492b8cc21a8448cc46b0f6d1be609b892b066e0ccc39082bf0b661be43dc81688337104c381874d0336246439149258b361cc2368c4d90da1246638f8a2308360bd439289570dbf1b7c396442b81d610aa0b2c4d1099a05944a4419b8e9a106c511859f0e46066c381491785b219de33b85ca8337066c36887fa91030b8438a46d1893a252c268800502ca1b420cdc3050e3e1cb44ab8724815709cc13a80ab03351cd617a82ef0e69025604a888091e7218c39648cd910e131a464c87106e226ea45dc2d70e29225604a88948e9b1d34459c2990b4922ae11e88e2846710cc1f4413591fe1c82095c93b02560ccc09a833880bf08cc02f44e985861c821c6c36109d20e3244ac45f05c21abc2e6416b84c605aa448c469124921be17488108edf1c9439386fb08d61dba431c81d0e5d203616186fa9003064c20247fd90020a1a3b7c371026e110c34687888e9b1d34394475d8f7214cc2d785b10ede173a3a6c75d0e661cb414c841b08262074484872e872b098c1ca88f3050508762d9874c80bf017c0e0416b843a0a240b582b48df31be43fac7150f970b1c37d442b889e0412081c42b023a040a10ec289056a08740d946f986620ccc11881370df11f1617086f0826b08ec485412b825604d42f9478988d610123b5c73105921c523b4c72105821c523b3c12d09091d864b487308ebb104c511841b05321b7e46387fb061b136418644a592561b7c47f41ad894a06b23abc5b511551d560c487f48ea3078434b474d85ae17223a4c5ad0bc1179e22f89ea80e3160403885828ae7179c2b941ad835a13423a3c4650bc91d163de833889ab08f44ca44a38aba128c26a47378636)) (q (ReplayFast.packedGroup 6 0x14f43b442038e5e22ac08bc9410b4103d608b800f124a013c2e883eb0ff21c940c7812d0e5e05a439680f5057e07e43b4821b10121f7207ac8e301ea080c390423b857e16cc4ba421b88ae14f42e741f9857e07b43e581ce831f257c273852b0f020dd425b84b5003e0dac1cd83cf0436162436881f9035a063a08bc117001e1bbc20c815b8f8e1fe2096c12d0fa9045e1f5815b0ff21b4408b42098e3e106446c82590e5d073e38a82a30b6608742a883b50a52073a101c6fb03db11642f341cf88920e7a0e3c21d0e29068e1cd821a82c3235438f415b801e2114377413b91e2239c267412d83be0c32073c0b50216041402680e7001104ae11e897903820674014802f0791045e397872d04b21c7a07ac947107a04a2070c4150fb502be11e88e0810702bc0708082809f013c1498329135a1c0c075c9d70ff1037e22b85c681a708e44c9409f89d614ac3c084b4811310644f2406189ea1f62028c52b0f021fca027c6ef0516210c007401786e210244bb84c6801f003c394401181ce1c740e38083009e16341f38640801f0ca42e8802707d61bbc09e856b0b3604ac3988017013e01840e7872f001e04ec33086a100220f1c329848880230ca42e8802707d61bbc09e856b0b3604ac3988017013e01840e7872f001e04ec32c86610d420f8444887b5071d003e2e8832907d6009c2cd87310dde027c381812b002e01840e7872f0ad61c540288089002210e421d84410bea1cac283813d066e26a4120838f0dd61b9c2fc8627017e031400780a70f9a151c306850d0345004609e8010811301442e8832907d61c5409580270dde15ac2cd8731002e027c3818061039e1cbc06982a3011210e42fa87fa811304f41c881ed00620b32028c5d106520fac38a812b004e1bbc2b5859b0e62005c04f8061039e1cbc069808501d61c841f7813d0062014432c86610f6a1a842fe4051827a27c4234846f006202244d486050c3e27b406f81610552194432786a10dc60142075c5d106520fac09580270dde15ac2cd8731002e027c03081cf0e5e034c37d85b303ee03ac21c83af0a52045c1cf40eb8b36174419483eb0e6204ac01386ef0ad6005c04f8061039e1cbc06986fb0b6607dc09e8173006218fc15186fb0ad61bbc09e873106520cdc1668229021a080c1cf844f02b5034e09e808d088600461c88010813f0ca42e880270256166c39880170ad61bbc06986fb013e2204167813a813f1744194859b0e62009c377856b0256005c06986fb036e04f41b9872f02d223f415d87b30e5a250432c865d0cbe0d9c0c987b50c2e189c21c843b08821a1409a808f075e11f4285872b02ee247441088e912560004044809f0cc9034e0db80ef011a110c37c823b0795005e2b586ef05d20bbc17a87210e3e098c00b8703052e0a0c3c5809d0e5e034c15f82d905ae1bec38a808d0cae20f442840d385ea1c7c381829705de1c8413182e906b1005e177872105ee04f400b82bf05b20b5c37d8715011a110c33b817b02ea233c4ac80be802f0bd438f82ef0e42098c2d982e9027a0adc15a80d3002e08c40be872b12be1cbc07a86fb12c603ac4818327075e10e409640f5827a023422185da802f0ba417787210b660bd438f8263056e034c0db82f905ee04f438a83fb0f721bec3978169011a110c2e989190d321a9434d869f084617e431186350f06189c46780f507e2242c10483a70cd2005a0f6c13d0c1504ee09e893303da0cda008c13d00620f2c4d486030bf60cdc4f8846902761a64352869b0f6a17e43c185d7018a00441f8413b827a00c41e589a910b20f8409d86eb0bf20c24062412d8e4a21641e088dd0d3e1524096456b8d021bba095c5d106520fac0958924811f023c2b5468180960a4c397801b0e0508364eb8a1a80a308340284665920e0cda305c60b07971984350813d07220f2a11dc13d119e08ec30b86868c17197433086170d4226c4062403184820f1c42d83368023004411e8547069a00c20ecc1d90c1517f64f8846907c20e3a1e5c48b1122196432d865d0f6a1e0c30b80c507e2248c1e545db858e0ce43cd80f68aa3172c2d9871687970dfc1c783cb0d061a0433285510c0509ae11886c6825717f4013872902561c0c13582bf00c20ba417a82ef0e3e1c8414b826305b20b5c3c582830df61c54397809d011a08e40258851107a27fa030c2bf0e0604f42ed86fb00c21cbc02589190f7a0cca030c443011a04f42b3801b0666196c32e86610c421e0c30b86a101f201841f845db857e1c0c16c88810bb61cbc02585070cad176e09e801b0a0e0cca135c12b0e06009c13582e905ea0bbc38f8721052e098c1acc5b30d2a0a0a135c7290bfa04ac38181cf0e5e012c1ac86fb011a110c48c86a50d36198c3c1826b07e20d2c3fd84ef0a7222b21acc7290bfa073c397804b027a0d64220843b0bb61a6435287b50cc60cdc120838e8bb71ca42fe812b039e0d6421c86c10e4a1fec38184f70e521cbc025813d0bea194c38a8239066e19640c987b50bb61524396868508f91b0639485fd039e1cbc09e81ae8ca711ac39445f5831217d21acc0ef0e5e012c09e85bf06b21a6435287b50cc60cdc120813505460b341c8c46f13e10d6609e87ae859b04f44998337135208e416640618026018209dc33704820e42095c5fd0e5204ec15f8293027a) (ReplayFast.packedGroup 6 0x13e02782f505d2003c393871f052e098c3c581ab11e603ce4bf8728809f04ec02782f505d20cac1968725001e02dc0d682bf0b661c7c38187270e2a098c0cd802f0f720adc37d872f00fa0a240ca81bf0c66186c35080c501e621641bb41ad858e1c7c393819b0df504ee02782f505d204ec0d6872483370b840cd41ad8b6602dc38f87030e2a22ec131802f05c21ee415b86fb0e5e05a403e8129040e0a2209dc725009e04ec09e81a78e061cac017811c8277013c09d419b84c616cc22f82d9038a173415a807d1172200c144413b8e061cac394802f023a07b409886fa809f0ba405b828b05fe098c19a856b0e5206ac396897f009e1c9a08ec17d07290046008873080730e7c4cf8690802328cc013803900220ca44eb89ad0e521c7c055c2f5119501d629684b4802300e4519802700221f54381872900ea11ac408872503361cb203ac2f705f21ca409e87250e5a00bc03a401180720e44519802700221c8438182c505260bbc3948507126500461ba8011012202dc18280ab0941024626c849d099a05944a584b709720fd413480908157004418282ff01562044375864b10e61c7a055c74f0e7623543ac40918a02165c2de883080eb11ac1b8831906c620dc1de83c313f500461318375016e0ca408e84d9093a06b4266854300ea0244394813d0df60cd43928703104611ac375896f13e226142fc82bf0ed610e4397867b0a5e021400880aa812304c4165813b0f460cca03ac26307d6069c394813d0df60cd43928703005e11ac4a686eb0dd217e4350867b018612240428075013a0f0c48586110122002c40b8008834f1ca4235894d0fa61e7a08ec11d034e0cd4394872511e61c0c396813d005e11ac4b782bf03ea1daa0d3c11d0dfe1bec165813b06661964264872882770a4c3a5870a823b1ca409e87250e061cb4017846b06e220dc18c83630a9e0ef41bf40398722103c5198027065200e4277833d135a047439089690e6a1c7c20788730f1a191432c86e510ae0ccc2ec86fb024e11944ec411d823a0b2c09d876a823b103c277833d0e3e0bd409f8329135a0964396849d03f220bc39781fb0cb21ed42eb8543034e00241f2811c83f70bd40fd4259881e13bc19e871f065226b407e82f50cd61bac33181fb905a0ccc11c81310e2a04ee37d82d5072500e601c8721058a0bbc1c8840f1466009c05b87c70e4a0cd4381872f02d200bc45583310e5a197432f84d9093a18bc31381fb037e05cc0ca813a80730e442078a33004e02dc19480390e061c7c15089e113c61cbc12c872c85ff0ca44d640398722103c5198039057e0b2c3b5813f0df6205422a8775016a27340734039804e103c3e383350ba21c0c397816912fe00e426c849d06ea17dc50640398e5a00e417480ae827f16ec2de884f027d00e6392802f04c6103c39682ff0e2a00e437d81310252197430b862f10c10bfe2a4851d0ade1afc3c8886c83eb02d42358371106e0d8c17f8543077607d2085c09702150dfe1e189d0807300e41bf43958462217a1c9c0b5081e115415283e50072002404b8187009a039c08487df116d0dfe05a82a48633224c21e868c83eb167c2c08587049207d418c4363891225c41c242ff897e20041ca86130e0d0a9622a87c9003a159210dc71f0e520bd405489a4841313cc2d041f9881e1b3a055c49d09ae217425a81ad1415009e2e883290dde0dfc055836301560e4401386ee83b70fe42588596827f16342dd85bd10620fe2013c5d10652009c381837f0f2a1f1c10440fd8f8e1cba055c39101561bba064c4530ef6124c285859101f902ae39588690ba20ca401385990e62114c0e787950e3e0dfc381818501921cb405586cf10fa04fc39241cf857e07e42e7821b0b9504fe11e82f50ba20ca4013882d0cb2197c1bc878d0c9a1ed409f8627039e247439082ff054e0a942ec819708ca10840ed8495092218dc0a9839707420f7a064c3290ba2009c3ca81850e061c7c17a845306fe067c12c872f013e0ebc39082ff0c8e18944cc872510ea13c420b83d301920e4a1d7c1cf046220d21c8c00f0e4d0dfe20c802686f314640be865b0cba197c353862f0c4e12bc0e0837f0aed0dde0e7872886d704c4094870106710cd61498702851f0a3c321805084671e344394081810208ca161c2c3088604dc19a87bd10b104fe3c686c4806304fc01843678a2213fa1acc5ad10090c9e1d583ad0b9d04ae149812a81cf0b5407342e185b20fea167c2ef094907de26c89ae8107099c04141df85c207da0e2c5b30e31070e27684a6825b137436c40f585ba1f0a070c4ab076d027e0ef837680a304c404680be801f003c07a87f9009e027c2b3892500a21cb405587c103be070c256409f809e1fe400785d107d60c9c396837b0259018629c87810ea9013e25f80f50ff213bc255800f0ba20fac027856706f224943af8051013e1e0444b81a306d6105443a81c500c1022632582ce809f003c07a87f901120d6425f804f01c20d9c38f838f8f560d921b3c3590609038615d80e10e490d661668724811302241ac8305097e1c7c4f787a906c90d6607580f4811303d415d87f9001e022437743278e4a1cb4186c41510c90c26098808d0cc9073e45d81ce859f206c39042cd882a10aa15dc29f0ddd0aa633587b1138103d6381800f01ea24843fc421b9012)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca409e82e9001e214c2f1874906521fa42ab813f0b260994133826300121c8400582ed008a14cc29882e3073e10942e5404585d21fa439687290df6110c04685e308ca0fac2e487eb05c610a423181eb0742011434983070ff6226c39240458bf2188c09780448087249405b83eb02561c7c02f81830e061ca409e82e9001e214c2f184650086063c11e89a30671063e3a483eb0e5e155c0c5839f089e05d64b587fa808703bc49280b707d604ac38f805f03061c0c394813d05d2003c42985e308ca063c11e83390cb61974330863b0c2e1a8404783a5090a122421c843b078e179c2e585c70e42220428582ed008605d44ac418f813a1c0c17485e30e921cbc3ae87e90ab6155c1b982310e5a04fc16c826504ce1c8400482ed0016062c1cf844f08f2171c02c875f00b605f44ac819903a606e4303862c831714c423087ea83070a5c2d185a509ee107202fc92505d204ac38f800f10a6178c23281830df602340988a0f07d603ac38187fb124214dc48187810e4a009c42384d90c26017c396416b943e05aa09fc5e3027e0a220c1c00f10a6283c1f58459120a171a095c92505d20bac39081830e5202a400788530bc6119447d808d0df60b642f3844f0255060e054800f10a6178c23288bf0d2617e402886fb05b2078a0b7c5e10b9610a41da816b914617220b3c5050442158209fc965036604d6003816f0b2e10b41f4412d82fa06e2095ca1f0b9222c41cf4129888603da07fc0b701fd020633e80810df9015602a8297035228943fe40ff81720cd2057c465140102ae3458a1a812f0dc4445830680bf064c183403985260812013c9a1096d003e0078391004e104427b85a0804f003c1c88411004e02dc19480390542235c007839108220ca401380b700720a841fe805f066a025c18280fe80730e44007887d00be003c057839113b600e4055870301ff1ca43978027047a1ecc32c87b5104a1cb2055c027016e0ba417787210b66098c15b807d02d5025e38580ab0e09017e0578039001e0e4420a845312e616342d785b107f2013e1ae839e8073013c15f800f004e00e450a821b001e00e42158411072100e600783910822212400783910822025c013813d01fe02bc15f87030e5600e4235872105b222ec37d82310672196432e865f0cc21ed431786270d4210fc1d285a1046205f4235837b09e2250402f872f104a24744e840ff866a009a057c00f072228cc2088848812f1ca4027c00f009e25f4397404f8722003c027887d0e5a24843958415004e159c2a48097142a0b3438f82f5071d025e2b382bf001e0dec01383350e06080c39082d705b222ec37d80d312720daa027c391001e1054519804f0e5e0f4c04f838c809f0e44519800f004e0ca42b3804f142a0b3438f82f5071e0d8420a84db025a062c0c182e700120f94152404f801e0e4451984ed08fe009c19483350e06025c22a804f0eda070c172859103fa1f9204bc56702d21c0c00783610e620afc01383290df60b9c09486590f6a02bc396836505f2025a057c36109b607f43fb40978cbe189c32e862f0a9215bc2ba850b0a3612f40b9812a809f105409f836109da0afc22a840d0eda025c07f80930b22165400487e502ce0af4174887d015e1cb201cc2ef034d00461e08508801f003c01c8011004e013c0d18721026a063c39489430e3d04d614b878b0e5e1c94394813d026a1f4c0cd41a38b66068c4ee8503031e1bec10d82c7057e1ee438a41a383461c9439789d3031e1ca409e846b136a1a64119871e834723cc394418f816e15ac394404f8722003c01c8027081e1694145829702760824027413b89ca1682027c38f0e721cfc154873c801f00e40088027009e06b4390870306ea1744149800f02761c9c0c7895f057e06ac0d381a28357139c367871b0aaa0fdc41885b11261068e29584e70ace088c0d185c70f0e0fdc41541a38b1616bc2d881a3073d063e39781ab0e4904ee2e8818f0722103c22987d5106625cc3bd82bf0275063e0c7840f0f8d06b638183910e4a06b414985b3038a257c4988503057e10e437f83330cc21a843d78728838b1cbc0d681ab852606aa0d6c5b3081e114c3bd823b0faa24c409dc50b0e5e0a4c11e83310cbe189c2b785490e59013e01c8011004e013c390872502761c0a0d3c9f711fd04ee09d81ad0ace23bc19a8729059e071416081a6835b00bc09d8567001e0cd4393840f08a606b40938131092a11942ec86eb0cc6249c0e2c75d0df506b622981ad039e0cca09dc33502761cbc0d5870282771c0c0178391066a1cbc229840f047a04ec093849508ca17643758663039e0cc20d6c453081e196432e87b50c2e17640628465010a124401a86af079e260c3bd413b88a6103c19b86590cba1ed430b85d9018a11940428495092218241d4806f07bd013e3928391009e06b428186ff0b6604ec1da85c90b9614840d7c44b073d06b61c8804f0e4a1cbc381833503571ca4235813d1309066e0d7872882770afc19a81a71175013e2d9840f0ef625cc29a82bf07c6168402780c98a62260a027c4f90e5e1c9419a85b30e0600bc11e83310cba197c3178627037e06540644039804e00441778721009e0bd417483910b661c7c131813b0e52066c3e3893108b6112c1f9803883370dd42e88a0d11e504ee20784530ef6168448183e303b5) (ReplayFast.packedGroup 6 0x7c38185ad02de1da414b89dd00861c52008c7490bbe0ba400840438b4613dc2d680270e4e117c4bf85c70a1603a4394401f8e2a1c0c00680df003e0a5c3c5854d00861dac041c7250e5e1cac32b89390291010e00680df052e03ca00fc297065202dc2778369034a2734004804307ca099c04185b90b6e16d40d4805903ce0e7c22e801e81d31c9439783c10472259c32b4043939a00241f2826701061a440d4805903ca113400fc3e507fe20c4074867d05ca00ca006c715004e00342e88043003e1c7a021c2bf0de21c9a00fc00d01be01a439085ad08be01a40ac82eb0b8e0ca4381815b0e5204f4054887310f6192411482390c361cbc05f80c309e6276c0c58521010a008c1cf865507c60db40218003000a007c13681c912f6259425483250fd1056e05b840f031e04ec392872d015221cc1b887d682b316b42e384ab0e061d7c277823913ea1f9c394413f8a1626aa03ec5ad1261003638f871500fa1dac398800d025304f43c7400d81be0bac39085b905d202a4006812f0e5e195c28e82390cb2197c2e181930c4e04a2097c2eb0e4216e417489db1402178439284650a861564513872c801b02a417982f1015e0032094c40708ca12042b9400d827a1b5436e86db0326198c2fc86a1081627fc05f80c3091208dc006837d0c1903ee4fa84ef143501f60138329016e01f4075c0df0e5227d42778a3281cb0ba450085e101c311942a18a2681bf009c393407d8e121c2c150897e80cb009c39387290e5e103c1044027801e009c39940458f4207a2021c47901c900860108702806704240328104804f24940138033008a003c429804307d602dc03e871f0df602a41474045901a1c82019c925001e214c01382bf0b96078c227804502d61aa2010c0b512c60ad44e782b7001207740f0839f01c6013402c824d03fe0eb41d8825101f600cc0c38020813f23543814027801e009c399408f8cda0e0a030c939066100fe46a87248063057c0df819d12b1009e07f800f0062023409880ef00860fac19480b7004e0564030808f0b361cc442981830e52110c04f812f02d2037c232832f09c6178c32d865d0cc2227c31087830c2e1a8407c83f1018a122c01f834b0ff6008c1dd80730fee14e412e40df806204c4013808f016e0fac03080430b361cc40c1800f10a61ca4396812f02d2119419783090bbe1964201854301ab1e44260408f804e1ca406f84f106f6018405b83eb0b3600c422189dd001e023409880430e061cc4429807d0e42038419786590cb6197432686210f06185c09480f901aa0fc4467808f01b20e9c0eb40e1845208c438a85330b8e160c2c4855707560f5c1cf889f0851037e01380b707d610740ad409f888604c402181a70cc21a844c0872e80c3009c018808d0262010c39483330cba185c48a871e80a31efc199402780620fac028802713a60c3403080e106ea1fe418681f7093a1f0426c853709a209f4507839e80c3027c0cd402787d61fec06f802700622484381872500c21cba070c1a301c2166c3a940e180c2166c3b240df81d60142013c7f912fa01441f584e701be14ac29b802681bf139c4ee80310e061c942b381310086251c01786130c32185c3c8860f0cba0cbc118859b0ec603844a840618262010c0ba405180620fac19480b7031e01841ba80510da21fea028c71f008602a43fc8051095a184c0ca818080c302dc194818f01be2494018813100c21c7c021813f034f05a419740618e3e04c4021813f0ff20cbc39784ef00c208e438a4175847a05d206fc00f124a214c1f5897d01be1fe429584e7004f1e0401341a38b361c4206fc53101bd05d6197883d128d00c607f803082df0b6418d816e80fb0c6c03e40318df6003c492885300860fac05b81a30e5204f40d381750666196433086a107c206b421c8461089e00c4242839f08ca13ec2ef85e30a8605ac2ae831b11021cb439082390306277c38181d1033a084a0d6c3eb03461ca40d3817500861bec007892510a602dc2e587eb1102060c38183ed0e4a1fec11c850b027a0ccc32f86270cb2064c48184ed083e168c0d6872d093a23942f0827d11a106b62a5846d120105d60d381a30df6003c49288530e5e062c0ba844f073e155c49e85e1064611ea0bac72f001e0fac0ba41a783461ca438f813d00861e3a0d1c6fb124a069c0078a131102068c397823900860cc40078a131102068c397823908b21fac285865f0c4e06b40dcc9030ff106b622c8475141e19c419085430eea237c2b841a388b2068c3f541a7924a1bec0f684590fd6003c509888110a6069c2b382390e421c7c0218329016e063c4a2887b08ca049c2f184970efe06ae1d683de834f11643f5872f0347062c290839f08ea19c42ad857b0eea125a008c4650021066e26f84b30b45063e20a85a10b4a13dc150413f8cb2064c39289ef0e5904d627885a2825720e44b088d28103155c1cf4043801e010c399407d8bc61d24040816f00fa048c16b867d0162001c44c40818bc61d24131870d0e6e05bc14b813505ae04fc44c84cb0101017e29e87ea808703fc007892510a6010c15f82e902dd0116389816b0e91010e492812b0e3e003c42982e907d602dc2f1846500be1ca409e818300861bec046812f008a027447b412f82d20bf44ff40458086249405b83eb02561c7c02f81830e06)) (q (ReplayFast.packedGroup 6 0x21e04380f6849f06744ef424d8e1e06c40f3820d03fa0e7a0f2c1e5037d09160f087228487015c3664241885a10ba11fc433086a165a11ec425085a0fe2037c21300de08320eec1b10b95029614880a482f30a340ee40f982f203e2032c39900c90446149811080730b2401c40558642015211dc295118103c605b80f0846f06c4376423388fe118a117c47f083908ae23f83dc844711fc1ed422188fe11ea10dc4990e51086624b872884271254394420d89221ca2103c49b0e51054e0a9872882af055c394414382861ca20a2c1450e51051e0a38728840b1124394415582aa1ca2101c3d10e5108061ea872883ff11dc39441fd88ea1ca20fdc4510e5107e622b872883ef1154394414b82961ca20a7c14f0e5107d624687288363114c39441a788321ca20a8c1510e51068629481b08133065c1ba406d877a1114245405d80ba01640368106800f069c0d04005800e001404c41f1829205bc4888164815f098c18d80ae83db106c3ed40f1836e03c20f4c5e10bbe160c03881251026086444f832483cf14943f541e58836070a0f1c29b061d078614d89d483bb067c41c87d112f1076e42c89711075075e015887e81370014003809a839f05240b784b8815f12fc05740ed81da1cb2048c0910e5907262aa872c838b1b3c39641c390ca1cb20b2c1650e5906fe368872c8367231c39641b18ea21cb20d6c7570e5906a6251872c834f12cc39641a583621cb20d1c4bf04c10686447872c8337158c396419790fa1cb20c7c4370e590636270872c8317252c396418991e21cb20c3c6970e59060e35b872c8303157c39641758aba1cb20b9c4bf09f105be26c872c82d712fc0d94167897e15820b1c4d10e59056e2ac872c82b312fc2544149893a1cb209fc4df0e5904ee3e0872c825f011c457412d8b5a0c442f1412b831a12ea094c2dd12a5015602b8054823f0a7c4ea41158e8a2162089c2950ded044611e89fe821716cc16985ca821307ac15182d70aa1040e273891081f70a743dd40f9832e074c0b1404d809a042a078c0b900010336218811e8077033401d40ed89be15640d840eb86e204aa074c4f10ffd039e2d685ca81cb147c0f983a7095d03862c685b10b5e0eca06fc23f037d03461748274817f21c444381bc816b139c07487c6814b029413f40b38152020c309878d04ed02be2dc82b502ce1782056c6c3008704f4021408b85a60342023c5450981000e001830b0f9e011c0814083811a2452040c399073a150203ac235025901762d985b101d900ce1758838803f045405840118d76154a000c703003e000401980df0ba21f1402e87210df613a40988075052e275c4e9897f0a9a1cac39687290e4a0dc400883c10a8626444ce84c10a2e143411782410d62277c12f40758ba21f1437d88c50e3d01762d682d7043a287c2e58529035d00ce000801f01be1744397812f0a66093c3f887eb138e160c1d5808080471a4c202401f8e06007c106873080431334396401f81be007c39087310ec2020a00fc05d010a037c00080b70b721c7c39880210df6022c00f82e901f600cc394401f8e3e0ca400f8729004600ce43b89ba8047111c098800105e200cc208872506ea01d439784f30bc60ae4232872d090a0dc4011869880670bcc17882cb026202a400082090e5e00cc03a8725015a1454395818912a902b622386d70b860f1c36e860d13f101d616584470262288442c850b0a36145428786a50e56198c0c488f106720c5c396856913be289a019c4f709de01d2010c5b9016a0b54010831f102602cc1268049006608040c38679001100ce16a81e1055a1134019405d81be1cc402e82e90e3e02b407d8728815b02a409e80bf0466184a02ec0df00ba1c844b4808381f61c7c39482eb0251017606f800103d60ca42dc871f00421bec09882cb003e1ca448a84470c26185430b81930c421e5c32e869d015a03e42e189bb067210fc02e82f10d46090a00fc71f016e103c0c7813b0e4a007c3964021816a0b544b18083015e008400480e7030e013412281090562044c10040758e5601d439240af816a0b544b1844d001207840c3804d0566080412280e31179020e05a82d512c6272a006c66906b5000638180df0002003414b89dd13ae25fc2a687f501061c52008c5ad0021020e041872880eb14545104065906201d2000c0010e05010e1e088a91335008e0548193046602bc2054001801a0384000804301be1fd438f8715026216b411c8023082228bc32b86610e4a1a841e08859136a266c21c84650a86171c500813e8047168427b8239026216b409d87250e5a039443c400181c2003437d87150e3e037c032872f058e04bc2d0841106ea03ac09885d10b5a02a4392872b0292184c31c8659122a030c0458087004600ac0ac832f045208ac000872d0ab2134c2ef819508ca26cc13c4001810e022c054837113e606540d081c9000217bc0b986bd0be611b42058a270d26154c088851309fa03c40f8415985d20bc41798a010fd21814232872d0bda068446441498e4a02a40c9823305d228043f484650be21cb2097c4f30e5d03ae27785a10e5e03a638785d10a5601f44e3852281c3003407080eb0df61cc416584470e2a147432b87990b850386398806500861c7c39782cb027a037c097878e8087003437d401f8bc203842f1400d801a) (ReplayFast.packedGroup 6 0x69c00e40138956004c01aca2f0ff5004e19484ab0e62007430086ef0e3e28a40d8810b0e4200d40098025804a1c0a01ac1b105ba210429e880903b9004e148802f03620fac25585670e2a01740b28519046a05f437d82bf0d8e18ac316878d01f218ec35382fb01ca01040f781f3095e0754009834b01ae028420080a5010a01da012c29b0b4900764598025006a007451987330b421d242bc85570fd610a41cf845b0ff500d600e80050e5e009438f80b706f616842d2829d05761c8c0b9816914661ccc0d680b70b4a0aec381829d0e460a2c002874910a6150c0c085e308ca00d41e084d50d961b2433186a10b8a039c02882bf05d60ce439081370bce1bea01ac14503fe07f402c839f040607e410340258e3e02dc395800506f60ba450d8731003a1ccc2d088530b4a0a2c14e82bb0e461c0c012872f02e605a401a81eb006e013c3f580e700a61dfc171814b0356081a029c72f0e5607ac174831d10260514103820306ea15040d4819500ea18ac3c68272809f06c4514403783d6167402883790e4e0cc422f87f4806b1cbc39185a505160ba439580050e2a00d41e08051087200dc0278721143e056c0d0889d073e1b2422786a104721bea028c7eb01ce142c15f8061113900de38a8037078210e402785c90a1614a444e839f0d96113c331880d0661013e15f888106621bec33081370d42121c4cb8246806f077c29e86fb0fd60b0c22d8726806b1c54002837b006a1dfc01b804f03f2017a027c3df073e07f4102820c806f14a40ba81870bbe087c0ff8324806b1c5445d81a1143e172c102839e804b1c7c00282e90b4a0a2c05b82bb0e0603ac0e2401d801e1c8c14e85a4800b1c940e18725109228cc0318723001e042445986ef004e1c9c39285a505161ccc0a8870310161cbc0b48853000a13ec00e85df0bc6150c28082e9113e17243f580db00b60afc21c813d0222091c32c83bf0f22130c1278050803b00140318723001e042445986ef004e1c94424872b0e660544381880b0e5e119400e8321113e0c6c1918721006a1fac07385290e2a1e14012809303a500d60318723004e1c9c0a981b0803b00140318723001e214c08488b30dde009c39387250e660544381880b0e5e1d2428085c90fd6036c15f8439027a1efc088400580c61c8c0078853021222cc37780270e4e1c94399880b02a200140b3805712ca089c2f1801d009e0e7c22d87eb08020eb41108053006e081a00ec42d084a00d400e895b00f20a22002c0630e46003c429810911661bbc01387270e4a212439585a10b4a1ccc405872f02a21c0c3a4868904f6177c44f83230e42019c08b839f03fa10943d28035004a039c0ac88810009045e3f683cd00a5019e1c5838900ce08f41cf822108b6081a084c72500c61c8c007873302a21c0c405872f02d21c7c0c281170e62214c424872b02121c84175803302f2191c3c6817d0c4a196438a87730a86177c094892f02361722094c42501ce046e15f833082131c940318723001e1ccc405872f022e1cc4424872b02a2214c38f8703030a05a40ad81090a86046a084c7490bbe0ba441a8715117608740848a1f0a5204a20adc50b0a32071a08bc7250b32045a0a8c4f701e20aec2d34129884a0e7a08dc11b0ee5018e392880b0e4a018c08bc8490e55018e2d2829b0e061cbc08b86010e3e067c14e86ef0516166439880630e66214c094871500ea24b4315412985ba04a450f85cb03460e7a031c4ab033e0574359864b0c6a018c03a87210e2a22ec2d9810b02520ed41cf844b0ff5050e45f86ee824b0a6c2d1410790520d6a077c557024a24f2069c18f02b6160c41381e88127050c069405d81c21c9c049805d0e46117c16f810b05360a541b986f10e421c0c38f87250e5e24fc0cb40e18e4e024c145805d8b4a1044517874305be0172049c0930e4d03362d7848e8127024c16f872281270dec066872300bb03bc37880e1012627341ba886300b903be22f880681c3117c2e780e11009017622f88050b1a173c2d785b1073e0ec41fc85310772163c2c5898b02160d640f1819b0322167c0778215048605c410b805c81df0d241a08a070281033639180ef02a207740e8858d0b5e16c41cf845f0b9e0c9c33983b90432024c066810684c3177c2f08315044107ee223861c831307ec1fc41258bc20494110416583ba173c2c685af137e0fe205dc1490042066c0b285010311001e0d9813f0132001a046c443011a02ea12fc29b110909760db837b11aa23640dfca2f037d096614a88c10afa168a11cc13710b1089618885e30bca163c2da8167044a0a0211bc44b0b620f8c249414f8622053c3f142018b6e088206cc39d02cd023e1b880d9011d054e2128220828b054c0a2805883a7080410340e381c604120e8c5b3046e172a071c0e3104d053e2db82210bc9037e149802f07821b2c36186c90bf219bc35080c31076100c24440298052037a06dc1b10b8d03662a4879113ce27a435a84c681a7053c02c401183aa0042012c29302fa0b0411c8519027a27fc08e86590cb6197c1bc8029004a193431d86a70c4e07bc07284af01a6074c0ea81d10bd20d5c2a186670e9217ac30182e901b60a9a06bc0d701b21df20abc2c505d60a3443382ae828f051c0ab805882d70a1c132816a82270b6c0894251943a0dd207bc06b0435))) (q (q (ReplayFast.packedGroup 6 0x840f08703046a1c5407a8731005e0f0409981fb088e1a740ed866f06de0e1c1a58371004f07840134023804208a400680010e5e0f041bd80b70956008c0f18703005e08d438a80310a8606040ba80330e4e00e437d80410e6216b416e85cb143e06ba020c51503f623d42b6403986b20b6c2268141068a013445287cf062a00f4022804904aa14fa019c7150b36023439886fb0f5a16b40ef89870b9500c6011802b80021cbc010800d03c61c0c11a8715005e08a41bd8375034a167c01580310e3e0f64054803305d20c4c3ce86fb02662222019c5e504021782011c00109560084114800d06f60dc401186490d6213042a180330e0605cc4cc89110e3d00ce00680b700021cbc14d80b900561c7c0548033024e03441a34033815200cc23280d10bc900ce0da89b480630c542f28119068d00ae11d88b5029d008e1b8800d016e0004397862910761c0c14d8a2d0e3e0154112823b116a053c06c822080430034000872f07820dec05b80210e060784395802300721cc4018822e804700340f0872b03c6000439783c10d7e1b0c0c987910cde270c1b8887100560e0402384c1041e0d3c4ef83068043000439783c1005e0084361803300450086010872b00021cbc00683c100721cc40188a288073145444e40318ba216b43bc85710a8609841cc839d0896271c2a082dd01cd008e010872b005e0004397800d07821b2c36186350cde0e1c1a88727004600c439880390896116c1308175073d00e601781b70fd6039c16e8715010205f436381bb05160f640ca8311025a0a1c09182208063008450d40238b5a28ca010c02f00021cbc0db83c1001a0084361866f10760e1c1b7834b0046009e0f881ce8047000439780210d8619bc1b8883a80430dec00680010e5e0dd44ca8543002a235438f82950fc6053c3f78224802b05240b78020801b00043978723004e03c407f87270e0605a40068a2f08220dd4392802f0782008c3958031002a270c398866f0b5a02b2018c14902de00840b18543032a149c26a4015827a0f04017837113860d8c0ed86750cde11b423386630d86152c2e08110801b0014000872301e205a438180270e4e02dc39785a10b4a0a84006816f006200542c685b50b6e0e7c4188188802b1cbc01880270e4e00e400a403f9206036a00ac02f004e1c9c07f8015024e04c437d81f70426081c23283bb012d00561b8802f00ce217c19c865d0c2e18bc33780c502be270c00a83c500c500e615f81dd015e1d82018c02f004e1c9c07f83c1027a00c402186c3006719bc4e140318b1a16e42d685b50b6e1d8441889c902290036002872301e20004395800d0047013c2d680118b321cc2006c001000a1cac39780079436004a000c0010f8e286c00087c7003a1bbc2d2820900a21c0a000c0010d161cac0038723001a1c940118731006616b43c586ef14321c0c008814700be096438f4023800202aa006c0010269001e000800d000e1c92006c41101d2014a003c0010d161cac00386ef004e1c9c5178a1b0021000600086ef000f00cc2098a16800300fc391859f051602dc020802700020a843938051145e1044003813d0e4a0dc40178023001a019a011c02f027a075c03086750b72198c3a08138801b1c8c09e80010082009c393800706e200bc03a80310aae150c01c800d00461194032858907760e1406a866c80cb1c8c11482490646178c50485b90b6e1d041cf885f00ca05fc3954023805e0dc409e802306c617e431a83bb0cf6162400a8229038100c62c080710776227c3a38362801b00bc1b8813d004e01dc0cc84c10d661ac431a86290d4206f4018838300da05dc006407792b2018c0ce88cc80eb00e42978a1a80cf030c4f3861280c7028c2f7803080c3016c1e1889f10320d8a018c0a70be608b40184039805e0dc409e85bf0e2a1dac01c82310cba220c42f862f0cde05ec0eb803080a71c9c01386ee807f0a5438f829d0dde230c3818053082200fc0034053853a1bbc4618703142e014639885ad00a612ac02880610e4e28bc4ed80db046e0322030c7310b3a014a02fc1b7143a094439288d501d90146398828b00221c9400284110e4e009c391818d052a1c7c0cf80b300a1014e2d685670e561d7c27387c7016a1ae403e8727004e1c8c19d833f05be178c214858903ea0eac119403380661c0c14f878a8067159c39885ad00a61c8c02f872b0ebe139c3e3868b0d72034c0f481a708360a2c14c82bf0a861c9438f8371033e131c35986b10cc6192c31e8033060e1c8423288bb05b2280411886fb026e0cba02fc4ab00b3007420987fa80a721ac14e89088023010438180111451014637d82df06e5010646180f10e45004639885ad00221c8c020805108b6031a020c1b7000e16b42e889c711aa1c7c3798910802306dc003802f0ace1cc42d685d1027a03fc02080510896271c403850b0a660afc38a88d506e208c4135817d0c5618b4319862f0c6202fc3c8863b0c521974053819d098207bc0eb832f00220c0a028c0ef073d013e38180ff027a1cbc0b480df008501060078733143e116c15f87eb0a7a047438a401389561cc41bd856700261c8c007873310a600dc377802701e21c9c3818a2f046e06c407980db0b420a840b9837500820e7c3f683ad0a7a10041038715010a049c0be8854808306b413e81a8806f) (ReplayFast.packedGroup 6 0x6c0f189ef0d260014044400780060dec0008733001e1c8c008800903c6001c09d88d9052a06fa003c0030022001a004c01100060024003c0070e55002600986ef00060004399800f0e4600440048727145e180438f85ab013d002600986ef00060004399854900121c0c4eb871f13de02a43d380170dca24dc2eb8271001900260008733003211cc00180130dde11c41b88549001e1c8c01788d5002a263c38f809d052a023c087800b06960d341a98721138a131c35586ad00110066000873311d6000a004c0130dde02740008733001e1c8c14a854905d20c0414187cd0032164c133826506ce142c004812b0e2900663e681d912b1002e04e819503320674142828704ce0994450800900b6002c4ac4015805e0dc42a489e70812005c336868f033a270c1c1862507460f140974013800600043998549001e1c8c008837b053a00dc0d381550b521804277871f06e21c0c0cf88a70d6218f400b8307013a119406780f7007500460008733001e1c8c00886ef053a000c1bd881d02761e4c3fd401180221c9c2cd80130df60004399800f0e461cc416f801513121caa00ac0111451004e008872700021ccc02580030782003c37081cd0e060914395401180021ccc025800307820dec007872307d6207423580110e3e0a5409d81e30e561c0c01780130e62005437d813309121a6435287b50bf218d410885d901862574174809d050e065401481bd02ee256200ac11300b9004e0008733001e1c8c001837b103a004438f82950276286a008c0010e66012c05489430e42000439980030ace09bc1bd800f0e460dd440e846b03c6004c39588f900060004399800f0e46078c381802f018604cc37d80690021004e0b780ba801b1c84002c005124a0004399800f0e46022c08582050371001600180010e66003c391846b0b3622fc398869303260b4c08585f90d3210e404180950df60dcc397400380021ccc00787230e4a00140118411143a1bbc393846b00061cac006871f0b3602a445f87310d2617e432580130106206c37d8721021621340454013942a0f62006c72500061cac27680010e66003c48887228007001439284111451000600186ef0002003420987fb023e04ec14c81e4801b236400e400180061bbc011800d0e4600043978015003a047c459870302d21c7c0c2801300321cc40ab87210b7200842328371033e255c17485e10a86131c0a686b08043178c2ef8a01044e150c0a2821b077615d442586be8033004c00a80030dde0074459871f023e1c0c0cf800d030a0004391802306f60064010846506e2255c18382e90d1e1d243128543098d00862d688b306f6178c2ef8a01044e150c0a2816704360e6c1ce849f019a0f7c3bf806b055625ec010809d019601ec1f44021833e09e432386250ee500662d6870f0362093401f83df03fa01ba009c0030dde008c0108015003a047c38188b30e3e067c00680010e4605a4397801906e2004a00ac0010e5e000c3778023001a1c8c20981a7004216b43fd811f0e0605a400a80198b5a1afc00c867f1139008e392841b00090086398800d0e46000c37780010e5e249439384130f2a21a400e871f030a1c0c0b484ab02ae067c39085b906e2004c315866d0d7e00644948381113a111421e850f020d00661e086990d7e120c4cb84d480271e44262400d80061bbc43587270056000c377886b0e4e249400186ef053a003409d81ed0e4a16940d380010e5e0784381886b0e4e03d438a8013069a0064397823506e2005433686bf005a00843f185df0e3e11940cf8949060d00861b883c10a86059c2b884c10416144435889df029900661cd839d019a079c16f8232802b0dc40c98791129e0c1a009c371078222341c084650cda177c09687910a861dcc38f400d80061bbc43587fa8007000c002800d0c02169438f829b0e06235446c8a1b0006003400280150c021c7c2d2829b0e06235446c872b005e02a4145872706f600043978731002616b411b835904c21bec0ba8133073e030c50f86130676064c2ff85e2802b000c1f589b9002a1c7c0018005001a23540124015800618040064003801a00040018a2f0e4e005438f8295003204ec11281f503fa166c39889030fd500660018034802b000c50e8725145e00343fd826f03c20974381400380061c94208872700322504010871f002a0dbc3b886930bf2192c0138022805716b4492402783c60032011c71f015200341ec80830df603440d6892505be008c07340158e3e25043938725001a060c3fd81e10276052400a802707b2058c0c5818106be065404d839f02da1ddc059823f0b2e090437d84270bc6050419d81048047287c214839e80432444006401980061c94208800d003213dc0924019801a02dc00087030032150c010871f07b202a40cf82770c8e18942614021852a0c4411285dd004208841ce816712ca1f84140807f016100861888057024605ac49a40198e4e1fec0068703016e13b42d1891105161c7c054819f04ee192431e81430b361194338873080070034000872f0042008c39581e10e0608d438a80310df6044c38f88d50056003401886fb004208a4000872f00461cac0f08703046a1eb438a81130e3e0dec05b809f030205d40a08345114a1f3c18a8045009214ec1118073007a0064001403180021cbc011872b001a)) (q (ReplayFast.packedGroup 4 0x1c9c517860102c1004600287f88017000c000873308d60c1c006800306f6001c39780010e66003c39186ef001213cc38188d50e3e180411783eb052a0dc401780050e561a4c34786230c6a183c31281d7070621c42608355069e06540cc820f0a9e0404390800b0452094c12d8827049615fc38a88a11422043409085990d8e0a1c00f86050f9a163c39880e1068617b42e386fb057e037421c8133010d002e0008733001e1c8c001800d0dde001c397800909e61c0c46a871f000a1cac347862510e20dc42608543052a002c017860f070a0eec1c1834b0f4e1b9434985f906f618041178585002202f404285990e6214842988655073d0046093886f068d003600280588013001439580010e66003c39180090dde03ec5144009800e1cbc0008733001e1c8c488871f00060014395800911aa1c0c12f8a2f14510026003872f00021ccc007872312221c7c001837b08d623540548a270e0623242a1829b04ae06542c385d5039608aa002c0010e66001c397800f0e46230c0008733001e1c8c003872f000a1bbc14e868a800b0004399800f0e46001c397810307b202dc3818009000a1c7c001837b11aa0dd4117809112861c82004c00701f90016003872f0f8e0004399800f0e46001c39781030e3e000c0d38a2f0dde1c9c12e80a90e06) (ReplayFast.packedGroup 2 0x50e56167400180010e66003c39180070e5e00240f1870303660a74377802f027e244438f828b038a1c9c5178099039211ac05488f90182030c042812702661bec22688cb12860ba439082d101c60d12004c0070e5e000c0008733001e1c8c00484f30e060034377800b0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570340 : (runProg 6 (evenMask 217) (s1570340,get4 s1570340 0) p1570340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h44 h52 h58 h60 h64 h90 h107 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u43 := (R (R (R Z4026 u26 26) u90 90) u107 107)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have good : Claims4 f s1570340 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1123,(R Z2169 u122 122),Z3373⟩,⟨(R u65 Z431 65),(R Z1389 u123 123),Z2437,Z3689⟩,⟨Z685,Z1568,(R u101 Z2729 101),Z3980⟩,⟨Z891,(R (R Z1839 u44 44) u52 52),(R Z2906 u128 128),Z891⟩⟩,⟨⟨Z87,(R u71 Z1171 71),(R u37 Z2291 37),Z3452⟩,⟨Z496,(R Z1441 u90 90),(R u121 Z2523 121),Z3762⟩,⟨(R u71 Z748 71),Z1597,Z2781,(R (R Z4018 u26 26) u90 90)⟩,⟨Z932,Z1905,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z932⟩⟩,⟨⟨Z261,Z1202,Z2340,Z3550⟩,⟨(R Z570 u44 44),Z1502,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3827⟩,⟨Z787,(R Z1654 u128 128),Z2802,Z4050⟩,⟨(R Z996 u52 52),Z2028,Z3178,(R Z996 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z1234,Z2375,Z3618⟩,⟨Z626,Z1546,Z2679,Z3881⟩,⟨(R u1 Z817 1),Z1752,(R Z2855 u103 103),Z4157⟩,⟨Z1058,(R Z2061 u103 103),(R (R Z3259 u123 123) u128 128),Z1058⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1128,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3386⟩,⟨Z444,(R Z1393 u123 123),(R (R Z2460 u44 44) u64 64),Z3712⟩,⟨Z703,Z1582,Z2748,Z3990⟩,⟨Z903,Z1860,(R Z2911 u128 128),Z903⟩⟩,⟨⟨Z158,Z1182,(R u101 Z2310 101),Z3479⟩,⟨(R u43 Z503 43),(R (R Z1473 u25 25) u61 61),(R Z2537 u97 97),Z3784⟩,⟨Z759,Z1606,Z2788,(R (R Z4027 u26 26) u90 90)⟩,⟨Z948,(R u101 Z1932 101),(R (R u124 (R Z3103 u123 123) 124) u128 128),Z948⟩⟩,⟨⟨Z287,Z1212,Z2358,Z3578⟩,⟨Z589,Z1515,Z2624,Z3831⟩,⟨Z795,(R Z1658 u128 128),Z2811,Z4075⟩,⟨Z1019,(R Z2033 u39 39),(R (R Z3206 u122 122) u128 128),Z1019⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1279 121),Z2385,Z3635⟩,⟨Z632,Z1553,Z2685,Z3885⟩,⟨(R u65 Z847 65),Z1758,Z2863,Z4167⟩,⟨(R Z1075 u69 69),(R (R Z2112 u97 97) u107 107),Z3317,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1149 7),(R u124 Z2263 124),Z3415⟩,⟨(R Z465 u26 26),Z1402,(R Z2482 u128 128),Z3722⟩,⟨Z728,Z1586,Z2757,Z3997⟩,⟨(R Z912 u90 90),Z1868,(R u121 Z2942 121),(R Z912 u90 90)⟩⟩,⟨⟨(R Z164 u3 3),Z1193,(R u101 Z2317 101),Z3512⟩,⟨(R (R Z541 u67 67) u107 107),Z1490,Z2570,Z3791⟩,⟨Z770,(R Z1628 u64 64),Z2793,(R (R Z4032 u26 26) u90 90)⟩,⟨(R Z964 u67 67),(R u101 Z1937 101),(R u121 Z3137 121),(R Z964 u67 67)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1222,Z2366,Z3595⟩,⟨Z598,Z1529,(R Z2644 u123 123),Z3866⟩,⟨Z800,Z1726,Z2821,Z4110⟩,⟨Z1025,Z2052,Z3211,Z1025⟩⟩,⟨⟨(R u71 Z370 71),Z1346,(R u43 Z2394 43),Z3656⟩,⟨Z657,Z1558,(R u124 Z2690 124),Z3945⟩,⟨Z859,(R u43 Z1773 43),(R Z2882 u52 52),Z859⟩,⟨Z1101,(R (R Z2139 u41 41) u44 44),Z3322,Z1101⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1163 71),(R u124 Z2268 124),Z3436⟩,⟨(R Z487 u90 90),(R u124 Z1430 124),(R Z2486 u128 128),Z3758⟩,⟨(R u71 Z740 71),Z1591,Z2766,Z4011⟩,⟨Z921,(R u101 Z1891 101),(R u58 (R u57 Z2951 57) 58),Z921⟩⟩,⟨⟨(R Z189 u67 67),Z1197,Z2329,Z3527⟩,⟨Z554,Z1497,(R Z2591 u122 122),Z3823⟩,⟨Z775,(R Z1632 u64 64),Z2797,Z4038⟩,⟨(R Z992 u52 52),(R u101 Z1941 101),(R u121 Z3144 121),(R Z992 u52 52)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1227,Z2371,Z3614⟩,⟨Z609,Z1536,(R u124 Z2675 124),Z3875⟩,⟨Z807,(R Z1735 u33 33),Z2837,Z4148⟩,⟨Z1041,Z2057,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1041⟩⟩,⟨⟨(R u65 Z415 65),(R Z1366 u59 59),Z2424,Z3663⟩,⟨Z678,Z1563,Z2696,Z3961⟩,⟨Z871,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2886,Z871⟩,⟨Z1113,(R Z2164 u122 122),Z3339,Z1113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1124,(R u43 Z2188 43),Z3382⟩,⟨Z436,(R Z1390 u123 123),(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨Z699,Z1579,(R u101 Z2736 101),(R (R Z3981 u26 26) u90 90)⟩,⟨Z894,(R (R Z1842 u44 44) u52 52),(R Z2907 u128 128),Z894⟩⟩,⟨⟨Z141,(R u71 Z1172 71),(R (R Z2299 u41 41) u61 61),Z3458⟩,⟨(R u43 Z497 43),Z1447,(R u121 Z2525 121),Z3763⟩,⟨(R u71 Z749 71),Z1598,Z2783,(R (R Z4019 u26 26) u90 90)⟩,⟨Z944,(R u37 Z1906 37),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z944⟩⟩,⟨⟨(R Z269 u5 5),Z1205,Z2342,Z3572⟩,⟨(R Z571 u44 44),Z1503,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3828⟩,⟨Z788,(R Z1655 u128 128),Z2806,Z4067⟩,⟨Z998,Z2029,(R (R Z3182 u61 61) u64 64),Z998⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1274 121),Z2377,Z3619⟩,⟨Z628,(R Z1547 u90 90),(R u124 Z2681 124),Z3882⟩,⟨(R (R Z833 u25 25) u49 49),Z1754,(R Z2856 u103 103),Z4160⟩,⟨Z1067,(R u121 Z2096 121),(R (R Z3260 u123 123) u128 128),Z1067⟩⟩⟩,⟨⟨⟨Z35,Z1129,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3388⟩,⟨Z451,Z1394,(R (R Z2461 u44 44) u64 64),Z3716⟩,⟨Z704,Z1583,Z2753,Z3992⟩,⟨Z906,Z1863,(R u121 Z2939 121),Z906⟩⟩,⟨⟨Z159,Z1184,(R u101 Z2311 101),Z3508⟩,⟨(R u43 Z509 43),Z1474,Z2541,Z3786⟩,⟨Z761,Z1608,Z2790,(R (R Z4028 u26 26) u90 90)⟩,⟨Z952,(R u101 Z1933 101),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z952⟩⟩,⟨⟨Z289,Z1217,Z2361,Z3579⟩,⟨Z594,Z1516,Z2633,Z3832⟩,⟨Z797,Z1712,Z2813,Z4077⟩,⟨Z1021,(R Z2034 u39 39),(R (R Z3207 u122 122) u128 128),Z1021⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1280 121),(R u43 Z2388 43),Z3645⟩,⟨Z635,Z1554,Z2686,Z3886⟩,⟨(R u65 Z849 65),(R Z1760 u97 97),Z2869,(R u65 Z849 65)⟩,⟨Z1076,Z2117,Z3318,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1151,(R u124 Z2265 124),Z3432⟩,⟨Z473,Z1411,Z2483,Z3724⟩,⟨(R u71 Z733 71),Z1588,Z2760,Z3998⟩,⟨(R Z916 u90 90),Z1869,(R u121 Z2943 121),(R Z916 u90 90)⟩⟩,⟨⟨Z179,Z1194,(R u101 Z2320 101),Z3514⟩,⟨(R (R Z544 u67 67) u107 107),Z1494,Z2580,Z3792⟩,⟨Z771,(R Z1629 u64 64),Z2794,(R (R Z4033 u26 26) u90 90)⟩,⟨(R Z966 u67 67),(R u101 Z1938 101),(R u121 Z3138 121),(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z320 71),Z1223,Z2367,Z3599⟩,⟨Z599,Z1530,(R Z2645 u123 123),Z3868⟩,⟨Z802,Z1727,(R Z2830 u39 39),Z4112⟩,⟨Z1028,Z2054,Z3231,Z1028⟩⟩,⟨⟨Z386,(R (R Z1363 u25 25) u59 59),(R u43 Z2401 43),Z3658⟩,⟨Z671,Z1559,(R u124 Z2691 124),Z3956⟩,⟨Z864,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2883 u64 64),Z864⟩,⟨Z1102,Z2144,Z3327,Z1102⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1165 71),(R u124 Z2269 124),Z3437⟩,⟨(R Z490 u90 90),(R u124 Z1438 124),(R Z2487 u128 128),Z3759⟩,⟨(R u71 Z742 71),Z1592,Z2767,Z4013⟩,⟨Z922,(R u101 Z1892 101),(R u58 (R u57 Z2952 57) 58),Z922⟩⟩,⟨⟨(R Z190 u67 67),Z1199,Z2330,Z3528⟩,⟨Z563,Z1498,(R Z2592 u122 122),Z3824⟩,⟨Z776,Z1633,Z2798,Z4043⟩,⟨(R Z993 u52 52),Z2011,(R u121 Z3149 121),(R Z993 u52 52)⟩⟩,⟨⟨Z334,Z1228,Z2372,Z3615⟩,⟨Z612,Z1540,Z2676,Z3878⟩,⟨Z809,(R Z1737 u33 33),Z2841,Z4149⟩,⟨(R Z1046 u5 5),(R Z2058 u103 103),(R (R Z3236 u59 59) u64 64),(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z422 65),Z1368,(R (R Z2430 u103 103) u107 107),Z3665⟩,⟨Z679,Z1564,Z2700,(R (R Z3962 u26 26) u90 90)⟩,⟨Z876,Z1818,Z2888,Z876⟩,⟨Z1115,(R Z2166 u122 122),Z3351,Z1115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1126,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3384⟩,⟨Z440,(R Z1391 u123 123),(R (R Z2458 u44 44) u64 64),Z3696⟩,⟨Z701,Z1580,(R u101 Z2742 101),Z3982⟩,⟨Z897,(R (R Z1843 u44 44) u52 52),(R Z2909 u128 128),Z897⟩⟩,⟨⟨Z155,(R u71 Z1174 71),(R u101 Z2304 101),Z3467⟩,⟨Z499,(R (R Z1469 u25 25) u61 61),(R u121 Z2529 121),Z3764⟩,⟨(R u71 Z751 71),Z1600,Z2784,(R (R Z4022 u26 26) u90 90)⟩,⟨Z945,(R u37 Z1907 37),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z945⟩⟩,⟨⟨(R Z270 u5 5),Z1209,Z2343,Z3575⟩,⟨(R Z572 u44 44),Z1504,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3829⟩,⟨Z791,(R Z1656 u128 128),Z2807,Z4072⟩,⟨Z1010,Z2030,Z3193,Z1010⟩⟩,⟨⟨(R u71 Z362 71),(R u121 Z1276 121),Z2382,Z3620⟩,⟨Z629,(R Z1548 u90 90),(R u124 Z2682 124),Z3883⟩,⟨(R u65 Z840 65),Z1755,(R Z2858 u103 103),Z4163⟩,⟨(R Z1072 u69 69),(R u121 Z2100 121),(R (R Z3262 u123 123) u128 128),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1139 7),Z2260,Z3390⟩,⟨Z453,Z1399,Z2462,Z3719⟩,⟨Z705,Z1584,Z2754,Z3994⟩,⟨Z909,Z1865,(R u121 Z2940 121),Z909⟩⟩,⟨⟨Z160,Z1187,(R u101 Z2313 101),Z3509⟩,⟨(R u43 Z512 43),Z1487,(R u58 Z2561 58),Z3787⟩,⟨Z768,Z1609,Z2791,(R (R Z4029 u26 26) u90 90)⟩,⟨Z958,(R u101 Z1934 101),(R u121 Z3132 121),Z958⟩⟩,⟨⟨Z290,Z1220,Z2362,Z3589⟩,⟨Z595,(R Z1525 u26 26),(R Z2641 u123 123),Z3854⟩,⟨Z798,Z1723,Z2815,Z4078⟩,⟨Z1022,Z2050,(R Z3209 u122 122),Z1022⟩⟩,⟨⟨(R u71 Z368 71),(R Z1282 u90 90),(R u43 Z2389 43),Z3652⟩,⟨(R Z651 u69 69),Z1555,(R u124 Z2687 124),Z3940⟩,⟨(R u65 Z851 65),(R Z1761 u97 97),(R (R Z2880 u52 52) u64 64),(R u65 Z851 65)⟩,⟨Z1087,Z2135,Z3319,Z1087⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1158 71),(R u124 Z2266 124),Z3433⟩,⟨Z479,(R u124 Z1427 124),(R Z2484 u128 128),Z3733⟩,⟨(R u71 Z736 71),Z1589,Z2764,(R (R Z3999 u26 26) u90 90)⟩,⟨Z917,Z1870,(R u121 Z2944 121),Z917⟩⟩,⟨⟨Z187,Z1195,(R u101 Z2322 101),Z3515⟩,⟨(R (R Z545 u67 67) u107 107),Z1495,(R Z2588 u122 122),Z3803⟩,⟨Z772,(R Z1630 u64 64),Z2795,Z4034⟩,⟨(R Z969 u67 67),(R u101 Z1939 101),(R u121 Z3142 121),(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z321 71),Z1224,Z2368,Z3610⟩,⟨Z602,Z1534,(R Z2646 u123 123),Z3873⟩,⟨Z803,Z1728,Z2833,Z4113⟩,⟨Z1032,Z2055,(R (R (R Z3232 u59 59) u61 61) u64 64),Z1032⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1364 u25 25) u59 59),Z2411,Z3660⟩,⟨Z674,Z1560,Z2692,Z3958⟩,⟨Z865,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R (R Z2884 u52 52) u64 64),Z865⟩,⟨Z1106,Z2145,Z3328,Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1167 71),(R Z2271 u107 107),Z3439⟩,⟨Z493,(R u124 Z1439 124),(R u121 Z2516 121),Z3760⟩,⟨(R u71 Z745 71),Z1594,Z2768,Z4015⟩,⟨Z924,(R u101 Z1901 101),(R u58 (R u57 Z2954 57) 58),Z924⟩⟩,⟨⟨(R Z191 u67 67),Z1200,Z2332,Z3536⟩,⟨(R Z568 u44 44),Z1499,(R Z2593 u122 122),Z3825⟩,⟨Z777,Z1638,Z2799,Z4045⟩,⟨(R Z994 u52 52),Z2022,(R u121 Z3150 121),(R Z994 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z1230,Z2373,Z3616⟩,⟨Z618,Z1541,Z2677,Z3879⟩,⟨Z810,Z1749,Z2843,Z4151⟩,⟨Z1051,(R Z2059 u103 103),Z3251,Z1051⟩⟩,⟨⟨(R u65 Z424 65),Z1372,(R (R Z2434 u103 103) u107 107),Z3668⟩,⟨Z682,Z1565,(R u37 Z2716 37),Z3971⟩,⟨Z877,Z1825,Z2892,Z877⟩,⟨Z1120,(R Z2167 u122 122),Z3359,Z1120⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1127,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3385⟩,⟨Z441,(R Z1392 u123 123),(R Z2459 u64 64),Z3708⟩,⟨Z702,Z1581,(R u101 Z2745 101),Z3987⟩,⟨Z902,(R (R Z1844 u44 44) u52 52),(R Z2910 u128 128),Z902⟩⟩,⟨⟨Z157,(R u71 Z1175 71),(R u101 Z2307 101),Z3477⟩,⟨(R u43 Z500 43),(R (R Z1470 u25 25) u61 61),(R u121 Z2532 121),Z3776⟩,⟨Z758,Z1604,Z2786,(R (R Z4025 u26 26) u90 90)⟩,⟨Z947,(R u37 Z1912 37),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z947⟩⟩,⟨⟨Z284,Z1210,Z2345,Z3577⟩,⟨Z583,Z1514,(R (R Z2619 u52 52) u59 59),Z3830⟩,⟨Z794,(R Z1657 u128 128),Z2808,Z4074⟩,⟨Z1018,Z2031,(R (R Z3205 u122 122) u128 128),Z1018⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1277 121),(R u43 Z2383 43),Z3632⟩,⟨Z631,(R Z1552 u90 90),(R u124 Z2684 124),Z3884⟩,⟨(R u65 Z843 65),Z1756,Z2859,Z4164⟩,⟨(R Z1073 u69 69),(R u121 Z2109 121),(R Z3263 u123 123),(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1148 7),(R u124 Z2261 124),Z3401⟩,⟨Z455,Z1400,Z2479,Z3721⟩,⟨(R u7 Z719 7),Z1585,Z2755,Z3995⟩,⟨(R Z911 u90 90),Z1866,(R u121 Z2941 121),(R Z911 u90 90)⟩⟩,⟨⟨Z161,Z1191,(R u101 Z2316 101),Z3510⟩,⟨Z531,Z1489,(R (R Z2564 u49 49) u52 52),Z3789⟩,⟨Z769,Z1627,Z2792,(R (R Z4030 u26 26) u90 90)⟩,⟨Z961,(R u101 Z1936 101),(R u121 Z3136 121),Z961⟩⟩,⟨⟨Z293,Z1221,Z2365,Z3591⟩,⟨Z597,Z1528,(R Z2642 u123 123),Z3861⟩,⟨Z799,Z1724,Z2817,Z4107⟩,⟨Z1023,Z2051,(R (R Z3210 u122 122) u128 128),Z1023⟩⟩,⟨⟨(R u71 Z369 71),Z1341,Z2392,Z3654⟩,⟨Z652,Z1557,(R u124 Z2688 124),(R (R Z3942 u26 26) u90 90)⟩,⟨(R u65 Z853 65),Z1765,(R (R Z2881 u52 52) u64 64),(R u65 Z853 65)⟩,⟨Z1098,(R u58 Z2136 58),Z3321,Z1098⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1161 71),Z2267,Z3434⟩,⟨Z484,(R u124 Z1429 124),(R Z2485 u128 128),Z3756⟩,⟨(R u71 Z739 71),Z1590,Z2765,Z4001⟩,⟨Z919,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R u121 Z2945 121) u122 122) u123 123),Z919⟩⟩,⟨⟨(R Z188 u67 67),Z1196,Z2325,Z3524⟩,⟨Z546,Z1496,(R Z2589 u122 122),Z3805⟩,⟨Z774,(R Z1631 u64 64),Z2796,Z4035⟩,⟨Z970,(R u101 Z1940 101),(R u121 Z3143 121),Z970⟩⟩,⟨⟨(R u71 Z330 71),Z1226,Z2369,Z3613⟩,⟨Z605,Z1535,Z2674,Z3874⟩,⟨Z804,(R Z1734 u33 33),Z2834,Z4133⟩,⟨Z1038,Z2056,(R (R (R Z3233 u59 59) u61 61) u64 64),Z1038⟩⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R (R Z1365 u25 25) u59 59),Z2418,Z3661⟩,⟨Z675,Z1562,(R u124 Z2693 124),Z3959⟩,⟨Z868,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R Z2885 u52 52) u64 64),Z868⟩,⟨Z1112,Z2154,Z3333,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u71 Z1169 71),Z2276,Z3443⟩,⟨Z494,(R u124 Z1440 124),(R u121 Z2519 121),Z3761⟩,⟨(R u71 Z746 71),Z1595,Z2772,(R (R Z4017 u26 26) u90 90)⟩,⟨Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u124 Z3098 124),Z926⟩⟩,⟨⟨Z247,Z1201,Z2333,Z3545⟩,⟨(R Z569 u44 44),Z1500,Z2594,Z3826⟩,⟨Z778,Z1643,Z2800,Z4046⟩,⟨(R Z995 u52 52),Z2025,Z3158,(R Z995 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),Z1231,Z2374,Z3617⟩,⟨(R Z621 u5 5),Z1542,(R u124 Z2678 124),Z3880⟩,⟨(R u1 Z814 1),Z1750,Z2850,Z4154⟩,⟨Z1054,(R Z2060 u103 103),(R (R Z3258 u123 123) u128 128),Z1054⟩⟩,⟨⟨(R u65 Z427 65),Z1373,Z2435,Z3670⟩,⟨Z684,Z1566,(R (R Z2722 u49 49) u61 61),Z3973⟩,⟨Z880,Z1831,Z2898,Z880⟩,⟨Z1121,(R Z2168 u122 122),Z3372,Z1121⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570340 ok1570340)
