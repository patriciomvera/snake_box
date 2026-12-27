import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2486810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539287) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 8486430125394151096454) (lf 16712016073)) (node (node (lf 9961593105864873607174) (lf 12080701492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95119232770189) (lf 53331750363153) (lf 13577312605488510992432)) (node (node (lf 1237015) (lf 102266124582956) (lf 1237015) (lf 1237015)) (lf 11363464594523139899412) (lf 6376104027) (lf 1720444884832075870)) (node (node (lf 121508719730843) (lf 117660629778496) (lf 121508719730843) (lf 121508719730843)) (lf 106115557138605) (lf 1585320401323032608) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3506535) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 16913301628) (lf 1368103) (lf 1368103)) (lf 8560262142083443769540) (lf 68727060930605)) (node (node (lf 14026940557) (lf 15435874311) (lf 14026940557) (lf 14026940557)) (lf 4228243495) (lf 5839167571) (lf 9445818464107209818288)) (node (node (lf 18143619768341) (lf 12080144436) (lf 18143619768341) (lf 18143619768341)) (lf 3691421721) (lf 68725987057749) (lf 141304358904001)) (node (node (lf 6375596059) (lf 15033172035) (lf 6375596059) (lf 6375596059)) (lf 69823216672815) (lf 9445746397716005126304) (lf 3309873))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (lf 11879637129) (lf 1925339) (lf 9298240007368015970476)) (node (node (lf 10403111059) (lf 109961363914776) (lf 10403111059) (lf 10403111059)) (lf 11215908654132681342992) (lf 1540278906820018198) (lf 1876181)) (node (node (lf 972861642219094152) (lf 12214362166) (lf 972861642219094152) (lf 972861642219094152)) (lf 12617998490) (lf 123709890863261) (lf 3187075)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 140750441906352) (lf 13208364209916567142438) (lf 3195205))) (node (node (node (lf 13490135177) (lf 3441021) (lf 13490135177) (lf 13490135177)) (lf 102816082665643) (lf 14832738445) (lf 140203907735727)) (node (node (lf 117108257235091) (lf 105563585773596) (lf 117108257235091) (lf 117108257235091)) (lf 16174817457) (lf 136903762043081) (lf 8523833435)) (node (node (lf 120409073868947) (lf 109963645616186) (lf 120409073868947) (lf 120409073868947)) (lf 35738221912093) (lf 105785658223678075989245982) (lf 3326217)) (node (node (lf 123705863938201) (lf 16107044943) (lf 123705863938201) (lf 123705863938201)) (lf 125907840344261) (lf 128108608659657) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3342687) (lf 1335429) (lf 1335429)) (node (lf 11611185315) (lf 136353804124246) (lf 11611185315) (lf 11611185315)) (lf 57729259987013) (lf 7315742819)) (node (node (lf 1433735) (lf 12885426183) (lf 1433735) (lf 1433735)) (lf 130303739076749) (lf 101553901283135817486237712) (lf 132507192107241)) (node (node (lf 87421443301523) (lf 13892943916) (lf 87421443301523) (lf 87421443301523)) (lf 1499191) (lf 14967087323) (lf 140754603065566)) (node (node (lf 121508719730837) (lf 131954281152576) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472877) (lf 123710025212065) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (node (lf 11745419427) (lf 138553901154406) (lf 11745419427) (lf 11745419427)) (lf 8560262142083443769480) (lf 139104396091627)) (node (node (lf 11879587985) (lf 16644104312) (lf 11879587985) (lf 11879587985)) (lf 16040468655) (lf 102157552558725185994768402) (lf 1007699)) (node (node (lf 2214797321) (lf 13893009460) (lf 2214797321) (lf 2214797321)) (lf 8120623129) (lf 68725987057693) (lf 141304224751809)) (node (node (lf 86441664369572614550798358) (lf 15435874371) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362592317) (lf 6913024035) (lf 3522869))) (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 15637815433) (lf 7315529805) (lf 69826572574827)) (node (node (lf 29139004465171) (lf 117657945423896) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783085) (lf 119311441649815) (lf 2039929)) (node (node (lf 17044376608787) (lf 13893025846) (lf 17044376608787) (lf 17044376608787)) (lf 1548349) (lf 9298154428528259072156) (lf 3285391)) (node (node (lf 53330676293657) (lf 136352864600136) (lf 53330676293657) (lf 53330676293657)) (lf 1153027620096835744) (lf 130857454854342) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (lf 129205167055019) (lf 647239) (lf 9372026984762365821102)) (node (node (lf 99516339658901) (lf 10469629980) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 136903762026697) (lf 1711436586065690716)) (node (node (lf 51129237069845) (lf 15302344762) (lf 51129237069845) (lf 51129237069845)) (lf 68723570810925) (lf 123710025162911) (lf 3244303)) (node (node (lf 123705863905425) (lf 16912449615) (lf 123705863905425) (lf 123705863905425)) (lf 125907571875973) (lf 136904835915977) (lf 3195219)))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 126458870415456) (lf 11611185285) (lf 11611185285)) (lf 12101532526851584983048) (lf 16040960235)) (node (node (lf 2214731789) (lf 14227767303) (lf 2214731789) (lf 2214731789)) (lf 8707709976289488486540) (lf 132506252353737) (lf 141303419363537)) (node (node (lf 118208171548823) (lf 126455380754476) (lf 118208171548823) (lf 118208171548823)) (lf 34638307581975) (lf 1810525) (lf 140754603065566)) (node (node (lf 8117414157133615939732) (lf 13422362691) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823350956091) (lf 123709890961569) (lf 3326241))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 139654083887216) (lf 15503581351) (lf 15503581351)) (lf 1695949) (lf 139104396091621)) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (lf 1071953480082866342) (lf 1531274456545771540) (lf 1666398938913718322)) (node (node (lf 119307280507029) (lf 15302295604) (lf 119307280507029) (lf 119307280507029)) (lf 8120705049) (lf 123709890978005) (lf 141303956250849)) (node (node (lf 10671579287) (lf 16644595832) (lf 10671579287) (lf 10671579287)) (lf 4362575921) (lf 1062977070777794724) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 3473785) (lf 84122371432581) (lf 84122371432581)) (lf 127555161342088) (lf 14027432133) (lf 69826438324327)) (node (node (lf 46731190542357) (lf 131951596797976) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607919) (lf 122060287959190) (lf 16712016089)) (node (node (lf 87421711769747) (lf 15302311990) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504349) (lf 69825498701915) (lf 3449251)) (node (node (lf 87046201075363972919787536) (lf 14228774996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 811075) (lf 1071984270166769830) (lf 3424585))) (node (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 1695943) (lf 62129856946257)) (node (node (lf 117110136316053) (lf 15302098972) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 123709622395033) (lf 14020088513050138345532)) (node (node (lf 85837127663781805736280084) (lf 138550948364346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557187757) (lf 140202699612319) (lf 3195157)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 7822338331541218279556) (lf 132506789388489) (lf 3473749)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 139653010145376) (lf 15369281669) (lf 15369281669)) (lf 128107132035269) (lf 68727060930667)) (node (node (lf 5436219409) (lf 15033171975) (lf 5436219409) (lf 5436219409)) (lf 4228259887) (lf 8855446076609906966728) (lf 141303419347121)) (node (node (lf 118209782210711) (lf 139649520484396) (lf 118209782210711) (lf 118209782210711)) (lf 1499286) (lf 68725718605909) (lf 141304358969585)) (node (node (lf 2214846487) (lf 14227767363) (lf 2214846487) (lf 2214846487)) (lf 34638576148527) (lf 141302345441489) (lf 3326247))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 1794255) (lf 132507057627309)) (node (node (lf 3422740499) (lf 102264782405656) (lf 3422740499) (lf 3422740499)) (lf 35737416605713) (lf 990910679573102740) (lf 2039989)) (node (node (lf 88520954912905) (lf 138550545711156) (lf 88520954912905) (lf 88520954912905)) (lf 94905178124558541550665770) (lf 123709890928845) (lf 9482770506747171700960)) (node (node (lf 1318945) (lf 13422420040) (lf 1318945) (lf 1318945)) (lf 141300197728433) (lf 61029942616135) (lf 3375425))) (node (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (lf 32438613270563) (lf 14832738501) (lf 140203907735787)) (node (node (lf 46732801122309) (lf 94568469331996) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 119311441764505) (lf 8389615723)) (node (node (lf 120409073885339) (lf 138550679928886) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 69825364451415) (lf 3383707)) (node (node (lf 123705863954585) (lf 15034081376) (lf 123705863954585) (lf 123705863954585)) (lf 46734412161093) (lf 62129454243913) (lf 3195211))) (node (node (node (lf 774704907479523460) (lf 10469212167) (lf 774704907479523460) (lf 774704907479523460)) (lf 90673421238057828838834188) (lf 53331750395977) (lf 62129722695761)) (node (node (lf 7822122132367603810436) (lf 138548935098396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187605) (lf 8265118743802991411352) (lf 2089087)) (node (node (lf 88521223397517) (lf 109964048269376) (lf 88521223397517) (lf 88521223397517)) (lf 103916399665309) (lf 1843297) (lf 3326231)) (node (node (lf 87650737709102135901454371) (lf 131955623329876) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 98530627489893313900199942) (lf 15638241481) (lf 3408215))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 15302574166) (lf 29140078338083) (lf 29140078338083)) (lf 8486466157489704943750) (lf 9150666052579048063176)) (node (node (lf 1187975) (lf 12214255623) (lf 1187975) (lf 1187975)) (lf 130303739125925) (lf 62127843385361) (lf 13577312605488510795824)) (node (node (lf 47832447000599) (lf 105564659515436) (lf 47832447000599) (lf 47832447000599)) (lf 103915996881045) (lf 8255152219) (lf 1720444884832075838)) (node (node (lf 88521223348365) (lf 123158187999296) (lf 88521223348365) (lf 88521223348365)) (lf 106115557138589) (lf 123710025212121) (lf 3277083))) (node (node (node (lf 78582687194285503361908741) (lf 3178857) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 56628540203047) (lf 17047519358) (lf 56628540203047) (lf 56628540203047)) (lf 7969930299079227113608) (lf 62129722466349)) (node (node (lf 10805715081) (lf 15436144742) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 1677910037) (lf 13087703092) (lf 1677910037) (lf 1677910037)) (lf 8120623157) (lf 53332555767837) (lf 141304358772929)) (node (node (lf 4228112407) (lf 15033983072) (lf 4228112407) (lf 4228112407)) (lf 69823216672799) (lf 9445746397715736690848) (lf 3391797))) (node (node (node (lf 1237127) (lf 3424627) (lf 1237127) (lf 1237127)) (lf 15637815463) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 84672462880915) (lf 10201194520) (lf 84672462880915) (lf 84672462880915)) (lf 11216124826914795126800) (lf 1540282755446259734) (lf 1876149)) (node (node (lf 972865490711134344) (lf 13087719478) (lf 972865490711134344) (lf 972865490711134344)) (lf 103366643761306) (lf 139103053652125) (lf 3195139)) (node (node (lf 53328528777233) (lf 15302459464) (lf 53328528777233) (lf 53328528777233)) (lf 140750441906336) (lf 13208364209366475784230) (lf 3227973))) (node (node (node (lf 7379382255801213173892) (lf 3473789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 15906480269) (lf 140203773485287)) (node (node (lf 99516339626131) (lf 10469531676) (lf 99516339626131) (lf 99516339626131)) (lf 16174686353) (lf 119311441666201) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 116560715481146) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311917) (lf 123710025195735) (lf 3178765)) (node (node (lf 106113677893777) (lf 16107823216) (lf 106113677893777) (lf 106113677893777)) (lf 112713432342661) (lf 15638257893) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 12148056227) (lf 138552827412566) (lf 12148056227) (lf 12148056227)) (lf 57729796874309) (lf 7449960547)) (node (node (lf 1433759) (lf 12886007872) (lf 1433759) (lf 1433759)) (lf 6936768500368374268044) (lf 123709085556937) (lf 141303419363565)) (node (node (lf 100615582834835) (lf 117659287601196) (lf 100615582834835) (lf 100615582834835)) (lf 4228309043) (lf 14832853147) (lf 17181958382)) (node (node (lf 121508719730829) (lf 136352327729216) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472861) (lf 123710025179297) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 12282290339) (lf 139653412798566) (lf 12282290339) (lf 12282290339)) (lf 8560262142083443753096) (lf 132507057873069)) (node (node (lf 14027071633) (lf 16912449543) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 1744981) (lf 1007667)) (node (node (lf 10330320810210796666888) (lf 116560312827956) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362510361) (lf 68725718556749) (lf 141304224686305)) (node (node (lf 10805829787) (lf 15436636262) (lf 10805829787) (lf 10805829787)) (lf 35738356260897) (lf 13060772241828601151522) (lf 3359031))) (node (node (node (lf 40133315338245) (lf 3408249) (lf 40133315338245) (lf 40133315338245)) (lf 96768164659336) (lf 6241755205) (lf 69826572574823)) (node (node (lf 46731190509587) (lf 123155503644696) (lf 46731190509587) (lf 46731190509587)) (lf 132503030849709) (lf 122609976533143) (lf 25233924200)) (node (node (lf 32437539397651) (lf 116560447045686) (lf 32437539397651) (lf 32437539397651)) (lf 35738222026805) (lf 9298167940976408625308) (lf 3326211)) (node (node (lf 53330676293649) (lf 138551887888456) (lf 53330676293649) (lf 53330676293649)) (lf 565315) (lf 130857454854310) (lf 3293511))) (node (node (node (lf 9887797112474236461060) (lf 3383707) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167022243) (lf 778319) (lf 9372022478413690945710)) (node (node (lf 117108525703317) (lf 116558702215196) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 119311307448473) (lf 1711436586065690684)) (node (node (lf 33537319477269) (lf 126456320278586) (lf 33537319477269) (lf 33537319477269)) (lf 68723570810909) (lf 140202833862815) (lf 3260687)) (node (node (lf 123708011454617) (lf 16913129596) (lf 123708011454617) (lf 123708011454617)) (lf 125907840311429) (lf 16712016103) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 131956428636256) (lf 15369347237) (lf 15369347237)) (lf 12101532530700077023240) (lf 15906726059)) (node (node (lf 5435957257) (lf 14228185172) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 123709085524113) (lf 141303419363505)) (node (node (lf 118209782161559) (lf 131952938975276) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 53332555817045) (lf 17114710238)) (node (node (lf 8117414157133615939724) (lf 13423370312) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823350956087) (lf 141302345474257) (lf 3424547))) (node (node (node (lf 13221666949) (lf 3375473) (lf 13221666949) (lf 13221666949)) (node (lf 15503646887) (lf 138555109113976) (lf 15503646887) (lf 15503646887)) (lf 1679555) (lf 132507057823949)) (node (node (lf 1543675923) (lf 94568200896536) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 1531270608053633044) (lf 2072825)) (node (node (lf 88520954929289) (lf 126455917625396) (lf 88520954929289) (lf 88520954929289)) (lf 1405189058732671028) (lf 139103322218715) (lf 141303956250817)) (node (node (lf 14966579355) (lf 16913031292) (lf 14966579355) (lf 14966579355)) (lf 4362575905) (lf 1892455) (lf 3277119))) (node (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (lf 127555161325704) (lf 14832771277) (lf 69826438291503)) (node (node (lf 46732801155093) (lf 136349643374616) (lf 46732801155093) (lf 46732801155093)) (lf 12953460909) (lf 118761685827734) (lf 141303956185305)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 69825498701911) (lf 3490053)) (node (node (lf 88521357631641) (lf 14362001487) (lf 88521357631641) (lf 88521357631641)) (lf 1614019) (lf 130857387475110) (lf 3457353))) (node (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (lf 59926403964965) (lf 1827023) (lf 62129856946225)) (node (node (lf 99516339626117) (lf 126454307012636) (lf 99516339626117) (lf 99516339626117)) (lf 3691405331) (lf 136904298930329) (lf 1711436585126035516)) (node (node (lf 85837127663780156267462668) (lf 139650460008506) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 106115557187741) (lf 140202699579551) (lf 3211543)) (node (node (lf 6644080675) (lf 123159530176596) (lf 6644080675) (lf 6644080675)) (lf 8412670172895966150788) (lf 16175145189) (lf 3490133)))) (node (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 15436906598) (lf 99517413499013) (lf 99517413499013)) (lf 128107668906181) (lf 62129722712109)) (node (node (lf 9731940489) (lf 15033491552) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 8265082710607389065360) (lf 141303419314385)) (node (node (lf 7895918115861830975622) (lf 100067638165556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282282134) (lf 51133398294557) (lf 141304358969569)) (node (node (lf 4228128799) (lf 14228676692) (lf 4228128799) (lf 4228128799)) (lf 69823216705591) (lf 9445746397716005191888) (lf 3522861))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (lf 11879637157) (lf 1925327) (lf 139104127590605)) (node (node (lf 5570256915) (lf 105563317338136) (lf 5570256915) (lf 5570256915)) (lf 62126769446957) (lf 1761367) (lf 2072805)) (node (node (lf 119307280490633) (lf 139650057355316) (lf 119307280490633) (lf 119307280490633)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 9482770506747171569856)) (node (node (lf 53328528793629) (lf 13893173320) (lf 53328528793629) (lf 53328528793629)) (lf 141300197728417) (lf 13208364209916567371846) (lf 3522881))) (node (node (node (lf 10268844169) (lf 3375485) (lf 10268844169) (lf 10268844169)) (lf 58827831877675) (lf 15906480325) (lf 132507192090799)) (node (node (lf 83417800140907063963435012) (lf 98966515908636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132504104607917) (lf 123709622509769) (lf 8389615707)) (node (node (lf 102815008776339) (lf 139650191573046) (lf 102815008776339) (lf 102815008776339)) (lf 35738221977645) (lf 69825364418591) (lf 3178761)) (node (node (lf 123708011454623) (lf 1867855) (lf 123708011454623) (lf 123708011454623)) (lf 46734143692805) (lf 66527500755017) (lf 3244363))) (node (node (node (lf 918820095555379332) (lf 10470088732) (lf 918820095555379332) (lf 918820095555379332)) (lf 90673421238059478307602444) (lf 62127843418185) (lf 62129722499121)) (node (node (lf 7822230220957885309074) (lf 139648446742556) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094074917) (lf 9150593986187843240088) (lf 69827243663455)) (node (node (lf 121506840682651) (lf 12885549120) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021045) (lf 1585320401457348688) (lf 3490073)) (node (node (lf 11208532131) (lf 136353669906516) (lf 11208532131) (lf 11208532131)) (lf 98531217785703672605851654) (lf 136905372803273) (lf 3424599))))) (node (node (node (node (node (lf 1106053) (lf 3277151) (lf 1106053) (lf 1106053)) (node (lf 29140078338053) (lf 126458199326806) (lf 29140078338053) (lf 29140078338053)) (lf 1646665) (lf 1925227)) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 130303739125901) (lf 62128917192721) (lf 13577312605488242360368)) (node (node (lf 84022336846697872777953286) (lf 13087637548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685058213) (lf 6376087635) (lf 1720444884831944766)) (node (node (lf 121508719763613) (lf 15302393920) (lf 121508719763613) (lf 121508719763613)) (lf 139101174472885) (lf 123710025212113) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3441003) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 131956831289446) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 8560226109437932765320) (lf 68726792233005)) (node (node (lf 11879456905) (lf 16107233392) (lf 11879456905) (lf 11879456905)) (lf 11879702699) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 2214797335) (lf 109963242962996) (lf 2214797335) (lf 2214797335)) (lf 4362526745) (lf 68725987057741) (lf 141304224751857)) (node (node (lf 6375596055) (lf 1867843) (lf 6375596055) (lf 6375596055)) (lf 96111964126363120197550110) (lf 9445746396616225063072) (lf 3424565))) (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (lf 15637733513) (lf 5436448837) (lf 1957999)) (node (node (lf 1220629) (lf 13892780056) (lf 1220629) (lf 1220629)) (lf 11216124835161333678096) (lf 122610110881991) (lf 1745077)) (node (node (lf 972865490711117960) (lf 109963377180726) (lf 972865490711117960) (lf 972865490711117960)) (lf 103366643761306) (lf 9298167940976811344076) (lf 3227907)) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (lf 1153027620096835744) (lf 131407277777063) (lf 3342661))) (node (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (lf 129205167038635) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 117108525670547) (lf 13087506460) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607889) (lf 136903762043033) (lf 8255266875)) (node (node (lf 981886983952621714) (lf 117660227125306) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311901) (lf 140202833862875) (lf 3162383)) (node (node (lf 123708011454621) (lf 16643981391) (lf 123708011454621) (lf 123708011454621)) (lf 125908377215173) (lf 136905372803303) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 15369281699) (lf 139652339056726) (lf 15369281699) (lf 15369281699)) (lf 12101532530700077023300) (lf 7181459499)) (node (node (lf 927837191354318982) (lf 13422878792) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 114912724066449) (lf 132507192107217)) (node (node (lf 118207768879251) (lf 123156845821996) (lf 118207768879251) (lf 118207768879251)) (lf 3691405335) (lf 14967070875) (lf 17181958366)) (node (node (lf 6936696433977169445004) (lf 138551351017536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103915996946589) (lf 123709890961617) (lf 3211553))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 136355548954736) (lf 15503515811) (lf 15503515811)) (lf 745549) (lf 130307900350637)) (node (node (lf 14027202705) (lf 16912539772) (lf 14027202705) (lf 14027202705)) (lf 16040452267) (lf 51132995624981) (lf 811091)) (node (node (lf 88520954929301) (lf 117659824472116) (lf 88520954929301) (lf 88520954929301)) (lf 8120705077) (lf 68725718556701) (lf 141304224686273)) (node (node (lf 10805829783) (lf 16107724912) (lf 10805829783) (lf 10805829783)) (lf 4362592305) (lf 15638241477) (lf 3227961))) (node (node (node (lf 9739988966106397196292) (lf 3424633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127555161342116) (lf 5167947789) (lf 62129856897071)) (node (node (lf 46732801122323) (lf 15302066200) (lf 46732801122323) (lf 46732801122323)) (lf 12953460911) (lf 122060287959238) (lf 17249018089)) (node (node (lf 10404368998033204142098) (lf 117659958689846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723839311931) (lf 1826911) (lf 3350935)) (node (node (lf 87045020344130017658339344) (lf 139651399532616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 581699) (lf 1071984270166769830) (lf 3342663))) (node (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 1053937981860438178) (lf 909391) (lf 1974385)) (node (node (lf 99516071190661) (lf 117658213859356) (lf 99516071190661) (lf 99516071190661)) (lf 3557187619) (lf 136903762026649) (lf 1711436586065559612)) (node (node (lf 51131384602653) (lf 131953878499386) (lf 51131384602653) (lf 51131384602653)) (lf 68723570745373) (lf 140202699612375) (lf 3293455)) (node (node (lf 123708011454609) (lf 17046683727) (lf 123708011454609) (lf 123708011454609)) (lf 125908377182341) (lf 15638257865) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3228003) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 136354475212896) (lf 12148056197) (lf 12148056197)) (lf 12101532530700077006856) (lf 16040943787)) (node (node (lf 3288604689) (lf 14362001415) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 132505178546321) (lf 141303419347177)) (node (node (lf 100615985488019) (lf 136350985551916) (lf 100615985488019) (lf 100615985488019)) (lf 12282282134) (lf 68725987057755) (lf 141304359002361)) (node (node (lf 8117414157133615890572) (lf 1597519) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823350956079) (lf 123709890896033) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3408241) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 139654620758136) (lf 127005875298467) (lf 127005875298467)) (lf 1794253) (lf 132507057823917)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (lf 62125695688749) (lf 12544200348022960848916) (lf 2040037)) (node (node (lf 119307817394327) (lf 131953475846196) (lf 119307817394327) (lf 119307817394327)) (lf 1405189058061565976) (lf 123709890977949) (lf 141303956119745)) (node (node (lf 14966579351) (lf 17046683715) (lf 14966579351) (lf 14966579351)) (lf 11806208975238779502624) (lf 61029942616163) (lf 3309887))) (node (node (node (lf 10268778629) (lf 3539321) (lf 10268778629) (lf 10268778629)) (lf 1400875) (lf 15906513101) (lf 110620845065368920025317422)) (node (node (lf 29139004465157) (lf 138548666662936) (lf 29139004465157) (lf 29139004465157)) (lf 11879686289) (lf 122060220711062) (lf 140754200363224)) (node (node (lf 102814874558611) (lf 131953610063926) (lf 102814874558611) (lf 102814874558611)) (lf 33539064438813) (lf 53332690001951) (lf 3514795)) (node (node (lf 106113677910173) (lf 14362992726) (lf 106113677910173) (lf 106113677910173)) (lf 1630403) (lf 1908841) (lf 3490121))) (node (node (node (lf 95118293049477) (lf 10200743943) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238059478307651620) (lf 1958095) (lf 62129856913489)) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (lf 3959840803) (lf 136903761928345) (lf 17249050861)) (node (node (lf 85837127663781805736230924) (lf 12885450816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139101174472891) (lf 8265145767599913156766) (lf 3227927)) (node (node (lf 2886000675) (lf 15302557780) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 136904835899593) (lf 3539285)))) (node (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 16107995248) (lf 125905692565637) (lf 125905692565637)) (lf 119310502109321) (lf 68726792478765)) (node (node (lf 10805715085) (lf 1867783) (lf 10805715085) (lf 10805715085)) (lf 3154468903) (lf 8855378520966094717072) (lf 9445818464107210014896)) (node (node (lf 7896026205551422750854) (lf 102266661453876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282282134) (lf 68725718605853) (lf 141304358969537)) (node (node (lf 6375612447) (lf 14362001475) (lf 6375612447) (lf 6375612447)) (lf 69823216705583) (lf 8302034753247350751392) (lf 3178801))) (node (node (node (lf 319495) (lf 3506545) (lf 319495) (lf 319495)) (lf 11208532105) (lf 1794243) (lf 130307497500845)) (node (node (lf 10134659219) (lf 10201096216) (lf 10134659219) (lf 10134659219)) (lf 62125695672337) (lf 1540282755446358086) (lf 2072789)) (node (node (lf 720660063086346376) (lf 102266795671606) (lf 720660063086346376) (lf 720660063086346376)) (lf 94905178115550791936065562) (lf 123709890928797) (lf 9482770506746634698944)) (node (node (lf 53328528793625) (lf 116561655005256) (lf 53328528793625) (lf 53328528793625)) (lf 141300197630113) (lf 13208364209916567371814) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (lf 32438747488291) (lf 13758931085) (lf 140203907735783)) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 136904298930391) (lf 8389615675)) (node (node (lf 120407194820755) (lf 105565599039546) (lf 120407194820755) (lf 120407194820755)) (lf 35738221977629) (lf 105784551419033653416149022) (lf 3211529)) (node (node (lf 88521223381137) (lf 1867983) (lf 88521223381137) (lf 88521223381137)) (lf 11953832472922519257092) (lf 66528037642313) (lf 3260747))) (node (node (node (lf 918828891648401540) (lf 11543830572) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390292645) (lf 62128917192781) (lf 62129454063665)) (node (node (lf 7822230220957683957892) (lf 98967589650476) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4094074901) (lf 9150562459341049888920) (lf 69827243663423)) (node (node (lf 121506572230805) (lf 13893107776) (lf 121506572230805) (lf 121506572230805)) (lf 103916399599773) (lf 1585320401457348640) (lf 3522841)) (node (node (lf 11476983971) (lf 138552693194836) (lf 11476983971) (lf 11476983971)) (lf 127008023060679) (lf 16712081641) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 1315075282931302404) (lf 131955757547606) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 44535120453701) (lf 7449976939)) (node (node (lf 1433745) (lf 12483354682) (lf 1433745) (lf 1433745)) (lf 130304812884133) (lf 101553310987325458780586000) (lf 13577312604388730732592)) (node (node (lf 84023517546408279781031942) (lf 109962706092076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103366241058964) (lf 6376087579) (lf 1720444884026638398)) (node (node (lf 121506572181645) (lf 126456722931776) (lf 121506572181645) (lf 121506572181645)) (lf 106115557073053) (lf 141302345490653) (lf 3522845))) (node (node (node (lf 11074084997) (lf 3457387) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 136354877866086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8560262138234951729288) (lf 132507057873125)) (node (node (lf 14026940553) (lf 16643981319) (lf 14026940553) (lf 14026940553)) (lf 11879702695) (lf 6107619411) (lf 1007715)) (node (node (lf 2214797333) (lf 12080242740) (lf 2214797333) (lf 2214797333)) (lf 8120705079) (lf 53332555702301) (lf 141304224751841)) (node (node (lf 6375858207) (lf 1867971) (lf 6375858207) (lf 6375858207)) (lf 1581121) (lf 7181492323) (lf 3506485))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (lf 11879620745) (lf 6241787981) (lf 62129856929895)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 122610110881943) (lf 1135043460841767092)) (node (node (lf 1269787) (lf 12214460470) (lf 1269787) (lf 1269787)) (lf 12550750362) (lf 9298167940976811344028) (lf 3252619)) (node (node (lf 53328528744465) (lf 131954818023496) (lf 53328528744465) (lf 53328528744465)) (lf 140750441808032) (lf 128108608413863) (lf 3162439))) (node (node (node (lf 24740152582149) (lf 3539325) (lf 24740152582149) (lf 24740152582149)) (lf 102816082649251) (lf 663631) (lf 8855513644349823500462)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320592) (lf 123709622493337) (lf 2072701)) (node (node (lf 1286173) (lf 123157785346106) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 140202833862871) (lf 3211535)) (node (node (lf 106113677861009) (lf 16644694136) (lf 106113677861009) (lf 106113677861009)) (lf 117111478853765) (lf 16175145191) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 15302656096) (lf 12148121765) (lf 12148121765)) (lf 12101424440460528091144) (lf 109412288176133265261609002)) (node (node (lf 1187857) (lf 1105999) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 132506252353741) (lf 132507192107185)) (node (node (lf 100615985504407) (lf 15302230060) (lf 100615985504407) (lf 100615985504407)) (lf 4228309015) (lf 122060556427418) (lf 140754603065566)) (node (node (lf 8117288054694580748428) (lf 139650862661696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9298010295745849426076) (lf 141302345474265) (lf 3277089))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 12282355879) (lf 138554572243056) (lf 12282355879) (lf 12282355879)) (lf 12175328519692063703106) (lf 139104127639725)) (node (node (lf 7674638256168252833928) (lf 17046757502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 1531274456545771588) (lf 679987)) (node (node (lf 84122774184073) (lf 123157382692916) (lf 84122774184073) (lf 84122774184073)) (lf 8120606745) (lf 68725718491165) (lf 141304224555201)) (node (node (lf 14966595743) (lf 16643981379) (lf 14966595743) (lf 14966595743)) (lf 4362592289) (lf 130307497435301) (lf 3277113))) (node (node (node (lf 9740205138888510980100) (lf 3449251) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 127554490237064) (lf 7315628109) (lf 69826572574767)) (node (node (lf 29139004497941) (lf 126454038577176) (lf 29139004497941) (lf 29139004497941)) (lf 16174686383) (lf 999917878962077846) (lf 17249018073)) (node (node (lf 10404369013426501148690) (lf 123157516910646) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064504365) (lf 53332690034775) (lf 3416479)) (node (node (lf 87046200935750735069642768) (lf 14227767375) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 680003) (lf 127558852591782) (lf 3375433))) (node (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422562) (lf 1712335) (lf 62129856946281)) (node (node (lf 117108257235077) (lf 123155772080156) (lf 117108257235077) (lf 117108257235077)) (lf 3557187603) (lf 136904298930377) (lf 14020088513050138345532)) (node (node (lf 51131384569877) (lf 136351925076026) (lf 51131384569877) (lf 51131384569877)) (lf 106115557187765) (lf 122610245099679) (lf 3326223)) (node (node (lf 8265006124671624773776) (lf 17047347326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8412670172896167502018) (lf 136905372803301) (lf 3424597)))) (node (node (node (node (lf 873787397950718084) (lf 3342691) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369412773) (lf 138553498501216) (lf 15369412773) (lf 15369412773)) (lf 114912455614601) (lf 1941613)) (node (node (lf 5436088337) (lf 14362402902) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 132506252353681) (lf 132507057856721)) (node (node (lf 118209782145171) (lf 138550008840236) (lf 118209782145171) (lf 118209782145171)) (lf 1499302) (lf 53332555816989) (lf 141304359002305)) (node (node (lf 1302559) (lf 1695939) (lf 1302559) (lf 1302559)) (lf 69823350956063) (lf 141302345474209) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3441009) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 139654889193596) (lf 127005875364007) (lf 127005875364007)) (lf 1925325) (lf 139104396091597)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 62126769446959) (lf 1531274456545656852) (lf 2040021)) (node (node (lf 119307280507017) (lf 136351522422836) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 139103053766813) (lf 141303419248833)) (node (node (lf 999887088878043286) (lf 17047249022) (lf 999887088878043286) (lf 999887088878043286)) (lf 106115557105825) (lf 57731273482311) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (lf 32438747504683) (lf 14027432077) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 139648178307096) (lf 46732801187861) (lf 46732801187861)) (lf 16174686381) (lf 123709622509781) (lf 8523849851)) (node (node (lf 120407060603027) (lf 136351656640566) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860077) (lf 69825498701855) (lf 3547567)) (node (node (lf 106113677910169) (lf 15033172047) (lf 106113677910169) (lf 106113677910169)) (lf 1613893) (lf 66528037642343) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 10201653272) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307651596) (lf 1712209) (lf 62129856716849)) (node (node (lf 117110136283269) (lf 136349911810076) (lf 117110136283269) (lf 117110136283269)) (lf 1482805) (lf 9150593986187843240136) (lf 17249050813)) (node (node (lf 88521223397525) (lf 13087801408) (lf 88521223397525) (lf 88521223397525)) (lf 103916399665325) (lf 9371954918371161129118) (lf 3277079)) (node (node (lf 6644129827) (lf 126458065109076) (lf 6644129827) (lf 6644129827)) (lf 56630687899719) (lf 16712016101) (lf 3359063)))) (node (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 16644866168) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 119311039013001) (lf 68727060930637)) (node (node (lf 11879456909) (lf 1867911) (lf 11879456909) (lf 11879456909)) (lf 7449468971) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 105565196386356) (lf 1253401) (lf 1253401)) (lf 4362526773) (lf 53332555767885) (lf 141304358904033)) (node (node (lf 2080595991) (lf 14362894422) (lf 2080595991) (lf 2080595991)) (lf 69823216705567) (lf 9445746397716005191840) (lf 3211569))) (node (node (node (lf 581639) (lf 3359091) (lf 581639) (lf 581639)) (lf 15637733541) (lf 1925315) (lf 9298240007368016167116)) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 1540282755446358038) (lf 2072757)) (node (node (lf 972865490711134356) (lf 105565330604086) (lf 972865490711134356) (lf 972865490711134356)) (lf 12617998506) (lf 139103322218701) (lf 9482761497348356702400)) (node (node (lf 53330676293663) (lf 117661166649416) (lf 53330676293663) (lf 53330676293663)) (lf 106115489988768) (lf 13208337187768711561254) (lf 3178821))) (node (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (lf 96218878664867) (lf 15906611405) (lf 132507192058031)) (node (node (lf 99516071190675) (lf 102265050841116) (lf 99516071190675) (lf 99516071190675)) (lf 12953460881) (lf 123709622509721) (lf 8523833451)) (node (node (lf 120409073901723) (lf 13087752250) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311925) (lf 105785658228184424664121374) (lf 3227913)) (node (node (lf 106113677893785) (lf 15436734566) (lf 106113677893785) (lf 106113677893785)) (lf 11953868503918561476612) (lf 1621361843598311496) (lf 3293515))) (node (node (node (lf 918828892453707908) (lf 12080021511) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390292621) (lf 62128917192777) (lf 13577312605488510992464)) (node (node (lf 7822230220957885309060) (lf 100067101294636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557072917) (lf 9150593986187708924056) (lf 69826438225983)) (node (node (lf 121506572230797) (lf 116561118134336) (lf 121506572230797) (lf 121506572230797)) (lf 139100906021021) (lf 1585320401457250336) (lf 3195163)) (node (node (lf 93469629776035) (lf 139652204838996) (lf 93469629776035) (lf 93469629776035)) (lf 7896134315035445444742) (lf 16175145161) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p2486810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x261435a898b056619143f885dd08fe2c625f2c84d109e20da3f8c64505662614360897f0a421284361891f12f217e45ee87f10c2e188448182130b620f5c25787ed10be20345f1c57b0a9a154c386898e8fe3148434188391076218c3f886f317c30bf45d54bdd930a25e42fc86c112fe148425086b513161b0c48f897b12ea11f45ee8b6310be1fe441a86810bae0c8c4c3893f17bf08cc18d85cf02020fd42604bdd8d8225fc35a898b0c2e188433c89030d96084c42585b110be0f5c3f684ae97b707343e088590f192f662a685530e12263a5ebc32f11752f562118b5b08551d7e423875e97a701842154ae98cba17223fdc57d15d21fea576caed10b904e605180250272018a5e8c31f12b52f3e35a8a228e7b1b54359873c979b1b745e5c5290dd92f263f0842e978f1b0c5114bc58d7224ea5e1c1ad06312f060d785090b1215da5dfc22f062d2ef65d587a50dd92eee1a98b0897730cbc46b4bb787060c1a5dac06103be05145948bb381ce037400b4bb189ea18045d7c061084d2eb62d385a914b52eae29084b097530ff42e44ba78d5212c25d2c6f117471e942584ba18dd62aac3434b9f85b20b240464b9d838216023bec80f17291dee57a877a8eaf1d5c3be4b9b8656263a3b3c76701012e660d98164972f08cc18b4ad995b212c25cac47f0b012e4e08b831a8fb71f6c2174b91894212ba5c7c11309a52e3608083189717034c2594b8982260c625c3c14704aa0cf25c2c27b17070acc1df4b818266092a5bfc10b002d1f7611583168e9310bc3a487dc84df0aac0fe826e950707645414b7d82260c6a2f0c3fd0bc2173a597c6dd07362cbc37547638bc60932035c47d090a10bc03587d710ae1d8a5bdc86b0fed2de622f861308852dde0f382df078d2dd63b5882d0f652dce0d780a901192dc608884d096df043c0464a8d951a1ec25b6c2cf01192dae1fe8a9896d3015c1f3842696cf0b94168808c96cb02a4154808c96c71fb442e86e90d521b6c36c84b1095e10bc06c83dd0fae215c3df47418e821f5c2174b618c96154c3834b5f90b21d0a5aec4850d0d2d6e20185ed07fd2d6636b86ea96af0bac1a9830114d21baa5aac1b30a1a15da5a9c4a1097d024e208809308192d463718338969f1aac3824b4d8cc20b3c35147518a421d425a5c1df03c2260a583c2af055209423a8c75106021aac35786ed096a1e964308755909e1fba3a8c7a50f4e1d443aa88610fe62c1a5a4c0430216043c00b808d04560824163824a968f09ec30e8625085d2d1635586ec96872d0453d808c9683098419f4b3784c22cda59fc2cd077d2cf6325867e961f1f642174285850a064a4cbc997161d2cee2ea86ca96730c8c4a64b3782a6023259ac20904952c3e57885f9161d2cce2a98704835706ac1a04b318c022c8a597c705165b2a9442d4b2b83be050a594c25103f6094a55cc5210b01206655c8818964f0d6c1af8916964b0b5c1098252964713d436a4b2181ba2c2a545ca8b06012c7e106824e963b083c58dc2d704a52c663428b17906e2c563a8884d0d952c4e119824e96232bc4213842907c2127a587c43108de11c41f98422961b0ff42694b0b8456005a584c6dd0dd92c1e25a86a90dd92c16114824a96071acc4c64b01802e2bfe1e983d5084d2bf63aa885295f708bc18a4af9802e2bde115831495eb204c432474f8e9e212c3654af3859a08bc1284af188de11c421447878eae1e1a577c2cd01192bb63a7880d0b012bae214842708a20fca556c52315592ba63a8880e95cf12842594ae58c6a0b6c24887370d492b8e1fe842895c30ff42e7477f90b21dfa556c581155a1fb256fcadf05a60b5c4c44adf92060b844894add89d603840a04adb8a4612da56cca5d10952b5e107890e9337266c00b4ad5892210a2569c4f509d627ea443c95f110e005a568c98503d6283a567c4f103d6050a566c7510fde12da565c2e113092b261708250958f1afc562c6c513f92b0e27a84e314112b0617086a2957f1c0455ecaa510152aee0d98162957321ac4194ab787361c1255ac081085e1d9c42c87d89567204c4084ab18afa2abe42e8aad90be2032555ca6510692aa65528832903b213c40e4aa782160c62552c86b10d12a8e427886e9543213c4264a9f8bc6172a54eca6110911d662a987590fee12fa54dc5530af92a6611985ce952f21bc54ac84f0ff52a4e2a0853508852a463ab87a8951f1ac4376883f151b21ac42d4a8b94ce1e9a544c6c3065a2492543c52d0dd92a161008252950707a40464a81907e1ac253fc4a10a5a12c253ec2e103ae0f1a027c081009e1d9442b875a94f7054c1a04a798f9a1d36040874d0edd29de294857c94eb04240614a7383fa08e2538c1db03da0232537c3d7096529b635a89c294d713944df4a6994ae2182533c7550fe5299642f885c94c71b144de4a6190d620623d5c86b0f55297e2f982e304a6029c352474780061d163a387448f771d5c3dd4a5d90be1fb252dc003085e1d1442387da94b311042a44a578ea21e9252ac6dd0dd5294e001874d0e95294642e8a4f90be212a3d1c85f0f452936330870a9497179c1198250887f10fc00b4223844619342de4a4988fa149c2c04a478a2e153c2be4a4592a6175c4aa4a439422175c5094a41943628fe2eb8a1c947b0c7c51dc327126d28e618f83251169) (ReplayFast.packedGroup 6 0x17542eb88b717be233a18ec10106391ece28883690c421bcc430884f0fde061425581eb09e21ecc4cb84a1096203145eac0610289265e28883690c421bcc0f584f1132e2b8c43387bd0f5209c437382f7141a267c36b8061028a050c05e8c2f0e1e03f4019803117aa11dc2c984530c820f1c1598ba10baa16c45014c2f80c213c40f58143028a02f4062899f031205f4073801706462534115834112ca1f94100824f0bf2280a4cbc6e7086210e42a48061132e30ae073814495c7010c0208ace8f6714441b486210de6217442f883510b621ac434818505ee0c8c0308acf022607ac27881450c421b9c4ad8883128e1b5c61587010e06069c3d986810d061754522847715c51ece13882b3057a0ad41df808103121dac1c7882d066e1ecc1d24c2b8c8a192c4a985ed1751308e1b988dc98330f4c1ea8420830b06141978369184630ac60c88bb10ee231438685890ad60f1c610c2df15dd306661081eb16ee0f1c166870d0b0a160c60c4c21984230b62c4870c984325dc4458b0b0a2230846164b0b80aa0c6418b810b161530b60a28143018a04040898981094212c43f5886b0fee12fc2a6870c9857144438f872313121884379885d10be212c613cc270d9530a60898142984f175c612cb97130d308e0c28c230e4619f2611c18514b20cbc5f981850cfa07ac60a82df059a3064610c5830e19307e1fb8c1d89421b2c2608c1b96f6212260cc5a308e615ac04680430082050a60bca51177530560f583c697f3016c0574a598b0a1c32387c43714b10aa62ed8986830b0cbc1b4851109561b9c2e282a9030a1c3c45d867d059f17cc445897d059e2fe44268c0f109e0f5c43086f30c2e16c418c8b7f841a08645bf4bf98be62fd64458b97130e1b2c2ed897900c21f5c5948219154e005a167c2e3059e2fe2387c6e709561c3c5fa4c1188ea11bc3514bf58e422fba5f9c323116d1c3e390854703c607540ef8877118a0b840468bf50cc218cc2a285090e1d061615486e70956151c4c2872105c20f1c0c283c085531444154898906d21884379885d10be212c36585d7130e1d461918b97127d0aa6288832f06d20aa446886210de6217442f884b064622dc18b8233119e16b62eb86ca8ae7128436588c90bae17744678bf311810aa637384ab04e2301c288854703be15cc10085ad0ea230442d884590a8a110421c85090e262e5c33382a9055e0932609c373068130461b485d50e9e2eec379862112da0dcc18b8243077d1d461b48c1106461d42608c5ad040216c41eb836906460bfc4aa84b70c422bd63f98af50de5303e426884b109e217c43087ed181b1bb435484ae8b5b08041b4873f0de61d3c2d68a1d0baa29042ee82331386018412745738a220da42b985ad0e7e1bcc42e885f10961b2c5ffcb9714812c4616f808c92831284260473f8c4228722d6c32312a115ce28883690ae60c8c37384ab0a8e077c2e28bff110625044a38949110a25543a886210de6216c42e886110d6217c42787f7101a212c3f78c0d0b6630042d6820d0432005c06e8b1107ae1b2c2ee894500c204f40808109021a02344a6808f09422d4c2608bab0aaa0fd41fd84250f8e11dc42b873f0b01303652286ca97ff15cc2d68bfd8dce12ac2e28319062e010c08581fb17f91cfe3c5873e8b8b10cc21e85448b5b14441b483230dce12ac1388c070b5a10c421a843708b216c42e287510632044c08785748ea3175460645ad8a220da419186e70956151c0ef8271180e1514220843d087214242e283d70ea203141eb86c9095616b45888319062e1c4c02181130216043c157808d0cce08d400b805107d213dc0a24b11910a255431086f310ba218442f884f10961fbc25784a10d9625342ee8a4517fe251403084e307fa2c422e2c5b10baa1714606c95518171884604c6f30e9f1d3c42e45c5862e1c4c15785c50ccd301e22f864108821512602cafb063a04f4022823300b6277c046454b83be043c18e854b027a09040c083be980711fc3434c01846219942e54bff85be016c09e8253165204345fec219002d15ce19789830ae6232a5fac08d0cc21a7435085f108a6126a2b9cbf513b2226c5fe8323129d152e0db813f027a15cc03084f68a8f152c21a854697fb2ddc5fdc317045e2fe60468bf7821e0c625fac5110e420c8c4a7836914261884379885d10be212c5cb8a430d952fce11985e097e308cc18d4bef85c20f1a5f6c54d09a12fae2508b8a97d31abc17c84b297cf18541364be38412098c1454bdd841208b413181fe97b308c432f85ca8fcb0bac1a983008faf0cbc129806111751f063e087bf10b2215c3f287d7091210bc04b85150af92d8e253854f0979204636b87048fe301c40ee81948f87211c3e1473f81a6035c0e6467b8fe2260c4c486e7130a1ad436086c313161cfc4bf891f0cf620443658323065e17542ee85d7127e22ec4bc8987163308cc527c06104a12046290884d109e203c5f1467d864624fa33dc9850d8225fc29086c3123e25ec4ba847f08fa19f4425885f16c619ec3388bdc8cfb11fc4c286b513161b2c33a867d17b91fc64c189890dce25ec4ba82b3130a1ad436086c313161cfc4bf891f094214843f88bd9102215ec23f847d17ba19d433886cb149e2d8a408c80b102221ac40987f710a612f436583f50baa175c2e489868fe3)) (q (ReplayFast.packedGroup 6 0x1f161b883c4890f257c54988de889b059c2a4442d821a13420c5c2130b6106161978185090e062c33e8511030a0cbc243818b131e0da436b86ed10c2213c3f78c0711762dfc4bc85ff10ce1ef43cd885d10be212c42d886b107e2f0425884af01b2033417f8985184a1b5c35888bb12f625d44bb888906d216a4001874b0f6e1f143f083dd085a11345a382b317e92f06030897d09422604271811309a22f040a14b7f86d21b5c376885d10be212c36588d78bb630920c5c18b16fe235a5f9c4a109612f7e062813e96ff0da4595c2e10a221b5c3768861109e1fbc43387bd0f52217442f884b09561b9c3658323180e2f7c4dd88c1111a25144cb8b7f132622342ea8b2904a6080459589c297bf144436b86ed10c2213c3f78c0710ba217c42586cb0baa0c8c17088670f7a1ea436484ab0dce176c5ef8943110a252445b895112a6265c5f982511652094c118820104320c0400b80c501ae051409e88dd0212043404684f7092e1cdc29a8a4497e7015402d86e70956265c4a488851286144436b86ed10ce1ef43d4885b10d621a45f9823d046208b40468017021211641f88c2f0b62142c5fe86170186253406284a11749116622c845f0b6130be22183f10c4e16c25fec50b0a12030c09d84d097e7015402d8949110a250c170824d0b9e172c100820d07fe191432f8301002e0434380808d01ae15345f988dc97bf0b845ef88bf10ee231446788cd0466292c12685cf004e08341ff8b93002d2f7e17084ab0dce265c5fe8bde980f1abc17c84b097fb010402d8bfd04662fec2e8c47508e217425fec05b0082277c5fd4bdf94962ca412988a31356286c1008b2b84320c0400b80c5082d235e0c5836911ae2734191895b0dce12ac4cb851105c22f7c5258a2b0bb61b2c426884b109e217c43087ed0dda2eec35489730962035c59583be97bf22bc4f78b7f80b62fea595c37311f5062e255818b06d21444373884d10aa213c3de88610f522d1437686d7136e22bc46b8a23132e17c403082e11652094c10082190602005c19180c512b6105e085813c831709c4595818b09221cdc4628877117e1b9c17b85ff05c21a8c52285350a160f1c1e08a71071e0ab41a3418b8a220da459588d70dae1bb442e885f101a216c43588690fee231443b86c909561b9c2a388cb06461b2c45b85d505c22dfc5cb88cf082e13ec5fe8bdf03152ff60ea811917e70efc0c081b683170b842a3808d03c612540c544178baa232c462887711ae12ac20b88c90942154c38085b90979105e2a3841717e6078c0ea808d17bf2f7c5794417892a13442668119082e2bcc0464bf385c2151c268811903170efc0c58bdf15e602bc0464bdf80be2ed65df808c96ff14442a685090e0215ec2a2864508ee117c34f4b2b86d21d62522c6a30d4a117c30884428eb312ac3ac86cb06461b9c4cb85d50f82151c2e2806105c209445948253008a2ed4271894d1406086400b8a438216037409e47c18e6e2fba3acc6cb00c21d62305c6d70aa61c042bd860b088a1f041ee475989421b9c25589970a221d64567813d0a8e03140c4817d09621fcc40988650dda2eec36b834112e5265e0ef81eb0a8d1d662ea851109561b9c17b82e10eb2094c2a384f1028a02f43f3c03101f91d6602181010baa128419182e11652094c3f38a4b1286256c5da86d709e21bb44a7875910b51f9e08084a10646265c36b86ed10b621ac3fb8b530fce13024cbc043136e256c08580170432288a3f3c4a10dae154c376885b10c221ac427883f0fde12c406282f9028a1ac427885b71421121e0c2832f06d2144425586e7090e26244688a310dae1bb442d885d10c221ac42f884f0fee20fc42587ef0cea271c3f38a250d9601844cb8a07094212c406282f901ae1ac447a85b703be1304080813c932f0184191895509c6265c0898b2b0a8d265e19189550226018456747e786462e5c4aa46758d960c8c2ed8955172e2892243c3690a221884379885d10be212c24386750d961dbe2eb85dd138919d61b486210de6217442f884b0d960c8c2ee8b971289121e28883690c421bcc430884f0fde217442f884b101a216c4358869030a0cbc13884ab0dce121c2a385c5180e1dbc3f384a10d9612c425783230baa03141eb89970cea2e5c4ad46758dae154c38086750af5265e465889b1696283c4a780610b622dfc09e47e78a220cbc37384ab090e06142a3876f0fce01842f68997167208cc1278bfd1405265e27183fd17be151428484cc8fcf0c8c46488b704661784466476f86d21884379885d10be212c3b786cb0fce175c46747e786d21884379885d10be212c3f386cb03be175c4c347e786d21884379885d10be212c36583230bae2914502811309c61ece03081428edf0da431086f310c2213c3f7885d10be212c42d886b0fee128436584b11486175c0628987119e28ac0ef855300c204f43a8c101097d121e28883690c421bcc42e885f1096061419784870f661d442d689868ea30cbc0c284870f661d42243c579080a14441b486210de6217442f883510b621ac43488d710ea230c36b89971192121c5f988ce890f192c2eb87010e0619fc34081a701320ad4040876f0f6e20243f3855d085a121a5f9c5ed07fa173c1198bf297bf11642298420932f0da431086f310ba217c425885b10d61fdc25086cb0646) (ReplayFast.packedGroup 6 0x2f8c5d942818cfa222c4be897702f60a0447080d70c72260c18b831917f608ac0858497002e01bc5fc47458bb61b2a31cc88b12fa25dc18b831917f608ac089810b00b6260400b84a104222eac12987f315fa2cea16ec15506810b2e4358a80850b0b74165808c85030a14140462b800616ac3a587b7102d1716131833e85030df43a285c50c560a0419f462b86fa2cdc0c945c586fa01c43f8829101ba039c2e2428586fa18e4315844302b20a141a1474586fa0a4c038837d05260a3403a826104c6023400b815301ba29d2363c3d7095d165e06c8593829a000c3a28780859f10bc32a87d910b220a20c2caa5109105ee0c2817b065e0b3c45943bd80aa050a167c1850d8e05ec48182cf1206242443e82df17f50b3e16788d906d61b9c2558547121221f428883bd0e461cdc2c985970b1e246436b86ed10ba218442f884f10961fbc5a48bfb0a97016c5fc814508c200ac03f43bd89561b9c60c8997078d0b3e60c8bf50a960ef4484887d120a0b7c16682cf011a0374073810f15f1152e2a58c188eb31534266454b97ea144425586e7132e0efc1b9818912022eec42e885f1096152c39b858f028a018460b454b97ea144437384ab132e0efc1b989011776217442f884b03120d2443e89050d921d6448987390b5a2c2c2a58911180a0514119811304a217b427b4759823e1c8448c875916552fd65fa8c19865e22ca5fac4ab0dce265c1e383c3031221f448486e70956265c167c2df059a0234087813d02ff090418a417b8d8e05ec0bf82d3059d2b3e08c83188a930c5c1178a70890f117c2308290859f2b3c37384ab0a921c3c2a38c190df22fd46268487065e21744338861116221dc45c885f0f7a213c06b82eb10961ea43f783010402309c1e38a71045e0b3c1264c278dce12ac2a385110e6e2d225fac6e70956151c1b88bf498332b3c37384ab0a8e2ee43918c2d078d2fd61df859707812d2619788b111a2035c258857311992b3e37384ab0a921c3c2a38997077e0f1c1b887230b26163c243885d10be212c1e3873705ee12ac5fa86cb0baa305c0308c19159e10ac12980351691305e3658675172e1dba33ac675138d2fd602d8bf902860514037810b01f92ed651889cd15c717743a7417f97ae05fc363817b11161b9c255854914b30b545fd46a18cc21a820bfc6c702f6222c37384ab0a92151c19788bb02fe07a45fd417f8d8e05ec44586e7095615245fd86c70dce12ac0bd854711c20dac2a4870f02fd292e250865b97461bb20bfc88b12ee05fc18c8317021608ac00b806f17f2164c52c417f8a22263c36b86ed10ba217c425817f184e26220bfc05b010e292c3358497167602bc5da828904a505ee0bd817f05a6196a267c113099d2b7e0468a938086011418a465b870e07941df417f82f61b1c0c2851112ee25f4549817f15c6257432d8ade82ff05ec4be897715261b1c2888ae312ba05fc4c4865b982e309a0bfc6c702f60cbc45d81e112fa25dc5498ae312ba14440bf8bbb0312217442f884b0d96235c4bc84f117a905fe363817b12fa25dc549832f11762b8c4ae86dd0a222eec42d885d10d6217c434884b02fe263c38f865882ff25f44bb8a930c5607844458b3b176a191430a865b0e020a442a6807102fe023408781b6976b1a742c9869e95c70df457146598cb21c2a5baca510dd105ee0bd82d316e92de63a786e896eb05ec1c384ab0dce0cbc5bc8b7510ed2de60bd83870dce12ac5fa86c7077e078c0ea8bb4859f17543a7417b8dce12ac5fa86c70a22222c0bd82cf12ba2eec42e885f10960cbc45d85ad130e08cc5bc82c705aa2ff6046810f06352de6119898504261d8a167c88b0dce12ac5fa832f11762b9416a82ce95cb0df45a145c584c6005a167c37d0b8a01c40ee8be317f2114c2a2850b186905ee4c4888b0dce12ac2e286c70a2205ec4ae8353065e22ec16789848fc318d42d8417b97ea17141be8b43067e0d045fe82dd00e2098c5bc817b02aa1514149801708a6009c57246c7830a1b1c3f04c5180b604f2626c36b06a6237a623c163068130ce2f986a48d8f2dfc61986c70a2212ac373867d132e0c8c4a28c4d127a0bac1a98bbb10ba219c430885f0f7a213c42587a90fde314446e80d7060212dc100874f07ae17542ee8c4712a131464a28c51070e314e16983c898a31cdc4aa8c4f8bba1b2a626c6e70956265c625c371188931262ad85591569311e2d8863512a9311616983be988715ec20384bc8f1702040e6876510ae1e2a620c63503151b1e0c2867d18661b1c5bf4ae384ca0cfa363c7e10dce12ac36384f1132e0bdc57182d300c2051456780bd187e1c3c07e8009042200ac129824b0bf217b411c82ab051e117c31f4c3f85a630f61c383be9877294437644878a222eec243897306d630e636b86ec8a9310c421c8548986f040409f4c3396fe06143f0867d05a630ca61acbb3031930ce33e86e70956151c1c38b75932e0efa416cb7501011dae416876a8d8f1b1c5bf4bc184c20d0a363c4ab0d8e2f02618c55310212cde59b8290985f0f5c23b83f508492ff6285834097eb10c421c854497831b9c4cb854705c20efc1c387e08d8f1b1c3f04a4598322912572c0af08c201c42a446c785ee1b9c25586c90bfe2b943634b7f86460cbc45b43f387a60fca5a3cc1907e610aa3f0c32311fd))) (q (q (ReplayFast.packedGroup 6 0x221441f483b911620ea41cc8811071209e449899a904b225c413481f9146209240bc87b103d205644f8816902722bc40a480790fa204a3ebc88d100d1ede23887d68cd7223c3db43d5808e0f52221c0450cd5100e238840287ff11c41ff440188e210021fdc46907f50fe623483f887f70f341fd43f9879a0fe200ac0150885002e00584428027004c2214017935a005a423c9a3002d21164d98016908722fc00b48419362005a41fc943002d20ee4bb80169073248c00b4827933e005a412c9ab002d207e4728016902f269c00b4815936e005a409c905002d201e4c980168f6f265400b443d887a005a1eac3d5002d10ce219801687a70f4c00b47998f6e1e623c8c7b70f211de63db87788ec31edc3b0442f900e10ba040c80701011e1640387848f97201c3e545ab908e16aa3d6c8470f591dd642387748f93211c3e444a990b212a23e3c859161d1d0e42c87428ee321643b8476590ae1d923dec8570f8d06a63de81a88f371ef43cd4793909e1e4a0fcc84f03f11f4642787d08f13217c3c440239026008a3ffc8130ffd1f5640987d48edb20ec3b647e9907620e23efc83b103d1f4e41d87d28d632114358479390861ac23c4c8410d61183e412860e8edb209c30745ab902a16aa3b4c8170b5512a63f484a8885f1f7c21741f98f2607e20d4c789035102063b680808ecb1d9404047538ed20202011c75300451fde6088a4480d7119c03542cf88da0b3a3f7c3d11759013e57f8aea807300e4027418b8bc6062a3f6c4eb16d11f5e1ea8b5a844b17cc592403d807a0892082c03b0209089e01e822689530f3c25445ab87a216aa244c46709110f761e583dc8cab11b432a456188d615822aec46b0ab9157e235855e87bf0f2c1ef404d807201321fdc03f07f50fe601f83f8820f00ec08347b18bce2f623d4c47516c919d62398b7287e30f4c1f840638082018a24ec46f0939126e237849a893f11bc24f449988de126208dc04302350476021811c8cd70aac539466788ea199a11cc045047115de239857687df0f4c1f7466988ea19a22bac4730ae9100e1ea840287ff0f541ff460988ea19aa200c3d5080115ce1568be68273010409c41f388e62d52096c12d0fae265c0f942078e420f1a0f9c32f189a07cc29680d7040e1e5436585d50c1222e45dd886710c21ef442787a90fde1f9425884b704020f5c46685730fc22342304cc4d0c120f1c39087b08c1331343ca86cb0baa081c30486d70dda219c43087bd109e1ea43f78c07096e0c041eb82010fda1f84603830104021b2c2ea8919049a0184119876f0ce91fb6430884f0fde1b2c43387bd0f52301c18089dd040212c425085d51232093402d822f011a2b3c50147b18f2a1b2c2ea82070f622eec43388610f7a213c3d487ef0fca24641008061049a08cc3b789ad16151ec62ea895f1616094c10989688f2b2134425884f10be21843f6860b974e1bb2304cc4d12e62eec42e886710c2217c3de884f10961ea43f787e5096e08043a783d70baa288c48c85b100c218d45da420786462dfc49e8bbb10ba219c430885f0f7a213c42587a90fde1f9425b82010e9e0f5c2ea8951123216c40308635128a17744aa41f3865e0c8c62688df1162237417586dd03e62eec42d885d10c221ac42f884f0fee20fc434880d10961fbc30488fb0f2a036430588f5040e084c478460b91d2238c3368a7511de182c5c488ec8c1712842a986b1095e310c30547959776217442f884b0d961754430884f0fde219c3de87a90fca12dc10083d7040e23c42d8863511e918261e3872111ea16b45cb88f283e71b7417588e911c621e413885210a3214ac4778a5911f629d447a88f104262e2447684a1040e2124435883f0d6207cc06c80cd175a23cc119876283e721543de87a90dba0bac0f987e4840f1b2c2d685d511e608cc12641f389422124426884b10d6213c42f883f10c21fb43588b5903e618243ca87b1100e1f7a0f9c4a115ce1ac401081f3040d1d2e3a586ca94eb1cdc1e34a598e460f1a4cbc12d06e20efa48cc6cb180e175454283009227128408184be91af0ff45d7476b8ed60202001c00316be1dca3d8c5190f6120b641683a48fe7277c2f185c88e871d0c00147d980a6092a3ebcc3d02591ec6295842e8e97192c4268aa30e0518e60d28810895b153438942a990d61ec2096c12d0cfa222c4be832f14b222ea096c12d17ad0a0608b8318825b04b44ae867d05520a04445897d169607740e98521011a2eec117885d10be212c36585d511ae09440308978855304b44ae867d05520a06470852d01ae2eec43387bd0f521f9410082810e9d0aa6096895d06a61b74175867d12f625d444482a90d962124426885510d6213c3de87b1107e21843d486ed0dd614ac28c863901b2033425686b1175a309231cc617025a25741a986dd05d619f4445897702f61f9410087d70e9601c402d86391642092a3ebc07501ce18e23a5c88b12fa2fea31cc18f170e0a3a154c28104262612140c5d5049a1f5c11982a912f104b633e888b12fa0a0431c88e106d625f4445863911c214b44bb8bfb06320c5c04e80a3021604b41158017042200dc12983d70baa303c365463986fa07745a142818cfa0a044c4863911c214b406b8319062e044c1198981130e128456c85ac8c73222c4be897702f60df457280710fe2) (ReplayFast.packedGroup 6 0x934052824e9a170cac4c1435186a2342418087a714ae299c4308bcd13fa282c2918bf29a13035c06788c69a0f07142a983651a0534160e28d038dae34062948ab099ff0dac1ae898c97971b5c5e54cfd843208341ea85ce81ff0fdc2a980ff0d4e1ab44cd4cfb93ce18dc314889299f311c423984d48a1f02fc2874cf7974e1ba267ac7210781145e28b85510af933ce085831a99e311fc2bd4bfd85be0b345fe4cef8e2e1c32676c32f117133ae087814299d305140d68140852f0a6c14b85bc99cf08cc5be4ce5991e0cb44b740c981921d0a66fc1e319bd338e170824c99c3195c2e54cdf83aa023266ec191031a118403e4cdb86d21b0c48e4cd98c6a084c0c58293005e1b0422e83f099af077c1e447a98e160f0c1e08bc30f5133565da84bc99a7017c2124a9d953a1702576caed0de5334636c861d0dd5333e166871d078619d43864ccd8e6a07941e44ccb8e6a1b52664c8030abd07260e485210af92af63828abd0af9331e28c8ab4906f20dc20a4a73932a192c5394cc5954a3152661cb2d132932c636d8b6319621bb2660c5fd0e661b5265fc5150db61bb265ec5251977187c3794cb98dda1bac22785150fb532de0dc83be95571b5c3748aab167932d60da811c996703140248144996329943fc4c578a9a315a644c1d519112a662f58a98995f1c34656c4c7063132ae2fe86d4995303140a24ca7894e156432583f7133532961ca8397156921ee30c8ca4856f0adc43d8ab5194b1b64375464f8c9e192455a4bbd894214845de4ca38942034c5d54ab195621bb2557caaf0dd900960128031049d32860148035049d327e2fb82130499327623f85d91679326e0e08a76993308842e0481d903a203240cc5d907ee193440c4c978166041264ac5d907ee104a649cab3188612ba648c6e9155e15ea647c6b512d1323629086f299170b5c1264c89973e0f02643c11709a60c6c1198400990b265435385ba8cef19dc41086df0e05320e20184e1080132060a18c7f828a02f408e4c7d88fe15fa63ac6df18e931ee25084bc98f304040a14c778c96265438386df12bd31d63708ab498e71ab42dd48e58dc21c02410c48511c9206640c8684903b29742584819903216ea07fc5bb104220743ff886f097a1aa462a40fb81f6001c07f4aef98e60f0c0ea8aef078131ce0f182df079131c62918c6f894212c425e8c6d94ba1fe2635c7ff104131a610a820b110d319e10a843e98af315c3844c65842e0c1a377c6ef15561a0a631c347067e0dcc0b14c618f26218262fc35f069a247262ec1b902892dbe068852d17462f625b6c2af0e1529e615581fd04d915261718b6c87f315241e3426b94f20fe211bc317063208dc5b741ff84d607fa46fc38311bd316e5ac8c5995561a0262bc6450b7531562a98700989b1bac555867e987b12dc54083d915692b36068852d159a2f6261ac2db07020f22616c38107852afe55f857a984f128429086e910b621844328b7b0eaa2acc258812101a624ea612c90d070e23ba60cc8db070e23f260bc521159a1ba2607c485038e2ae2603c47f03822ae2090c5210942154c5d584bf024215f2602ca650dd92b36566886097eb21843aa84ae97cf19143804be3894a12ca0ccc199034a15f25ecc6dd06b22a1a5ebc6510b752ed635685be95cb1f1c59b8ae515692ece1a68353123d2ebe1cd8702975b1dfc0a64b878c921c0a5b9c3bf159e2e7a46cc383070223625b4c8ef01c603cc4234b658a56187c3744b5f88ce11ac2bd4b5b879e0f2c2574a6f818a29ba5abc6c314412d564f580150016004c422484f93a2213a4a1c9430c6218ec4f180150016004c00b4943943a277431b80150016250a5a4c9350c6224c25a1c2210b792cde1d183a10ecd2cae0e18580964b038c07988428a27144c2be4b218f860f7228fc47d0a3e15ea225c4b1089612ca0b6c16d09612bfe57f855c961f0f3c1e584b2961724ec38b891e95ff128c28084b095fb154c496419b833606743824af988da11ac3804aeb879e0f441654a758dc6155c53a4ae78dc60e74572c64f0e052b660ba84b700ca0f5c01b4aa984360c1a41ec83d0d092a8e405857c952f1534542c64b0e012a062518513096129d61cf8704828f051c2a6850e94e72aa4340484f8016213a522c4c9063524164be8904936f0e541cb875293671b8c1c88b32923324a448c49b18c22199a4d6c949002a002c009883e935729744d3483d956620f24d3c0d10a4612c24d1c6e31665267e371899493371c0454b84bc932f120423c895e932b192c38149938ea61f241fd48378fa220da2f7c5ef0d3925de016819492e71aec50f48938016224a4afc5510aae2ad24a1c0131029248e25284b08e2b1ca438a898e92330054009800b1071241600a8013001620ea474c02d1081239623e8ab491c72a94381484f802a213a45fc54d0af9225e402855c9127005400988408e4f1ca43938982911f12dc2c083d708ee10aa446c6b30d7224e243ec1b10182047243dc2b70c322ad243cc263041208ac0ff485d81c2042c42e813d15f6016c0464877817e0d02435c05d092a02ba434c2ed05de1d1a42fc053015d0b261b882c905b2215a42ec10910b3056c0614857811a054c1a1484f8026209a426c6dd16ad005e4528016908f226c4234845915a2112421c877108521064548840907f)) (q (ReplayFast.packedGroup 6 0x2ac2091c5210245072635c81c8824715f4405880d16f629745a9812317e50bbe4c282bb121d072668681c91a46107c6a3832b05de1e1635a898485df351c6b2871506561adc39a8d6b1ae60bbc069867285df35dc35b820105de1f9452b886117761484339c6b513e90bbe10082b31aee1adc184860109d2323c18b823d045e0bbc1d28d7515e2138433943a58d6a23c2177c64b0dae0704294836b0dda216c4338aa515221e1c4ca8701060205c414c81a70aa20bbc0a783a50f0a1ed26bbc6b5141d35d61b98cdf077d35ce18b82331ae31ad450d4d6f8d5e34aa6b6c7e506a6344a6b5c71d179d1c561958d6b0e2a263438e8a369ad70cac6ac86b7168a1ca439a83511ace2e5c5144d678c960c5c18c81fb1ace35a642282191441359e08081170182282c2a984a116a61fe454a8a5d10de269c62a88f90dc6304c64747258e4a1ccc3948a2e8e4b2624392898c9acb351c1958d5d8d6a35726b0c7310e6a26226aec9850e662872696ca250e66261a695cd130601345e6368b529a1f26043998a069a1b348c662c6b91a91320e30084270842017c6954b4592fe1ca44fe47278736267a1a8c727142d07266918351039235845a282b307812d161c18d48922724bc190894e89d3010402282508393354c37386010daa138427784e91a46107c15986b50d72244c6478b451a8a07244c18d0f12fe247c2908ca309421fac3aa8b7b101e34b44c78553198a0eb623b857a83930eb4195892b125e35745cd83190e1a04042a681c910162dec5a94afd8466320a489cd530c021b5427486b90d6a13bc691841f040227d435a893101a60d4c3f28a0f0a42344a1a8cd530c021b5427084ef09d2348c20f82010566244c35a86b906a228044f9892f11de128419580d30a5a260c2588b450fea323c54887e486a31ae436a84e109d208041598afd06a2323c5a28d450942344469243518daa13a435c84e11a1a1b9c250892d06a223b2686c6e71a4a0d444754afd84022bf44fa4b458d720c5c18c83c7078207ec0d6811b06e2001c10f4afd8d722bf468688ed0fd62dec69688fb0aa61d463a8831895fb148435c82b301a2269c3f587f50eaa2dec5488861101e2bf45a28d170d560c044968d2d12752d161a4836506d60f0448f4afd8dae1bb464d836b15f9244e48988dd0d72180436a84ef129e354c274894b1a4613844a684a1134e1d5443087f515220344290841f0402246c1b58b450601244e30086d509c213bc2748d2306421ae4495892d125e236c25089a70fd62dec489854d0aa61c3449d4d638dae154c0e0852906da2ac26b0c6b91a4d26ae4d587f89aa71acc6a7c6b5144134f618b83c7045e337a696c70d063215343a84c27966e1d9c2ab8704903b20742be4a398aa62dec5528b53061e2cca367c6170d4919ee51c88b6883f348c30082b304a6016412680451a3a1adc33d86b30d721b3c36a84ef09c2107c6968d511a7a24d46928929125a24bc35286a30c2e0abc0d7893b0dae309a69ec045064234f460886a31aa60abc6a7894f129606bc662895a9a7b278c6a989549a2b262419589348d9f1ad435c86b700b2011430086cf1ac23454693822b045e34a469e4b9b973624ea662c6d70df2309c30b869f1946191466287ea9ac3011439989e3126a0c844aa822b045e34a400b4d5f93061ccc5094d5d8dae154c2908b33157a21b40938a5d17e5356e4bf873313f119ee33d8d569ab31acc446832b1319355e35c8d558d6a352e498832b130935164c0832b125919ee33d86010566094c02c824d1a3a352c35c8d449a971acc35c8d509a8b1adc30082b3049a34746a586d509de138435a89310ce635146a9c045045e02345e183c68ce727644e8867313a9354602289eb12720c844ac822b045e34a44224d4b8c020acc129824d1a3a352c1158d489a9f2534190892c9a9b254419089309a971cd433686b700b201143008d4b10720f54413884707a610cc339849f104a13842104d4b9a8235266a28d478d6a24c26a2c3211a871ad44a846738dae1be46518c270fd619cc6624d41808a08bc6948d3f8d6a277233dc66d0c020acc1298059009209340228d1d0cf634fc4f786b912760c844ad822b045e34a44094d3f8c020acc1298059049a347438e86b91a5934ee1c683069a5b34b4494832b12f934b6693822f008a34ec0464d279a4e34b449f4d278656349a69ec839065620ea69dc22b1a760c6408a883a9a7701141958d27045608bc41c8d299a52023233dc0450c021b5435c84e909de1384359867b16da34e404681af1a1e0cac693822b0632045441c4d3988ea11cc38441af811a0f1c0d7870c8cf71acc49d89ff1432283451b832b01a60c84651867b12b61fd418c8757078e04040dc812a8ef71dec0954d3792aa0c8449a4d358d4a1a8c15786110c1134ce29481c1156134c6178839b062534be1a48b589a5b247c19088ba9a57332c399849e9a2b10c423784711a2a1082694c1150631349e51c891a9a4b1adc35c892a9a471ad44664d218c02347e0308252896b0f3c1e584b49a3b180468dc05f04a534660d8811a8b8f171c20048e38dae192c5ac8c5b10b60eb44714d178a421bb268ac02907e52e8e18086af17462d12689c7a714ae299c430860a9a230cac4bf4d0f930219ec4c6435185d60d42686c8ed116223ac65188da814b) (ReplayFast.packedGroup 6 0x1b443d68aae95bf2bcc11782cd15be009c1264af181fe280a452c52906d62292576c04707fd2b7e043806315e52abe567808c95331acc4e54a75823e048c5364a7185be014c1294a459a9226ae4d58321065e255a4d5c9370652246a07fc5d90c9603fa4cfcb2d133d1a4e11685ca8b9b08cc2e6869304992296557858091430d94680467b8dae1c0a2c5c11709a9120624081cb0b0113e6240857e89931ae426444e9953208cc0238a4507fd1326693867b117506be35a86b9035e352c46643f98dae1c020d7c0f302461ae435a81af1a9a348a0d7c5fd05c213a43998c1107f21adc2fe82e109d21ccc60886d509f206bc2c584c902322a641e383171a6a08bc055808c8b170c6c57e84d4835f17f43998cad0da903ce35a8d2301e6162c45086b502461ae453a85fd05c2293436a84e90d6e34e40d784c509f226ac45286a5195e29c411c824d04a20a1c013821e94e32ca405183c6914b0b8405582068b171ae45768adf1a4622845388d37114a278c5df831707f2162c12186d494e317f41708a4d09d234e453883c695db355c69140f38d72352a071c8f101e6038a574c4c10ffe1ac2307c64704b6183a2c5c70d08e6162c2b58b1114b12b7e3368a75914234e435c86b71a461ad4091889f1a9624c41908951177e1c2c38687dd06320c5c0da8233011a199c16f843708820f1c1fc8d3d07de15d404e80a301f6131c08b86d5087e08fc01b470991da0e1c48544c595d219741ff84c50e1126ae6678cf491432284691491794ba299460648ad88fe22b2450c6b9114122b60e0852915d9228638e8d54911b1a9c35485bf18d613023d6c2d500a61386108825286a302f418c41c9976a1302095cd0b125d048e3598d0d0256348c35c86010e2a0cac091888d06a2072436a84e10f5922365cd8d73143107261a8871d1305048e691812b0d72180409186d50d6a2f3c38e8d4a824704ac5e784e11a461c541958d0d0d6e1ae4446871d0e3234444c68d4501a6328c290875510c22eec64783191a320d041a48123177a15340e4488d89c215e468687ad8c021ad435b870d1a722a4c18b83190e162db411981b5011a100c08d857500be001c21a844107e6199c24a842486a313bc38d86d483931b743898c8f062e0c64119822f1a32199c30a8346825704ac36b888d02561b5c691832b06420d4435b87ad03922c0c6b986b3142d1eb635989fc86a304ac36b87ac8393348c09586d70dc6323c0e486a91ab21acc18c88ad13d6282c0808d850aa62d4c4d588f883930c84195860109c21adc36a86b31ab21ccc5a289591ae60d4456781c88257348c0958cc48f5b1acc4ac47158d72351a199c05907d21092095c6b91a4604ac6aa426b9ade196a095cd8b1996348c35c86010d661ccc09586ef04d613a445083331af21c543d68317042608243778601047a3634270828116011eb630084e9049a34741158d41104a0f5421983d314e91c56359873311420ccc3d6871486671ccc30086b31b220ccc12647158c021acc39988a109d214846bc86ed10c21d5448b80d30e2a12dc10083d7049a34741158d41104a0f542198a7589c2320a48bc3170d6a08ac10f88391a3a3502450c60100b23604129820104220ccc3d689310e2b0bac6c4433392721c54517426b8e661acc1d382d305be0b34199826b069f1eb449c834f122d1eb61a9835711f90cce16682df0c021acc2bc83331af20c5c18c8045045609043d6811713aa34a23d6c3d508660f4c24f84248667354418b426b8d6e001413589eb011a2b3c35a8d8e84d718043648d5d0a421bb44328ab316be216c5528a611af201641848405181e22843258a7515ce0ccc17580d31b12196c10086ad049e08842e1803f04d50cce43f83330f5a1d4a450c059003222844998b6b1259228629086ed10ca2acc6078b5f10c21d545ad885b154a0bac0698d890cb60804252824f14ea2b9c11988a112221d4c10187468eaf18845ac46ef8d6e19ca095cc8f062e362c39986010d6e332c69186b90256138435a8acf0eae1bbc4fa4757845e0b7c1208af115bd1bbe0e48317045e011449889dd1b0a02344788d1d06d6345c10086af1b11072618b822f0466011435989eb145e28a40468d6705be3472095c31902020c5c11980451b16180435983a70d6e332c69186b90392100c6c9834907720dcc1b88d33025628846c08d90825714846bc86ed125a343c502890b11da219c069864b0c4207043ab8c170dde04ac1eb847700921092699c9fd13e223ac2a98d329b27364c18c4d918e661acc49c8a2f1aa21c5468e4d8b8d6e332c69186b90c021b5435a84e10d6636446478319144227d449880d31b160d246c9c3411a33030468c4d119a2224aa6c8c6010d661b5427086b50d6e332c69186b91b1f27d45108d8d92620d4c0698d8b977a280a6c4c0d30a4234aa6c3ccfd049d332e69186b9199635da6c2c37306320c5c1178d7505be02340d88340999718042778ccb1aa9360e1ca86530e05360602c8d7f8432094a6bec455093d0bee29082fb05fe1bcc3d28baa903b0714291881c9af714842a986d710c2203c43786e90af619c462a4d738c0235ca6bcc553024535ce2778cca93470e6c4d14d658c8a1a0a57ac0d10a5a2bd42584d1781a21ed6296865a81c7205407188f0824712840918127024a345c5d5441f875e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c2ed83270b99338e688825293bf242421d84310e5a190c694872113de1cb44f586950d32185c238846f06d22d644308aa1065e23144ef8061084a16bc67149df9a660c8c4ef82331291338e19788c508e2094c0308d33064617364ef85cd129130464f18ce312fa30444ee4ce38ba2279c69a89dc8ba3174435989ea8ba310ec21886e70d6a190a21cc9e3087210ec21886431a52242421d84310c86174435a89e68ba327ac2e88943865a25f22e8c5f30ba2277c30b82e118221ccc39089e713de338c494836916b22184550894299c717cc10b8ce2928711c4237824d1a66085c2d7842500c2349c4944439887210ec4a14d35865a34a2608c5f305c23042699c745137534a636189289a4f0cbc4624d1d865a24a2688c061066223122e8c5e70ba1343e31a89dc9a1b1aec4ee4af194362bc45074d0b86e62bba680c9f501a6233267ec17b12fd33de1af81a2846b08d418b4cdb90da1c0a001c0d9019a000c64b4cd986fa1712667ca31186228ba665c983131225e44c780ff130d33164c7871b130532be51a8a150e3e28b2063c0c7124519c637085510e0219c42bd4cad8d7e256212fc25f0515329e35184550d39328e2908b78994305640c94c8f8a4212da644cc6512a1314e6298c879886246a151c70505461c02641c215107d314e6298c7385c20efa629c2f703be22dc62987331355318e52e8a6519ed314e442894903aa2d9c1e04c499a86255a621c6c312a130f60ac83408eef1afc48d41078ed61ddc0834c1994460e4c4a844e989d21b5260bc52d149521761be83408e6313cc39846778c260d1a233c4670ced1f26006885c857f0b5c66c41a38a421b5c376885b154a31545bd84a10aa612f44308755095e21945598c4316660a8c5a981a308da00ec2be857b012e1d4c3e483fb088a1d943f1864b09110ade15f82b695cb2be457244b5896a30f24cbc46b132d193e236864e9043119c4104c0f88d631224afc46b12bd30360068d2897d71b84653485786e6215a5e6c5e319f92ed61ac8bcc97270d5c66d41c785aa071a199c5f906652db62fc8d80949b1c8452644c9823e1322592cd611abd236646c8c18912703a459247b793ce224a023c0470f6d100e02384028803011c200496f991e25ba1a2c26506892dae23f85d908191cc62fe87310da92d7e2fb86d4823b021402d811d02852d16250852d17492bc657889c294eb114424e4a45868e06c463144cb8996131c21148a58bb20fdc1ff45c7812e025434143ff96f6298463984c0824f0d241b483bf05a62452092ca4514ea0494195832f131622a44f38a1f024e25bc1ff87dd063236145df811711ee21040e08219165a272423f86bb14661b5c45243ff948a29d4092832f024e25bc195898b143e22a42bc866d0df228241ff8553172e289c201864b0b8e21b41fc8b3d8d7628ca2e3c5f91412297459e8b6b041a08644208b4505be017c21280ab077e0f1c1ba8738824f29d4092832f148a287c454832b131615e4336811f0dc6171c0938a0907fe17e45cb8a2708062a144368a5d167a2dac5af805f084e1b0427d4b5f865e08641068b5e96d70f5c1f28beb13f52cf62fc8b11167a1f745afc841168b22a44f38317045e34a259ec5f907d20ccc6be85b087ff282445489c907fe03fc57eca270fb308cc58141278b8e1b8c53a8125065e291450f832b131619b437c811f0fb2289c18b864b150a0884117822b10da21cc4388a5d15661f7c57e8b2d1392176463e85bd024e1ab436086bb13f62eac5194b2d93ce22a42fc8aaf16230b7c68d45c7824a29d41978a45143e154c50483170456171c57ec21915cf0a0442045c794ea2914092832f0aa6282418b822f13ce22a45578a75024a0cbc50f86c114ea29142bc8125065e0cac4c58a1f0aa6282408f86f90cda1f6418b822b0a9a0b7c57382530bf222a42e384ff09992b9e454805f00a610042c588408fb308cc57085e30fba2e4c56f85cb108233f43348ca10c2216c223ec6bd1465071e10887d8824b29d452289370662247c092892508fa071c4984ae1846617b457041c7926e04a44958ae70af21be45cb89330bae0c5c2d682211092212c5308a5d0b7a1ab44d388db0d76071a23ec92515ce24dc43f8921124e2e5c49985d70b5a21244288a61154a1fa418b867f0d02088423e84850b7a1a9c2d387010e060a644af4ae78c8a192c49982330bda172a0e3c66d0e7224e40b389291102071c31088fd18323222092c125150304a449541c78cda24e439c862111fa306462941bd954216b2094c6c11261049653a89370bba11fc2028881148a15e408f84ab09fe1b2c42987d5156604944968afd0b66100409487590afd04a623f8a75126e177436588510fd22914198891f0af2101408f84ab09fe212c52e88530faa04944968afd0c961a141598b3d10922a94494888110fe248449381b9037a07040948127038e236c20a8a811b0a0f6448e8ae7156a186c60c83be824b17743658853156621245bd855316a6049463e4afd926608cc23f84051102321c57e83f512622c0e2f185ce95fb104c02489310bc6361a555c621144129d653a8317148929d635a8a750d66288253ac6b50dae29141198a75080a0114200822b045e11fc35b89f50a42286c32585d9157e2aac2a68621121e2bf46bc8a0295fb27742c584cd102a) (ReplayFast.packedGroup 6 0x2a443dd835d0e0a2d3c38383b50dbe194c2178ab50fb61e840d48149058605a41808203040a1d1a62ac395156a31d43288c5491d3099c5cb88e9063204040898dd3065a24cc492892d1a3b176c1fb8ca58d96306c26144f98ca22ad40e584f892ef176c58a48e989d621ae196892a8b17016c0ee813c84cf099c6dd893714660d7c0d18b891411147e09e826983a63522133c4ab172e371403083190202010c085810f026204d46dd8a271586154c2c58b5311ee2dec54a880b10de26cc4b7837f0a3e0234117833f04ce0a941348841049634744bb451f8aa6229c4d789e5011e21ac5168b61150a147c652486b80c217fc2a4886b165223a41294dbb9b8a0c64021810b021e2e5c27181011b9a04d40308dcf1b76374e2a98db49b7736ec6e8cbbf0119373e36585ad0baa0cb44988935163e15245b688389b77023c424885316f62a945598dbb1b522d4c4e98dcf140e192c542851f0e0e329636f86e11949373e03085ff0a9221ac5948253005a2092685ca931a160c526d2c0e71b49257e3818d830ca2257a6e6c32d1265372e19688da9b930374073831b0456371e6d288409b8b12ac5c484f682db05b42be47fb87ee071429187fb18f5336e2d386510f12336a1d5c1a30a420eaa142c635050a0a4a682c35f1a09370e51489d5034537061ae86b311ed36fe35e84f69b7b282427689f0875720441d5857c9b770f341e7899d0aa612f26dcc1d30319239e1fb88e69b6f00ec01f84c29b6b0cb44964db385560cfa69bc0411a6d18de31b89189143071445044718a4611c26d8c32d125d36be42486ca9b5b039c41c4dab838613e263dc55318f5264e23489929b5300ec01f89411129369e0758d929b4b0cb441c4b27964e24e41b188fc9b4706fc2be4da18d8a13da6cfc0df01da21026cec553136621cc3ff8b5313e91df63aa877c9b371b5c60b49fd941627f40f988f89b33280c47881f38aa607ca649c4a110da21cc52e87ff1925365e06e80e71089365606e80e71049364e06e80e7104d162e49b89fb03e7128440e4117822e030c0f9858a9b23082c10a88409b1f009c01a84249b1b1aec5144d8b95ee207a6c4cb771a7d361e20880930099207606b881c8d8f14443634d8588ee10326c0c37312dd35f61198b7304a135d61b588f69ae701540a24d6f818a04f26b3c05b028535860f381d70119357e2f38a269ab304340a04d578432083442045e18bc6138c1fe80610bc22c34213822d021a1fca6aac63d0c5a1eda6a8c4e50da9353609f81450222016c0464d4983ba02326a2c0e701ba210259ac1c705aa2cd44204d418a421b044fd4d3f9526277a58fc22b163d34f610c806d006d34e62008b8e80a301440a24c5980ba316269bc05d011931660ee814496fb316437547bf87f61ef43df47b396fa2e3c117840113b21eca694c5eb0c0210022e9c0dd1075011e2e980470b952ece17b8d2917660d7c4ae4d299a52263269acb6712d534ce505835312c934a61a589708f531aec4c24127869222a40938a330e2e1ea268ec5370a861eda5b3ca9316cd049e454836b024e0c5c47b822f13dd343650e85dd1385342e117808c99f31b0450f4ce386fe0d021f3c3e70971337e20084cc998b1d0c4018560981b30346624c2194461c6c5074c0d8e6a1c7450c4bfd8202088418a44318862342a5fdc43118412e7e2188d7496e710c45fe4b6788623612595c43118192abe2188aae95df10c45774a83886234f24f7c43119bd08de21882368a9310c42a449eb88622dca005c4310015004e21880128f9310c43e449e788622e7a164c4310591215e2188856802b10c400a49df88622fea142c431050927762188b6693b310c4541408d886202324eaca2906be261a4e8cb27131a0da448143eb8c7a08741f585b0937733fc47c835f11c125f65e687629253029c0568250918b00cc21147f387d20f4a223c57d088e15fa23ec35f08f91db61fb8b6a88eb19243b64473890a2caa238c4a101ae12c2237c1df188910c62188d0d13d510c62188ce313dd10c62188d3f13ce33e44be86e70cda11c4237847308ea1be4462873913ba27640f589df125234cc4e8817b0b3a137c27889d5137634743f94d278e9e30e2608c74f17b127664ee8d291a7e349c4f3494984820efa484c2d3025923166088d35121227542508d3f13ce33e40bd843112fa0cbc462894913b235ec29081a30eaa0bf4258494988de11cc0f585a0921334fc4f38323065e24244a44d3593a234ce36089dc9a3b10c43258d3f13ce175c36b83f70b5a21245308aa5114a17044ca810104420c4418a89489a23192c62d4b15962a21ba67cc9df19f1343e1fb84bc99f324a41968d3f13cd14be30f852f0de5338e23984750e2505be31086ea82d705bc0b5857c996f077c1df49e38aa62d4a0b6c16b02d91aa63548a84928703a45db46f58202130a218c9dd0d6a11d4237843113c61bd434f8943182324a44efc6c313b9250e4f382e11285242667c811311891bd64f185f313b91a66108802b0525174610783068b9b1364266443b8aa632dc2be443986be2d62218c9e31a1e278c21c85d113ce30444ef897d1a3a278c21c85d113ce30444ef84310dea27aa218c97d0d2a1a644848617087611cc21884750dce0d8c32185cd109629945ac871313dd173610b897d13ce338c4dd821708e2)) (q (ReplayFast.packedGroup 6 0x354a1d5c3ab0456258c2fe8a9889f3226c201814115ee039c6ca881f07a62ec41d541d383a613e226ac6a9097d0f9635d8a0e83a71ea426a898b172e263436b891f0292261c0e988e113762f2c294885b10ca2a9455983e5080626042a981a3150a15ec44a897f131211dc4bc86d113090f960898b8f080201840a181b917da15f20e9c9870dae247c44581491712100c4c0855303a62254080810b021e25e40308bd712fe0f944ce8a4113121b2c0c28a8497af154c25081a316a61fe452e8be089ab1ea426a8937171228245198cf7164f33e44fd44d5972e1ea45c48b271b6a154c19688db09aa24e2593c7a9171205245498b270632043c5eb805b1ba12f5e18c810f01d605140ee8dd0964f36d42a9832d126624ac49c88950346249462f8b2700c22efc66c889b17ae36940878c5901192f5e57b889b1b4a05023d4cbd70f51074e2a9889512f201840a181dd03a6342a44ac5db07ee2252638c57d09b313643654c558466178c5e68b1297af1aec5eb8a1e82d305a40274bd78d760cb4498499d80c217fc2a487ed13392d3e03083e587ca17e42134a998a9209423f9c8a9143e17e42138b1f0fe527f650d85f9084e2c7c1f4881e932f176c4cb49cf8bfe24d241ec5ff107926ce0778840933b2ca4580499787ee154c44ac8950d9523ae03085f9163e109c1f48aa7160122be6da8a089137042c06e8140912b099c42446f581fe1f5a133cb7b0dea099a41ec49508511d465bd8750903b1aec49847f582a636e2368c3e50be21082289cbcb11d913b623b8580880f15442894149972e052450c8a2b171228343688bc5131e13d44e683f709da27fc184811f0fea23ec20384f5139a0fdc27689ff0632040409b89410ffa1f4c40e8a23021e042c4578b1f10260864129854913be28c469e83d716d520762fb8a228feb12840e2835d01ae148c40e84b10a9e15543f587f50eaa2dec3c38861128205c405b81050d661dcc51b877f1776053a368c1490da220de5e3893a8ff71d3c37646d182921b1e4c7832d1469101e09880e701ba2bdc40941f38412092c16382d5011905a608780610a92094c6c7849513bd05260b48149172e28444c1831909ca280427a89c107ee13b44f9889b11322684080810b021e04dc4a087fd152a1f7c3f4886f03e6101c15985491426176432585bb0d0a1a9c2d3848308f6360c6078a84880f2ca412988470432283a0f9c5f7141d05260b486b902d213b427a84e5172e05240988af703e6247c4c3898112f225fc2a983ab07ee31c447041f389da13940f9893313ee28142508553103a23cc07380dd103d07ce27684f509ca1b240f9855307561fec5a78c5511d634144fe43ab8aa603146c980e701ba1f5c1fb8c6f0d6614846cb41f3818a13b427a84e50d9236f44968895133a26fc6ca8b4f11da27f429181c50dae341461c865b10b6218443286ad14c22a943aa8ab31b0612dc2c089970816101c5eb414982d213d42728b970632010c085810f026e05244c08ccb0bfa15245948253107608644c24149863205a427684e5172e0eac0f9810109da13d427286c90ff62d3c3638c55137a273c4488999029223aa363c137021e042c02184f509ca1b246de89bf11da071429186c70fba209468182530566152450385d908fe192c41e8b948d8f13942768c74875705a427684e5172e0eac49989f7140a1acc6e143ab863204dc087810b008605a427684f5172e1b441d589bd01fe27e42fe85491652094c413821913e90eae2a98137026a043c0858043020213d427286c916a61fe45bd8a9514ba202c43789b312de2efc04687dd106e0eac54c84a101fe335400b86c7145d0eae2a983aa8d8f258c1bf806d1a7a1b1c0ca4cd58a92094c3598d68906f17dc2fe89628da304dc087810b008613d427286d10fba209400c89bf112a274c08f831713be0884047806d1a06094c01b82b30a9233541eb8a07136e176423f864b0ebe1a1402688369a0708645014cd58566152450385d908fe192c342883314c22a942de86a7132931c606b8c708ff724b4492892b11b6154c3fd4c758bee2bc262ac1a313fb1acc4fe4b4f9b8226ea0f9c93313ee28140f988f295e324c46cc89f495a703fc00b496395e22872474c22f049520062a482528a2f03b457b884682d305a428b87078d86283a28bc16909f3260c6d88a14885f039c06e884682d310bc0b4847d8d862612217c16906320404089810b0262368427584f9085e154c23e851711d60c1c0e28ac70692340a23ec55316a62a54437847d0a3f1afc5ab44f98d7e10bc27c8517060e1b0c1bc8d9d12c5145e1058215104d13e62a98b53152a21bc23e8b5689b32acc42944d58dae228223ec8110752068a217c6c3140505a65cb8169085e15342a989810226138c20084d4885f05a44c58b97130e0c6408081130216043c09b8981085e25fc2758d1d12f110be4c0888b131612ac5a984f716f6212436585ad0baa26244c28549163e2db441d4267862a2dec530822119a906a602a80e70a3d05a65cb826711d224dc4f289af114e289c4fd8ad309b227246de83f70aa60c6408084c30ff22dec54a8a65101621bc6df8a3308fa1b5c5ac8c3910220fe46c1844f0a2a0e5c27c414987ee154c2618a9510de07142a980ff07ee130c4008b7b1016145c6d5857d088e05241cb8c548293) (ReplayFast.packedGroup 6 0x2be444986c306320cd436588010f5f2a4c3d748018baa043c2788137100234323d7c9df00b607a40a243359526229c19a89df0f5e023c3b548938dae14b437688610eaa031407680df17e60c6408987dd104908d61d4881711ea08d431088e311e5221e1838319062e0d0419f80bd036208ac53c88930882058a0a4c1490722201c41bc6c312d1201e1bb888a82930e4c1c88999100e052447f820f0b8a20dc1834807954e201c18384b501da1f744434807954e083c1058215100d12d65538a93060e03a40768319062e0d0419f810f03fa10f40b14107820e1be41d384b5142a020419888ca896b1be41d38777020e12d2554c6bf11a928ee35f897092bf00bc1f841078df20e9c4af87770d7228ea01dc03b020d294e60c8351102928ee04088b5024a06bc49a4285843a0a124cec6350d49257e3bb808112be26741988be2933b02044ccc6c31199263e2f98a1e92c71b0c50e495f916a0cc449b48bd855a18223bbc0810eee260c45d82f7065e049468a81af1315228625282ca8eef1ddc19580811a4513a62f584e8911f128c252814c8a6f14dc650477781020cb419588d28e77294c40443038dc2154438240db879e0f2c4cc8b8b1179020604080db146a0c0c5e246c781d234ea06dc081131e036c193895a860702044c780db17a10206040898301b6253c1938a15060612d635c892e890314b447743038102036c4a7831f130502d63258a61154a3212040c0810d8a036c05a893f0102247c19186b7131502d604086c501690b0e10a8844816b020435b80db016a036c36341ef8d8e02d651d891a8103036c040894b12fe0c9c4fd8d25010225fc06d831f12950206040878501021c544508081896a1ddc06d873b01022f8449f40818d8e0d245d681a312be02d40f78081064e2822040c3490a4230e442d8aa5072620442a886d70e0601844328ab3133a21843aa8b5b15f2219c3dd82c3038a0ed42c08327147a0a6c453830315520202161c39300c20d242908c3910ce1eec2408327147a0c0c48a88f7155203a462e83b483df01842908c3910ca2acc4308aa10eaa068c4428957129a246c36582c30baa1534216896304a6093c1538bd311ba071444780c5028a33a405481ee97a703a462c8ce90119257e1a48bad034602d42718ac3064e253205acbad0a420d2461c886515662674430875516b61b5c42d8aa515f2219c3dd8bd3072620443818551016a09c424081c5076a1604193829b114e0202240c327147a0e3447b40b58692148461c885b154a1b5c1c987030c8a2044430875516b6219455988670f7628f405a81c5064e0ed42c088a7139224541598099057611dc23c8a2d12be357c35140b58692148461c885b154a0e4c408855110ca2acc4ce86d715f221843aa82a9064e229c4e4891511ee12041bc896f05e22d4419d825704b602d25e9c6c7190d2eb65198abd864e2562363c32d063e255a25ac6c70f0a2af438a86c6816b12d461380b517592af636388a1863e036c6a146c78eee036c55e86c717c22af45f686c691171b0c48746c7927e25644ab86d70a420cb448d888b11ba07141b288a10d8e2f2c2a6886110ca10b43aa8aa11566258c3658581060e175423b80c5096e0f5c2058bd31289222e4ab8959065a246c29080e9060e083c4b188ff06c6068c4a6888b05852af655e8bd717c22fb651e832717c71b0c50f4bd78a4624fc4ac8957038a1b1c196836509c6246c5e5894510c221943aa8aa115661b2c2c0840b12a22b6c10b80c5060d2af655e8bd717c3262c191847d88fa247a5ebcabd17ae0c9c47b4bd7947a03a4183821716370c9c50f4af1865a210255ec93f12ae2374196891b01d232223bbc6b30eed2aa615982bb04a617fc51643039b220c0c6ac499d8aae368a3bbc99d0eee1afc48f4777933a2aa4193877695531afc49b4a99819a2f8a4cec777063e0c8c4c547778d661dda491c21912451dde06d877701b6255c196893e92c7082c6414923841a20fa44dc55319e1222e2a6842c8f430fa42d846d18c961b42233c0cd1245107e0768aa8876705541a2801285871b5c16183a9083d0b0e36b8811157a21b41d98c048103026404084670f420b0a41bc0df01da20fa3b8c04f006a109a363c9591a0e25322e9c0e70ba5145e36b8b650c9d05261c983911279036e0a48bcf01b5074e0628c3681b705240e98836816712842ed83f70d9621244258b7b14ba130425e84b1095e0694059801f192e036c3b8877283a705243634169865a263a0a4c1690d720eac0b486c5172e074c0a4816915262e2420188eb0a2e283c201873d140627f42a98a1f143a290432585ad062e212411086d194c22a942de86a71509145e47585ff0da2013c10a825283a710040a481690e7a2e3c0e98a15142227cc4e08a010bb60fdc365884916f6250408085170281074e0a48401171e2a4c0b481d30d86258a0e9c73d03a61b441298b29042a1ea610b88148e7b037c08581408da32fdc2a441d38be6286c2f98a1f1406265c4e1416983a61ad44c281d3172e1ad40b48a0e8d531adc4f944f98bfa2c6a0b4c1691a8e074a0b4c1d30d6e074c35a816917122bc20b4c1690757016c69f416983a61adc0a48b890806074c54986b509f20eac30081690e790eae0a481d315262e2427c810f0d6a2efc04681dd028a280c1d589f719ee))) (q (q (ReplayFast.packedGroup 6 0x22ba0e7cb7b020e0fdc0e7894102022bdc498831b11b6221c15b431b83c21cf409f40b382920cb415c893101660ade35d893881670ae40a486c9020e18c426f88af112a15642ed86cb10920fdc0e7884b14ca0cb449389210612221c46d80b303c20e5429589c482932e5c0a4404789e217b40308ae106362c4c128810b021e2f342a48047160e19a44cc808d086e00942498b46808f08cc02341498c62041c2558149056e2724030810709e20cd4089810b08061fca19ac8a90636050c11789d8856f1ad454982b70806270c35a84f30c0201845d88771009e34841278033054e266215bc4f302261eca0a4c2b70292099e59e8a1e839f1a9c53086fb04cd052615b89af114e279451382b9126e0d7c0838631080a100431c8b8f115e073c51686d7143e17cc1fb84a10292104439887eb10b6221c21c86ed11ee185c295851903c20cd42d883d717d212cc54c80c501b21fbc09f810115d10cd60f083348e630fdc25086d7115224dc0838b7b154a250438181010b6a0c6c57b82cb045e0be44ec87bb077a04fc3b988f688230adc51382b9020e18c420284010c722e3c45783f709421b5c471889311ee078439887cf0fd6104465984b28e63128415c893706be1b5c3188b7b0e622504295810117be196a471c2b7135e229c4f28a27057224dc1af81070c6210142008639171e22bc0e78a2d0dae287c2f983f707ae0f64398885b110e10e447b861703c216c419ac335041a238c3b9c0dd1b8d1cc64f289af11520ae431883090292041c5bd8aa504ce250438185590ab60404328831b15ee1f1c117877313b204141de80b11b8d18e615b8a27143e26bc45389e5057224dc1af81070c62137c45781cf145a17cc1fb84a10dae0c240a487310fd6216c44384390dda23dc30b852b0a3207841ca88e30b620f5c2598be91532036466d87ef0f8e1e4c574877310de18e464b47318572041c31884df115e0fdc39849c5857218c4184814916f62a9413389410e06156c080865115ee04f43e380550ee6371c058810491c70cd41068dc7021604f43c6c23d06351cc65bd83b1971a25020e7c3f709421b5c0a481070af2073a1cac1311b910ade20284010c62041c35a86b3072a0adc510439589e62e3a15bcd710dae0ae408386310d6a1cc40a48579126222744d289db140628741af84a107ee073e32585d907622fac1ca80b51336187c3c687b91066216c2ad8887056e0ed43428097039d1cf606e8dac857318c40a482b911c62e5c0838b89138a100c27880610e7a27f24dbc6b5144d266627889d9027e05140878d3691c71b0c267840517122bb447186d7143608cc02385cf0c8a175458a870291c710145c48aed11c61ad457e48938a5a2fd444347bb86ca305a15cc2b90a3d1bee37d85ba899f1afc51042b98c62052444982b90d8616cc08389c309e2018450e84cf1712100a267c5ff15a90ae636185b3080a100436b82f70c620c240a4810711c6176c365884910aa212c4298b7b154a1eec53287d510221c0c6c188870a9a19442678da911e207840748a0309420fdc26080b3020214ac09e80490822104c1e58c0f118a0ae404b83630769238e35c8a1e899f137c26748938dae26544368a65110e224c36188c591e2243c363c20f0d8d224e1b18756910f0d9454343b18dae238c1d88a7290030f341e885ba8e97128468746319a46234c196899911690ea62eb874a872b1b5c2ec899511c621b430f861914ca1f1c11ac5190dd905261c98149046a0e5448d8959065a1acc4ab4395846a05241ca83171aa62e244578a93020e08841158233045e100c4ec83a910020cb45198a271392221c4348631047a00c40a1810b1b8d18c650f8a930632277c0808630910f08cc5138a93045e27641158221154e210402a813d0202277c50f82190c63221c516872b0c62297a443c64b0bb220da434c1310631200649b8933072e24921d4c9d909e2018467581450286023405e8493118a371a1cbc8950bb60fdc37f8a9d0d950e5645a88d5065a0e4635988d2846b05241c9823512360cb4624433584320b0e498832d143d08d60a4823505862e2445784a115261b5c1d48397072a0e4c0838391062e08841158233045e27645538dc70032015409e8145020213c44ef8335011e0cb44d788a713ca289c4e489b707ee21a44a08ae90ff2169c53284390dda113c6634335866a24cc49288950bb61bfc41b47b58d6a20523d7cce512390e465c488af062e128406286d7072203743d7832d0f6a23da3d7c4a10f6a236a1c8c22b0942031436b8dc701ce196c1c8852d065a23da1c8cd9b11b50dee2208c468587041c27987af0632044c1d480c505861ad450186d7182e23c2161c6f901ce1f7435a8a52846b052445a832d1a46234a0a4c393046a32b411a814915522a9c35f831703f60b0a0a4c235029209c41c8880106f612d451d437b872228ec1bd8b56906f0fdc4a08c6b0b81200645c88d506f6221a11ac2350726310a11ac99902920e445498837154e08d418b8801067e31a2400c1fb04e2319c53c4235933220dc35c8149060e20040748234906f0c1441b433593ca0cd241bc391106e0de435c8801102f1b0c4784235952603b406f881704562bdc087812f0496093c2a485d50469200654989990dae0bdc1d48397072a0e4c083852d0dda216c4308aa51542) (ReplayFast.packedGroup 6 0x25ac48888f311af03740738a9c8db71b6c46b49a98d82286a45ecb8b065e24ca3e4c387168229ea3e2c32312a517be1c58cd6850b1c846c44077920e261c5c589331146286c17085f3050a254c35a8a2700ee0cbc46781df0876016c4ef443b81ca094c10c8a43103d045e1b98cb680ef241c4c38a1b00ee17cc14289530d6a289c17080e50d7628a45c589331146045c4b5832f119e2e2450283ab04a62bcc10c8d61103e081c3e48a2b034627da08bca1b171624cc35a8a27022e0cbc4674117920e261c50d85f3050a254c17080e5022e0154553881e822f241c4c38a1b0be60a144a986bb14520b844798b8b12662ed44338a910f7610044518579066e17bc3908a2b10ca2acc0728529044a094c1c78201043210ec3f2881f140a031408b47bb81ca2e2c49988a300c22db41298af3103e08046b0810b1ade1f922f7c5f305c217bc030822515e60e3c6b083c88bdf17cc17083c1071e18d4620899d0426114452f849a850b2e2c4998323136d087602a8d7e81cb08ac4d440779b1a0d244838987171624cc1b5836906a623cc488896b19b201dc072817980ea1eea072c8a3130e18d416d817919b219b45c5893317be0a4c148821d117a207c0aa818d01ca27dc0968a271a5a17ba0bcc9ef178209840bc829080ef244466c82db0e421f1416e807703aa0a1440f4907920e31a66b88a26987b1aec50d49079716373203bc91106fa01d403b8c3d120d009e01380ae956f1b8c55b4c678dba24440b7c35702dd2d360628a7e94fb1adc51344ed85c21c8453e8b77078e02340dc84ed1699317e16683c0975b148c5ce4a9b8eaa2a6a5cdc31900862b3c5fd83bf03da1f741408341067e0dec0b18abb04da10d45cd8bad0525105e06f841697171b0c50d4a8d930e0cb45c549d58216162c69f443986762a3437540f594520d241b4836b06a6275448888f312d6079429e8cd901ea207c072843881eb01d407a4c5d8e3a1c3262cc37d1782064a13bc06504ed3146196898698932d641b683571a6a23ca623c6c113ed30ee00f83dc8ba72ecc4e88cd90ba60df466c8195032201d40aa883a973301842f6824e8f431e144c544758bf21e8222ec6e304b611d21f9c50d173100be017845d07e530de10c8a70985704342694c278a522fda26acb7b154a13525d7c6e3175d30662fe8b23035d2a6e4078a9a8bf7139436a85e50bf530161bc88e097ef18845f4c36d0de5182e52e8a650c152f861cf833b03421c12529c64714a52f7e13282c905212f061be8bc113dd0a7e1ce8339053e1c0a5ebc63d0c5a004a5e9c0070022042410f80df02792f4629487fa83e708ac0f9499d8be62672528c6cb14a22f3637686dd12d12f2610b85f304a516fe61d85ac879f0fdc2ed85be879b0f341e784c095cf2b9c1a34bc58c661a925b5c26d068d2bf61088afc8df7029437d824c935308341264991879a0f2c4c88b6b13512ec63ed86db19712aae15d8aab0d012eb618d863e94f729ec046405380a6084401b4b9b89fe337a5c5c6bf12652d5e3988b5712712d6e58e8b478d6625ca58ecd4f14652c660688a7e962b0ba4175893c8abf06942af4485890a160230ac615055a199a589c4a309612bf6037828e95532aa41d38afd16262e6a0d9c347036614342ba4b1386562bf408f833101e624da583cd5512292bf61988ae98d722f8a55dc50d15752b9e2b9870a9477185453c432586620c9451d895695ab14ac65d42358db608d2554c331033d27a657c86d713d10bd617a825916a1257e22e895e953b336440f4047808e27d2539c5ff14e52a1e08389f494e7018458e499399b225ba483c91119b20ecc40f461d8c4a18745e448d78a32128c32d419f9326241c46b819e94a7169c2dd4a3b874e132207ac0f50329241e35b899306561ae448349b381c226ca4e2c1d919d50f9e07783e693272714360899293fb28f44ab49939326287a4f5c64b0bb216ea4ecc03507a527164c9804713f5264e35b8992933303bc00b405181de01424c9c1070ce5241e083892a91c713cc04048d7820e235c36289fa91af0bdc0838d24915f1b1446348938bb6270a2fdc5fb1a71221e505811311a9067e19589368077067c05b803a8efb148c3be47bb85ba207a318cd450c61183e30d860e8a6f17b429b45158a2a32c2372ca9313d5183e372860e88730df421c4285800a0a120d4c005035107ce00781f28f67014c69e453789c6235a1bfc37f0a6d00fe01f899280bf017c41e43b386fa0eca3b9c1e718a117461c085d08e7b17545208b191a191cc635f881c8087010c08c808c8df70b1c046463982022502318c19500ea2102113c63d0c5a24620fac1f5044d10e60aa8439032112ce404855c887314d42a083b28823015c61543958c42241a19ac5ff0a920c6c117824c863717fc2a48d1b01190ae6115824c83df1f745734107808e041c198832b126e1b0c02381070662287a083c0470d720cac6a34047808e041c0f786c30291073e088814282932c6c4a84107808e1ae435a893101670c7c4a84047820e1be42558631057205241968881016608cc0e780471249073e6738405065a073a15bc05b0289073e57687d9126102ce15c8149065a18c405989251712041c278832d1102100c47589308167052419682b912661b2431884050bb6100436588491096299405981cf171e)) (q (ReplayFast.packedGroup 6 0x1da3ddcd7d00ed1ec65f880768f4725f403b44e989d201da3b7cae100ed1d8e5ee80768e7b2c0c03b44c5898a01da33acb9700ed0afe15f80768ccf2ea403b466599c201da11bc23700ed198e3d880768cbf300403b418b831601da32ec76300ed195e5868076846308c403b422d845a01da1fec3fd00ed182632f80768c07199403b45ef8cc601da2f6c65700ed08ce11980768bcf179c03b45e38bc601da2f5c5eb00ed17a62f680768bcb17a403b44438b66110a2e7c5b30ccd08e62d982388b97172c03b45c98b9e01da201c5c900ed100632e807685cf16cc20140f58b661822044c5b30c05020e2d98400808b179403b4041801e0034002883b01ea022404180450082094412782e7041e0c7c440421f808a01040bc88a904a20b4c127800f000a1ad435c821e85f305e445480f5001e001400686b911020be418f883a85f305e445485fd008a0104564427786de0d020c9c2e1186505fe28c8b1282f303d419188810d86227a07aca93110901de61e80f513ee29f45c589330646254c03b88bd01ea27dc07780e10ce901de03b8a11120e261c45e81eb171624cc191895305f204fc0a2810b00aa19d207aca2900ee284445e8907130e07ac6b88a2702fe25ac3e08a2501ea312c48840f580ee28444838987117a07ac17c8b8b126605ec2f781790ede28ac042808b056603d4451862116b2219c430879b0eaa1cf4479837302a6215c0c9825504ed1dbe391856b0b3d17be03b8a11117a241c4c381eb171624cc451812d122218842f788610eaa1cf408b88f28e7b22f45c5893301ae0c8c53f89df12a517be07a8077142222f4483898703d62d6452c8a2a82ff241c51380771422261c0bf85ef0e6e01dc50888bd120e30544c345ef971624cc3e288bd120e261c03b8a1103d62e2c49988a3025a244451286dd02de219c548886115421b2c2ea876f0f761cf20bfc6dd171624cc4838a2702f60be403b8a11117a261c0f588a30bde24443fa8a2502de1e8c42d8477154a16942ce87230a9a28ac5fd8ab7036a254c0bf81428feb241c17089868f470acc36e8b8b126603d417c8077142222f44838987114618845d0876f17f601844e287c48bdf2e2c4998077142222f4483898703d6228c4844179920e261c4518bfa81eb241c4c388bd00ee28445c5893311460d242f78a2901ea26dc1b4836b06a627dc48888f312d6235c0bc8a270fea279c66645ef80ee284448389870e5e1e8a17cc5ef05f1235e1a48907171624cc0bd836906d60d4c48888f311ae25aa2f7c907130e22f403b8a110f461cbc2c78a29136e17ba3d1c8bd120e261c1a48077142207ac1e142f9917a01dc50884e713ee137c5028907130e2e2c49988a3187a28a450d87a30d560be41758c17135225ac4798a250e6e10c250dcb8b1266241c4c38077142222f40f582ff143626a65c58933120e261c03b8a11117a13cc51384e713ee228c0f58c3d14522424488832312a6137c50284f10c421dbc365884b14ba299453f8c49135223ca3d1c7a3171624cc483898700ee284445e84f3144e139c4fb88a303d630f4514890912220c8c4a9830101ae23cc520884b14ca1f045128621189226a64d48a2b0e462bba3e0c077142222f4483898703d61f02520c077142222f42798a2709e2241c4c381eb14811e8e03b8a11117a13cc51384f1120e261c0f587a310962906365876f14371f0451248d780ee284445e8907130e07ac46b8179032926a61b9838718ce25aa467c6dd02dd1d5e1b48756917b233c5c58933065e31a20bcccd902f11d462a987508bdf2e2c49988a306920dac1a983690bde23ca40fc521161101de03b8c688eef077c03084e3028917be4b589110fe21f2203bc077143510ee1ef801f00420c0203bc077188d04d66b0813515f505de2758b4e80ef01dc47984ab02ee1b242bc8b8b12660cbc1968323119e261c4a981df0bde10ec030805509ee04fc08586758fba207a21dc5ef03be228c09e8145021e13dc5fd85f9087501de03b8a25171624cc0bb88a30a460cb406b8987065e0c8c46789530bde28145f98a5d10961b2c2ea876f00c22bcc58f8d61027a043c0858bfb16da207a2f7c8a302261dcc57b8afb1ac22cac09e8055103d05de03b8a25171624cc4d48d71144e2a742f785d518a229043b7821305a605dc68f80fa82ef35c451380770bde2a7452089a913ee2e2c4998c51074e031445186bb1452242433a817712d519d65c5893306a619d22f7cb8b126626a46b88a2713ee1b2c4258a5d0bde23cc07d847114f628122f7c777145626a46b88a2713ee1b2c4258a5d153a03145218a0509422eac51488bd119e17bc5464a439ae2290c51345ef85a61c5c2f74a43971624cc1978323119e254c08980dd01ce362a3bbc9a9153a35c451386cb178227dc03b8b8b126615e437c8777018a212c53288a30dce14843058bbb0e720d244db896b1486304c07d4a9d935227dc6b88a27018a244454e8bc1987a28a254ec077144a2e2c499852106d21884379832f0646218446789530eaa2e245f98a0494f70c8c5c4895294bf138c6144675971624cc03b8a250646254c1968987065e233c45185211a261b745de87fb140a17543b784e3022601843dd814315f619d42684a4381f605dc0a989e7078905de0bb8bc093bf2e2450249b7971624cc1a9836906d6) (ReplayFast.packedGroup 6 0xf944f085d705922984217c8490b590f9623684690be60cbc191832d1186251c4bd82e1050a27b435d89e910e21f7c16485c30bb6088452789b886cb0b8452742c988d211b42dd42b788f214942c0427d865e0cb445d425f86e2261a0d4c27d0591011602284c50da904ae38e83c68103020409588ef0352232c6bb8a15065e0cc44978983041e2edc31282d304be30fa0d4c081025623bc363892f035228944a741a9856e04ac47780810d8e24bc0d4836507ca260c1968a150fba211c217821100aa01d401b84f91a42092c1178269011a217c228849887cb04ac4778081056e09c46128cb686cb042c06e858b1a1506a609588ef0116043c0d48365108e10bc4ea4365821e2bda15bc12b11de0204363892f05aa0b4c4c1831f1a7e253a139c2d5058e0232095ca0f140a04ac13982b701020b4c507821306ca0e9c1f286c3125e24244a94365922208bc5c08afa856f04ac1f282730102260c1968365125e083c69f82d500b6094c36285d513e61b2c296884b0ff6182c36e80c512ce0ddc1834273929e35dc50a8323056d04ae465812b129e09cc489412b91961d8450a8123035e03cc33a89c11426286435483e50dae192c2ec80810d7204ac169892f019e0dac2968d170c16283c356881b1686327a3b0c8cb065e0ada383c2d307020f02329c371168118960408b690ba1097e1c388a30306097a27cc3ab09f112061578238877717fc68f433d84de0a3a15bc707125d09ce35c8329142908de2eb8674837b054c04641b3845a01da040ca0f01021b0c497416f8dba2b8c0b740b983ce0ada049c2e107810206507890d144a253c4ee8d77142a06cc50c8081037a0e9c1f286d706d2024c05c81d7062a08cc57b806117120b9c11b813d140205dc47780c5182e27ca05cc90d1aee285451289dd0366024c2fc894f010202e41dd4237969610bc09e40b9921a28944ee8d77142a06cc049894f143202040de83e50dae0da4008806115f62e2456e808d140227cc3b984a1018a10bc240865a8127253c50c8081037a09cc04980b90f61024e4a789c1037a0f9436b811f06d2275c4d08899010a075c56782371402176c44a87fb0a9a024c0db852d02a223ba139c9c1129e286404081bd0f62176c1f283690d96212c5328b590c42284c57b85f305c2087442340b9929e28640408b891382176c4a783e50dae047c1b489d71342226450089e707ee1b2c3fd88951426212442a884b0ab2156c3d382a916f62a445328b590c3a1de404989410a5a325c08288ef017202dc08b830112ce09cc19e40938ab20da42ed86cb109629946688b590c4a1f6c3e1861d0ef21d8442987d510aa2a442ad884907ee024c082800107be361a049cb7b07ee0ffc26086530d5e024c60741bd87ca0da44eb89a111320404085810f022628040de8a0f0f7627042ed83f7112a1b2c2ac884910aa212c4298b7b07fe2a4453287d509822504328865316b21abc31287db181e1f0c049c43b01251eee2fc83bb8de203945b68846837b044c0de85e90f7506f657687d9141d06ce4ee8a25129e06cc1dd810b037a283c3ec87c500c22bb21ddc1b3144a1ec44a741bd82261ec20d9c9dd144a253c5c48d77142a277c512894f13ba286c6bb8a1507ca24341dd81bd10c206cc3108a28836728944a783e51422259c385870d062e28ec0d941bd837a28a61428a1287770f941b48721142618842eb874f0fba0f943798a1112ce0c5c5b38d3f154e0eec47788470a5a27cc2758050943735dc50a89dd144a253c1f2890d06d227042ed8a1b142618845c48a010d9621244258a6114ca1bac3538a29079d286e1968285130522362ec83f7111927764ee8a1a9453088418b4a2789760b9a512c323143735dc50a4a17949a02324a9c6c113e509fe164889f04fe054c4a94a1186a62952502c6b5142927de1e081d70f4d27be1fe8c2a93cf28044e081791b5d277e196898293bb0cbc46543e587ca285a0bcca610c96175c1fb8c9902f127661df834102a61bc24e2c23300ed26de0d489b1821e02323ddc23700ba1eea4d4c2310119220630a888115f926461b58bca83932dec53081c887770eec6d9891081530f0c15381ad01520232392c72517562c924c3c3c30782075c44f497d85be2fe24b5c6f1077d04d604681ab077d001600281348f9300143e444ed800a13b22d9c0050b65254e0028c5884d300141344933800a2762484c00512111bee00286fa8637001418d4335800a0cd2475c00511d5178600285e0922300146b04907800a35323ddc0050f7510c6002843091e700145cf48d7800a2dca262c005098922f60028aae9153001454148a3800a27ba11bc005046d15260028548913f00144f343d3800a0f4a21ec005087922160028b00887f001421f42c9800a0b22219c0050865215e0028856825b001409647a7800a2772046c00501191bc60028bfa892b0c8c4aa431d8d6a28b217cc93f11ba314c4aa419b8aae066c2be421f8bfe125466941798c960c7445240418cc21c42007c52d01ae0dac00683010f4e295c5338861174e1bc2006c6ab0d5e2e92002c00f000a00340bc80410bee2052020c21f05f201020bcc179115116ce2d98b9a8c2b16cc30a4077973201da440c5b313611fd62d989908d271a4c03b47d98fb201da3e2cc5500ed17862f080768f832a7c03b45378a6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c41084470af6149c3bc430d86461cc20bbc30d064605dc36b836506ea24e21b2c6d7158d05de18684bb0f7e0b9c1948323064e2ccc1d4886f12ee2a84365836505ce22bc53185d502ee120636289f482ef018410b817704a620bc4bf4365925622d4492817712610c36191848106ca24e436b8a39061a36ba1b2c4810f7e0ca419385530df20c243c486cb10922dec552874b134630c45b08ccf12e2263446a89cb06ca0dbc221833e8f130c8c497830d89421efc2a98b3310da21cc3ff8b5318f60c342db878889031afc1bac7bf06520c8c19388b5123e12044248aa513462d8448e83751269120618486cb0b5a17542ed89351692249417083650e5a1a740308b2909011efe19187bf065222d44a38b570942154c36b88110a4228e44398c930fd6202c3ff8925095e15ec63d80610bd230ba3dfc3230f7e24be36b8b568f7f251c19383230652154c5998a3910e61fac40587ff18f61efc35f892e8f7f128464987bf088924be2908523125e23e2222c4b1095e15ec2228c3a928f251c42bc6c510ad251e1918a8091370184275814489b3177426c889a925f23545108939131a03a41c18c6484af096c12b8764812f025c2bd49278a4a07ac1e3491385c214941e048978e92225a486c7491009242e1288253046208044888ca90601242660684ef0da91d063a0875a8c1307b40ed808d0c1208c43e040a18142026c21249018682056c04642d985b201bc14942a7854e08e2477c5251869232e2918be89187039c06e88129153192c53083ff17fa17023e2c7b102161f12435c85710d522663a78b588fef17fc17087f688d3180423486d483570f041e181ab0de121c61e083c303b61bc2107c20f0466179c64548578d8627d2423c1db03da02320c2c1850e0120be17089f8905b124421446a58d461a9430880f48d5317fc35447ef86e20f023e5c7cb105d1f6e3e1872a8f8f14e429889ac8f7719142014285850a2ec230ec2850c391e561428a5a80770a1401d478b850a20b23bcc2850f151dae1428c768ecf0a1459b4765850a2ad23a0c2850e811d2614287488ec30a143e3474d850a1d323a9c2850ed51ce614287668e5f0a143b2472b850a1f6a391c2850ea513b614287ee80730a1401c43cd93ee0f0a13bc493084502c605884ed0e7102c6276827718860a1425084bb0a420c645df831704561b0c0808221147e1b2c424884b10a62dec5308a5d156636a45a983cd175612bc2a6854f018a007c183821504761c4c1df86450b9e06e42de8605087e16042d480b1088a296a276c277094214841a4838107060dbc27687230b5a16fc42586dd0e562402391c95511ea25b418b822b16de1b7446887fb1a7e2a9c2ea872289db0dbc1c1834904ee12843618521179a1cbc43088650baa1d5455988f1134e13b446647398e42024a39bc21715ad1cae5328521184e188446786f318c60d24062830718ca0854105881511e20b744b446998c9a0ad4342427798860c645df872b0d320b7c37882d3008606c40da890b04ee33bc4b28a0b06ae1b0c39746998d861a6239ac5210f2a1b2a34cc7350e560c5c11587370e2e1b2c4258a21140614845c48281119a205410a87390c16318c1a486170e7e0c1c34c890e8e7303140688bb711e11cde38683c7078222a42a681b906920e141b7872f11f2148c63847358e562efc1708cf5040e0d241c2836f178602340518bc914421cbe2908a508e572efc2ea85db0bae1cac4df8a03140e085c170820717860c6a395c31704562efc45e828105be1c8c10380a31792094c10a88148e47287461b8016808f1b0c023471f82221bc238dcbbf11790a164ed82850d86249a363c21501da0c1a354c4910d4919ae11684508c4b13c40f5859488731b7421c429f8dc60a7a2e4c6e317c116ee1d3890886cb17fc1b245a589c627ba2d1c1e712f9010639080408b4317cc62043e789d60f9a2bcc5790e7113de2bc84f689ff15e427f44fb8af213ea2a2c5790a89126e2bc849a893f15e424f45778af215da2bac5790ae9151e2bc85468103168c040459d8b3a02022cfc5a10101166e2cf80808b33166c04045958b4a02020f4c1e9010107b60f6808083b3076404041db83b602022b1c563010114d629a80808a6714cc04045318a6202022c8c591010107ae0f5808089af135c04044df89be020226dc4db010113c627880808b1f1654040458d8b1a020224bc4970101162e2cc80808927124c0404491892202022c4c589010116162c280808ad315a4040456b8ad602022b2c5650101159e2b380808b0f161c040448f891e020229cc539010115062a080808a7f14fc040448b891602022c1c71f010114f629e808083c30784040453b8b060202292c737010113e62c7808089cf139c04044f38a760202277c4f3010113763958080898b1cd404044bd8e46020224cc4dd010107960f2808088f31c6c040446d8e5e0202235c08b010a215a1bac3750e5a024a228c3fd0b910a1622889e5050a0c8c33a894688d313bc040428593b60a1435a89e488a31ad44ed42c98de20f1a142c32d12f60cbc461845113da0c8c4a3828513c2175c16486ad08d22e244e9446988d611a43658c1b0979114616489db0d4e2be44378aa1065e0c8c19688c3128e25ec22885ad13c111462f982e1043a0394553866a87cb24441e342c993b6) (ReplayFast.packedGroup 6 0x1ccc1858d5b09421c943a887ea891302c41d8822f122211241c283950cea19b407f85790d6a270c0308d21088b33ac378439594121ad450143858cea02c41d8822f12221124173843104560e541c28445141911260898d670e35111633a80c50e4234fc18c84bd0e2e2e3c50382df02160efc50585d7104a0d2439a80ef13e10e161ca80b1076208bc21880c5122208ac22483190216043c09786f1077e094c1a485d5070a1f5c4e680ef097a1c5c4de873513950e1605883b1045e10c44888395063204bc08786f104a617541df8349011a042c33a84bb05ce08ac11088eb07760e1425e8717088a014440a44458d96212c52e881501da11144fa438589760b9c40980ef0709112633a80b1076208bc4888221079e040424443cf87ee176c1e743958cea02c41d8822f0862088422484d90202043c09786f104a617541ca83f7079f07246d74395876208bc26c80b10862042c224822b0cea0f3c0778394879f12ec17387d711d620521cac0b1076208bc21884d9025e043c37882530baa24441df808d021619d422484bb05ce1be41158221072a26f441388eb07760e160198384872b042c08080c5023e1b2c424884b16f629840e48a5d16a6278c5f9854d08da14442ce84930fae0f3c073839489b302c41d8822f12221222224c6f9089202c41d8822f0862244411582210cea13640a18ceb0216044c378808d05ce26fc41283bf1a3e017c47580ef006617541c2c423070a124a26cc06100b61c6c4df444981620ec41178911089212261d58142889319d42ed840501620ec41178431018a24441158221023e042c08781130de220946ca83bf01de23b41a489f10d9621244258b7b14c2129c37b83ce8863244405c89b1027d0ec646b83ab04950e5e2928a2c81630e5c03080b111ae092a058c0b1072e13d411583190216043c42086f116da287a1cbc39701622e2418c810f026e1bc412986d309ee1bc412986d319f10e5e058867509de137c25e852509ce27245048a35145a27ec2ec864b072e08845c68836872f235c18a813704950e5653f88e6816302c416f8d3e816302c400283be816319d418483b917120e5403084eb09e2347c1dd85f90496175411083850e2e1b2c4258a65072e02c450143978706045c1c3843081631b2c4258a5d13ea0e5c0588a20872f23c42388930870b1b241d38579070a0e2c3658849109629741cb8b0b141a27fc23888fa872f280c2a986d113f223d42388934872b2e241dc83490cea1b241cb84ab09ee12f4493846d0726271c4e689cb137e175c2d686d71092212c2df88a914ca14b44738b59070e0e521c9cb89069219d41c986cb1092212c5bd848914ca11245ac8c390a5a0ec450386210e110ec65bd867507ee0ec2224c235141a28c44da874b07ee2b5443d87611282200c2af439797120ee41a486750d92001408f83970632042c08781370496094c110822f045617542248089011a081c396869b17f21364365806d1092212c5bd8a6114ca0f3c28989c3132e288a289c5131419136641287d7132e204a1cbc3b9072e0eac1294397863217cc5c483b90d9219d408081370496088436089bd13f213dc4f884bd111a0e5c4ff44c38a1215d21e7c101110e272c1fb83cf0d5a13021cbc397075112fe4d989fa8913122451744a78a5a182a244ca37139605e45054449924e13c40444445818a1cd46cb8a0b127211c447c4431926228844b4890f0e7e28421c9c5db0ce90d960f481d901190c3e17387c485bb0df416e430b81c226620d5c81711b505de2788bd4808f1b14023416d864605ae324830d02ee0e8c1cd83930aa61be4364816b02da1e240d584a106520c3c5a987f916f6202c1b2830b11a90d9652e8521012e15f45ed8444861726344b8843111f106ae42b864882db1924186817707360e4c2a986f90d920c3c185852316a605b45bd898d12e2202c1b781ab0afa15e40dc8c7286170ca40bb830f061605ac18683a107460e4c56285530dae14a41b2880b101a203c5bd8aa514ca2a8426183f90dd21b2c303866f0b720fec3e5865486cb14a436b8553012e15ec26c8b7b154a2bac6db84bf09860fe439784a7007e1f8c1b285b909121b2c2248b7489b31b5c424885b0d961ba433c844909121f8c39786c5112105ae0b584d910ae05b629486d70aa612840d18a390fd6202c0b644d982d60c340bb839b0726154c4c6897106de215c29184d9145e0c3c5a98c7316f606e4551416b902e1b1429381770e6220443df86fd07360e4c3c48c7303be0c340bb83a107460e4c2a9832910ea231c46a84a102d5149e0bb873110221efc37e817707260c344c6888907420e8c2a986c50a4e25fa408c1770aa621cc3ff830f16a6215a3dfc17707360e4c3c4830d0aa60fe44c6897111f20d040a987a7196e0ca446a47318df20c34364857902ee0e6c398896d0df20c3436485790e6205dc1c9898907361e240d5473182ee0e6c1c987890bba1364365885315661cc23c4c78906de30123c4c8df12b91cc62a98c7d037205dc1cd83930e620f0c4ae4731861a05dc1c9873103562632398c52110ad10c60ef84308c930c3449c887f15021b5c0bb83a107460e4c2a98527894235e40b5c1a3147214843f5880b1756025c2be816b0ef110c621883bf05c215e2223c32312390dd6116843c812f025c2be43658c92)) (q (ReplayFast.packedGroup 6 0x1461d5844a806b210402a82110716014401a88f71a8a01d44db814500a6106c3d640519082084402a8d3f166a0b54110823300a2107c36183f306ee1b1419e405193920f9c1fb84bb000a262c69f87ad0baa015407081c700a227ec27b8143028a04046a281c909aa23da028c3e707ee1eb42ea805500a226cc09e8101026207243e740359a7e0f9c25d8211138a0b9c02a800513160b5403787ad015a2fe401a8477083207141f9805301c212fc5568470889700441158b351a7d09de2b285330b3d079e0468d3703d209dc0a183f50c71071e0e381e91a7d071e69f80e1038e0cb427781e7046633cc59a41e789de287c27884ef13922e340f344138a5a2d6a0f3c2d50426092c1108225145a17641f383f703921f3c18c8131810a07cc16a810b026221040378053015e0f5c6c241c7810a07cc16a808f07ce047c1f781450202042c06281c7044a084c3e2824b04a608842ea85f90bee079c4d789b313f621046a289c9145a128441b801900de23dc1fb8647015e072423b87cf0fd6104c5f9844b009a146c3a041e787ce0f3c09541c787de042c04281f305aa03840f38233038e094421f8433087a17ac19687b683cf0fbc085808503e6079c6e3803585aa00d20f3c3e709760b9c1f7810b0202051404281f30d92067c25c81e71842288c40a86b70daa071c4fa85d504421c2c32288368973124c300842883cf042c04281f305aa021c3eb81e7139a17f423c88810e1500d63d6806f015e124c01a448d8ec23322217c179085d04a603084f11059038609480e081df0154077821907da092c04f8d3e81c324c435a8319125624dc498810f021604041f384bb091a01842fc87c5163e0b9c41c8219015a0384127448d89762bb449287d90bb6307a1f6c3ed043200da22dcbf5103d10c640b8dca87df016c0f4814287cf2e241f3433d87de01ce21b845b00e60cf21f9c0ed07e5109e27384b8884707a40bb43f380de014a1f3c3e7140502b65b680ad06650f9e1f386b514110f9e361892d00620cb44c043938be608721c5c2c711d10e1630a871284d708ac105824e83cf094c59481e683f7015427041658bb604ae4e18031151225e2070c22f011900c61d58030816331b4238403180620c5a01ac497011100c6058822b0632042c018803501c2085410c893081c31ea441c4031816208bc18c867502260b9c115810b1266040411f8221000a109c2188031104a0f3c3eb4035816208ec117891106320f1c33a811305ce043c046822b021624cc01a84ab000a1b24070816503f612f4236812a83f7001436484ab016208ec1158933045e023433a82e701c224441df83c703f61bdc09541fb85ee02c411d822f12220f1c1df822b000a19d41d3871703f615d40b1826b071e0844096884484d7312c1a38a3b0e2507ee220843d0b9e1c4c1088abb16d60e3a0b2c0050d9200d425580b104760c64089822b021624cc117810f011a19d417380e1026224441df83c7047e2d9c1c5812b097a13dc21280a1091a059422085cf0e260fcc261818e82cb05942a2818e82570f1c1df80050d9202c42bc84f10b160e4c3eb802d805a217a070c927043e13da05cc6d704d500d628981fb01c200d45538826806b144c0708af31222001436480b10cea086401a8031005a04ac218810f02261bc404682e710be2ddc2c584f7043e02e2070c1fb000a02c433a8b89070a038410c80310256040408786f104a2088450183cf138507ee05881fb11ae2ca2070c0b101c208ec46b40e1870a094411080e10cea2e2441287d7000a2e341e743858cea2e2417380e115e6244427587ed19d622143788b2881730b9c01a803113ea13ac1f383850172108c229849e8a2715f4058438583d6139c0a240e18216038409541e780621f5a002c1e7070a001453644d58fd611c21c2c0b10cea01845c486010d6e1ad427a82e70ee1079e0588aa7002d04ae57d891102790016058800502262bec2898911028604f4272803103dd001605883190216001400bcd57143d001618c81e7000a043c378810b080a02c433a84ef025613542938219041a005c1c288248a4f0c6408781e7000a135433a86f1025613bc1858a0289ab1bc439983c68617288c07f8a1c83cf0eac18581e71a7d0c2e058814500620c6408786f10216101433a8527061621042af8b2886170c2c29380b1028a00c418c810f0de2042c33a812b09aa15f611f831689ab2ca435c86b709aa03f2293c145198202c401883190216149a185c30b0631157e420820d01110c2e05881450062042c18584c50a4f21041068a1e8a271e3405844d98346288226ac8c31b2a03745694449958629ac4e44445903a24e21d8c06109e2050a1cacb7701190e1637a8812861711141e340b19b1219d405883b1044208bc11589110862031422482e7070a0e5418587211a7e0c6425e87170e3a0b7c08083bf097e28cc5168349177a22344e488eb143d0c2e1c2830b09132f3c51a430b81620ec4115822f086224442248385072a031418584c508da367c25f8d45146624dc47b86d706d6305a185c0b1076208ac1178431122211241c283950cea154c18586bf0e5a1ca449b84bf1a8a28b447b80ff08e227243f5806118f21352185c385163a02c41d8822b045e10c44888449070a0e54244830b1b3e12fc6a289371aea068a185c0c5074e) (ReplayFast.packedGroup 6 0x351c49b832701c2246a0c2c1850d95084e193891e83a317e41098d1e83871d4c3c781d0817705b41cd82f106ae1b7461c87fb10b621942ed85dd05522a9455982f506720cec2e483030e060a7c12d82cf0caa0adc4158829106216ac3bf874d0596070c44780bb095110f628480808867288c20dc19f13090dc61cd83c106e225ba20cc4910c49104e55488cc881b26f429089ca880f084c04e43f38d46329c24d8929010e029c11ccb2904710fb6219843d0a890fae1b68af487bf188434043dd8b4e183a1e5c5dd189e2f9460143b5813a0dc448e417f82fe243457f43ab85e20e6c5a8439f8fc202721cec5210dd10e4e1fb8b7b14c2315c3a5438b8e32306216dc2db01390e263148636870b0dc404e43778bd61b521a8c3c318be244219ec389013902c61cd80b086670cbc19188b100622372179c3cb0fb60f7a176c55111c90a86150803c859b00c44a242bb857a2d72134c269135622d2155c9f102da252a07fc0ff13b10a8e4a58323125509a617b89ab16fe234a0b5c91b02d624b2121c16d127908fe002895683df120c34341e98de2094a0f3c231149d072e178839b0dc60cec0a38ab6838f13c40f58144836314a45ce413183961212094c0f11135014e030805281a71bc41238bd2818f0bcc450409d813a23fc063832301a5049e38087030746157202ec4a109e2021c02e81e714de051208cc351060d0276445809c815302a41e040ff867e228c1558316813b23f404e80fe822b149435440418e420104423859e81ff240c063832d01a503ee2f4866a81a7222c47e40978aa21b8420382a3012e066c3bc409d818e0cbc04e40c7922a1ad4487409d806222ca002cae90009014e2fc82528087149408a4005800a19d4029809d062e010c59340a3877e0f042bc884680b3135c2664043926e08bc11088d3168e28cc0218a2d00b228d4051884701f60efc06988a7135e1b6c07f88f7070e24546c086210dae192c06980b1119e0e741cf884d10b62184431820504062a943aa87e9150a031c29581190e561d943ca87c3057a2a641ee85d90d0104662d3845c818f2fcc063873b15fd03fe36b864b01a614b42538d170172206c35684a1143e08042de8a090bb22cb44e440fb86920efa051c0ff145901665a38a3311a624dc069822f024e028c25e85211a2601641008ba280b32d1c51988d3045e24dc0698043024e028c25e8521145a12ac02c88a311e60efc4b783870dba24545de86211412287c59689c9010613fc23f80ab899a15346484059926e049c46980d30a42182c4068a2d095608bc47b80fb0382301c64d89c90a9a0e1402c896f06320d1c38980c1148a11042e740598a421b745dd8bbd10ce218450487870eaa07bc02c8ad881471c341e3854d0372228c42388f70a42182c4068a7680872d1c5198937045e010c10387211786228c04688f70156028c08c898f04a50466100823f0d9e003a021cb47146624dc117804306920dac1df88a311ed010e5a38a330232149429088d3146a24dc06984ab045e068c05c8a09040207bc4c78a1f14e22cb4021808309fe134a08cca35168e28cc469893701a612ac11781150a420f041e383490372228c0d18c390c1602e447b80fb1412219c430880d040207bc3c38755175a2b6423b82450d49045642383c681ff049451a40ef89f216441e340b1933e233a056c1c10ef62f2a029c00511a6014c05689c90cea25cc0588a35062e1bc416f82cd05c208ec1218a1f0fba2cac4208059165a0fa423a82e7063210940da84550e1a127c25e40b1863228cc1708a2d0c960b4c48a86210de20acc08a811903620b9c18b822b0476210450f833308ea11dc341883514ca11543208677119e25ba056c675013a2f8c49b831705c20b4c48a82df0de20acc110823b048628b42ec8405159e282405680b1146a03fc325846d03b6287c0778a75093a18ec2d840ef959e282418c8101036a20dc2cf84f313f502c618c81b519dd02b65678a0907ee28b42ec8a3306d218846888a35063204040da81c90e1a20cc60184bc813b001446980539552262a01ac47101ae2a2a002c005006901462ff8128806b28b401a8d3f05c60e4c50f4005954e005c0028035862e08ac5538840800b34fc1f384bb00a22bb400287d9143d00663228b7c800b0f9c25d803500a2272448a83f70032001425584f700a606e40ee88f7143e148c3618b9501c2203452e847080a7015400483e7028a050c0768d450202038447b80b11281001623f8005131617641f383f7011e015400482bb114e26bc4fd84bf0d8a03841ad8a1f01de0fb4110809d00da04f447b8101038a07243dc880b10660ed42bf8a49148e300c34c81a70c361d9200cc1e900a227242ec83e707ee015408f8053028a04f4273810113f625043fc87fd0ffe29743e987df14a62f8c07084a10bb20fdc00c88a7135e287c05688f70f660f5c2578a99081a361c23d875d0ec21d0c28182ed0b521ac2056c0d717e614b459e405387ce00240628d45097e23dc43483f707de04044a087f914ba104c5f940519a7e0f9c25d89c505ce02b450f4035954e0f9c25d80511082084401a89c505ce015450f87f30bf202b4199822509e20fac24f4035806a0154108838b04d223dc0dc800513160f9c4e48a1f0d86089407081c7145a1b044fd877d08e100d60288aa70069))) (q (q (ReplayFast.packedGroup 6 0x2e241b580d712a20ba4180820106ed103e17b84ab028a050c3f3811106ef1bc4690404f82261ad43598a210dae12ac36484d703be104440a837710b62a940308a5f02862544088804f0c962ebc4b7837312d5013e2f283fd009d0dde290839d17761884279430b8dae2a141fc85e507fa1eea0e9ca2102d212842a980b31af60dac3aa8a9503562eac5a981df03a5044e364819f000628742fa8d5d1645029e00184950d9204bc0538113098a0dda053c1691aa6044c36b86ef0d92067c041864b0d6a261456884c504121b240cf8985000613140188ad11386280c25083f713361534053411d80b612a408e42098dae13342a68569150a1bc443683c914ca0d243758c390c4214b41c340a7893a020404280a71901044e3648113025f1ad421941138dde354c290800302d21b5c24486b90d6a351c3668a1d138611fc276830b0a2a1ba4648886710c2218c432854d0aae154c54887d10eaa1fa45598a0308ce2ae4268842d099a0fd4089895105d204444d2889d0de208241b4890b009204bc02a840f120e20541ed829503e21a4c3a386450b8e1c8a104c1fb102a08b410485f68a2b1ad44e18003143a1ae46a3847f09da269444e86cd0a421b5c36486210c3e186401882d303f6254428a885b10ca2a94559819b0ce22b94239809d813a06aa28acbbb132225bc0d586310c6a016c254881489db06e40ef8ab903562034532899089132d7c36a86ef1aa6148400181690dae17ac185ca1d138611fc0b480830616192c5018759157d0cf6169833d07910e96001849481d703ac0d5416982d212221c3c387035505a65e3893b064605a211ac4e307490176278806119d601720b4cbc712762f3c51a8bb9179e28d45e3893b12b600c40b441a592822b5411a81a489b314f40d5430f87ce12ec2788061061e23aa260c365028a04fc02d89b0896332442c0819d0ef1123e23d868483cb07940d5448d86b22c220e8c2d303a110c625e81eb0b2d0e962f4806101f6169444243938db21864651438b81da35ca02ec84b14ba21245bd805d011906ae0d588e1074a10c447b41a5834a1232199c525083106ae0d583a5066623da17cc2db07821a542d5422b891e2f120d7c2e10be62b7c02140f3829a1dfc39c40cd98460be2001c1af0d6a000a049c36f0125000e2fe86c90006067c3c2873319560b843778d5109de354c0668349078103360d18a028007000c51140b389b2288a001c7150d6a000a022c3e71299000e0d780f309621e1438c80030bfa35440598aa706320c5c69f810f04561c3417188150aea143430381fa80071bbc0d7800309ca280c25084b10f0a1b244b7834b05d603cc1c589c3113a1c640228b5b07ee1b742908515151e2ef422d80d9019a0f64276400389621e14364896f06961bbc079838b1386269444e81af023e1c640228b5b0dba207c42d8b7b063e25442fd86d51406175425083f70e960e4c5de84c10aaa16a400144d595522352079c719195613bc07944b185c212c211cc23904a112c60d78719149a0f92252c875110600c44444015865e06bc002400b802a002a065c4a5019612c2237ca9b17e5002e009800b1552210a209c41313090276237809c86e3135404e41d183a20272138c3710139034e13880d283f707ec04e4227844e0272039c07301390d3e138834e85bb0b7404e46398fde027216cc2d90139083e107809c84ff09fc04e425f84be027220fc41f013909ce139809c835306a404e46378e0e02720c5c18b013918d63b1809c8c631f2404e42bf857e0272317c85d013918b6329809c83e707cc04e462984e23372312cbd70139183e4ce809c8c0f09c457345f78df602722d0c5a101390d161a2809c8ba329cc04e45cf8c6202721d9c3b30139171613889d08b77336404e45b98ba202722d9c5c5013916ae3d6809c85df09c4177459f84e229e22cbcc2d0139162e372809c8aff311404e457d913e02722b9c8790139121e243809c825b04b404e455f84e215ca2a5c2710a9515763f8809c844b089404e407180e20272037c06f01390b1e163809c80ff09c403f426584ca02722a8c2710c810a26144809c8a6718bc04e45278c5a027228dc2710c850a0e141809c80eb01d404e426384c60272169c2d3013901e6138807880fb09c403e426d84e209b2147c28f01390a46148809c8a2718f404e428d851a0272149c29301390e3e138838e850f0a1c04e421184220272104c2090139086e10d809c85ab0b5404e42d785ae02721c3c38701390df61be809c871b0e3404e43818702027208cc6d716f103e61b7830702321b1407c8319177e0d0401585b31a31140e48883b703cd04e609c8b0489c31b145434495892a258c49a4495892a2344270832f1459125650e84950d8624d224ac4e1092a28b227fc5bb01391256196898900621252237c38708dd13ce4c9809c89d703342cb449d89de02042cd84530939138635a8a1c89af077c06e84e5021a04fa18ec31d14390986130809c89ab037c2e8408984960934030808885170a2c04e44c387ce24fa25fc64b0bae061225cc6df170d12be43e83408953050c05e8144890b07ac22ec8ef013911562988904889712f44384303808e22ea0f7c2bd03dd0b3e23b8d6485971aec4664047833e0e9c13e804711690ade31a809c85371a1c14d867e81c3351c49b8331116a) (ReplayFast.packedGroup 6 0x6f431740af8b76365c038805b0aba077416a818d015e05642298b5480eb0e9c5d9835d03560d7c1ad85bb069210dc2208265068a0ecc0a9884500ea08420b9c35f09a902460b9809102e102a618b80a906310b961ca841885b312ec20280610892347c165c6f103ae073a070c32d01c10b16221828e8147028c463429f865e231a142c37d035509ae339886b13f509861bc81aa84670314260421b84c20cfa103c58302d107a636e82eb15d505d663086ea81ff159c0b440f98a42299448b887b197a0a1400f8b2081a724c42098985143a212c03086b9143e16b419385e912a209ac4e28233042a33cc40a40ab930a071420989f50a522874305880d10962ae423b80ab1262261435c8a1f0b5a0c9c33a895081570cb418f8a1f12a213d430083e70cea01845138428809f02ac30f86191262035c294804f0df226940a1871d070a2cc44b489c30dba2ed423f8c1710ca1b6c5598749157215ec402819d0ac102ae49880d70a52013c379886710c22a443aa847114060f9c272895105d20c7c18089850402050c169871d1a420e146a889c312d234a423f86dd015502ce50e89310e7e0b2c50f804f0e3a1adc59889f51386148423f86f310ca2acc2bd854d18b9026e04d8a1d05ee1b1c07c85b9060e082c40a86c50d7e2ba45ab89f50e7e148407f86f310c22a8462785ad0d96270c2d285d5140602cc32f891101a60efa07fc2f701f22d5c2dc836d06ae06ac4b481df13b103e6363809b018a037c07480f1102a06ac4fa86b90d7e082c50f8a2101f21cd41b680fe81f3343451f81b2813728740a1844b0d8a05a402789f5143e147c36b809b0d8e05d406280df01d220540d5820b0a5a1bb44308755154229fc6278a031386138c07c820700c207a20bac3a715a228742dc81770e7e270c5718b588137050c07f836d06ae06ac4b489430416085404d40ff883e0dc4462881506b203fa0a1c03112a224c40ba8142822f0b84292811682eb1be4027812e828700c44a8893102d20d4438e812f8646287a07cc601143e17a42ea8a1d00c2138c01883a701f2031406f80ed01d203c440a81ab13ea1afc105812f15a2050c08886f1049608a4221808d092602bc01784cb0b3a1c3c2a584610c7e0e04146412f94421cd4608834906da03fe2d9896881f301840e38777099e06ac3008a1f0b7217543a78c2681e72cec03084e3006225441918931042a03b41c58307076e094a052c0610062254417085ff07762ca4219806109c6085440a80df1ab1021e1728085010e0c5c14088f3067e0dec2cf81fd102a086c17c82d8807709fc466806912260c2437386f913ea1b240598a030e36021c042803b12d203fc33a82810fba0dec07c833f04da1cda01dc08f003a06ac0f18c7280730a7c079833a803b1b5c29086ed10ca2acc42d8aa5033621843aa88670f0e0aa45668d1701a20704357812f02e205d414f803b003a00e2034c27f13ea1b5c543866d113a26941a4838307020dbc0d589690a5a2f6468b87fb10b6219c35784a3094217541548aa50f36172414f8a030e36023c042872f0e9a1e7430e82c500d2080419a80a5112608ca235c46b059609fa235c2f7002a233222dc32912a110ce1918930832b06540d5425785e21e4a034c27b04ea01a412b4431941605b44ac42cd86460b32213c71b1289104651e898a872b000c3368525081632ba1c4c015013d0c365df884685a30344067892a85970c8c12dc03112a10056001801484b319f448f40a3865e24aa025c25904b61e52020c6bb0006012c051804b008205a4255827e854b0d9426f890684ff2a1c4c2404b968e09fc16586bb065e1afc49840238096008a13fcb4700620c3435d895084ef137c103c56916e1045e0f583c8802b00544d54041800609fc02086bf022e15ac2b287a719f60e2419782cb03d6081a08bc4dd0e190106208827f05a207ac08b84dd04ee010429f86bf1232000c3db8031064626b2020c4dd04fe0a9416880410ad60e52168c27f0d7a137420882a5108e109c02082d10ad61e9c08a44278596104426e827f054a211c13b86bf022e000c29f87b7065e2462208c27f092e1374386856b142d0b4600180410b2a159c27e42a585a21a8213fc6bb0dce2d6c4c2832d16ad078615189fa83530c8c4a540a38d7a028a08bc4dd0cb1028e4fd886b12fd027e6a389368137028c0aa80dd03c20dcc314818d0322026c04f84f90951027e1b980a302aa03740f0818d0c52027c66b40a3886620ec0518117087e06a423586f083530a9413640a3886620ec208884106e6109c37381e104fe20e44a18431090a18b40d480a2886710cc41c86c31029109e1e988271b4e14f421344338f6a2bc213fc3a702f609fa208c04f03be0dcc38e83c284ff09fc096440f923e33f44c6428b80aa051409e84c71969084613982110515102e0cf898a86ef0d5c40f41c983722e52056c3f7039100e601c80ac861703140748bf30a4606aa0e9c34d08b504be29184a7101a212c2c086cb081612da053c1e10355013e35c86ef1a8e013c27288e309de13d40018169092a1ad44e18a0308fe1acc51080b309da0d241b4857e809f1b2409780a7009e044e2628468809f1c540b486ef014e044c35a86b31442074c501804f0356264442d8867154a2a44185854d00c210b40d586b31442029c377840f03ae)) (q (ReplayFast.packedGroup 6 0x114c013829284830be4175837884670d6c1e3420b927201440f380e11319079e0188025865e2352004c009004a0a9c10e4187865225620bec1e7122104ee1b983be81eb067c27080e0810303840cf405584160ae2023c22d03fd00b607f835e8017117c020800300160154344868b0c221a3c34680470466093412982af04821b0c28d817d023600b41b2808101d204ec21e844c81030154344868f0082117c308804704660934157800300161a2c34686c30a3605f408d83650776090401681870c2e14441838349071a1134284808101ea0be44498c0884832ba4023417d908e1172023c0550d1e1844005845f0082000c1348927008d03be07787b680ab000c005817d04d2010422f80550302011a077c0ef1359011e02381d98822255a0bec04108be01540ec817d090a1b0c28d417d80161b0c0be8ae88467085c28d873683b30154005845f0082000c08d852505c204c42c786a30be6146c31b413185c214941e340558016117c0208003088204c4134811b0a4a0b8402a81e507060f220c3cabd131904c6098818185c2249a098c00b0c4e04c40bec98502e70c9c4a8416581c219f2099c5ff09221494560411b82e622ec45b832711a503d60b9830309ce09fa077c323123101464ac8323127100b6298802d0f8d011e07a80e108a900b619389048017000c020802d008e001422f80510c4e002c29886c301e901460018005005a011c46683311309011e023802d00a10156362844c80a30b8429283c7008607b40ed822f062a0cd41258063000e1c6c08d4047808e14941708051078e010c2c4832506bd01460238913050e117c02080510a3616bc33a85f305c2149407783c7035e07b42c784210e360b9a028c0471226000c002845f008211043138051089a0e0c2354051800600140168627119a0cbc3628930808f00b4001800508be0144298800b0c4e01544c28331008d002e005890480ab081c308837880a300b40018005008203d410b8412805b00c40018005008201542a4817d00a216442c684f909ce03d469f803100b62f2420b802d04a61a2413f835e805b00b4095c20b102903d6070840e80a305f402a854908be01441b2808d0982125c02d8bf9030e0204015869500fe0a24129405180aa03d4080867507ce000c00284bb05ce014409583f702ca00c40998531183a06f2099c22f02fa000c00283e700aa152433a84bb05ce01440b2803108be1444020813303b21a2c10386950562060412641d98082020434b868d049a0d7c15881818c260a0c4828b5506c6349a099c22f00aa03d42a480310006001422f8041014e04cc22682510d8a1a2407082b10c2624120bec0550cea0f9c001800509760b9c028812b07ee05942a6853b01ea040465240f587de342a02ac003000a0f9c01885110116076408783150f620ec457b812b07ee03d426c81bd00aa06dc2a6853b046631ba02ac18102fa054409e8055047a20ec18380e081eb043c0ec845f008203d429d84e7093a06da07ac10f15ee1ec418a81d9011600c4001800508be01042608ceb077a091412084a3036e161c07a44a38a1602fc226883b01e2038207ac08b0b0a0d74351861101e91276285844c89170ca4466446b88d624c2244c59f0abe172a23cc32f119911d6197832304b62332225c32f118111260ef83c88867138c17344298c8a192c1bc441982d2185419f437f89a606d41bf44018c8a0d7a02bc05701ce05121f1c54d06f50f4624c80ff181a1b5469484cc8767122c1f1842a875f0a140a98340871f0c941bc416782ce0e3a07ec16701f906ae0b3854680ff059c03f407b82ce01ea03cc16700f1058e0b38162831b06340d5418f831e06aa0c8c19103550e361c681aa872b15040d543918a6a06aa0eac1d5035501c603881aa830f061c0d5406d80da06aa0bec17d0355039e07381aa8307060c0d54189831206aa0f1c1e3035507760ee81aa83bf077c0d5437386e606aa1c1c3830355037606e81aa81d303a40d5415982b206aa0c0c1810355054e0a981aa82a305440d5415782ae06aa0aac15503550e2e37c857886ff1be42bb40f58df203d21bec6f90cd105a6389816886f71c340b443798e1605a21afc71102d10d762b5816886b712f40b4435188f205a21a5c5ef02d10d162b88168867315b40b4432d8c0605a2192c66102d10be6200816885d71c840b4417f961e05fa16ec0d709d50b5e1e8862a835f00c40d742d58006127214ec5d313750536070814c80a7085c029411585c20452148c2d70c1d09760188ade802b0bdc00a42118702107a0fac21908e907a614e81f482e70c940b941bf820e09aa0dec26b12fd05ce49f84c90652262a0a6c91f0646130a098c003143d02be03a881f10ca2acc430875510b607a415485210dba0bac23f8b950af604c423381bf075e0cec19c8507029a1e0c3bf8753100609742b084eb1779021632284ad02d101d603a82f7010a2aa40708390810b01d41ae81ab06960d6c1a482f7015e021403887af02e609942998273052105ce17b835b06960d740d58075015e1ebc0ee807106fe05cc2a180e10d661eda0b9c2f706b60d2c1ae81ab00ea02bc3d782dd03ba16ec1a486b301c2173a057c34b19ca0d740d5835b069202bc0a9821b011902be1ae81ab19c601d61ae81ab06be0d6c1a483a7176605cc03a80af0436) (ReplayFast.packedGroup 6 0x121c013826307d9023e0018a1d014a02a44c2801901be0e1c04740df824a2332054c9f5130a006449880df143e02a40ef847881bf0e1c6b5814880870e1c02140a5814a261402ac38700a9034e43b80e71029029605280bd80320382054c02b1442006427f8930814b287c0528351098a106a052ca1f013626140cf801912620cac466831f12a20c6418b8379021e0abc04684ef0982016c07380dd03e61ed204dc38703ca0f0a049c3211199023e00c8142810f0dec1e2835d0af900ae00c802b130a03845a3407782b20d02036c35d059100be00c8475126100ae3738019126211d45ad4019899e01b44c2802b143a00bc00c884b14ca024c1c08c270705006603b89f50d72287c0368985003223340158a1d189e270c36585ad0baa026c281812880ef1ae450f806d130a0064466802b143a313c4e186cb0b5a1754043807701e608d203bc02b143a00bc290806d130a0064466809b07060e045fb8865156611cc430875510b62dec3d5836f12d2270c4a88a0306160c1417880611a3e01dc37883b70442065c09e810112820c4c1cc803e805f023c425802e811f023c00c88cd014a03c44fa852d01da037c40a802b143a01b44c28a6517b22fdc4b483810b6500be00c88cd0056287435c8a1f00da261462789c301360e040478019119a029407889f50a5a031435c8a1f005628745fb88610eaa2fcc50180ed01be20540368985025600ba052c06d130a006446681eb0d72287c0158a1d01260e041b78969119e21845508177189e270a049c06d130a0064466802b0135023e0368985003223340158383013500ae0158019119a1ae450f806d130a269444e808f124e024c1c0836f070625a4294803112a205b405d8a03014a270a049c019119a01b44c2825b003223340368985011e249c1df81df1222024c0368985042224441b885b90e6e174409c8814812700ac35c8a1f02da280c29486d700da261400c88cd06da1fec05288930cc5023e0368aca805701b44c282e100322334015806d130a0bac0498969011e2ed44328ab30a520f1c0dc8911064a22fc1af408f85d60e0c021c1df078500ae03681811309007636b874d0a2e202409340198d72287c03689850032034c4a8801d0a4a287402186c513ea14b401586210702021c365884b14ba2c64501830d0b15021e35c8bff143d010e021806d130a0e0c00e805583ca15fa021c6b9143e01b44c28383003a079400c8525143a0d6c0698951077e0acc33a803b8bae192c2d68be507bd00ae35c8a1f00da261400c801d06b61494069895117fe046200ec0d312a2006408f86e70d72287c0368985008600ac1c5801d060e1b1401d808701c601541ab8969062e07f419f4055860e0b6c02a829303060efa02ac69500a9021e021802b003a1b144fa852101a6254400c86b90dce0e2c08f8a1f00760c1c062806d130a07041b6835908de25a4501862d010e22f2015c0430d72287c0698951003201b44c282eb143a00ac183834907020dbc1c186c50e7e25a429489f507d622b436e84a1138616fc3b78a028057034c4a887dd01a625440368985063202f4062801905d6287402186b9143e038c40a852901ee00ac4fa8675046e16b44258c630e6a185c310834905a60a4a021c6b9143e034c4a88019023e1b9c39b812b011e0e2c362803b06da0d5c0218968811f04ac39b86b9143e01b44c282eb143a0c5c33a822f047616b4595884b14ca309c1c1806983c60efa021c06d130a0dbc0aa8340807b0d040a9808c8033034c4a88019011e02a435c8a1f007a19d451f86c500d100f635c8a1f00da26141b7896907060e041a489a51a4e1b2c28e884b14ca233c5ac8a1d0c2e187417086a90f32270c036898505c21ae450f86cb10920aa44a88675078e010c0f6829515f61c6c0808a03015a0fdc44a803d07fe1bfc17a4019811e01b44c280a906de25a436e838106921ae450f83170cea08bc423823305661bc4170835d143a1cfc51f801906bd023e036898501520dbc4b486dd07060d2429481c1156215341bd801d8d72287c036898507060dbc4b4832912a20d241c08d6314061c6c047801d090102a635c8a1f00da2614054845a82930f0c0ea857d0781042e0f1808c81a7047c35c848b143d01b65748173074e1b1420986bf144209ac0a4806d06c20bdc4d28bbf06320f9c33a8d3f0fba0c5c080810b021e2054110812b01da0f3c4e1831b0846287406980f9015501b61d384130d8a2ba41d382450a3e09ac193895107ce128418c8101021634fc0ee805b02560c1c13087dd0cea0c5c4b48815044201b401b83cf07ae270c0bb852103a504ae10a812a82931b1428f83a704d6104c1288a1d0292092c1c688070a5a25a4246886115421ae450f85d1041e1d144e1424b874e104c0a4826b0a3e092c39b8307018a09fc4308bd9096a25a213fc75514fe0f9a0a4c6b90291094635c8a1f02e61f741d384130a3e09444b486dd069a09ac35c8a1f0632042c40a841f071a14b42df867484a30e9c209880704a2254420f85b3154e2052128c6b91635092e1d388c50825091607484128453053413e40fb865222d2044c35b03d601fe1e386f106ba0dea017c4df03d61b2403083b101f6044436186f1011208a404684930b4601fc017846109961672037c14503ba34fa016c403005a2bb2013c06f08be)))) (q (q (q (ReplayFast.packedGroup 6 0x299469784488183059c19b878a80130a242f380c102ae04f44d6823d0cc9000e004800285df178400141938326000a115c22b00050b961878002835f06bc00142d5880e000a0e8c1d100050b2658380028317062c0014227844e000a029c05300050b0e3048002843b087400142bf88b2000a15cc5e300050ade3e0800285631cf400142a78cba000a072c0e500050a7615f800283eb07d400142958c4a000a148c29100050a3e2d080028513248c00142879a82000a142c7a300050a0e5b6800284ff2e4c001427398ca000a137c39f00050896112800284d7189c00142638a4e000a106c20d0005086610c800284c317c4001425b87d2000a128c6330005092e2898002849316c40014245856e000a11dc5f30005085e10b8002846f1b0c00142358d76000a10dc3e1000508562fc800284231ad4001420f8c421774604420985a60f1a0ffc34b0aa107f6310836d16b107ce038891c83db1b040014033925a00cc49241e3864612920eec52d123e053406b836b14950756262839683a703dc236833c8393029c14e41c59272009451941ad9656210a0d4c37f0999067e588871a802b00544694199856600ea0c1c44b124900ce29b84e3046a00cc079417d83fe0df2015c8d303be00aa0b9c2e502c7002c08a404b86aa012c1d540818102247a0acc7610ecd050e17583cc82730b4c1c283190cea0d041df81ad083214340608162825f0f8c64d412b97060f2a094c3850afe086c488412783aa078c5df808c8247009449c40f380c217a40798144821f077c08786ca82170754085410f90962994467891d01ff0dcc59f803d877e0b7c01e40f78062014207ac031129503ce67486f102f901a61b98bbf0682054c01e86f100d103c6002826881db0acc48e80eb83be04ea071c3691919037e17082eb078d034e23b83d7085610cc21240cf8bd2114205ec0e701ba2102059c1990aaa2d4a057c35b078e0acc378835d06be191458b83de815b0b4c31c40ab89fe06a2049c16f124901d6166816f127901be1ad837a80bb0d742cd404f80c213c463f83b0805f0d9402e83e6805703ac44d401984de0a3a006c0a701d205da001c019126200ac510800d06d601bc0498075005e287c00183a5024a013c466409380562884006806f0a520064498836b00ea00bc50f8003074a35ac05588cd024607044e188ad172a1cfc40682d314ca0f042468092815701d40178a1f074a000c037802b14420064498800d06d6013e35b80b3009e27d203ac019130a0b0c00c893100de00ac510800d06d6000c03a86b713ea035c0554075803224c44c2832b119a0e94006806f038a00ac510852913860c7c4a883e7172a202c33a85d9015101be03a802f00322614040806e80eb01d40378a1f033e044c4c24093870a25a203ac0ad130a01d400680191262024c056898500622334067802b144201bc36b836b074a131435b84e913ea020c60b8a03094e1264266886d152d02b607a806e8127254400c8931064601bc05680191262287c049802b144201bc1d284c5074e1b5c00c8931001a0dac35b8ad109de27d436a80d7182e17ac6948209140502b600c8081130901fe186807e80eb00bc50f406f80de287c03a802f130901d603780bd143d01be037800d003224c40158a21074a0d4435b846913ea270c274852d01ae01d40138a0307ee0f8c63740758bb2003400c893113ea035c0158a210a5a104c1f38bf301521faa037c951003224c4097800d003224c40158a2106a201bc35b89f508d214b406b89c307a2280c1908bf3119a1fac56884ef12122dec2f5874b07ee15344a082d502020fba037c019063e24c2013c35b01fe0dea006c01900ea02bc0068081130a00bc0188a1f119a04941d2400d815e01d4013802b14420064498800d005e00c450f812300060e946b586b713861cfc27489f51a0211fc2ec852118c602b440681c8801b02bc03a8019126200ac510802706d226146a580e1119a287c1f380030e7e034c27a86b700c227d403785210942031400682fb1a55034e0138019130a038450f83a505de00ac51080030e7e01d46a588cd07ce02bc4e186750bb2300c0548832815f01d400c8931005628840138369015e02044c2802f0062079450f812300060e9426289c309d21cfc2ec8d1105660f1a057c075003200ac01380a5130a352c07088cd143e0f9c27783a506a211a436a89c309d2175421480a910662aaa056c019126200ac510802706d20f0c1e38373056625a436e8ba081530c6418b8101044202b2052c35b03ca01fa03ac019126200ac510802706d2254403a831f06460c844c28a1f119a000c059407592a20064498809300ea254400c893100562884013831f0646261450f8143098a0e9427783730daa25a405885ea80eb254400c8931005628840138369063e0c8c1908985143e23340ef80031ad6050c05984ef121201d40c4806d0b3501d60a28249078d01c60f2835b06e60f0a013c01900e2038450f86b700e200640708a1f12620e9419588cd063e25441f3819f00ea02940158a21113a09ac01389690dba02bc5de89c3018a13d4030806e804f01c400c8931063e254419588cd014a00ac1428573075e034c69f827303ba009a038c98500e200bc35b8a1e811f0e1c0a44071930a00644988475011e287a013c071032a06340ac81550a8a) (ReplayFast.packedGroup 6 0x7b44fd8521080a0bbc0308a0909422e445d583d7018a04f4080894107ea0fec20184250f7a191423b88230bbe19fa011c0cb12220ae416982d50afe074412982a703f60e1402d822d108200640468295021205741824021800e255c04f82e9057207b44fd8a330a4226bc45386d7135609a401181ab1322035c1b5885b10ce21844328bbd05522a9454887870eaa2acc504830105de08044e4846703361b6c64783d700420f6412480370406012c3a387430f2a25bc3c08161029e01e40488a2d0ece12e201bc28f05920e2c0e5825f12dd008e51986d705d20e9c0f689fb0a4226bc453803706d2068c61c8a0910b6218443282ef05522a943aa8ab31392119c04b819b007a0dcc4b7839b00720bd419d859305ba0f6c1028067004500f60ef80cf07160f0a01bc38703a2010c14e838a800f08dc003800981c20962003c237046a07b400482b90196001c4a5895912361484134891109fe0da401b894d007a2514576803e807b1284065891109fe0e9c0bd8521057201841208495017e188442d886105f62dec3aa800f17222fcc1eb80c5027a040443e8941031e0fd4050842508ae127a01bc91b03da252c0658269122213fc1b482ef019a2512003c2b903da002402889ab04d20c8c4958521010a24b40038349007a00dc5768925007f100c17c80e2806f00f40f6892b0a42032c48882b9080a018401f8241092a2fdc310885b10c2218c4328b7b0eaa1fa45598b9117e602cc2398036807f0184202834903da24ac25085210196244415c83a706e6247436e83770cb6216c430886310ca03145bd87550fd22acc09e8b91016604041eb894107ea0fec20184250f9a191417c84770f22125455c81cd0c42171a01ec349019624441c3838503a2082448e892505d61b7424a85dd17a1001e0428009019609a4488832300a2050c24a857f0c42001c0958924800f050c24a82b9019624442bf8621125a07b44958521080a018405d87f9101a20d40598007119611cc430875517222fcc01bc3d7018a04f4080894107ea00fc2018425056a0b3a003c2b9019624440f6892b01761fe4030857f028600f400380e7043207d412d828b006e05a423181fe807b01840a18495122215fc310892d0a4201f43aa88610de600f413f407d97222fcc1eb80c5027a040443e8941032206341fa8461014201f205dc061028612542bf86210a42299463186f3018a09fc257813c810b01440f6832312561484134800909760bbc0198085069202ec066c0cd01c7083c24a40cd85720be417582e10d3a0bc403c40bb819624441c28209123a006417586dd0c2e02ec24a4085897600cc17781ed1256032c4888143092a313c429885115661fa4042857e81970cb415b40bf8c42038a042c939124a148412084950c42177423f867f010a15ea009c6f1061d002611a81ed001206f408d8107127e05b411b814c801308dc004401181d209ca004c1ed0026075c00484bb0022185c134805105de1b5c03c8495017608f416640bb83da24ac01985dd194501e6128826b01dd004600981ed04d20bbc02882b9002202ec1668323129624f41bb816f10ce21844aa8a910eaa0b84331821d019601e406b80bf0fc901e608680dd0ee601e404640cb907e030e116828480f3054406140118572014413482ef002607b400882cd06460da44a585211872349c43085dd0eaa01e406b80b9017f2b6c10083d7049101e61d380cc8023014436b82b9001209a4177801303da24ac490887f124a14840d481ab06da2f2c5e888610bba1d5424a80cb05c2198c10e8079018a03f405f865b15b61b6c00886af0d5a0f5c1ed83d9049208041a3825504da18143328795044207e203cc66312220b841e382b9043a01e402d87731652043441c40798cc60ae410e836d1796216c55282ef00f20234088821b0486191434883f908ca15340db815b06060a12121c2b908061a4c42c83d4843703bc24d85ed0d3d06a60f6892b06e6077c0c58c4f18e612520c5c3730dae212c532839d0c421254067c1df18e5004e00481ed0316004c0b582ab086209a40d480cf08620d4c1218d3283530e140e881568317092c13180ee802709a40048013035200660f682b905aa0b4c0c582af049a257c21b80188353138c1fe81a882ab055421f401380120e14009815783da0b5416982930315004e1c285b305aa0b4c0c581f5051a086c1e98265002500260f68435088209a4004830d0aa2075c3318313122204340b0815702ce31ca0abc0dd02ae030a189c2e1061d0c360048269048a0e2c15c82d505a6093411883e4801309a40f6830d0012075e0b582ab08620da4067c1a316710026220843503da033c0b08051057202ec19182cd129624f40b7852112aa0b84331821d061e24441f8810d049208046b680c501ae002406140bb9256246c490887f123a249429080ba82c30ae4220815f0de20c3c008816109120d1a0afc1d7022215bc0af81b6861f0ae410e837505090c361348435055f07440f682b905a60c32067c4e30bd2199c1fe80cf0cae0abc088837d1a6e20f4046430d831608741f8430b86920e1c5e5802484df09bc149c95f05250ade11882b6860f092c1318b54810f0d6c1c28086860b0d140db423b84761252181c22d07a50bde469832b13150bc619c835e847b17741c58c4f0796046442582b30a52)) (q (ReplayFast.packedGroup 6 0x1b742df849505c203941418843007a068c14088c88073001c0098521004609a400e88b5123a0d3c36e85bf092a273c17080e5050620e401c803d85d62efc08583c680730ddc4328ab310c21d5442d8b7b02420a04496403385c20a0c072883916220cd40458b2a804709a41c3821505a60b54126822f021615fa00ec06904d1004e11b81ed001f028c4fd40078422001a005c36b0171001e33a800b000e262c5f68956800f08dc1348007001e004c0f5835b00d9004e007800700dd003e11a82370016027c51986d70816255c0f689fb135e229c003801d001e004c011896f06a609a40198bd914d200e2019c39b06a60ba436b80550c42233c597843910b6219c28381a10f560aa45528a9107560bd425c82dd060208142c980b7018e34c43b4879903d1008e005866d0572255c04f82e90dae07b44fd840b114e001c13481eb004618841b486eb10ce2184548879b0eaa00e41b98033167e14441ca87b70c0a00f41528a0909422fcc0ba846701b20b5c0f8820303ee09e413a80650566063410e8154807b037405e8017008d00e6005895705d207b44fd800701ae305c1808a09040209dc15c86f104a60a9c02d89a88067001c005840b03d60ae41b98b3f0066037405e8017045a05f4349403383d600f2011c3850592055a009c00f001628cc00e8957013e0ba436b81ed13f6102c4538007002625bc1a9839b04d2074401182ef0c42233c06b8a09109a10e442d88610942095c102820302960aa416b860d0755004e15c800b000e07b413481eb004613c41778061038e0ec402784a9036a005c07e84af1a3e0ecc1dc844d0b35003e0058a33003a255c04f82e90dae102c009800f12de0d4c1cd8269006618845978147087100ce005840b12de0d4c21a86d703da27ec4ab800705aa0b4c1578055054e185c06b8c1704622cbc1878a09054a153428740138016027c0f689fb000e0e4428480d706d6305c1348a0909be10b4268871f061d003e005809f03da27ec5198957000e00cc1b4832111a6003c06b8c171412137c2b1815f085a004a019c2b9000e0b54169838504d2094c0f58b3f00b604d200ec00b0816001c51681d505c20b0c1e3400b846a002a00cc4a901f9002e11b800b0032007402881ed000e09a40b2832303d60d6c120894b0412125406b852d17ee21843aa8aa114fe313c4a682ef12890086122826e801701440f68019037e19f400c801d06d607b4003800b04d20c8c166894b0a5a349c0c085dd0929002e36b8019003a0dac0f6800700161254134832303a20bbc278894b0c4225345a281ed018a03cc684400b800e149417086a900160ccc1344019803200740f6892b127214b448d8007019600cc4928021092a17746278c11109624745328bf70426211c0434033803224e448d801d042607b4495852d000e0e9c120849504d2074401987a517ed006600e893903da06fc48f892b0a5a246c003801906da30e4430875515420ca445a8033124a313c01bc181092900ce48f81eb03da24ac2028177169a00ca00cc2b903da06fc48f800705a60b54016826904a60a9c02d8231011a09dc576840300320df421b8263055d00662928245015a0062016c1d104d100862f38020803b0074004402185f2081c016401d800e007401b835b00e2090424a826900860084028832300e9008649c809303e5007601c8037000e0074134802100a2015402b803f0929015e0f2813080970e1c2bf402183ca24e4492891d004205bc09884948043079446c857e803b001c01b8373004209a408b8495003a014401fc6d706d2188437588611542313c166401d86e6045c24a802103ca07b4495891b1272249431085dd189e046442885110a3214ac3f481ef003a2bb401e80dd01ce20e411682b0807b0dcc0c8815312d500760f6892b124a313c4258a6510922a9436b887f12420ae425d84df003a065c1d186f10e0a19ec10e854d0c8a10b43498838803b193c00e83a10cf500861b981e5074e07b416981570496098c007822700420c1a01bc037001100e60b28080806f001c134802383ca0ae427880610952015c442820d03650086096884e801f0dcc03b4007846a08dc00381d9046e07b400389fb146614844d788a7013e00840658241145a09a4488802306d202fc310885b10c2218c4328b7b0eaa1fa45598037139211fc2338ab90af6067401c80d7001e11c401e4039800e027c5198021048228b40f689fb04d2008c05f88651566032c488862110b62dec430875510c61fa401b89c90a4211fc2bd854d0072019c01f80dd018602f201fc2b9043a032c488800703da00fc57684f70562047409f822d011a0424420403f81962444483804b002e04343b9803e80cf0acc1dc84010d05012e06589110572094c153821d00b604dc1168841007f02340a881b68073001c519809f00420904516826901962444011862103da27ec05f885b16f621843aa88630fd200dc4ab82e90572148401c8a0915da13dc5f982b1018a25240a24039946628b44fd80bf10ca2acc4e4852108fe15ec55c819d10c21d542338369135e229c25d80391a5600f636d82050406331201cca33145a27ec05f88670f3618841b480c505fe00fc01c8017021a04f412383be807300e401e403f832a01945c2403d857e151201cc43508821544124895f031a142c0ca40378572) (ReplayFast.packedGroup 6 0x175c00985ad1092298440088510fd2214c559884b14ca2a94336838b004200d40138042806b001c32582ed0bae000c1d38939124a1b5c5b2867b072611fc3b0868515721e7c14c8095058100a60108013007200c40148051000e000c01a85db059900e60098021006700c4255802d800e000c24a823b05c20b541478245049a257c1624029800e000c49c89250a42176c3658d2710962994014837706da062c48e4029805a001a010c007002600a433685ad0716212c429885114ca2acc3f48021006602fc0124033800e00a4336838b0b5a212c5328853156621443f480210616009c0a44029800e004c00180330052060c2ed8025006b14841b48d268053004c007c4ab0006125411d82e105aa0a3c0078225049a00a41c2806300e60fc2019c00704d2004c0018939124a14842ed86cb1a4e212c532803306da0ddc034891c8067001c009802d8006249449c85210bb6349c1a484ab001f000c24a82e1001d004e0098031000a00ae0f680a2804f26441054021800e000c49c8925116a11fc64e81b10c42023a00cc0070c960bb423f8c9d0d0a1a64311861b057a05643b5401383da0782007c2d5092a08ec010400d8c420da46264003846a004c0898237000608dc0e28237001e000e0f68031000e004c0f584f1001a0854030817700060062007c237001d0076003852d0bae1b5c1d484bf0b5a04640d3884b0c32187c52e80d1163205fa007c013001e00461ad807f04d1003e0788007003a003c36b81ed001a009c006802b06da0044016402b800e1b5c00785bf0039009e2d685bf10960dac52e88b5125a2c64495401f91a60e24516401d801e1b5c009800d003a125400f849104c20db461c885b154a058c29285990b2a15340ed87a717ce1a8a00ec013092a098400e841d04d204c45798846803b001c00984db05ce003400f8269122604c410f813302ce076c4238d0b055a34641a3400f83da0034296800e8027084411b801d146603dc009401d804e004c006801d141208dc04f836b047e07b410a81d105d227ec01a847104021d5468f886105c2309c24a4027846e004c01881ed001a14a400e8013042a07441b68027123625344a580d7177a005c68986ab092a0c0417082011a3d009e006801303a20db403082150a520074015832302d50076009801d146600cc07b401d802600cc00e800d002607b44fd809f01ae0dac10a806103a20b6411f820105d20c0452b88611322309c013831c803b004c00e803389c601841658052803b0034294821500c207441b6801d0057009c00b8494804f001c01882e105d60e3c11c401d800e07441b68061042a00c429484e30dae30e443088650eaa2acc00e85bf092a0b8410e8b29110a04342548141037203142c080d315b5004e11b80131466235449c832103ce2562009c007001a004c17380f103da028c27d8269004e22d41b58d090e6a1f742eb849505c2017c5df82830359009e003852903820cbc168892d17e611bc3aa8a5d101e212c64d85ad0a9a1254175837a802f001c2eb8c0a8027004c51988d50246061c10a8217033d004e11b800703da09a40068215000a028c009836b1a120cbc39a85d7092a0b8407282830502210a009c007042a22d4068801106da1cd42eb89350066083410c82811071004610a82d5033d0036108801100260034008801303ca00ac519801700720d6c01384f103ca00140bb804f0312017201cc35b0785005e0e8800709e2079411f800500ae08540308173076212ec2548a2d10fa005c058824f12de110c1b98342805700ac07b8012805700440098031000e00ac24a81d10c42175c27881e5074e007401c8c8706d205ec10a806109520a2468f82b30de234441ae835b0b3500e6044800703a200ac24a80b1088e001c0e8802b092a07941b9821500c22cfc0cc8238805713c419984910a4a0e443fb4013846e004a011c727000d004e07881230022004c0118369000e07940528131092a175c3108898803f091408a4013800e00440f283a7124221fc01181ed125609a418480a50dae04c424a85d70c4200ec25f83a90b5a046415e82b5034e1e2c55085190a560f743b240118026007c1c18010803f004c01c8a33013e00f4002895700560da44d788a703be011c516805b06e625bc02b8007017e218436e84a104ae16a41b48bbd0eaa14845c8801f10ca2acc42d8b7b08ce02cc0328747057a0ad4391405780c208545048ac300ad016e00381df0056255c10a806106d2011c51689af114e2cfc11c82b30de2065c02d896f00ce019600380bf10c21b7425082570b520da45de87550a422e4400f88630fd2188423380650d020aec3a3864d0e45019e5048ac3039d019600386dd017e218c3f488610eaa219c3cd885b16f61884290836909422e445de825705f6007c2d385b70b6a09ec5b1806b0d05016e00382390de20b7c0a989010686005c221824e80af12a400b82d8808f018410a82e101be347c0d18017158612a2015c11f005627ea01cc0130062004c01c803d00a200c40038521008e12542eb862118120da4087404783be033c1a4826100c20b8406f8253165208740d1805706460a24023804480af24b441c804789c612a201ec1d1002500e600e830903da03d200ec1ed0545004e11b8269000a048c0038013004609a400e852100720da419782151172))) (q (q (ReplayFast.packedGroup 6 0x644fd80d7182e2bfa00cc007114e1b5c3ab885b154a26543b383a30c961c04433878710c20d9c17489af09ce009c28885390a621edc3028ae50a0a141c3c981710b5203540644013802a255c11a8a3306d607b44fd852d1872216c5528013004625ba009c1eb0025004600580010022003a00ac00712ae07ac00189c9046a28cc008864b0bb200541b480b10c4225bc00f8c5a802b07ac0254011830228b2007c0f10003003c0188001002208d400a401196ae0006005800f0002006400880070bae07ac057401983d60d6c5f7849480230b4c0f58232801f002c00880018016006400d8001006e111400380310bae192c0f580030b5a21244288a610fd22004007846d003a0fdc5f588a513d602d452985c10b520c4415083c70f2e0acc2478760803b0c8c4a2400f800e298432589cb12b20fdc45280b506221702000c00b0032006c01b800103d6000c01f8007000624940b785ad0076247442582b3077e0dcc53281fc800307ac11a800f003a074c00384ff00621b5c2eb864b023e000c2d684bf1092215442588530ab2156c5308a9114ca1f542bf880106920e1c1c2887b0a5e2c5439587c30ebe1dd421d8323128a0fdc4528d870002041200ec007127200a436b83a8801f125400382db048a149411d8291001e00c416a81fb0456125c126807b0589006e00380190036175c3658849003a09a40038003085e112a00ec0070c96000c49288b5114a040c0bc891a8037007424a40198016006c00c8021004a0c8c0224025804a137c0158031046a0142015c00703d6047c2eb864b074e1b9c36b862106d200343ab802716fa026442d817b05660ad41918aa501ea129433d8a8509b2069c06083be804b07ac0e981ed03d600c405540218032006c0108235000e175c365884b14ca1d5c0124027800e192c36b862106d200345ac847710b616745528a968043008411a8019003607b401286d7000e0dac2df852d053d0086005801b046a07b401282d303ca0e9c096829e8033002c01b8018803b002c1348003035d006600c800b092a006c0f680030306001c2ed82e10476149402086cb1096297406d80250d96212c5328849154a1b5c1b487fb16b2334422786170d3a19140c287030a02069c44b40198032006c00e832f11910076003800b092a00742ed86cb10a61f54292828f05220f5c23b84150092089200ec52500060a441918497084d006e005801b003a001c00189250bb6002c11a887f004224e200ec0070016009c496801b046a24e436b801d03d60ea4014c03112360e6c1da857e803b001c005823512721b5c0018083116a12fc00e854d00b224aa013c0070036000c49285db10fe08d449c80550043001c31086d700760ea425f8119056a0af40d385010e9a12ca00dc4950302000c07d81af1235006601881ed0059003e292809a801708d40038021001e000c00c89c9013e002c0418a33004e00a400d8c268053001c0138a3300062724041812912de2ed400dc85b10c2218c4328a610fa21d543f48ab3000e08fc294811f08fe176445385810af611cc0dd802908e20fdc64a876d0a9e294c00d82f3009a187c3ad829b0e5d00a6003854d06d6229c50485cd13f6035c36d8bab0ac21ab440282230ea5009e0038a33013a18841b48003139211fc2ec83a7004e25bc46786dd10ca00345d08ab30c9a0af408f88a7050e12c2013c1df01fd00860788019846a001c00c800f0cda002c01885ad1096299401080270416309c09c8bb519d9009e010800f003200c4034802700520cbc46a816f117100a61698387024e0efa013c007003201a4010800f000616b44258a65139625845dd81ed08190086003800f0006006401885ad10a62acc49c8925116a11fc0d88069123a05bc1698387077e06e455c8a80803308d4007800b003209a408f8003074e00840f1802703be027402883230c4205bc49e801f0795009e0038c4f10a61f543fa8ab3109629944248a6108fe175c105836b0a5232f443d8cbf17a211cc2c0857b0ec21a9c0dd88030eca158414b88188043000c1664019801e24e41348003124a313c4298ab31096299423f80190c4205bc61380ed0795007e159813a80330274294848d0b0224740dc8013870a15fa007c2350016003c51680190062004a00cc01f001f003c018800f00161254009c00705d6000c11d82e101be0fcc1928910801f001c0058003001e006424a80130306176c012836705d614a43658c0910a6185c1bd8ab3032615341d6401984d2125400582eb000608ec17083c704ba042a007c00f0055005619189588027001c0018939124a24d445a85db05d61b2c4298ab3025d002e11a800700060064519809f13921b5c005866d0c96176423f838b001a004c0028957000e1b5c169804304e2330c4c840138032002c09288d28017004c00c8a33013e008400280070a420da461c88671522000c4e48a2d002a21843aa846710ca2acc42d8aa514c20aa436b89af114e255c11d82e1004e035c00586db0cb6323c100820504061ab41ec824d0f2a088432885c3081216f2013c2e9023e066c1d3809701d625bc1cd82f506760b742c98205060100860098033003e0066003801300060084014864b0bae16b4424885114c22a943f48801004e00d445589cb006200644ac4035800e175c36b86211945009e00380290c96) (ReplayFast.packedGroup 3 0x2c007800d131a247c36b82290012077421780a70b5a25e409682c7005d003e000898d0002001c005891f001a14842d6884b14ba21244ba85d7045200245f980a905fa03e2006c003001e2a9c00640118002000c67f81c8801f03840008003001a125411d87dd107608741718d3e801b0004004400b83da00040de4003846e000c070800104220bdc04f400380021e144c5827d08f9000611b8211001e0004005808880030004002800b00020e9c00189c9001e07ac4ab809f002a00440098267000e027c1b385d90c96047c45386d70eae1884006885b10c2316c241847b154a1d5415a89950e020e8c0e18753100a)) (q (ReplayFast.packedGroup 2 0x27f2000c001000708dc0708002800300043d04003846a000c0008007123e00342eb898d001e17140058229001216b41728849015225e2005c00b0a42005a007c1ed00060004003800b001a2634207891f12ea003c0088013045200242d682e51092212c4bc8b7b14ca0fdc3a5887b0349004e00380010006) (ReplayFast.packedGroup 0 0x11b80030422001400080030422))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486810 : (runProg 6 (evenMask 217) (s2486810,get4 s2486810 0) p2486810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h50 h58 h59 h64 h84 h95 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3724,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z4140,Z864,Z864⟩,Z1814,(R u84 Z2693 84)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3904,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1108,Z2029,(R Z2881 u64 64)⟩,⟨⟨Z493,Z4001,Z493,Z493⟩,(R Z1313 u58 58),(R u37 Z2278 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z688,Z4071,Z688,Z688⟩,Z1537,(R (R Z2461 u44 44) u64 64),Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z4156 u50 50),Z917,Z917⟩,Z1865,Z2768⟩,⟨⟨(R u71 Z364 71),Z3929,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1146 7),(R u57 Z2067 57),Z2909⟩,⟨⟨Z547,Z4020,Z547,Z547⟩,(R u28 Z1397 28),Z2341,Z3299⟩,⟨⟨(R u7 Z720 7),Z4089,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1571,Z2485,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1002 84),(R u101 Z1901 101),Z2803⟩,⟨⟨(R u65 Z424 65),Z3948,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1203 u20 20),(R (R Z2194 u44 44) u59 59),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z596 u92 92),Z4036,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2370,Z3318⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,(R (R Z1654 u92 92) u95 95),(R Z2619 u59 59),Z3633⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3876,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1051,(R u101 Z1940 101),Z2841⟩,⟨⟨Z470,Z3965,Z470,Z470⟩,(R u84 Z1226 84),Z2257,(R u57 Z3117 57)⟩,⟨⟨Z644,Z4053,Z644,Z644⟩,Z1514,Z2408,Z3359⟩,⟨⟨Z797,Z4124,Z797,Z797⟩,Z1750,Z2676,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3757,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),Z4144,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1821,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z328 71),Z3909,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1121,Z2034,Z2886⟩,⟨⟨Z520,Z4007,Z520,Z520⟩,Z1341,(R u101 Z2304 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z697,Z4075,Z697,Z697⟩,Z1541,Z2465,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z944 84),Z4160,(R u84 Z944 84),(R u84 Z944 84)⟩,Z1869,Z2781⟩,⟨⟨(R u71 Z368 71),Z3934,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1165 71),Z2086,(R u57 Z2924 57)⟩,⟨⟨(R u28 Z563 28),Z4024,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u28 Z1404 28),Z2345,Z3303⟩,⟨⟨Z728,Z4093,Z728,Z728⟩,(R u28 Z1607 28),(R u57 Z2503 57),Z3570⟩⟩,⟨⟨⟨Z141,Z3858,Z141,Z141⟩,(R u84 Z1015 84),(R u37 Z1908 37),Z2808⟩,⟨⟨Z446,Z3952,Z446,Z446⟩,Z1210,Z2205,Z3052⟩,⟨⟨Z600,Z4040,Z600,Z600⟩,Z1500,Z2380,Z3324⟩,⟨⟨Z777,Z4111,Z777,Z777⟩,(R Z1658 u92 92),(R (R Z2641 u113 113) u123 123),Z3645⟩⟩,⟨⟨⟨Z267,Z3880,Z267,Z267⟩,Z1064,(R u37 (R u7 Z1971 7) 37),Z2856⟩,⟨⟨Z478,Z3969,Z478,Z478⟩,(R u57 Z1239 57),Z2263,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z659,(R Z4059 u50 50),Z659,Z659⟩,Z1518,Z2415,Z3385⟩,⟨⟨Z802,Z4128,Z802,Z802⟩,Z1754,Z2681,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),Z4148,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1842 u44 44),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z336 7),Z3921,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1126,Z2054,Z2893⟩,⟨⟨Z526,Z4012,Z526,Z526⟩,Z1358,Z2329,(R (R Z3262 u95 95) u123 123)⟩,⟨⟨Z701,Z4079,Z701,Z701⟩,Z1557,Z2474,Z3475⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4164,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 Z1889 101),Z2790⟩,⟨⟨Z387,Z3939,Z387,Z387⟩,(R Z1177 u95 95),(R (R Z2140 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z576,(R Z4028 u50 50),Z576,Z576⟩,(R u28 Z1413 28),Z2356,Z3307⟩,⟨⟨(R u71 Z742 71),Z4098,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u28 Z1617 28),(R Z2590 u113 113),Z3589⟩⟩,⟨⟨⟨Z178,Z3862,Z178,Z178⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1932 101),Z2817⟩,⟨⟨Z453,Z3956,Z453,Z453⟩,Z1217,(R (R Z2219 u105 105) u123 123),(R u122 Z3092 122)⟩,⟨⟨Z626,(R Z4044 u50 50),Z626,Z626⟩,Z1506,Z2385,Z3333⟩,⟨⟨Z783,Z4115,Z783,Z783⟩,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123),Z3654⟩⟩,⟨⟨⟨Z287,Z3884,Z287,Z287⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z2862⟩,⟨⟨Z482,(R Z3974 u50 50),Z482,Z482⟩,(R u57 Z1248 57),Z2267,(R Z3183 u58 58)⟩,⟨⟨Z675,Z4063,Z675,Z675⟩,Z1528,Z2424,Z3413⟩,⟨⟨Z811,Z4132,Z811,Z811⟩,Z1760,Z2685,Z3712⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,⟨(R u84 Z906 84),Z4152,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1856,Z2755⟩,⟨⟨(R u7 Z344 7),Z3925,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1137 7),Z2058,Z2900⟩,⟨⟨Z538,Z4016,Z538,Z538⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2335,Z3295⟩,⟨⟨(R u7 Z710 7),Z4085,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1564,Z2478,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,(R u101 Z1895 101),Z2795⟩,⟨⟨(R u1 Z401 1),Z3944,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1196,(R Z2165 u105 105),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z583,Z4032,Z583,Z583⟩,Z1469,Z2366,Z3311⟩,⟨⟨Z758,Z4103,Z758,Z758⟩,Z1647,Z2600,Z3614⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3868,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1028,(R u101 Z1936 101),Z2834⟩,⟨⟨Z460,Z3961,Z460,Z460⟩,Z1222,Z2253,(R u57 Z3110 57)⟩,⟨⟨Z635,Z4048,Z635,Z635⟩,Z1510,Z2394,Z3341⟩,⟨⟨Z791,Z4119,Z791,Z791⟩,Z1723,Z2653,Z3663⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3897,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1101,Z2022,Z2871⟩,⟨⟨Z488,Z3978,Z488,Z488⟩,(R u28 Z1291 28),Z2271,Z3211⟩,⟨⟨Z680,Z4067,Z680,Z680⟩,Z1532,Z2435,Z3430⟩,⟨⟨Z833,Z4136,Z833,Z833⟩,Z1787,(R u84 Z2689 84),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3752,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z869,(R Z4141 u50 50),Z869,Z869⟩,Z1817,Z2694⟩,⟨⟨(R u71 Z319 71),Z3905,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1109,Z2030,(R Z2883 u64 64)⟩,⟨⟨Z503,Z4002,Z503,Z503⟩,Z1331,(R u37 Z2284 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z689,Z4072,Z689,Z689⟩,Z1538,Z2462,Z3446⟩⟩,⟨⟨⟨Z61,Z3793,Z61,Z61⟩,⟨Z935,(R Z4157 u50 50),Z935,Z935⟩,Z1866,Z2769⟩,⟨⟨(R u71 Z365 71),Z3930,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R u57 Z2070 57),Z2910⟩,⟨⟨(R u28 Z549 28),Z4021,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1398 28),Z2342,Z3300⟩,⟨⟨(R u7 Z722 7),Z4090,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1572,Z2486,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1003 84),(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3949,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1205 u20 20),(R (R Z2195 u44 44) u59 59),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z597 u92 92),Z4037,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1497 u95 95) u125 125),Z2375,Z3319⟩,⟨⟨Z773,(R Z4108 u50 50),Z773,Z773⟩,(R (R Z1655 u92 92) u95 95),(R Z2620 u59 59),Z3635⟩⟩,⟨⟨⟨Z189,Z3877,Z189,Z189⟩,Z1054,(R u101 Z1941 101),Z2843⟩,⟨⟨Z472,Z3966,Z472,Z472⟩,(R u84 Z1227 84),Z2258,(R u57 Z3118 57)⟩,⟨⟨(R Z647 u69 69),Z4056,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1515,Z2409,Z3372⟩,⟨⟨Z798,Z4125,Z798,Z798⟩,Z1751,(R u84 Z2677 84),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),Z4145,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1830,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z330 71),Z3910,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1123,Z2048,Z2887⟩,⟨⟨Z522,Z4009,Z522,Z522⟩,(R u28 Z1342 28),(R u101 Z2311 101),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨Z698,Z4076,Z698,Z698⟩,Z1542,Z2468,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z4161,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1870,Z2783⟩,⟨⟨(R u71 Z369 71),Z3935,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),Z2117,(R u57 Z2925 57)⟩,⟨⟨(R Z568 u44 44),Z4025,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u28 Z1406 28),Z2346,Z3304⟩,⟨⟨(R u71 Z733 71),Z4094,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1609,(R Z2511 u50 50),Z3572⟩⟩,⟨⟨⟨Z154,Z3859,Z154,Z154⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1910 37),Z2811⟩,⟨⟨Z447,Z3953,Z447,Z447⟩,Z1212,Z2214,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z605,Z4041,Z605,Z605⟩,Z1501,Z2381,Z3327⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u113 113) u123 123),Z3649⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3881,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),Z2858⟩,⟨⟨Z479,Z3971,Z479,Z479⟩,(R u57 Z1242 57),Z2264,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z664,Z4060,Z664,Z664⟩,Z1519,Z2418,Z3386⟩,⟨⟨Z803,Z4129,Z803,Z803⟩,Z1757,(R u84 Z2682 84),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),Z4149,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1843 u44 44),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z341 7),Z3922,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,Z2055,Z2894⟩,⟨⟨Z529,Z4013,Z529,Z529⟩,(R Z1367 u59 59),Z2330,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨Z702,Z4080,Z702,Z702⟩,Z1560,Z2475,Z3481⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z4165,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 Z1890 101),Z2791⟩,⟨⟨(R u1 Z389 1),Z3941,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R (R Z2141 u44 44) u58 58),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z577,Z4029,Z577,Z577⟩,(R u28 (R Z1416 u20 20) 28),Z2358,Z3308⟩,⟨⟨(R u71 Z746 71),Z4100,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u28 Z1618 28),Z2594,Z3610⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3863,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1933 101),Z2824⟩,⟨⟨Z456,Z3957,Z456,Z456⟩,(R u84 Z1219 84),(R (R Z2220 u105 105) u123 123),Z3095⟩,⟨⟨Z628,Z4045,Z628,Z628⟩,Z1507,Z2388,Z3336⟩,⟨⟨Z785,Z4116,Z785,Z785⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2646 u113 113) u123 123),Z3656⟩⟩,⟨⟨⟨Z289,Z3885,Z289,Z289⟩,Z1083,(R u101 (R u71 Z1999 71) 101),Z2863⟩,⟨⟨Z483,Z3975,Z483,Z483⟩,(R u57 Z1251 57),Z2268,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z677,Z4064,Z677,Z677⟩,Z1529,Z2427,Z3424⟩,⟨⟨(R u1 Z821 1),Z4133,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1763,(R u84 Z2686 84),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R Z4153 u50 50),Z907,Z907⟩,Z1858,Z2757⟩,⟨⟨(R u71 Z361 71),Z3926,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),Z2059,Z2902⟩,⟨⟨Z541,Z4017,Z541,Z541⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2336,Z3296⟩,⟨⟨(R u7 Z713 7),Z4086,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1566,Z2482,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z997 84),(R u101 Z1896 101),Z2796⟩,⟨⟨(R u1 Z405 1),Z3945,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1197,Z2170,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z587,Z4033,Z587,Z587⟩,Z1470,Z2367,Z3313⟩,⟨⟨Z762,Z4104,Z762,Z762⟩,Z1648,(R Z2615 u59 59),Z3619⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3873,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1032,(R u101 Z1937 101),Z2836⟩,⟨⟨Z461,Z3962,Z461,Z461⟩,Z1223,Z2254,(R u57 Z3111 57)⟩,⟨⟨Z637,Z4049,Z637,Z637⟩,Z1511,Z2401,Z3351⟩,⟨⟨Z794,(R Z4120 u50 50),Z794,Z794⟩,Z1727,Z2655,Z3665⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3898,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1102,Z2023,Z2875⟩,⟨⟨Z489,Z3979,Z489,Z489⟩,(R u28 Z1299 28),Z2272,Z3225⟩,⟨⟨Z682,Z4068,Z682,Z682⟩,Z1533,(R (R Z2456 u44 44) u64 64),Z3437⟩,⟨⟨(R u65 Z840 65),Z4137,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1788,Z2690,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3754,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z881,Z4142,Z881,Z881⟩,Z1818,Z2700⟩,⟨⟨(R u71 Z320 71),Z3906,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1112,Z2031,(R Z2884 u64 64)⟩,⟨⟨Z514,Z4004,Z514,Z514⟩,(R u122 Z1332 122),(R u37 Z2287 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z694,(R Z4073 u50 50),Z694,Z694⟩,Z1539,Z2463,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3805,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z4158,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1867,Z2773⟩,⟨⟨(R u71 Z366 71),Z3932,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1158 71),(R u57 Z2074 57),Z2911⟩,⟨⟨(R u28 Z552 28),Z4022,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u28 Z1400 28),Z2343,Z3301⟩,⟨⟨(R u7 Z723 7),(R Z4091 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1574,Z2487,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1006 84),(R u37 Z1906 37),Z2806⟩,⟨⟨Z440,Z3950,Z440,Z440⟩,(R Z1207 u20 20),Z2201,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R Z598 u92 92),Z4038,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1498 u89 89) u125 125),Z2376,Z3321⟩,⟨⟨Z774,Z4109,Z774,Z774⟩,(R Z1656 u95 95),Z2627,Z3641⟩⟩,⟨⟨⟨Z247,Z3878,Z247,Z247⟩,Z1058,Z1957,Z2850⟩,⟨⟨Z473,Z3967,Z473,Z473⟩,Z1228,Z2259,(R u57 Z3123 57)⟩,⟨⟨(R Z651 u69 69),Z4057,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1516,Z2411,Z3382⟩,⟨⟨Z800,Z4126,Z800,Z800⟩,Z1752,Z2678,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),Z4146,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1839 u44 44),(R u37 Z2719 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3916,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1124,Z2050,Z2888⟩,⟨⟨Z523,Z4010,Z523,Z523⟩,(R u28 Z1344 28),(R u101 Z2317 101),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨Z699,Z4077,Z699,Z699⟩,Z1543,Z2472,Z3470⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z4162,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u37 Z1875 37),Z2786⟩,⟨⟨(R u71 Z370 71),Z3936,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1171 71),Z2124,(R u57 Z2926 57)⟩,⟨⟨Z573,Z4026,Z573,Z573⟩,(R u28 Z1407 28),Z2348,Z3305⟩,⟨⟨(R u71 Z736 71),Z4096,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u28 Z1611 28),(R u122 Z2581 122),Z3583⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3860,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1912 37),Z2813⟩,⟨⟨Z450,(R Z3954 u50 50),Z450,Z450⟩,(R u84 Z1213 84),(R (R Z2217 u105 105) u123 123),(R u122 Z3089 122)⟩,⟨⟨(R Z621 u5 5),Z4042,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1504,Z2382,Z3328⟩,⟨⟨Z779,Z4113,Z779,Z779⟩,(R u37 (R u1 Z1672 1) 37),(R Z2643 u113 113),Z3651⟩⟩,⟨⟨⟨Z284,Z3882,Z284,Z284⟩,(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),Z2859⟩,⟨⟨Z480,Z3972,Z480,Z480⟩,(R u57 Z1244 57),Z2265,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z668,Z4061,Z668,Z668⟩,Z1520,Z2420,Z3388⟩,⟨⟨Z804,Z4130,Z804,Z804⟩,Z1758,(R u84 Z2683 84),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3769,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),Z4150,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1844 u44 44),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z342 7),Z3923,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,Z2056,Z2896⟩,⟨⟨Z531,Z4014,Z531,Z531⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2332,Z3291⟩,⟨⟨Z704,Z4083,Z704,Z704⟩,Z1562,Z2476,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3827,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,Z4166,Z958,Z958⟩,(R u101 Z1891 101),Z2792⟩,⟨⟨(R u1 Z392 1),Z3942,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1186,(R Z2142 u58 58),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z579,Z4030,Z579,Z579⟩,(R u28 (R Z1418 u20 20) 28),Z2359,Z3309⟩,⟨⟨(R u71 Z749 71),Z4101,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1630 u64 64),Z2595,Z3611⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3864,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1023,(R u101 Z1934 101),Z2829⟩,⟨⟨Z457,Z3958,Z457,Z457⟩,(R u84 Z1220 84),(R (R Z2222 u105 105) u123 123),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z631,Z4046,Z631,Z631⟩,Z1508,Z2389,Z3337⟩,⟨⟨Z787,Z4117,Z787,Z787⟩,(R u101 (R u65 Z1698 65) 101),Z2647,Z3658⟩⟩,⟨⟨⟨Z290,Z3895,Z290,Z290⟩,Z1098,(R u101 (R u71 Z2000 71) 101),Z2865⟩,⟨⟨Z484,Z3976,Z484,Z484⟩,(R u57 Z1253 57),Z2269,(R u122 Z3195 122)⟩,⟨⟨Z678,Z4065,Z678,Z678⟩,Z1530,Z2430,Z3425⟩,⟨⟨(R u1 Z823 1),(R Z4134 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1765,Z2687,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z4154 u50 50),Z909,Z909⟩,Z1859,Z2762⟩,⟨⟨(R u71 Z362 71),(R Z3927 u50 50),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1141 7),Z2060,Z2907⟩,⟨⟨Z545,Z4018,Z545,Z545⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2339,Z3297⟩,⟨⟨(R u7 Z714 7),Z4087,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1568,Z2483,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3831,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z999 84),(R u101 Z1898 101),Z2798⟩,⟨⟨(R u65 Z415 65),Z3946,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1198,(R (R Z2191 u44 44) u59 59),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z593 u92 92),Z4034,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1472,Z2368,Z3314⟩,⟨⟨Z765,Z4105,Z765,Z765⟩,Z1652,(R Z2616 u59 59),Z3620⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,Z1034,(R u101 Z1938 101),Z2837⟩,⟨⟨Z467,Z3963,Z467,Z467⟩,Z1224,Z2255,(R u57 Z3112 57)⟩,⟨⟨Z638,Z4050,Z638,Z638⟩,Z1512,Z2404,Z3352⟩,⟨⟨Z795,(R Z4121 u50 50),Z795,Z795⟩,(R Z1735 u50 50),Z2664,Z3666⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3902,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1103,Z2025,Z2878⟩,⟨⟨Z491,Z3999,Z491,Z491⟩,(R u28 Z1300 28),Z2273,Z3226⟩,⟨⟨Z685,Z4069,Z685,Z685⟩,Z1534,(R (R Z2458 u44 44) u64 64),Z3439⟩,⟨⟨(R u65 Z849 65),Z4138,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1799,(R u84 Z2691 84),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4143,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z1819,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z321 71),Z3908,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1120,Z2033,(R Z2885 u64 64)⟩,⟨⟨Z519,Z4005,Z519,Z519⟩,(R (R Z1335 u89 89) u92 92),(R u37 Z2291 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z696,Z4074,Z696,Z696⟩,Z1540,Z2464,Z3458⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3806,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z4159,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1868,Z2780⟩,⟨⟨(R u71 Z367 71),Z3933,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1161 71),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨⟨(R u28 Z558 28),Z4023,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u28 Z1401 28),Z2344,Z3302⟩,⟨⟨(R u7 Z725 7),(R Z4092 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1606,(R u57 Z2499 57),Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1008 84),(R u37 Z1907 37),Z2807⟩,⟨⟨Z444,Z3951,Z444,Z444⟩,(R u84 Z1209 84),Z2203,(R u122 Z2998 122)⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2378,Z3322⟩,⟨⟨Z776,Z4110,Z776,Z776⟩,(R (R Z1657 u92 92) u95 95),Z2630,Z3642⟩⟩,⟨⟨⟨Z259,Z3879,Z259,Z259⟩,Z1060,(R u37 (R u7 Z1962 7) 37),Z2855⟩,⟨⟨Z477,Z3968,Z477,Z477⟩,Z1232,Z2262,Z3158⟩,⟨⟨Z652,Z4058,Z652,Z652⟩,Z1517,Z2414,Z3384⟩,⟨⟨Z801,Z4127,Z801,Z801⟩,Z1753,(R u84 Z2680 84),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R Z4147 u50 50),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1840 u44 44),Z2722⟩,⟨⟨Z334,Z3919,Z334,Z334⟩,Z1125,Z2051,Z2889⟩,⟨⟨Z525,(R Z4011 u50 50),Z525,Z525⟩,(R u28 Z1347 28),(R (R Z2325 u105 105) u125 125),(R (R Z3261 u95 95) u125 125)⟩,⟨⟨Z700,Z4078,Z700,Z700⟩,Z1551,Z2473,Z3472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z948 84),Z4163,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u37 (R Z1888 u5 5) 37),Z2788⟩,⟨⟨Z386,Z3938,Z386,Z386⟩,(R u71 Z1174 71),(R (R Z2138 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z574,Z4027,Z574,Z574⟩,(R u28 Z1410 28),Z2349,Z3306⟩,⟨⟨(R u71 Z740 71),Z4097,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u28 Z1612 28),Z2586,Z3585⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3861,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1913 37),Z2815⟩,⟨⟨Z452,Z3955,Z452,Z452⟩,(R u84 Z1215 84),(R Z2218 u105 105),(R u122 Z3090 122)⟩,⟨⟨(R Z625 u5 5),Z4043,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1505,Z2383,Z3331⟩,⟨⟨Z780,Z4114,Z780,Z780⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u113 113) u123 123),Z3652⟩⟩,⟨⟨⟨Z285,Z3883,Z285,Z285⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z2860⟩,⟨⟨Z481,Z3973,Z481,Z481⟩,(R u57 Z1245 57),Z2266,(R Z3182 u64 64)⟩,⟨⟨Z671,Z4062,Z671,Z671⟩,Z1527,Z2421,Z3390⟩,⟨⟨Z808,Z4131,Z808,Z808⟩,Z1759,Z2684,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3774,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z905 84),Z4151,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1851,Z2753⟩,⟨⟨(R u7 Z343 7),Z3924,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1135 7),Z2057,Z2897⟩,⟨⟨Z535,Z4015,Z535,Z535⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2333,Z3294⟩,⟨⟨Z705,Z4084,Z705,Z705⟩,Z1563,Z2477,Z3500⟩⟩,⟨⟨⟨Z87,Z3828,Z87,Z87⟩,⟨Z961,Z4167,Z961,Z961⟩,(R u101 Z1892 101),Z2793⟩,⟨⟨(R u1 Z398 1),Z3943,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1191,(R (R Z2143 u44 44) u58 58),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z581,Z4031,Z581,Z581⟩,Z1447,Z2365,Z3310⟩,⟨⟨(R Z754 u95 95),Z4102,(R Z754 u95 95),(R Z754 u95 95)⟩,Z1646,Z2597,Z3613⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,Z1025,(R u101 Z1935 101),Z2833⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,(R u84 Z1221 84),Z2250,(R u57 Z3106 57)⟩,⟨⟨Z632,Z4047,Z632,Z632⟩,Z1509,Z2392,Z3339⟩,⟨⟨Z790,Z4118,Z790,Z790⟩,Z1712,Z2652,Z3661⟩⟩,⟨⟨⟨Z293,Z3896,Z293,Z293⟩,Z1100,Z2011,Z2869⟩,⟨⟨Z486,Z3977,Z486,Z486⟩,Z1288,Z2270,(R u122 Z3197 122)⟩,⟨⟨Z679,Z4066,Z679,Z679⟩,Z1531,Z2432,Z3427⟩,⟨⟨(R u1 Z830 1),Z4135,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1773,(R u84 Z2688 84),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z915,(R Z4155 u50 50),Z915,Z915⟩,Z1862,Z2767⟩,⟨⟨(R u71 Z363 71),(R Z3928 u50 50),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1145 7),Z2061,Z2908⟩,⟨⟨Z546,Z4019,Z546,Z546⟩,(R u28 Z1395 28),Z2340,Z3298⟩,⟨⟨(R u7 Z716 7),Z4088,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1569,Z2484,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1000 84),(R u101 Z1899 101),Z2800⟩,⟨⟨(R u65 Z418 65),Z3947,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1202,(R (R Z2193 u44 44) u59 59),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R Z595 u92 92),Z4035,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2369,Z3316⟩,⟨⟨Z768,Z4106,Z768,Z768⟩,(R (R Z1653 u92 92) u95 95),(R Z2618 u59 59),Z3632⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3875,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1050,(R u101 Z1939 101),Z2839⟩,⟨⟨Z469,Z3964,Z469,Z469⟩,(R u84 Z1225 84),Z2256,(R u57 Z3116 57)⟩,⟨⟨Z641,Z4052,Z641,Z641⟩,Z1513,Z2406,Z3353⟩,⟨⟨Z796,Z4123,Z796,Z796⟩,(R Z1737 u50 50),(R (R Z2671 u20 20) u50 50),Z3668⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3903,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1105,Z2028,(R Z2880 u64 64)⟩,⟨⟨Z492,Z4000,Z492,Z492⟩,(R u28 Z1302 28),Z2275,Z3231⟩,⟨⟨Z687,Z4070,Z687,Z687⟩,Z1536,(R (R Z2460 u44 44) u64 64),Z3443⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4139,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1813,(R u84 Z2692 84),Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486810 ok2486810)
